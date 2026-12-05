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

public import Papers.arxiv_2608_31091.LinearEstimators

/-!
# Channel Bounds and Discussion Results (Section 4)

Formalizes the watermarking channel bounds and channel specializations from Section 4 of
`arXiv:2608.31091v1`:

* Proposition 1 (Eq. (11), general upper bound on $1 + \chi^2(Q_1 \Vert \bar{Q}_\alpha)$ in
  terms of $\underline{\epsilon} = \min_{w : Q_1[w] > 0} Q_0[w] / Q_1[w]$ and $\alpha$), plus the
  corollary $\alpha (1 + \chi^2(Q_1 \Vert \bar{Q}_\alpha)) \le 1$.
* Claim 1 (BEC): the true closed form
  $\chi^2(Q_1 \Vert \bar{Q}_\alpha) = \frac{(1-\epsilon)(1-\alpha)}{\alpha}$
  for $\mathrm{BEC}(\epsilon)$, together with an explicit counterexample refuting the paper's
  stated expression $\frac{1-\epsilon}{\alpha}$.
* Claim 2 (BSC): the exact closed form and upper bound $\le \frac{1}{\max\{\alpha, \epsilon\}}$
  for $\mathrm{BSC}(\epsilon)$ with $0 < \epsilon < 1/2$.
* Discussion bounds from Section 4.2: the Chebyshev deviation bound for memory terms and the
  support-$>1$ masking empirical marginal, unbiasedness, and variance identity (Eq. (13)).

## Main declarations

* `Papers.arxiv_2608_31091.minRatioQ0Q1`:
  $\underline{\epsilon} = \min_{w : Q_1[w] > 0} Q_0[w]/Q_1[w]$.
* `Papers.arxiv_2608_31091.chiSq_watermarkMarginal_le_of_minRatio`,
  `Papers.arxiv_2608_31091.one_add_chiSq_watermarkMarginal_le`: Proposition 1.
* `Papers.arxiv_2608_31091.mul_one_add_chiSq_watermarkMarginal_le_one`:
  $\alpha (1 + \chi^2(Q_1 \Vert \bar{Q}_\alpha)) \le 1$.
* `Papers.arxiv_2608_31091.becDist₀`, `Papers.arxiv_2608_31091.becDist₁`,
  `Papers.arxiv_2608_31091.bec_chiSqSimplex_eq`,
  `Papers.arxiv_2608_31091.bec_claim_counterexample`: corrected Claim 1 (BEC) and counterexample.
* `Papers.arxiv_2608_31091.bscDist₀`, `Papers.arxiv_2608_31091.bscDist₁`,
  `Papers.arxiv_2608_31091.bsc_chiSqSimplex_eq`, `Papers.arxiv_2608_31091.bsc_chiSqSimplex_le`:
  Claim 2 (BSC).
* `Papers.arxiv_2608_31091.unassisted_memTermG_le_chebyshev`,
  `Papers.arxiv_2608_31091.masked_coord_empirical_variance_eq`: Chebyshev memory-term bound and
  Section 4.2.3 Eq. (13) unrepresented-coordinate marginal/unbiasedness/variance theorem.

## Source correspondence

* `watermarking_arxiv.tex` (`arXiv:2608.31091v1`):
  Section 4.1 (Proposition 1 Eq. (11), Claim 1 BEC, Claim 2 BSC) and Section 4.2 (Eq. (13)).

## Formalization Notes

* Claim 1 (BEC, lines 279–281) states $\chi^2(Q_1 \Vert \bar{Q}_\alpha) = (1 - \epsilon)/\alpha$;
  the exact divergence is $(1 - \epsilon)(1 - \alpha)/\alpha$, and
  $1 + \chi^2 = (1 - \epsilon)/\alpha + \epsilon$.
  Refuted in `bec_claim_counterexample` at $\alpha = 1/2, \epsilon = 1/2$.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped ENNReal NNReal BigOperators unitInterval

namespace Papers.arxiv_2608_31091

/-! ### Proposition 1: general upper bound on 1 + chi^2(Q_1 || Qbar_alpha) -/

section WatermarkChannelBound

/-- Support of $Q_1$ is nonempty because $Q_1$ sums to $1$. -/
lemma supportQ1_nonempty {kW : ℕ} (Q₁ : Simplex kW) :
    (Finset.univ.filter fun w : Fin kW ↦ 0 < Q₁.1 w).Nonempty := by
  obtain ⟨w, hw⟩ := Q₁.2.exists_pos
  exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩⟩

/-- Minimum likelihood ratio $\underline{\epsilon} = \min_{w : Q_1[w] > 0} Q_0[w] / Q_1[w]$
over the support of $Q_1$. -/
noncomputable def minRatioQ0Q1 {kW : ℕ} (Q₀ Q₁ : Simplex kW) : ℝ :=
  (Finset.univ.filter fun w : Fin kW ↦ 0 < Q₁.1 w).inf' (supportQ1_nonempty Q₁)
    fun w ↦ Q₀.1 w / Q₁.1 w

/-- Unfolding formula for `minRatioQ0Q1`. -/
lemma minRatioQ0Q1_def {kW : ℕ} (Q₀ Q₁ : Simplex kW) :
    minRatioQ0Q1 Q₀ Q₁ =
      (Finset.univ.filter fun w : Fin kW ↦ 0 < Q₁.1 w).inf' (supportQ1_nonempty Q₁)
        fun w ↦ Q₀.1 w / Q₁.1 w := by rfl

/-- When $Q_1$ has full support, `minRatioQ0Q1` equals the unrestricted minimum over `Fin kW`. -/
lemma minRatioQ0Q1_eq_univ {kW : ℕ} (Q₀ Q₁ : Simplex kW) (hfull : ∀ w : Fin kW, 0 < Q₁.1 w)
    [Nonempty (Fin kW)] :
    minRatioQ0Q1 Q₀ Q₁ = Finset.univ.inf' Finset.univ_nonempty (fun w ↦ Q₀.1 w / Q₁.1 w) := by
  rw [minRatioQ0Q1_def]
  have hf : Finset.univ.filter (fun w : Fin kW ↦ 0 < Q₁.1 w) = Finset.univ :=
    Finset.filter_true_of_mem fun w _ ↦ hfull w
  simp [hf]

lemma minRatioQ0Q1_nonneg {kW : ℕ} (Q₀ Q₁ : Simplex kW) : 0 ≤ minRatioQ0Q1 Q₀ Q₁ := by
  rw [minRatioQ0Q1_def]
  exact Finset.le_inf' _ _ fun w hw ↦
    div_nonneg (Q₀.2.nonneg w) ((Finset.mem_filter.mp hw).2.le)

lemma minRatioQ0Q1_le_div {kW : ℕ} (Q₀ Q₁ : Simplex kW) {w : Fin kW} (hw : 0 < Q₁.1 w) :
    minRatioQ0Q1 Q₀ Q₁ ≤ Q₀.1 w / Q₁.1 w := by
  rw [minRatioQ0Q1_def]
  exact Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩)

lemma minRatioQ0Q1_le_one {kW : ℕ} (Q₀ Q₁ : Simplex kW) : minRatioQ0Q1 Q₀ Q₁ ≤ 1 := by
  by_contra! hgt
  let S : Finset (Fin kW) := Finset.univ.filter fun w : Fin kW ↦ 0 < Q₁.1 w
  have hlt : ∀ w ∈ S, Q₁.1 w < Q₀.1 w := fun w hw ↦ by
    have hwpos : 0 < Q₁.1 w := (Finset.mem_filter.mp hw).2
    have hle : minRatioQ0Q1 Q₀ Q₁ ≤ Q₀.1 w / Q₁.1 w := minRatioQ0Q1_le_div Q₀ Q₁ hwpos
    exact (lt_div_iff₀ hwpos).mp (hgt.trans_le hle) |>.trans_le' (by rw [one_mul])
  have hsum_q1 : ∑ w ∈ S, Q₁.1 w = 1 := by
    rw [← Q₁.2.sum_eq_one,
      ← Finset.sum_subset (Finset.filter_subset (fun w : Fin kW ↦ 0 < Q₁.1 w) Finset.univ)]
    intro w _ hwS
    have hle : Q₁.1 w ≤ 0 := by simpa [S] using hwS
    exact le_antisymm hle (Q₁.2.nonneg w)
  have hsum_lt : 1 < ∑ w ∈ S, Q₀.1 w := by
    rw [← hsum_q1]
    exact Finset.sum_lt_sum_of_nonempty (supportQ1_nonempty Q₁) hlt
  have hsum_le : ∑ w ∈ S, Q₀.1 w ≤ 1 := by
    rw [← Q₀.2.sum_eq_one]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ Finset.univ)
      fun w _ _ ↦ Q₀.2.nonneg w
  linarith

private lemma max_le_alpha_add_minRatio {kW : ℕ} (α : unitInterval) (Q₀ Q₁ : Simplex kW) :
    max (α : ℝ) (minRatioQ0Q1 Q₀ Q₁) ≤
      (α : ℝ) + minRatioQ0Q1 Q₀ Q₁ - (α : ℝ) * minRatioQ0Q1 Q₀ Q₁ := by
  have hα0 : 0 ≤ (α : ℝ) := unitInterval.nonneg α
  have hα1 : 0 ≤ 1 - (α : ℝ) := sub_nonneg.mpr (unitInterval.le_one α)
  have he0 : 0 ≤ minRatioQ0Q1 Q₀ Q₁ := minRatioQ0Q1_nonneg Q₀ Q₁
  have he1 : 0 ≤ 1 - minRatioQ0Q1 Q₀ Q₁ := sub_nonneg.mpr (minRatioQ0Q1_le_one Q₀ Q₁)
  refine max_le ?_ ?_
  · have h : 0 ≤ (1 - (α : ℝ)) * minRatioQ0Q1 Q₀ Q₁ := mul_nonneg hα1 he0
    linarith
  · have h : 0 ≤ (1 - minRatioQ0Q1 Q₀ Q₁) * (α : ℝ) := mul_nonneg he1 hα0
    linarith

lemma ac_watermarkMarginal_of_pos {kW : ℕ} {α : unitInterval} (Q₀ Q₁ : Simplex kW)
    (hpos : 0 < (α : ℝ) ∨ 0 < minRatioQ0Q1 Q₀ Q₁) :
    Q₁.toMeasure ≪ (watermarkMarginal α Q₀ Q₁).toMeasure := by
  rw [simplex_toMeasure_ac_iff]
  intro w hw
  by_contra h1
  have h1pos : 0 < Q₁.1 w := lt_of_le_of_ne (Q₁.2.nonneg w) (Ne.symm h1)
  have hmarg : 0 < (watermarkMarginal α Q₀ Q₁).1 w := by
    rw [watermarkMarginal_apply]
    rcases hpos with hα | he
    · have h0 : 0 ≤ (1 - (α : ℝ)) * Q₀.1 w :=
        mul_nonneg (sub_nonneg.mpr (unitInterval.le_one α)) (Q₀.2.nonneg w)
      linarith [mul_pos hα h1pos]
    · have h0 : 0 ≤ (α : ℝ) * Q₁.1 w := mul_nonneg (unitInterval.nonneg α) h1pos.le
      have hq0pos : 0 < Q₀.1 w := by
        have hdiv := minRatioQ0Q1_le_div Q₀ Q₁ h1pos
        have := lt_of_lt_of_le he hdiv
        exact (lt_div_iff₀ h1pos).mp this |>.trans_le' (by rw [zero_mul])
      rcases (unitInterval.le_one α).eq_or_lt with hα1 | hαlt1
      · rw [hα1] at *; linarith
      · have h1α : 0 < 1 - (α : ℝ) := sub_pos.mpr hαlt1
        linarith [mul_pos h1α hq0pos]
  linarith

/-- Channel $\chi^2$-divergence upper bound (real form): when `0 < α` or `0 < minRatioQ0Q1 Q₀ Q₁`,
$1 + \chi^2(Q_1 \Vert \bar{Q}_\alpha) \le
\frac{1}{\alpha + \underline{\epsilon} - \alpha \underline{\epsilon}} \le
\frac{1}{\max\{\alpha, \underline{\epsilon}\}}$. -/
theorem one_add_chiSq_watermarkMarginal_le {kW : ℕ} (α : unitInterval) (Q₀ Q₁ : Simplex kW)
    (hpos : 0 < (α : ℝ) ∨ 0 < minRatioQ0Q1 Q₀ Q₁) :
    1 + (chiSqSimplex Q₁ (watermarkMarginal α Q₀ Q₁)).toReal ≤
        1 / ((α : ℝ) + minRatioQ0Q1 Q₀ Q₁ - (α : ℝ) * minRatioQ0Q1 Q₀ Q₁) ∧
      1 / ((α : ℝ) + minRatioQ0Q1 Q₀ Q₁ - (α : ℝ) * minRatioQ0Q1 Q₀ Q₁) ≤
        1 / max (α : ℝ) (minRatioQ0Q1 Q₀ Q₁) := by
  set ueps := minRatioQ0Q1 Q₀ Q₁
  have hmax_pos : 0 < max (α : ℝ) ueps := lt_max_iff.mpr hpos
  have hden_pos : 0 < (α : ℝ) + ueps - (α : ℝ) * ueps :=
    hmax_pos.trans_le (max_le_alpha_add_minRatio α Q₀ Q₁)
  have hac := ac_watermarkMarginal_of_pos Q₀ Q₁ hpos
  have hsum := one_add_toReal_chiSqSimplex_eq hac
  have hterm : ∀ w : Fin kW,
      Q₁.1 w ^ 2 / (watermarkMarginal α Q₀ Q₁).1 w ≤
        Q₁.1 w * (1 / ((α : ℝ) + ueps - (α : ℝ) * ueps)) := fun w ↦ by
    rcases (Q₁.2.nonneg w).eq_or_lt with hw0 | hwpos
    · simp [← hw0]
    · have hqbar_pos : 0 < (watermarkMarginal α Q₀ Q₁).1 w := by
        by_contra hle
        have h0 : (watermarkMarginal α Q₀ Q₁).1 w = 0 :=
          le_antisymm (not_lt.mp hle) ((watermarkMarginal α Q₀ Q₁).2.nonneg w)
        exact hwpos.ne' ((simplex_toMeasure_ac_iff Q₁ _).mp hac w h0)
      have hdiv : ueps ≤ Q₀.1 w / Q₁.1 w := minRatioQ0Q1_le_div Q₀ Q₁ hwpos
      have hq0_ge : ueps * Q₁.1 w ≤ Q₀.1 w := (le_div_iff₀ hwpos).mp hdiv
      have hqbar_ge : ((α : ℝ) + ueps - (α : ℝ) * ueps) * Q₁.1 w ≤
          (watermarkMarginal α Q₀ Q₁).1 w := by
        rw [watermarkMarginal_apply]
        have h1α : 0 ≤ 1 - (α : ℝ) := sub_nonneg.mpr (unitInterval.le_one α)
        calc ((α : ℝ) + ueps - (α : ℝ) * ueps) * Q₁.1 w
            = (α : ℝ) * Q₁.1 w + (1 - (α : ℝ)) * (ueps * Q₁.1 w) := by ring
          _ ≤ (α : ℝ) * Q₁.1 w + (1 - (α : ℝ)) * Q₀.1 w := by gcongr
      rw [div_le_iff₀ hqbar_pos, one_div]
      have hmul : Q₁.1 w * (((α : ℝ) + ueps - (α : ℝ) * ueps) * Q₁.1 w) ≤
          Q₁.1 w * (watermarkMarginal α Q₀ Q₁).1 w :=
        mul_le_mul_of_nonneg_left hqbar_ge hwpos.le
      calc Q₁.1 w ^ 2
          = ((α : ℝ) + ueps - (α : ℝ) * ueps)⁻¹ *
              (Q₁.1 w * (((α : ℝ) + ueps - (α : ℝ) * ueps) * Q₁.1 w)) := by
            field_simp [hden_pos.ne']
        _ ≤ ((α : ℝ) + ueps - (α : ℝ) * ueps)⁻¹ *
              (Q₁.1 w * (watermarkMarginal α Q₀ Q₁).1 w) := by
            gcongr
        _ = Q₁.1 w * ((α : ℝ) + ueps - (α : ℝ) * ueps)⁻¹ *
              (watermarkMarginal α Q₀ Q₁).1 w := by ring
  have h1 : 1 + (chiSqSimplex Q₁ (watermarkMarginal α Q₀ Q₁)).toReal ≤
      1 / ((α : ℝ) + ueps - (α : ℝ) * ueps) := by
    calc 1 + (chiSqSimplex Q₁ (watermarkMarginal α Q₀ Q₁)).toReal
        = ∑ w : Fin kW, Q₁.1 w ^ 2 / (watermarkMarginal α Q₀ Q₁).1 w := hsum
      _ ≤ ∑ w : Fin kW, Q₁.1 w * (1 / ((α : ℝ) + ueps - (α : ℝ) * ueps)) :=
          Finset.sum_le_sum fun w _ ↦ hterm w
      _ = (∑ w : Fin kW, Q₁.1 w) * (1 / ((α : ℝ) + ueps - (α : ℝ) * ueps)) :=
          (Finset.sum_mul _ _ _).symm
      _ = 1 / ((α : ℝ) + ueps - (α : ℝ) * ueps) := by rw [Q₁.2.sum_eq_one, one_mul]
  have h2 : 1 / ((α : ℝ) + ueps - (α : ℝ) * ueps) ≤ 1 / max (α : ℝ) ueps :=
    one_div_le_one_div_of_le hmax_pos (max_le_alpha_add_minRatio α Q₀ Q₁)
  exact ⟨h1, h2⟩

/-- Extended-nonnegative unconditional upper bound on $1 + \chi^2(Q_1 \Vert \bar{Q}_\alpha)$ valid
for all `α : unitInterval`. -/
theorem chiSq_watermarkMarginal_le_of_minRatio {kW : ℕ} (α : unitInterval) (Q₀ Q₁ : Simplex kW) :
    1 + chiSqSimplex Q₁ (watermarkMarginal α Q₀ Q₁) ≤
        (ENNReal.ofReal ((α : ℝ) + minRatioQ0Q1 Q₀ Q₁ - (α : ℝ) * minRatioQ0Q1 Q₀ Q₁))⁻¹ ∧
      (ENNReal.ofReal ((α : ℝ) + minRatioQ0Q1 Q₀ Q₁ - (α : ℝ) * minRatioQ0Q1 Q₀ Q₁))⁻¹ ≤
        (ENNReal.ofReal (max (α : ℝ) (minRatioQ0Q1 Q₀ Q₁)))⁻¹ := by
  set ueps := minRatioQ0Q1 Q₀ Q₁
  rcases eq_or_lt_of_le ((unitInterval.nonneg α).trans (le_max_left (α : ℝ) ueps)) with
      hmax0 | hmaxpos
  · have hα0 : (α : ℝ) = 0 :=
      le_antisymm (hmax0 ▸ le_max_left (α : ℝ) ueps) (unitInterval.nonneg α)
    have he0 : ueps = 0 :=
      le_antisymm (hmax0 ▸ le_max_right (α : ℝ) ueps) (minRatioQ0Q1_nonneg Q₀ Q₁)
    simp [hα0, he0]
  · have hpos : 0 < (α : ℝ) ∨ 0 < ueps := lt_max_iff.mp hmaxpos
    obtain ⟨h1, h2⟩ := one_add_chiSq_watermarkMarginal_le α Q₀ Q₁ hpos
    have hfin :=
      chiSqSimplex_watermarkMarginal_ne_top_of_ac (ac_watermarkMarginal_of_pos Q₀ Q₁ hpos)
    have hden_pos : 0 < (α : ℝ) + ueps - (α : ℝ) * ueps :=
      hmaxpos.trans_le (max_le_alpha_add_minRatio α Q₀ Q₁)
    refine ⟨?_, ?_⟩
    · rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_toReal hfin,
        ← ENNReal.ofReal_add zero_le_one ENNReal.toReal_nonneg,
        ← ENNReal.ofReal_inv_of_pos hden_pos]
      exact ENNReal.ofReal_le_ofReal (by simpa [one_div] using h1)
    · rw [← ENNReal.ofReal_inv_of_pos hden_pos, ← ENNReal.ofReal_inv_of_pos hmaxpos]
      exact ENNReal.ofReal_le_ofReal (by simpa [one_div] using h2)
where
  chiSqSimplex_watermarkMarginal_ne_top_of_ac {Qₐ Q_b : Simplex kW}
      (hac : Qₐ.toMeasure ≪ Q_b.toMeasure) : chiSqSimplex Qₐ Q_b ≠ ⊤ := by
    rw [chiSqSimplex_eq_ofReal_sum_of_ac hac]
    exact ENNReal.ofReal_ne_top

/-- Alpha-scaled channel bound: $\alpha (1 + \chi^2(Q_1 \Vert \bar{Q}_\alpha)) \le 1$
for all $\alpha \in [0, 1]$ and watermark channel distributions $Q_0, Q_1$. -/
lemma mul_one_add_chiSq_watermarkMarginal_le_one {kW : ℕ} (α : unitInterval)
    (Q₀ Q₁ : Simplex kW) :
    (α : ℝ) * (1 + (chiSqSimplex Q₁ (watermarkMarginal α Q₀ Q₁)).toReal) ≤ 1 := by
  rcases (unitInterval.nonneg α).eq_or_lt with h0 | hα
  · rw [← h0, zero_mul]; exact zero_le_one
  · have h := (one_add_chiSq_watermarkMarginal_le α Q₀ Q₁ (Or.inl hα)).1.trans
      (one_add_chiSq_watermarkMarginal_le α Q₀ Q₁ (Or.inl hα)).2
    have hmax : 1 / max (α : ℝ) (minRatioQ0Q1 Q₀ Q₁) ≤ 1 / (α : ℝ) :=
      one_div_le_one_div_of_le hα (le_max_left _ _)
    have hle : 1 + (chiSqSimplex Q₁ (watermarkMarginal α Q₀ Q₁)).toReal ≤ 1 / (α : ℝ) :=
      h.trans hmax
    calc (α : ℝ) * (1 + (chiSqSimplex Q₁ (watermarkMarginal α Q₀ Q₁)).toReal)
        ≤ (α : ℝ) * (1 / (α : ℝ)) := mul_le_mul_of_nonneg_left hle hα.le
      _ = 1 := mul_one_div_cancel hα.ne'

end WatermarkChannelBound

/-! ### Channel specializations: Claim 1 (BEC, corrected with counterexample) and Claim 2 (BSC) -/

section ChannelClaims

/-- Output distribution of a binary erasure channel `BEC(ε)` on `Fin 3` (`0` = 0, `1` = 1,
`2` = erasure) given input `0`. -/
def becDist₀ (ε : unitInterval) : Simplex 3 :=
  ⟨![1 - (ε : ℝ), 0, (ε : ℝ)], by
    refine isProbDist_iff.mpr ⟨fun w ↦ ?_, ?_⟩
    · fin_cases w <;> simp [sub_nonneg.mpr (unitInterval.le_one ε), unitInterval.nonneg ε]
    · simp [Fin.sum_univ_three]⟩

/-- Output distribution of a binary erasure channel `BEC(ε)` on `Fin 3` (`0` = 0, `1` = 1,
`2` = erasure) given input `1`. -/
def becDist₁ (ε : unitInterval) : Simplex 3 :=
  ⟨![0, 1 - (ε : ℝ), (ε : ℝ)], by
    refine isProbDist_iff.mpr ⟨fun w ↦ ?_, ?_⟩
    · fin_cases w <;> simp [sub_nonneg.mpr (unitInterval.le_one ε), unitInterval.nonneg ε]
    · simp [Fin.sum_univ_three]⟩

/-- Exact Pearson $\chi^2$-divergence for `BEC(ε)`:
when `0 < α`, $\chi^2(Q_1 \Vert \bar{Q}_\alpha) = \frac{(1 - \epsilon)(1 - \alpha)}{\alpha}$
and $1 + \chi^2(Q_1 \Vert \bar{Q}_\alpha) = \frac{1 - \epsilon}{\alpha} + \epsilon$. -/
theorem bec_chiSqSimplex_eq {α ε : unitInterval} (hα : 0 < (α : ℝ)) :
    (chiSqSimplex (becDist₁ ε) (watermarkMarginal α (becDist₀ ε) (becDist₁ ε))).toReal =
        (1 - (ε : ℝ)) * (1 - (α : ℝ)) / (α : ℝ) ∧
      1 + (chiSqSimplex (becDist₁ ε) (watermarkMarginal α (becDist₀ ε) (becDist₁ ε))).toReal =
        (1 - (ε : ℝ)) / (α : ℝ) + (ε : ℝ) := by
  have hac : (becDist₁ ε).toMeasure ≪ (watermarkMarginal α (becDist₀ ε) (becDist₁ ε)).toMeasure :=
    ac_watermarkMarginal_of_pos (becDist₀ ε) (becDist₁ ε) (Or.inl hα)
  have h1 := one_add_toReal_chiSqSimplex_eq hac
  rw [Fin.sum_univ_three] at h1
  simp only [becDist₀, becDist₁, watermarkMarginal_apply, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val] at h1
  have hsimp : (0 : ℝ) ^ 2 / ((α : ℝ) * 0 + (1 - (α : ℝ)) * (1 - (ε : ℝ))) +
      (1 - (ε : ℝ)) ^ 2 / ((α : ℝ) * (1 - (ε : ℝ)) + (1 - (α : ℝ)) * 0) +
      (ε : ℝ) ^ 2 / ((α : ℝ) * (ε : ℝ) + (1 - (α : ℝ)) * (ε : ℝ)) =
      (1 - (ε : ℝ)) / (α : ℝ) + (ε : ℝ) := by
    have h0 : (0 : ℝ) ^ 2 / ((α : ℝ) * 0 + (1 - (α : ℝ)) * (1 - (ε : ℝ))) = 0 := by simp
    have h1term : (1 - (ε : ℝ)) ^ 2 / ((α : ℝ) * (1 - (ε : ℝ)) + (1 - (α : ℝ)) * 0) =
        (1 - (ε : ℝ)) / (α : ℝ) := by
      by_cases hε : (1 - (ε : ℝ)) = 0
      · simp [hε]
      · field_simp [hα.ne', hε]; ring
    have h2term : (ε : ℝ) ^ 2 / ((α : ℝ) * (ε : ℝ) + (1 - (α : ℝ)) * (ε : ℝ)) = (ε : ℝ) := by
      by_cases hε0 : (ε : ℝ) = 0
      · simp [hε0]
      · have hsum : (α : ℝ) * (ε : ℝ) + (1 - (α : ℝ)) * (ε : ℝ) = (ε : ℝ) := by ring
        rw [hsum, sq, mul_div_cancel_right₀ _ hε0]
    rw [h0, zero_add, h1term, h2term]
  have h1' : 1 + (chiSqSimplex (becDist₁ ε)
      (watermarkMarginal α (becDist₀ ε) (becDist₁ ε))).toReal =
      (1 - (ε : ℝ)) / (α : ℝ) + (ε : ℝ) := h1.trans hsimp
  refine ⟨?_, h1'⟩
  have hdiff : (1 - (ε : ℝ)) / (α : ℝ) + (ε : ℝ) - 1 =
      (1 - (ε : ℝ)) * (1 - (α : ℝ)) / (α : ℝ) := by
    field_simp [hα.ne']; ring
  linarith

/-- Explicit counterexample showing that for `BEC(ε)` at $\alpha = 1/2$, $\epsilon = 1/2$,
$\chi^2(Q_1 \Vert \bar{Q}_\alpha) = 1/2 \ne (1 - \epsilon)/\alpha = 1$. -/
theorem bec_claim_counterexample :
    let α : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    let ε : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    (chiSqSimplex (becDist₁ ε) (watermarkMarginal α (becDist₀ ε) (becDist₁ ε))).toReal = 1 / 2 ∧
      (1 - (ε : ℝ)) / (α : ℝ) = 1 ∧
      (chiSqSimplex (becDist₁ ε) (watermarkMarginal α (becDist₀ ε) (becDist₁ ε))).toReal ≠
        (1 - (ε : ℝ)) / (α : ℝ) := by
  intro α ε
  have h := (bec_chiSqSimplex_eq (α := α) (ε := ε) (by norm_num [α])).1
  have hv : (chiSqSimplex (becDist₁ ε)
      (watermarkMarginal α (becDist₀ ε) (becDist₁ ε))).toReal = 1 / 2 := by
    rw [h]; norm_num [α, ε]
  refine ⟨hv, by norm_num [α, ε], ?_⟩
  rw [hv]; norm_num [α, ε]

/-- Output distribution of a binary symmetric channel `BSC(ε)` given input `0`. -/
def bscDist₀ (ε : unitInterval) : Simplex 2 :=
  ⟨binaryPrior (1 - (ε : ℝ)), isProbDist_binaryPrior
    (sub_nonneg.mpr (unitInterval.le_one ε)) (by linarith [unitInterval.nonneg ε])⟩

/-- Output distribution of a binary symmetric channel `BSC(ε)` given input `1`. -/
def bscDist₁ (ε : unitInterval) : Simplex 2 :=
  ⟨binaryPrior (ε : ℝ), isProbDist_binaryPrior (unitInterval.nonneg ε) (unitInterval.le_one ε)⟩

/-- Closed-form Pearson $\chi^2$-divergence for `BSC(ε)` with
$0 < \epsilon < 1/2$ and $\alpha \in [0, 1)$. -/
theorem bsc_chiSqSimplex_eq {α ε : unitInterval} (hε0 : 0 < (ε : ℝ)) (hε1 : (ε : ℝ) < 1 / 2)
    (hα1 : (α : ℝ) < 1) :
    (chiSqSimplex (bscDist₁ ε) (watermarkMarginal α (bscDist₀ ε) (bscDist₁ ε))).toReal =
      (1 - 2 * (ε : ℝ)) *
        (1 / ((α : ℝ) / (1 - (α : ℝ)) + (ε : ℝ) / (1 - (ε : ℝ))) -
         1 / ((α : ℝ) / (1 - (α : ℝ)) + (1 - (ε : ℝ)) / (ε : ℝ))) := by
  have h1α : 0 < 1 - (α : ℝ) := sub_pos.mpr hα1
  have h1ε : 0 < 1 - (ε : ℝ) := by linarith
  have hq0_pos : 0 < (watermarkMarginal α (bscDist₀ ε) (bscDist₁ ε)).1 0 := by
    simp only [bscDist₀, bscDist₁, watermarkMarginal_apply, Fin.isValue, binaryPrior_zero]
    have ha0 : 0 ≤ (α : ℝ) * (ε : ℝ) := mul_nonneg (unitInterval.nonneg α) hε0.le
    linarith [mul_pos h1α h1ε]
  have hq1_pos : 0 < (watermarkMarginal α (bscDist₀ ε) (bscDist₁ ε)).1 1 := by
    simp only [bscDist₀, bscDist₁, watermarkMarginal_apply, Fin.isValue, binaryPrior_one]
    have ha0 : 0 ≤ (α : ℝ) * (1 - (ε : ℝ)) := mul_nonneg (unitInterval.nonneg α) h1ε.le
    linarith [mul_pos h1α hε0]
  have hac : (bscDist₁ ε).toMeasure ≪
      (watermarkMarginal α (bscDist₀ ε) (bscDist₁ ε)).toMeasure := by
    rw [simplex_toMeasure_ac_iff]
    intro w hw
    fin_cases w <;> dsimp at hw
    · linarith [hq0_pos]
    · linarith [hq1_pos]
  have h1 := one_add_toReal_chiSqSimplex_eq hac
  rw [Fin.sum_univ_two] at h1
  simp only [bscDist₀, bscDist₁, watermarkMarginal_apply, Fin.isValue, binaryPrior_zero,
    binaryPrior_one, sub_sub_cancel] at h1 hq0_pos hq1_pos ⊢
  set q0 : ℝ := (α : ℝ) * (ε : ℝ) + (1 - (α : ℝ)) * (1 - (ε : ℝ))
  set q1 : ℝ := (α : ℝ) * (1 - (ε : ℝ)) + (1 - (α : ℝ)) * (ε : ℝ)
  have hq0ne : q0 ≠ 0 := hq0_pos.ne'
  have hq1ne : q1 ≠ 0 := hq1_pos.ne'
  have hsumq : q0 + q1 = 1 := by dsimp [q0, q1]; ring
  have hd1 : (α : ℝ) / (1 - (α : ℝ)) + (ε : ℝ) / (1 - (ε : ℝ)) =
      q1 / ((1 - (α : ℝ)) * (1 - (ε : ℝ))) := by
    dsimp [q1]; field_simp [h1α.ne', h1ε.ne']
  have hd2 : (α : ℝ) / (1 - (α : ℝ)) + (1 - (ε : ℝ)) / (ε : ℝ) =
      q0 / ((1 - (α : ℝ)) * (ε : ℝ)) := by
    dsimp [q0]; field_simp [h1α.ne', hε0.ne']
  rw [hd1, hd2, one_div_div, one_div_div]
  have hid : (ε : ℝ) ^ 2 / q0 + (1 - (ε : ℝ)) ^ 2 / q1 - 1 =
      (1 - 2 * (ε : ℝ)) * ((1 - (α : ℝ)) * (1 - (ε : ℝ)) / q1 - (1 - (α : ℝ)) * (ε : ℝ) / q0) := by
    field_simp [hq0ne, hq1ne]
    dsimp [q0, q1]
    ring
  linarith

/-- Pearson $\chi^2$-divergence upper bound for `BSC(ε)`: for $0 < \epsilon < 1/2$ and any
$\alpha \in [0, 1]$, $\chi^2(Q_1 \Vert \bar{Q}_\alpha) \le \frac{1}{\max\{\alpha, \epsilon\}}$. -/
theorem bsc_chiSqSimplex_le {α ε : unitInterval} (hε0 : 0 < (ε : ℝ)) (hε1 : (ε : ℝ) < 1 / 2) :
    (chiSqSimplex (bscDist₁ ε) (watermarkMarginal α (bscDist₀ ε) (bscDist₁ ε))).toReal ≤
      1 / max (α : ℝ) (ε : ℝ) := by
  have hueps : (ε : ℝ) ≤ minRatioQ0Q1 (bscDist₀ ε) (bscDist₁ ε) := by
    rw [minRatioQ0Q1_def]
    refine Finset.le_inf' _ _ fun w _ ↦ ?_
    fin_cases w <;> dsimp
    · simp only [bscDist₀, bscDist₁, binaryPrior_zero]
      have h1ε : (ε : ℝ) < 1 - (ε : ℝ) := by linarith
      rw [le_div_iff₀ hε0]
      nlinarith [hε0, h1ε]
    · simp only [bscDist₀, bscDist₁, binaryPrior_one, sub_sub_cancel]
      have h1ε : 0 < 1 - (ε : ℝ) := by linarith
      rw [le_div_iff₀ h1ε]
      nlinarith [hε0, hε1]
  have hpos : 0 < (α : ℝ) ∨ 0 < minRatioQ0Q1 (bscDist₀ ε) (bscDist₁ ε) :=
    Or.inr (hε0.trans_le hueps)
  have hprop := one_add_chiSq_watermarkMarginal_le α (bscDist₀ ε) (bscDist₁ ε) hpos
  have hmax : 1 / max (α : ℝ) (minRatioQ0Q1 (bscDist₀ ε) (bscDist₁ ε)) ≤ 1 / max (α : ℝ) (ε : ℝ) :=
    one_div_le_one_div_of_le (lt_max_iff.mpr (Or.inr hε0)) (max_le_max_left _ hueps)
  linarith [hprop.1, hprop.2, hmax]

end ChannelClaims

/-! ### Discussion bounds from Section 4.2 -/

section MaskingDiscussion

/-- Chebyshev deviation bound for memory terms: for `k ≥ 1`, any estimator sequence with
per-coordinate MSE bounded by `σSq` satisfies $g_{t+1}(\rho) \le \frac{\sigma^2}{\rho^2}$
(in particular $g_{t+1}(1/(4k)) \le 16 k^2 \sigma^2$). -/
lemma unassisted_memTermG_le_chebyshev {k : ℕ} [NeZero k] (n : ℕ → ℕ) (α : ℕ → unitInterval)
    {U : ℕ → Type*} [∀ i, MeasurableSpace (U i)] (μU : Measure (∀ i, U i))
    [IsProbabilityMeasure μU]
    (est : ∀ i, ((j : Fin (i + 1)) → U j.1) → UDataHist n k i → Simplex k)
    (hest : ∀ i h, Measurable (fun u ↦ est i u h)) (t : ℕ) {ρ σSq : ℝ} (hρ : 0 < ρ)
    (hmse : ∀ (p : Simplex k) (x : Fin k),
      ∫ uh, ((est t uh.1 uh.2).1 x - p.1 x) ^ 2 ∂(unassistedKernel n α μU est hest t p) ≤ σSq) :
    memTermG n α μU est hest (t + 1) ρ ≤ σSq / ρ ^ 2 := by
  have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp (NeZero.pos k)
  have : Nonempty (Simplex k) :=
    ⟨⟨Pi.single ⟨0, NeZero.pos k⟩ 1, isProbDist_pi_single _⟩⟩
  rw [memTermG_succ]
  refine ciSup_le fun p ↦ ciSup_le fun x ↦ ?_
  set μ := unassistedKernel n α μU est hest t p
  set f : (((j : Fin (t + 1)) → U j.1) × UDataHist n k t) → ℝ :=
    fun uh ↦ ((est t uh.1 uh.2).1 x - p.1 x) ^ 2
  have hf_meas : Measurable f := by
    have hest' : Measurable (fun uh : ((j : Fin (t + 1)) → U j.1) × UDataHist n k t ↦
        est t uh.1 uh.2) :=
      measurable_from_prod_countable_left (hest t)
    exact ((measurable_pi_apply x).comp (measurable_subtype_coe.comp hest') |>.sub
      measurable_const).pow_const 2
  have hf_bdd : ∀ uh, f uh ≤ 1 := fun uh ↦ by
    have h1 := Set.mem_Icc.mp ((est t uh.1 uh.2).2.mem_Icc x)
    have h2 := Set.mem_Icc.mp (p.2.mem_Icc x)
    have hab : |(est t uh.1 uh.2).1 x - p.1 x| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    simpa [f, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hab 2
  have hf_int : Integrable f μ :=
    Integrable.of_bound hf_meas.aestronglyMeasurable 1 (ae_of_all _ fun uh ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hf_bdd uh)
  have hset : {uh | ρ ≤ |(est t uh.1 uh.2).1 x - p.1 x|} = {uh | ρ ^ 2 ≤ f uh} := by
    ext uh
    simp only [Set.mem_ofPred_eq, f]
    rw [← sq_abs ((est t uh.1 uh.2).1 x - p.1 x), sq_le_sq₀ hρ.le (abs_nonneg _)]
  rw [hset]
  have hmarkov :=
    mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun uh ↦ sq_nonneg _) hf_int (ρ ^ 2)
  have hρ2 : 0 < ρ ^ 2 := sq_pos_of_pos hρ
  calc μ.real {uh | ρ ^ 2 ≤ f uh}
      ≤ (∫ uh, f uh ∂μ) / ρ ^ 2 := (le_div_iff₀ hρ2).mpr (by linarith)
    _ ≤ σSq / ρ ^ 2 := div_le_div_of_nonneg_right (hmse p x) hρ2.le

/-- When coordinate `x` is absent from `qhat` (`qhat.1 x = 0`), a single stage draw places mass
`α * p[x]` on `x`, the corrected empirical estimator `(1 / α) * p_emp[x]` equals
`intermediateEst`, is unbiased for `p[x]`, and has exact variance
`p[x] * (1 - α * p[x]) / (n * α)`. -/
theorem masked_coord_empirical_variance_eq {k n : ℕ} (hn : 0 < n) {α : unitInterval}
    (hα : 0 < (α : ℝ)) (p qhat : Simplex k) (x : Fin k) (hq : qhat.1 x = 0) :
    unassistedSingleSample p α qhat {x} = ENNReal.ofReal ((α : ℝ) * p.1 x) ∧
      (∀ X : Fin n → Fin k,
        (1 / (α : ℝ)) * (empiricalDist hn X).1 x = intermediateEst hn α qhat X x) ∧
      (∫ X, (1 / (α : ℝ)) * (empiricalDist hn X).1 x
          ∂(unassistedBatchMeasure n p α qhat) = p.1 x) ∧
      (∫ X, ((1 / (α : ℝ)) * (empiricalDist hn X).1 x - p.1 x) ^ 2
          ∂(unassistedBatchMeasure n p α qhat) =
        p.1 x * (1 - (α : ℝ) * p.1 x) / ((n : ℝ) * (α : ℝ))) := by
  have hsingle : unassistedSingleSample p α qhat {x} = ENNReal.ofReal ((α : ℝ) * p.1 x) := by
    rw [unassistedSingleSample_singleton, hq, mul_zero, zero_add]
  have hest : ∀ X : Fin n → Fin k,
      (1 / (α : ℝ)) * (empiricalDist hn X).1 x = intermediateEst hn α qhat X x := fun X ↦ by
    rw [intermediateEst_apply, hq, mul_zero, sub_zero]
  have hunb : ∫ X, (1 / (α : ℝ)) * (empiricalDist hn X).1 x
      ∂(unassistedBatchMeasure n p α qhat) = p.1 x := by
    simp_rw [hest]
    exact integral_intermediateEst_apply hn hα p qhat x
  have hvar : ∫ X, ((1 / (α : ℝ)) * (empiricalDist hn X).1 x - p.1 x) ^ 2
      ∂(unassistedBatchMeasure n p α qhat) =
      p.1 x * (1 - (α : ℝ) * p.1 x) / ((n : ℝ) * (α : ℝ)) := by
    simp_rw [hest]
    rw [integral_sq_sub_intermediateEst_apply hn hα p qhat x, hq, mul_zero, add_zero]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    field_simp [hn0, hα.ne']
  exact ⟨hsingle, hest, hunb, hvar⟩

end MaskingDiscussion

end Papers.arxiv_2608_31091
