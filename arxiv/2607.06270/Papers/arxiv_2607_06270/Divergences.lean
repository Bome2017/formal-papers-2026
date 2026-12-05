module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oren Richter, Adi Ben-Ari, Tom Talpir, Elad
   Schneidman, "Sample complexity bounds for the Jensen-Shannon divergence", arXiv:2607.06270
   (v1), https://arxiv.org/abs/2607.06270. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.RateDistortion.InformationBottleneck.CoarseGraining
public import PaperLib.InformationTheory.RateDistortion.InformationBottleneck.SideInformation
public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import PaperLib.InformationTheory.KullbackLeibler.JensenShannonMetric
public import PaperLib.InformationTheory.Cryptography.LinearHashSmoothing.Distances
public import PaperLib.InformationTheory.Renyi.Salicru
public import PaperLib.InformationTheory.Renyi.SkewedBhattacharyya

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Jensen–Shannon, Bhattacharyya, Hellinger, and Chernoff Divergences

This module establishes base-$2$ normalizations and canonical bridges on `PMF` for the divergence
quantities appearing in `main.tex` (`arXiv:2607.06270v1`):
Kullback–Leibler divergence in bits (`InformationTheory.pmfKLDivBase2`), weighted and midpoint
base-$2$ Jensen–Shannon divergence (`weightedJsDiv2`, `jsDiv2`), Bhattacharyya coefficient and
distance (`InformationTheory.pmfSkewedBhattacharyyaCoeff (1 / 2)`,
`InformationTheory.pmfSkewedBhattacharyyaDiv (1 / 2)`), squared Hellinger distance
(`hellingerDistSq`, matching the paper's $\frac{1}{2}\sum (\sqrt{P(x)} - \sqrt{Q(x)})^2$
convention), and Chernoff information (`chernoffInfo`).

## Main declarations

- `Papers.arxiv_2607_06270.weightedJsDiv2`: base-$2$ $w$-weighted Jensen–Shannon divergence.
- `Papers.arxiv_2607_06270.jsDiv2`: base-$2$ midpoint Jensen–Shannon divergence in bits, with
  `[0, 1]` bounds, faithfulness, disjoint-support characterization, coarse-graining monotonicity,
  and the metric triangle inequality via `InformationTheory.WithJSDist`.
- `Papers.arxiv_2607_06270.hellingerDistSq`: squared Hellinger distance
  $\frac{1}{2} \cdot \mathrm{hellingerSq}$, bridged to `1 - pmfSkewedBhattacharyyaCoeff (1 / 2)`.
- `Papers.arxiv_2607_06270.chernoffInfo`: Chernoff information
  $\sup_{\gamma \in [0, 1]} \mathcal{B}_\gamma(P \Vert Q)$ and its attainment theorem on full
  supports.

## Source correspondence

Source file: `main.tex` (`arXiv:2607.06270v1`):

- Equations `(1)`–`(2)` and Introduction properties (lines 40–52):
  `weightedJsDiv2`, `jsDiv2`, `jsDiv2_eq_weightedJsDiv2_half`, `jsDiv2_eq_half_pmfKLDivBase2_add`,
  `jsDiv2_nonneg`, `jsDiv2_eq_zero_iff`, `jsDiv2_pos_iff`, `jsDiv2_le_one`,
  `jsDiv2_eq_one_iff_disjoint`, `jsDiv2_lt_one_of_support_eq_univ`, `jsDiv2_map_le`,
  `sqrt_jsDiv2_triangle`.
- Equations `\label{eq:bhattacharyya_coeff}`,
  `\label{eq:hellinger_def}` (lines 116–130):
  `pmfSkewedBhattacharyyaCoeff_half_eq_sum_sqrt`,
  `pmfSkewedBhattacharyyaCoeff_half_eq_hellingerAffinity`,
  `pmfSkewedBhattacharyyaDiv_half_eq_toReal_bhattacharyyaDist`,
  `hellingerDistSq`, `hellingerDistSq_eq_one_sub_bhattacharyyaCoeff`,
  `hellingerDistSq_eq_half_sum_sq_sub_sqrt`.
- Equation `\label{eq:chernoff_def}` (lines 105–108):
  `chernoffInfo`, `continuousOn_pmfSkewedBhattacharyyaDiv`,
  `exists_isGreatest_pmfSkewedBhattacharyyaDiv`, `le_chernoffInfo_of_mem_Icc`.
-/

public section

open InformationTheory MeasureTheory PaperLib.InformationTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2607_06270

/-! ### Base-2 Kullback–Leibler, Jensen–Shannon, and Hellinger divergences on `PMF` -/

section BaseTwoDivergences

variable {X Y : Type*}

/-- Bridge between the canonical measurable-space-free base-$2$ divergence `pmfKLDivBase2` and
`klDivBase 2` on any measurable singleton space. -/
theorem pmfKLDivBase2_eq_klDivBase [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    {P Q : PMF X} (hsub : P.support ⊆ Q.support) :
    pmfKLDivBase2 P Q = klDivBase 2 P Q := by
  rw [pmfKLDivBase2_eq_toReal_klDiv_div hsub, klDivBase_eq]

/-- The $w$-weighted base-$2$ Jensen–Shannon divergence $D_{\mathrm{JS}}^{(w)}(P \Vert Q)$ in bits
for $w \in [0, 1]$, normalized from `InformationTheory.weightedJensenShannonDiv` on the discrete
measurable space `⊤`. -/
noncomputable def weightedJsDiv2 (w : ℝ≥0) (_hw : w ≤ 1) (P Q : PMF X) : ℝ :=
  (@weightedJensenShannonDiv X ⊤ w (1 - w)
    (@PMF.toMeasure X ⊤ P) (@PMF.toMeasure X ⊤ Q)).toReal / Real.log 2

/-- Unfolding formula for `weightedJsDiv2`. -/
theorem weightedJsDiv2_def (w : ℝ≥0) (hw : w ≤ 1) (P Q : PMF X) :
    weightedJsDiv2 w hw P Q =
      (@weightedJensenShannonDiv X ⊤ w (1 - w)
        (@PMF.toMeasure X ⊤ P) (@PMF.toMeasure X ⊤ Q)).toReal / Real.log 2 := by
  rfl

/-- The $w$-weighted Jensen–Shannon divergence from any `PMF` to itself is zero. -/
@[simp, grind =]
theorem weightedJsDiv2_self (w : ℝ≥0) (hw : w ≤ 1) (P : PMF X) :
    weightedJsDiv2 w hw P P = 0 := by
  let _ : MeasurableSpace X := ⊤
  rw [weightedJsDiv2_def,
    weightedJensenShannonDiv_self (add_tsub_cancel_of_le hw) (@PMF.toMeasure X ⊤ P)]
  simp

private lemma klDiv_pmf_top_ne_top [Finite X] {P M : PMF X} (hsub : P.support ⊆ M.support) :
    @klDiv X ⊤ (@PMF.toMeasure X ⊤ P) (@PMF.toMeasure X ⊤ M) ≠ ∞ := by
  let _ : MeasurableSpace X := ⊤
  have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  refine klDiv_ne_top (Measure.AbsolutelyContinuous.mk fun s _ hMs ↦ ?_) Integrable.of_finite
  rw [@PMF.toMeasure_apply_eq_zero_iff X ⊤ P s trivial]
  rw [@PMF.toMeasure_apply_eq_zero_iff X ⊤ M s trivial] at hMs
  exact hMs.mono_left hsub

/-- Equation `(2)`: on a finite alphabet $X$, `weightedJsDiv2 w hw P Q` equals
$w\, D_{\mathrm{KL}}(P \Vert M_w) + (1 - w)\, D_{\mathrm{KL}}(Q \Vert M_w)$ in base-$2$ bits,
where $M_w = w P + (1 - w) Q$. -/
theorem weightedJsDiv2_eq_sum_pmfKLDivBase2 [Fintype X] {w : ℝ≥0} (hw : w ≤ 1)
    (P Q : PMF X) :
    weightedJsDiv2 w hw P Q =
      (w : ℝ) * pmfKLDivBase2 P (P.mix (add_tsub_cancel_of_le hw) Q) +
        ((1 - w : ℝ≥0) : ℝ) * pmfKLDivBase2 Q (P.mix (add_tsub_cancel_of_le hw) Q) := by
  let _ : MeasurableSpace X := ⊤
  have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  rcases eq_or_lt_of_le (NNReal.coe_nonneg w) with hw0_coe | hw_pos_coe
  · have hw0 : w = 0 := NNReal.coe_eq_zero.mp hw0_coe.symm
    subst hw0
    have h10 : (1 - (0 : ℝ≥0) : ℝ≥0) = 1 := by simp
    have hmix : P.mix (add_tsub_cancel_of_le hw) Q = Q := by
      ext x; simp
    rw [weightedJsDiv2_def]
    conv_lhs => rw [h10, weightedJensenShannonDiv_zero_one]
    rw [hmix]
    simp
  · rcases eq_or_lt_of_le hw with rfl | hw_lt
    · have hmix : P.mix (add_tsub_cancel_of_le hw) Q = P := by
        ext x; simp
      rw [weightedJsDiv2_def]
      conv_lhs => rw [tsub_self, weightedJensenShannonDiv_one_zero]
      rw [hmix]
      simp
    · have hw_pos : (0 : ℝ≥0) < w := NNReal.coe_lt_coe.mp hw_pos_coe
      have hw1_pos : (0 : ℝ≥0) < 1 - w := tsub_pos_of_lt hw_lt
      let M := P.mix (add_tsub_cancel_of_le hw) Q
      have hPM : P.support ⊆ M.support := by
        intro x hx
        rw [PMF.support_mix hw_pos hw1_pos (add_tsub_cancel_of_le hw)]
        exact Or.inl hx
      have hQM : Q.support ⊆ M.support := by
        intro x hx
        rw [PMF.support_mix hw_pos hw1_pos (add_tsub_cancel_of_le hw)]
        exact Or.inr hx
      have hk1 : klDiv P.toMeasure M.toMeasure ≠ ∞ := klDiv_pmf_top_ne_top hPM
      have hk2 : klDiv Q.toMeasure M.toMeasure ≠ ∞ := klDiv_pmf_top_ne_top hQM
      rw [weightedJsDiv2_def, weightedJensenShannonDiv_def,
        ← PMF.toMeasure_mix (add_tsub_cancel_of_le hw),
        ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top hk1)
          (ENNReal.mul_ne_top ENNReal.coe_ne_top hk2),
        ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal,
        pmfKLDivBase2_eq_toReal_klDiv_div hPM, pmfKLDivBase2_eq_toReal_klDiv_div hQM]
      change ((w : ℝ) * (klDiv P.toMeasure M.toMeasure).toReal +
          ((1 - w : ℝ≥0) : ℝ) * (klDiv Q.toMeasure M.toMeasure).toReal) / Real.log 2 =
        (w : ℝ) * ((klDiv P.toMeasure M.toMeasure).toReal / Real.log 2) +
          ((1 - w : ℝ≥0) : ℝ) * ((klDiv Q.toMeasure M.toMeasure).toReal / Real.log 2)
      ring

/-- The standard midpoint base-$2$ Jensen–Shannon divergence $D_{\mathrm{JS}}(P, Q)$ in bits,
normalized from `InformationTheory.jensenShannonDiv` on the discrete measurable space `⊤`. -/
noncomputable def jsDiv2 (P Q : PMF X) : ℝ :=
  (@jensenShannonDiv X ⊤ (@PMF.toMeasure X ⊤ P) (@PMF.toMeasure X ⊤ Q)).toReal / Real.log 2

/-- Unfolding formula for `jsDiv2`. -/
theorem jsDiv2_def (P Q : PMF X) :
    jsDiv2 P Q =
      (@jensenShannonDiv X ⊤ (@PMF.toMeasure X ⊤ P) (@PMF.toMeasure X ⊤ Q)).toReal /
        Real.log 2 := by
  rfl

/-- Measurable-space invariance for `jsDiv2`: on any measurable singleton space, `jsDiv2 P Q`
equals `(jensenShannonDiv P.toMeasure Q.toMeasure).toReal / Real.log 2`. -/
theorem jsDiv2_eq_toReal_jensenShannonDiv [MeasurableSpace X] [MeasurableSingletonClass X]
    (P Q : PMF X) :
    jsDiv2 P Q = (jensenShannonDiv P.toMeasure Q.toMeasure).toReal / Real.log 2 := by
  rw [jsDiv2_def, ← jensenShannonDiv_toMeasure_pmf]

/-- The midpoint divergence `jsDiv2` coincides with `weightedJsDiv2` at weight `1 / 2`. -/
theorem jsDiv2_eq_weightedJsDiv2_half (P Q : PMF X) :
    jsDiv2 P Q = weightedJsDiv2 2⁻¹ (by norm_num) P Q := by
  let _ : MeasurableSpace X := ⊤
  have hhalf : (1 : ℝ≥0) - 2⁻¹ = 2⁻¹ := by ext; norm_num
  rw [jsDiv2_def, weightedJsDiv2_def, hhalf, weightedJensenShannonDiv_half_half]

/-- Equation `(2)` at $\lambda = \frac{1}{2}$: on a finite alphabet $X$,
$D_{\mathrm{JS}}(P, Q) = \frac{1}{2} D_{\mathrm{KL}}(P \Vert M) +
\frac{1}{2} D_{\mathrm{KL}}(Q \Vert M)$ in base-$2$ bits with $M = \frac{1}{2}(P + Q)$. -/
theorem jsDiv2_eq_half_pmfKLDivBase2_add [Fintype X] (P Q : PMF X) :
    jsDiv2 P Q =
      (1 / 2 : ℝ) * pmfKLDivBase2 P (P.mix (by ext; norm_num : (2⁻¹ : ℝ≥0) + 2⁻¹ = 1) Q) +
        (1 / 2 : ℝ) * pmfKLDivBase2 Q (P.mix (by ext; norm_num : (2⁻¹ : ℝ≥0) + 2⁻¹ = 1) Q) := by
  rw [jsDiv2_eq_weightedJsDiv2_half, weightedJsDiv2_eq_sum_pmfKLDivBase2]
  have h1 : ((2⁻¹ : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  have h2 : ((1 - (2⁻¹ : ℝ≥0) : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  have hhalf : (1 : ℝ≥0) - 2⁻¹ = 2⁻¹ := by ext; norm_num
  have hmix :
      P.mix (add_tsub_cancel_of_le (by norm_num : (2⁻¹ : ℝ≥0) ≤ 1)) Q =
        P.mix (by ext; norm_num : (2⁻¹ : ℝ≥0) + 2⁻¹ = 1) Q := by
    ext x
    simp [PMF.mix_apply, hhalf]
  rw [h1, h2, hmix]

/-- Relationship between `jsDiv2` and `InformationTheory.pmfJensenShannonDist`:
$D_{\mathrm{JS}}(P, Q) = d_{\mathrm{JS}}(P, Q)^2 / \log 2$. -/
theorem jsDiv2_eq_sq_pmfJensenShannonDist_div_log_two (P Q : PMF X) :
    jsDiv2 P Q = pmfJensenShannonDist P Q ^ 2 / Real.log 2 := by
  let _ : MeasurableSpace X := ⊤
  rw [jsDiv2_def, pmfJensenShannonDist_def, jensenShannonDist_sq]

/-- Relationship between `jsDiv2` and the metric distance on `InformationTheory.WithJSDist X`. -/
theorem sqrt_jsDiv2_eq_dist_div_sqrt_log_two (P Q : PMF X) :
    √(jsDiv2 P Q) =
      dist (WithJSDist.ofPMF P) (WithJSDist.ofPMF Q) / √(Real.log 2) := by
  rw [jsDiv2_eq_sq_pmfJensenShannonDist_div_log_two, WithJSDist.dist_ofPMF,
    Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (pmfJensenShannonDist_nonneg P Q)]

/-- Finite-sum kernel formula for `jsDiv2`:
$\log(2)\, D_{\mathrm{JS}}(P, Q) = \sum_{x \in X} \frac{1}{2}\, K_{\mathrm{JS}}(P(x), Q(x))$. -/
theorem log_two_mul_jsDiv2_eq_half_sum_jsKernel [Fintype X] (P Q : PMF X) :
    Real.log 2 * jsDiv2 P Q = ∑ x : X, (1 / 2 : ℝ) * jsKernel (P x).toReal (Q x).toReal := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  rw [jsDiv2_eq_sq_pmfJensenShannonDist_div_log_two, mul_div_cancel₀ _ hlog2,
    ← Finset.mul_sum, ← two_mul_sq_pmfJensenShannonDist_eq_sum]
  ring

/-- Symmetry of base-$2$ Jensen–Shannon divergence: `jsDiv2 P Q = jsDiv2 Q P`. -/
theorem jsDiv2_comm (P Q : PMF X) :
    jsDiv2 P Q = jsDiv2 Q P := by
  let _ : MeasurableSpace X := ⊤
  rw [jsDiv2_def, jensenShannonDiv_comm, jsDiv2_def]

/-- Base-$2$ Jensen–Shannon divergence from any `PMF` to itself vanishes. -/
@[simp, grind =]
theorem jsDiv2_self (P : PMF X) :
    jsDiv2 P P = 0 := by
  let _ : MeasurableSpace X := ⊤
  rw [jsDiv2_def, jensenShannonDiv_self (@PMF.toMeasure X ⊤ P)]
  simp

/-- Nonnegativity of `jsDiv2`: $0 \le D_{\mathrm{JS}}(P, Q)$. -/
theorem jsDiv2_nonneg (P Q : PMF X) :
    0 ≤ jsDiv2 P Q :=
  div_nonneg ENNReal.toReal_nonneg (Real.log_nonneg one_le_two)

/-- Identity of indiscernibles for `jsDiv2`: $D_{\mathrm{JS}}(P, Q) = 0 \iff P = Q$. -/
theorem jsDiv2_eq_zero_iff (P Q : PMF X) :
    jsDiv2 P Q = 0 ↔ P = Q := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [jsDiv2_eq_sq_pmfJensenShannonDist_div_log_two, div_eq_zero_iff,
    or_iff_left hlog2.ne', sq_eq_zero_iff, pmfJensenShannonDist_eq_zero_iff]

/-- Positivity characterization for `jsDiv2`: $0 < D_{\mathrm{JS}}(P, Q) \iff P \ne Q$. -/
theorem jsDiv2_pos_iff (P Q : PMF X) :
    0 < jsDiv2 P Q ↔ P ≠ Q := by
  rw [(jsDiv2_nonneg P Q).lt_iff_ne', ne_eq, jsDiv2_eq_zero_iff]

/-- Universal upper bound for base-$2$ Jensen–Shannon divergence: $D_{\mathrm{JS}}(P, Q) \le 1$. -/
theorem jsDiv2_le_one (P Q : PMF X) :
    jsDiv2 P Q ≤ 1 := by
  let _ : MeasurableSpace X := ⊤
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [jsDiv2_def, div_le_one hlog2]
  have hle := @jensenShannonDiv_le_ofReal_log_two X ⊤
    (@PMF.toMeasure X ⊤ P) (@PMF.toMeasure X ⊤ Q) _ _
  have hto := (ENNReal.toReal_le_toReal
    (@jensenShannonDiv_ne_top X ⊤ (@PMF.toMeasure X ⊤ P) (@PMF.toMeasure X ⊤ Q) _ _)
    ENNReal.ofReal_ne_top).mpr hle
  rwa [ENNReal.toReal_ofReal hlog2.le] at hto

/-- Maximal $1$-bit characterization: $D_{\mathrm{JS}}(P, Q) = 1$ if and only if $P$ and $Q$ have
disjoint supports. -/
theorem jsDiv2_eq_one_iff_disjoint (P Q : PMF X) :
    jsDiv2 P Q = 1 ↔ Disjoint P.support Q.support := by
  let _ : MeasurableSpace X := ⊤
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [← jensenShannonDiv_pmf_eq_ofReal_log_two_iff, jsDiv2_def, div_eq_one_iff_eq hlog2.ne',
    ← ENNReal.toReal_eq_toReal_iff'
      (@jensenShannonDiv_ne_top X ⊤ (@PMF.toMeasure X ⊤ P) (@PMF.toMeasure X ⊤ Q) _ _)
      ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hlog2.le]

/-- When $P$ and $Q$ share at least one point of support (in particular, when $Q$ has full
support), $D_{\mathrm{JS}}(P, Q) < 1$. -/
theorem jsDiv2_lt_one_of_not_disjoint {P Q : PMF X} (h : ¬ Disjoint P.support Q.support) :
    jsDiv2 P Q < 1 :=
  (jsDiv2_le_one P Q).lt_of_ne ((jsDiv2_eq_one_iff_disjoint P Q).not.mpr h)

/-- When $Q : \mathrm{PMF}\,X$ has full support, any $P : \mathrm{PMF}\,X$ satisfies
$D_{\mathrm{JS}}(P, Q) < 1$. -/
theorem jsDiv2_lt_one_of_support_eq_univ {P Q : PMF X} (hQ : Q.support = Set.univ) :
    jsDiv2 P Q < 1 := by
  refine jsDiv2_lt_one_of_not_disjoint fun hdisj ↦ ?_
  obtain ⟨x, hx⟩ := P.support_nonempty
  have hq : x ∈ Q.support := hQ ▸ Set.mem_univ x
  exact Set.disjoint_left.mp hdisj hx hq

/-- **Data-processing / coarse-graining monotonicity** (Introduction, line 50): for any map
$f : X \to Y$, $D_{\mathrm{JS}}(f_* P, f_* Q) \le D_{\mathrm{JS}}(P, Q)$. -/
theorem jsDiv2_map_le (f : X → Y) (P Q : PMF X) :
    jsDiv2 (P.map f) (Q.map f) ≤ jsDiv2 P Q := by
  let _ : MeasurableSpace X := ⊤
  let _ : MeasurableSpace Y := ⊤
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hm : Measurable f := fun _ _ ↦ trivial
  rw [jsDiv2_def, jsDiv2_def]
  refine div_le_div_of_nonneg_right ?_ hlog2.le
  change (jensenShannonDiv (P.map f).toMeasure (Q.map f).toMeasure).toReal ≤
    (jensenShannonDiv P.toMeasure Q.toMeasure).toReal
  rw [← PMF.toMeasure_map f P hm, ← PMF.toMeasure_map f Q hm]
  exact (ENNReal.toReal_le_toReal jensenShannonDiv_ne_top jensenShannonDiv_ne_top).mpr
    (jensenShannonDiv_map_le hm)

/-- **Metric triangle inequality** (Introduction, line 51): $\sqrt{D_{\mathrm{JS}}(P, R)} \le
\sqrt{D_{\mathrm{JS}}(P, Q)} + \sqrt{D_{\mathrm{JS}}(Q, R)}$. -/
theorem sqrt_jsDiv2_triangle (P Q R : PMF X) :
    √(jsDiv2 P R) ≤ √(jsDiv2 P Q) + √(jsDiv2 Q R) := by
  have hs : 0 < √(Real.log 2) := Real.sqrt_pos.mpr (Real.log_pos one_lt_two)
  rw [sqrt_jsDiv2_eq_dist_div_sqrt_log_two, sqrt_jsDiv2_eq_dist_div_sqrt_log_two,
    sqrt_jsDiv2_eq_dist_div_sqrt_log_two, ← add_div]
  exact div_le_div_of_nonneg_right (dist_triangle (WithJSDist.ofPMF P)
    (WithJSDist.ofPMF Q) (WithJSDist.ofPMF R)) hs.le

/-- The squared Hellinger distance $H^2(P, Q) = \frac{1}{2} \sum_{x \in X}
(\sqrt{P(x)} - \sqrt{Q(x)})^2$, normalized as $\frac{1}{2}$ times `InformationTheory.hellingerSq`
on the discrete measurable space `⊤`. -/
noncomputable def hellingerDistSq (P Q : PMF X) : ℝ :=
  (1 / 2 : ℝ) * @hellingerSq X ⊤ (@PMF.toMeasure X ⊤ P) (@PMF.toMeasure X ⊤ Q)

/-- Unfolding formula for `hellingerDistSq`. -/
theorem hellingerDistSq_def (P Q : PMF X) :
    hellingerDistSq P Q =
      (1 / 2 : ℝ) * @hellingerSq X ⊤ (@PMF.toMeasure X ⊤ P) (@PMF.toMeasure X ⊤ Q) := by
  rfl

/-- Symmetry of squared Hellinger distance: $H^2(P, Q) = H^2(Q, P)$. -/
theorem hellingerDistSq_comm (P Q : PMF X) :
    hellingerDistSq P Q = hellingerDistSq Q P := by
  let _ : MeasurableSpace X := ⊤
  rw [hellingerDistSq_def, hellingerSq_comm, hellingerDistSq_def]

/-- Squared Hellinger distance from any distribution to itself vanishes. -/
@[simp, grind =]
theorem hellingerDistSq_self (P : PMF X) :
    hellingerDistSq P P = 0 := by
  let _ : MeasurableSpace X := ⊤
  rw [hellingerDistSq_def, hellingerSq_self, mul_zero]

/-- Nonnegativity of squared Hellinger distance. -/
theorem hellingerDistSq_nonneg (P Q : PMF X) :
    0 ≤ hellingerDistSq P Q := by
  let _ : MeasurableSpace X := ⊤
  exact mul_nonneg (by norm_num) (hellingerSq_nonneg _ _)

/-- Identity of indiscernibles for squared Hellinger distance: $H^2(P, Q) = 0 \iff P = Q$. -/
theorem hellingerDistSq_eq_zero_iff (P Q : PMF X) :
    hellingerDistSq P Q = 0 ↔ P = Q := by
  let _ : MeasurableSpace X := ⊤
  have _ : DiscreteMeasurableSpace X := DiscreteMeasurableSpace.mk fun _ ↦ trivial
  rw [hellingerDistSq_def, mul_eq_zero, or_iff_right (by norm_num),
    @hellingerSq_eq_zero_iff X ⊤ (@PMF.toMeasure X ⊤ P) (@PMF.toMeasure X ⊤ Q) _ _,
    PMF.toMeasure_inj]

end BaseTwoDivergences

/-! ### Bhattacharyya, Hellinger, and Chernoff bridges on finite alphabets -/

section BhattacharyyaHellingerChernoff

variable {X : Type*} [Fintype X]

/-- Explicit finite-sum formula for the Bhattacharyya coefficient
$\mathrm{BC}(P, Q) = \sum_{x \in X} \sqrt{P(x) Q(x)}$. -/
theorem pmfSkewedBhattacharyyaCoeff_half_eq_sum_sqrt (P Q : PMF X) :
    pmfSkewedBhattacharyyaCoeff (1 / 2) P Q = ∑ x : X, √((P x).toReal * (Q x).toReal) := by
  rw [pmfSkewedBhattacharyyaCoeff_def]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by ring,
    ← Real.mul_rpow ENNReal.toReal_nonneg ENNReal.toReal_nonneg, ← Real.sqrt_eq_rpow]

/-- Equivalence between `pmfSkewedBhattacharyyaCoeff (1 / 2) P Q` and the measure-theoretic
Hellinger affinity `InformationTheory.hellingerAffinity` on the discrete measurable space `⊤`. -/
theorem pmfSkewedBhattacharyyaCoeff_half_eq_hellingerAffinity (P Q : PMF X) :
    pmfSkewedBhattacharyyaCoeff (1 / 2) P Q =
      @hellingerAffinity X ⊤ (@PMF.toMeasure X ⊤ P) (@PMF.toMeasure X ⊤ Q) := by
  let _ : MeasurableSpace X := ⊤
  have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  have h_enn :
      ENNReal.ofReal (pmfSkewedBhattacharyyaCoeff (1 / 2) P Q) =
        ENNReal.ofReal (hellingerAffinity P.toMeasure Q.toMeasure) := by
    calc ENNReal.ofReal (pmfSkewedBhattacharyyaCoeff (1 / 2) P Q)
        = skewedBhattacharyyaCoeff (1 / 2) P.toMeasure Q.toMeasure :=
          ofReal_pmfSkewedBhattacharyyaCoeff (by norm_num) (by norm_num) P Q
      _ = ehellingerAffinity P.toMeasure Q.toMeasure :=
          skewedBhattacharyyaCoeff_half P.toMeasure Q.toMeasure
      _ = ENNReal.ofReal (hellingerAffinity P.toMeasure Q.toMeasure) :=
          ehellingerAffinity_eq_ofReal_hellingerAffinity
  exact (ENNReal.ofReal_eq_ofReal_iff (pmfSkewedBhattacharyyaCoeff_nonneg _ P Q)
    (hellingerAffinity_nonneg _ _)).mp h_enn

/-- On a measurable singleton space, `pmfSkewedBhattacharyyaCoeff (1 / 2)` coincides with
`hellingerAffinity P.toMeasure Q.toMeasure`. -/
theorem pmfSkewedBhattacharyyaCoeff_half_eq_hellingerAffinity' [MeasurableSpace X]
    [MeasurableSingletonClass X] (P Q : PMF X) :
    pmfSkewedBhattacharyyaCoeff (1 / 2) P Q = hellingerAffinity P.toMeasure Q.toMeasure := by
  have h1 := ofReal_pmfSkewedBhattacharyyaCoeff (β := 1 / 2) (by norm_num) (by norm_num) P Q
  rw [skewedBhattacharyyaCoeff_half, ehellingerAffinity_eq_ofReal_hellingerAffinity] at h1
  exact (ENNReal.ofReal_eq_ofReal_iff (pmfSkewedBhattacharyyaCoeff_nonneg _ P Q)
    (hellingerAffinity_nonneg _ _)).mp h1

/-- When $Q : \mathrm{PMF}\,X$ has full support, the Bhattacharyya coefficient is strictly
positive. -/
theorem pmfSkewedBhattacharyyaCoeff_half_pos_of_support_eq_univ {P Q : PMF X}
    (hQ : Q.support = Set.univ) :
    0 < pmfSkewedBhattacharyyaCoeff (1 / 2) P Q := by
  refine pmfSkewedBhattacharyyaCoeff_pos_of_pos P Q fun x ↦ ?_
  exact pos_iff_ne_zero.mpr ((Q.mem_support_iff x).mp (hQ ▸ Set.mem_univ x))

/-- Bridge between `pmfSkewedBhattacharyyaDiv (1 / 2)` and the measure-theoretic Bhattacharyya
distance `InformationTheory.bhattacharyyaDist` when the Bhattacharyya coefficient is positive. -/
theorem pmfSkewedBhattacharyyaDiv_half_eq_toReal_bhattacharyyaDist {P Q : PMF X}
    (hpos : 0 < pmfSkewedBhattacharyyaCoeff (1 / 2) P Q) :
    pmfSkewedBhattacharyyaDiv (1 / 2) P Q =
      (@bhattacharyyaDist X ⊤ (@PMF.toMeasure X ⊤ P) (@PMF.toMeasure X ⊤ Q)).toReal := by
  let _ : MeasurableSpace X := ⊤
  have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  have h := ofReal_pmfSkewedBhattacharyyaDiv (by norm_num) (by norm_num) hpos
  rw [skewedBhattacharyyaDiv_half] at h
  have hto := congrArg ENNReal.toReal h
  rwa [ENNReal.toReal_ofReal (pmfSkewedBhattacharyyaDiv_nonneg (by norm_num) (by norm_num) hpos)]
    at hto

/-- Equation `\label{eq:hellinger_def}`: $H^2(P, Q) = 1 - \mathrm{BC}(P, Q)$. -/
theorem hellingerDistSq_eq_one_sub_bhattacharyyaCoeff (P Q : PMF X) :
    hellingerDistSq P Q = 1 - pmfSkewedBhattacharyyaCoeff (1 / 2) P Q := by
  let _ : MeasurableSpace X := ⊤
  rw [hellingerDistSq_def, pmfSkewedBhattacharyyaCoeff_half_eq_hellingerAffinity,
    @hellingerSq_eq_two_mul_one_sub_hellingerAffinity X ⊤
      (@PMF.toMeasure X ⊤ P) (@PMF.toMeasure X ⊤ Q) _ _]
  ring

/-- Finite-sum formula for squared Hellinger distance:
$H^2(P, Q) = \frac{1}{2} \sum_{x \in X} (\sqrt{P(x)} - \sqrt{Q(x)})^2$. -/
theorem hellingerDistSq_eq_half_sum_sq_sub_sqrt (P Q : PMF X) :
    hellingerDistSq P Q = (1 / 2 : ℝ) * ∑ x : X, (√((P x).toReal) - √((Q x).toReal)) ^ 2 := by
  rw [hellingerDistSq_eq_one_sub_bhattacharyyaCoeff, pmfSkewedBhattacharyyaCoeff_half_eq_sum_sqrt]
  have hterm (x : X) :
      (√((P x).toReal) - √((Q x).toReal)) ^ 2 =
        (P x).toReal + (Q x).toReal - 2 * √((P x).toReal * (Q x).toReal) := by
    rw [sub_sq, Real.sq_sqrt ENNReal.toReal_nonneg, Real.sq_sqrt ENNReal.toReal_nonneg,
      mul_assoc, ← Real.sqrt_mul ENNReal.toReal_nonneg]
    ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    P.sum_toReal_eq_one, Q.sum_toReal_eq_one]
  ring

omit [Fintype X] in
/-- When $Q : \mathrm{PMF}\,X$ has full support on a finite alphabet $X$, $H^2(P, Q) < 1$. -/
theorem hellingerDistSq_lt_one_of_support_eq_univ [Finite X] {P Q : PMF X}
    (hQ : Q.support = Set.univ) :
    hellingerDistSq P Q < 1 := by
  let _ : Fintype X := Fintype.ofFinite X
  rw [hellingerDistSq_eq_one_sub_bhattacharyyaCoeff]
  linarith [pmfSkewedBhattacharyyaCoeff_half_pos_of_support_eq_univ (P := P) hQ]

/-- Equation `\label{eq:chernoff_def}`: the Chernoff information
$C(P, Q) = \sup_{\gamma \in [0, 1]} \mathcal{B}_\gamma(P \Vert Q) =
\sup_{\gamma \in [0, 1]} -\log \sum_{x \in X} P(x)^\gamma Q(x)^{1 - \gamma}$. -/
noncomputable def chernoffInfo (P Q : PMF X) : ℝ :=
  sSup ((fun γ : ℝ ↦ pmfSkewedBhattacharyyaDiv γ P Q) '' Set.Icc 0 1)

/-- Unfolding formula for `chernoffInfo`. -/
theorem chernoffInfo_def (P Q : PMF X) :
    chernoffInfo P Q =
      sSup ((fun γ : ℝ ↦ pmfSkewedBhattacharyyaDiv γ P Q) '' Set.Icc 0 1) := by
  rfl

private lemma pmfSkewedBhattacharyyaCoeff_pos_of_support_eq_univ {P Q : PMF X}
    (hQ : Q.support = Set.univ) (γ : ℝ) :
    0 < pmfSkewedBhattacharyyaCoeff γ P Q :=
  pmfSkewedBhattacharyyaCoeff_pos_of_pos P Q fun x ↦
    pos_iff_ne_zero.mpr ((Q.mem_support_iff x).mp (hQ ▸ Set.mem_univ x))

/-- For full-support distributions $P$ and $Q$ on a finite alphabet $X$, the skewed Bhattacharyya
divergence $\gamma \mapsto \mathcal{B}_\gamma(P \Vert Q)$ is continuous on $[0, 1]$. -/
theorem continuousOn_pmfSkewedBhattacharyyaDiv {P Q : PMF X}
    (hP : P.support = Set.univ) (hQ : Q.support = Set.univ) :
    ContinuousOn (fun γ : ℝ ↦ pmfSkewedBhattacharyyaDiv γ P Q) (Set.Icc 0 1) := by
  have hPne : ∀ x : X, (P x).toReal ≠ 0 := fun x ↦
    (ENNReal.toReal_pos ((P.mem_support_iff x).mp (hP ▸ Set.mem_univ x)) (P.apply_ne_top x)).ne'
  have hQne : ∀ x : X, (Q x).toReal ≠ 0 := fun x ↦
    (ENNReal.toReal_pos ((Q.mem_support_iff x).mp (hQ ▸ Set.mem_univ x)) (Q.apply_ne_top x)).ne'
  have hsum_cont : ∀ s : Finset X,
      Continuous (fun γ : ℝ ↦ ∑ x ∈ s, (P x).toReal ^ γ * (Q x).toReal ^ (1 - γ)) := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simpa using continuous_const
    | cons x s _ ih =>
      simp only [Finset.sum_cons]
      exact ((Continuous.rpow continuous_const continuous_id fun _ ↦ Or.inl (hPne x)).mul
        (Continuous.rpow continuous_const (continuous_const.sub continuous_id)
          fun _ ↦ Or.inl (hQne x))).add ih
  have hcoeff_cont : Continuous (fun γ : ℝ ↦ pmfSkewedBhattacharyyaCoeff γ P Q) := by
    simpa only [pmfSkewedBhattacharyyaCoeff_def] using hsum_cont Finset.univ
  have hcoeff_ne : ∀ γ : ℝ, pmfSkewedBhattacharyyaCoeff γ P Q ≠ 0 := fun γ ↦
    (pmfSkewedBhattacharyyaCoeff_pos_of_support_eq_univ hQ γ).ne'
  simp only [pmfSkewedBhattacharyyaDiv_def]
  exact (hcoeff_cont.log hcoeff_ne).neg.continuousOn

/-- For full-support distributions $P, Q : \mathrm{PMF}\,X$, the skewed Bhattacharyya divergence
attains its maximum over $\gamma \in [0, 1]$ at some $\gamma^* \in [0, 1]$, and
$C(P, Q) = \mathcal{B}_{\gamma^*}(P \Vert Q)$. -/
theorem exists_isGreatest_pmfSkewedBhattacharyyaDiv {P Q : PMF X}
    (hP : P.support = Set.univ) (hQ : Q.support = Set.univ) :
    ∃ γ ∈ Set.Icc (0 : ℝ) 1,
      IsGreatest ((fun t : ℝ ↦ pmfSkewedBhattacharyyaDiv t P Q) '' Set.Icc 0 1)
        (pmfSkewedBhattacharyyaDiv γ P Q) ∧
        chernoffInfo P Q = pmfSkewedBhattacharyyaDiv γ P Q := by
  have hcomp : IsCompact ((fun t : ℝ ↦ pmfSkewedBhattacharyyaDiv t P Q) '' Set.Icc 0 1) :=
    isCompact_Icc.image_of_continuousOn (continuousOn_pmfSkewedBhattacharyyaDiv hP hQ)
  have hne : ((fun t : ℝ ↦ pmfSkewedBhattacharyyaDiv t P Q) '' Set.Icc 0 1).Nonempty :=
    (Set.nonempty_Icc.mpr zero_le_one).image _
  obtain ⟨_, hmax⟩ := hcomp.exists_isGreatest hne
  obtain ⟨γ, hγ, rfl⟩ := hmax.1
  exact ⟨γ, hγ, hmax, hmax.csSup_eq⟩

/-- For full-support distributions $P, Q : \mathrm{PMF}\,X$ and every $\gamma \in [0, 1]$,
$\mathcal{B}_\gamma(P \Vert Q) \le C(P, Q)$. -/
theorem le_chernoffInfo_of_mem_Icc {P Q : PMF X}
    (hP : P.support = Set.univ) (hQ : Q.support = Set.univ) {γ : ℝ} (hγ : γ ∈ Set.Icc 0 1) :
    pmfSkewedBhattacharyyaDiv γ P Q ≤ chernoffInfo P Q := by
  have hbdd : BddAbove ((fun t : ℝ ↦ pmfSkewedBhattacharyyaDiv t P Q) '' Set.Icc 0 1) :=
    (isCompact_Icc.image_of_continuousOn
      (continuousOn_pmfSkewedBhattacharyyaDiv hP hQ)).bddAbove
  exact le_csSup hbdd (Set.mem_image_of_mem _ hγ)

/-- Symmetry of Chernoff information: $C(P, Q) = C(Q, P)$. -/
theorem chernoffInfo_comm (P Q : PMF X) :
    chernoffInfo P Q = chernoffInfo Q P := by
  rw [chernoffInfo_def, chernoffInfo_def]
  congr 1
  ext y
  simp only [Set.mem_image, Set.mem_Icc]
  refine ⟨fun ⟨γ, ⟨h0, h1⟩, hy⟩ ↦ ⟨1 - γ, ⟨by linarith, by linarith⟩, ?_⟩,
    fun ⟨γ, ⟨h0, h1⟩, hy⟩ ↦ ⟨1 - γ, ⟨by linarith, by linarith⟩, ?_⟩⟩
  · rwa [pmfSkewedBhattacharyyaDiv_one_sub]
  · rwa [← pmfSkewedBhattacharyyaDiv_one_sub, sub_sub_cancel]

/-- Chernoff information from a distribution to itself vanishes: $C(P, P) = 0$. -/
@[simp, grind =]
theorem chernoffInfo_self (P : PMF X) :
    chernoffInfo P P = 0 := by
  have hconst : ∀ γ : ℝ, pmfSkewedBhattacharyyaDiv γ P P = 0 := fun γ ↦ by
    rcases eq_or_ne γ 0 with rfl | hγ0
    · nth_rw 1 [show (0 : ℝ) = 1 - 1 by ring]
      rw [pmfSkewedBhattacharyyaDiv_one_sub, pmfSkewedBhattacharyyaDiv_one_self]
    · exact pmfSkewedBhattacharyyaDiv_self hγ0 P
  have himg : ((fun γ : ℝ ↦ pmfSkewedBhattacharyyaDiv γ P P) '' Set.Icc 0 1) = {0} := by
    ext y
    simp only [Set.mem_image, Set.mem_Icc, Set.mem_singleton_iff, hconst]
    exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨0, ⟨le_rfl, zero_le_one⟩, h.symm⟩⟩
  rw [chernoffInfo_def, himg, csSup_singleton]

/-- Nonnegativity of Chernoff information for full-support distributions. -/
theorem chernoffInfo_nonneg {P Q : PMF X} (hP : P.support = Set.univ) (hQ : Q.support = Set.univ) :
    0 ≤ chernoffInfo P Q := by
  have h0 : pmfSkewedBhattacharyyaDiv 0 P Q = 0 := by
    nth_rw 1 [show (0 : ℝ) = 1 - 1 by ring]
    rw [pmfSkewedBhattacharyyaDiv_one_sub, pmfSkewedBhattacharyyaDiv_def,
      pmfSkewedBhattacharyyaCoeff_def]
    simp_rw [sub_self, Real.rpow_one, Real.rpow_zero, mul_one, Q.sum_toReal_eq_one,
      Real.log_one, neg_zero]
  rw [← h0]
  exact le_chernoffInfo_of_mem_Icc hP hQ ⟨le_rfl, zero_le_one⟩

end BhattacharyyaHellingerChernoff

end Papers.arxiv_2607_06270
