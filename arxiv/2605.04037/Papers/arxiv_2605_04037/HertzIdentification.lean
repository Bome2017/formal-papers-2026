module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulia Sambataro, Virginie Ehrlacher,
   "Model order reduction for parametrized variational inequalities: application to crowd
   motion", arXiv:2605.04037, https://arxiv.org/abs/2605.04037. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_04037.HertzStochasticOrder

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Order.IntermediateValue

/-!
# Hertz Reduced Cone Projection Coefficients, Ratio Monotonicity, and Parameter Identifiability

This module completes Subsection A.2 (`paper.tex:1325-1486` and `paper.tex:1595-1686`) of
`arXiv:2605.04037v1`:

1. **Explicit cone-projection minimizers**:
   closed-form projection
   coefficients $\lambda_1(a,p)$ and $\lambda_2(a,p)$, non-negativity on
   $[\underline{a}, \overline{a}] \times (0, \infty)$ and strict positivity on
   $(\underline{a}, \overline{a}) \times (0, \infty)$, endpoint values, and unique global
   optimality over $\mathbb{R}_+^2$ (and $\mathbb{R}^2$) in $L^2(\mathbb{R})$.
2. **Strict monotonicity and boundary limits**: pressure independence and strict increase of
   $a \mapsto R(a) = \lambda_1(a,p)/\lambda_2(a,p)$ on $(\underline{a}, \overline{a})$, together
   with boundary limits $0$ as $a \downarrow \underline{a}$ and $+\infty$ as
   $a \uparrow \overline{a}$.
3. **Parameter identifiability**: injectivity and bijectivity of
   $(a, p) \mapsto (\lambda_1(a,p), \lambda_2(a,p))$ from
   $[\underline{a}, \overline{a}] \times (0, \infty)$ onto the punctured non-negative quadrant
   $\{(y_1, y_2) \in \mathbb{R}_+^2 \mid (y_1, y_2) \ne (0, 0)\}$.

## Main declarations

* `Papers.arxiv_2605_04037.hertzLambda1`, `Papers.arxiv_2605_04037.hertzLambda2`,
  `Papers.arxiv_2605_04037.hertzLambdas_endpoints`,
  `Papers.arxiv_2605_04037.hertzLambdas_nonneg_and_interior_pos`,
  `Papers.arxiv_2605_04037.hertzLambdas_unique_cone_minimizer`.
* `Papers.arxiv_2605_04037.hertzCoordRatio`,
  `Papers.arxiv_2605_04037.hertzLambda_div_eq_hertzCoordRatio`,
  `Papers.arxiv_2605_04037.strictMonoOn_hertzCoordRatio`,
  `Papers.arxiv_2605_04037.strictMonoOn_hertzLambda_ratio`,
  `Papers.arxiv_2605_04037.tendsto_hertzLambda_ratio_right_aMin`,
  `Papers.arxiv_2605_04037.tendsto_hertzLambda_ratio_left_aMax`.
* `Papers.arxiv_2605_04037.injOn_hertzLambdas`,
  `Papers.arxiv_2605_04037.bijOn_hertzLambdas_puncturedQuadrant`.

## Source correspondence

* `paper.tex`, lines 1242-1486 and 1595-1686.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace Papers.arxiv_2605_04037

/-! ### Explicit cone-projection minimizers (`prop:lambdas-explicit`) -/

private lemma integral_add_fn {f g : ℝ → ℝ}
    (hf : Integrable f volume) (hg : Integrable g volume) :
    (∫ r : ℝ, f r + g r) = (∫ r : ℝ, f r) + ∫ r : ℝ, g r :=
  MeasureTheory.integral_add hf hg

private lemma integral_sub_fn {f g : ℝ → ℝ}
    (hf : Integrable f volume) (hg : Integrable g volume) :
    (∫ r : ℝ, f r - g r) = (∫ r : ℝ, f r) - ∫ r : ℝ, g r :=
  MeasureTheory.integral_sub hf hg

private lemma integrable_add_fn {f g : ℝ → ℝ}
    (hf : Integrable f volume) (hg : Integrable g volume) :
    Integrable (fun r ↦ f r + g r) volume :=
  hf.add hg

private lemma integrable_sub_fn {f g : ℝ → ℝ}
    (hf : Integrable f volume) (hg : Integrable g volume) :
    Integrable (fun r ↦ f r - g r) volume :=
  hf.sub hg

private lemma hertz_normal_eqs {p pMax A B C X Y : ℝ}
    (hpMax : pMax ≠ 0) (hD : A * B - C ^ 2 ≠ 0) :
    let l1 := (p / pMax) * ((B * X - C * Y) / (A * B - C ^ 2))
    let l2 := (p / pMax) * ((A * Y - C * X) / (A * B - C ^ 2))
    (p * pMax * X - l1 * pMax ^ 2 * A - l2 * pMax ^ 2 * C = 0) ∧
      (p * pMax * Y - l1 * pMax ^ 2 * C - l2 * pMax ^ 2 * B = 0) := by
  have hp : p / pMax * pMax = p := div_mul_cancel₀ p hpMax
  dsimp only
  constructor
  · calc p * pMax * X -
        (p / pMax) * ((B * X - C * Y) / (A * B - C ^ 2)) * pMax ^ 2 * A -
        (p / pMax) * ((A * Y - C * X) / (A * B - C ^ 2)) * pMax ^ 2 * C
      _ = p * pMax * X -
          (p / pMax * pMax) * pMax * ((B * X - C * Y) / (A * B - C ^ 2)) * A -
          (p / pMax * pMax) * pMax * ((A * Y - C * X) / (A * B - C ^ 2)) * C := by ring
      _ = p * pMax * X -
          p * pMax * ((B * X - C * Y) / (A * B - C ^ 2)) * A -
          p * pMax * ((A * Y - C * X) / (A * B - C ^ 2)) * C := by rw [hp]
      _ = p * pMax * X * (1 - (A * B - C ^ 2) / (A * B - C ^ 2)) := by ring
      _ = 0 := by rw [div_self hD, sub_self, mul_zero]
  · calc p * pMax * Y -
        (p / pMax) * ((B * X - C * Y) / (A * B - C ^ 2)) * pMax ^ 2 * C -
        (p / pMax) * ((A * Y - C * X) / (A * B - C ^ 2)) * pMax ^ 2 * B
      _ = p * pMax * Y -
          (p / pMax * pMax) * pMax * ((B * X - C * Y) / (A * B - C ^ 2)) * C -
          (p / pMax * pMax) * pMax * ((A * Y - C * X) / (A * B - C ^ 2)) * B := by ring
      _ = p * pMax * Y -
          p * pMax * ((B * X - C * Y) / (A * B - C ^ 2)) * C -
          p * pMax * ((A * Y - C * X) / (A * B - C ^ 2)) * B := by rw [hp]
      _ = p * pMax * Y * (1 - (A * B - C ^ 2) / (A * B - C ^ 2)) := by ring
      _ = 0 := by rw [div_self hD, sub_self, mul_zero]

/-- First reduced cone projection coefficient
$\lambda_1(a,p) := \frac{p}{\overline{p}}
\frac{\mathcal{B}\mathcal{X}(a) - \mathcal{C}\mathcal{Y}(a)}{\mathcal{A}\mathcal{B} -
\mathcal{C}^2}$. -/
noncomputable def hertzLambda1 (aMin aMax pMax a p : ℝ) : ℝ :=
  (p / pMax) *
    ((hertzScalarB aMin * hertzScalarX aMax a - hertzScalarC aMin aMax * hertzScalarY aMin a) /
      (hertzScalarA aMax * hertzScalarB aMin - hertzScalarC aMin aMax ^ 2))

/-- Second reduced cone projection coefficient
$\lambda_2(a,p) := \frac{p}{\overline{p}}
\frac{\mathcal{A}\mathcal{Y}(a) - \mathcal{C}\mathcal{X}(a)}{\mathcal{A}\mathcal{B} -
\mathcal{C}^2}$. -/
noncomputable def hertzLambda2 (aMin aMax pMax a p : ℝ) : ℝ :=
  (p / pMax) *
    ((hertzScalarA aMax * hertzScalarY aMin a - hertzScalarC aMin aMax * hertzScalarX aMax a) /
      (hertzScalarA aMax * hertzScalarB aMin - hertzScalarC aMin aMax ^ 2))

/-- Endpoint evaluations of $(\lambda_1(a,p), \lambda_2(a,p))$ at $a = \overline{a}$ and
$a = \underline{a}$. -/
theorem hertzLambdas_endpoints {aMin aMax pMax p : ℝ}
    (haMin : 0 < aMin) (haLt : aMin < aMax) :
    hertzLambda1 aMin aMax pMax aMax p = p / pMax ∧
      hertzLambda2 aMin aMax pMax aMax p = 0 ∧
      hertzLambda1 aMin aMax pMax aMin p = 0 ∧
      hertzLambda2 aMin aMax pMax aMin p = p / pMax := by
  have haMax : 0 < aMax := haMin.trans haLt
  have hdet_ne : (hertzScalarA aMax * hertzScalarB aMin - hertzScalarC aMin aMax ^ 2) ≠ 0 :=
    (hertzGramDet_pos haMin haLt).ne'
  have hX_max : hertzScalarX aMax aMax = hertzScalarA aMax := by
    rw [hertzScalarX_def, hertzOverlapJ_self haMax, hertzScalarA_apply]
  have hY_max : hertzScalarY aMin aMax = hertzScalarC aMin aMax := by
    rw [hertzScalarY_def, hertzScalarC_def]
  have hX_min : hertzScalarX aMax aMin = hertzScalarC aMin aMax := by
    rw [hertzScalarX_def, hertzScalarC_def]
  have hY_min : hertzScalarY aMin aMin = hertzScalarB aMin := by
    rw [hertzScalarY_def, hertzOverlapJ_self haMin, hertzScalarB_apply]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold hertzLambda1
    rw [hX_max, hY_max]
    have hnum : hertzScalarB aMin * hertzScalarA aMax -
        hertzScalarC aMin aMax * hertzScalarC aMin aMax =
        hertzScalarA aMax * hertzScalarB aMin - hertzScalarC aMin aMax ^ 2 := by ring
    rw [hnum, div_self hdet_ne, mul_one]
  · unfold hertzLambda2
    rw [hX_max, hY_max]
    have h0 : hertzScalarA aMax * hertzScalarC aMin aMax -
        hertzScalarC aMin aMax * hertzScalarA aMax = 0 := by ring
    rw [h0, zero_div, mul_zero]
  · unfold hertzLambda1
    rw [hX_min, hY_min]
    have h0 : hertzScalarB aMin * hertzScalarC aMin aMax -
        hertzScalarC aMin aMax * hertzScalarB aMin = 0 := by ring
    rw [h0, zero_div, mul_zero]
  · unfold hertzLambda2
    rw [hX_min, hY_min]
    have hnum : hertzScalarA aMax * hertzScalarB aMin -
        hertzScalarC aMin aMax * hertzScalarC aMin aMax =
        hertzScalarA aMax * hertzScalarB aMin - hertzScalarC aMin aMax ^ 2 := by ring
    rw [hnum, div_self hdet_ne, mul_one]

/-- Strict interior positivity and closed-interval non-negativity of $\lambda_1(a,p)$ and
$\lambda_2(a,p)$ for $(a, p) \in [\underline{a}, \overline{a}] \times (0, \infty)$. -/
theorem hertzLambdas_nonneg_and_interior_pos {aMin aMax pMax a p : ℝ}
    (haMin : 0 < aMin) (haLt : aMin < aMax) (hpMax : 0 < pMax)
    (ha : a ∈ Set.Icc aMin aMax) (hp : 0 < p) :
    0 ≤ hertzLambda1 aMin aMax pMax a p ∧
      0 ≤ hertzLambda2 aMin aMax pMax a p ∧
      (a ∈ Set.Ioo aMin aMax →
        0 < hertzLambda1 aMin aMax pMax a p ∧ 0 < hertzLambda2 aMin aMax pMax a p) := by
  have hdet_pos := hertzGramDet_pos haMin haLt
  have hp_ratio : 0 < p / pMax := div_pos hp hpMax
  have hint : a ∈ Set.Ioo aMin aMax →
      0 < hertzLambda1 aMin aMax pMax a p ∧ 0 < hertzLambda2 aMin aMax pMax a p := by
    intro ha_ioo
    obtain ⟨hn1, hn2⟩ := hertz_numerator1_and_numerator2_pos haMin ha_ioo
    exact ⟨mul_pos hp_ratio (div_pos hn1 hdet_pos), mul_pos hp_ratio (div_pos hn2 hdet_pos)⟩
  rcases eq_or_lt_of_le ha.1 with rfl | hgt
  · obtain ⟨_, _, hl1, hl2⟩ := hertzLambdas_endpoints (pMax := pMax) (p := p) haMin haLt
    rw [hl1, hl2]
    exact ⟨le_rfl, hp_ratio.le, fun h ↦ (lt_irrefl aMin h.1).elim⟩
  · rcases eq_or_lt_of_le ha.2 with rfl | hlt
    · obtain ⟨hl1, hl2, _, _⟩ := hertzLambdas_endpoints (pMax := pMax) (p := p) haMin haLt
      rw [hl1, hl2]
      exact ⟨hp_ratio.le, le_rfl, fun h ↦ (lt_irrefl a h.2).elim⟩
    · obtain ⟨hp1, hp2⟩ := hint ⟨hgt, hlt⟩
      exact ⟨hp1.le, hp2.le, fun _ ↦ ⟨hp1, hp2⟩⟩

/-- Explicit cone-projection minimizer theorem: for every
$(a, p) \in [\underline{a}, \overline{a}] \times (0, \infty)$ with
$0 < \underline{a} < \overline{a}$ and $\overline{p} > 0$, the pair
$(\lambda_1(a,p), \lambda_2(a,p)) \in \mathbb{R}_+^2$ uniquely minimizes
$\|p\,\varphi_a - k_1\,\overline{p}\,\varphi_{\overline{a}} -
k_2\,\overline{p}\,\varphi_{\underline{a}}\|_{L^2(\mathbb{R})}^2$ over all $(k_1, k_2) \in
\mathbb{R}^2$ (and in particular over $\mathbb{R}_+^2$). -/
theorem hertzLambdas_unique_cone_minimizer {aMin aMax pMax a p : ℝ}
    (haMin : 0 < aMin) (haLt : aMin < aMax) (hpMax : 0 < pMax)
    (ha : a ∈ Set.Icc aMin aMax) (hp : 0 < p) :
    let l1 := hertzLambda1 aMin aMax pMax a p
    let l2 := hertzLambda2 aMin aMax pMax a p
    0 ≤ l1 ∧ 0 ≤ l2 ∧
      ∀ (k1 k2 : ℝ),
        (∫ r : ℝ, (hertzPressure a p r -
            l1 * hertzPressure aMax pMax r - l2 * hertzPressure aMin pMax r) ^ 2) ≤
          (∫ r : ℝ, (hertzPressure a p r -
            k1 * hertzPressure aMax pMax r - k2 * hertzPressure aMin pMax r) ^ 2) ∧
          ((∫ r : ℝ, (hertzPressure a p r -
              k1 * hertzPressure aMax pMax r - k2 * hertzPressure aMin pMax r) ^ 2) =
            (∫ r : ℝ, (hertzPressure a p r -
              l1 * hertzPressure aMax pMax r - l2 * hertzPressure aMin pMax r) ^ 2) ↔
            (k1, k2) = (l1, l2)) := by
  intro l1 l2
  have ha_pos : 0 < a := haMin.trans_le ha.1
  have haMax : 0 < aMax := haMin.trans haLt
  obtain ⟨hl1_nn, hl2_nn, _⟩ := hertzLambdas_nonneg_and_interior_pos haMin haLt hpMax ha hp
  have hdet_pos := hertzGramDet_pos haMin haLt
  have hquad_diff : ∀ (k1 k2 : ℝ),
      (∫ r : ℝ, (hertzPressure a p r -
          k1 * hertzPressure aMax pMax r - k2 * hertzPressure aMin pMax r) ^ 2) -
      (∫ r : ℝ, (hertzPressure a p r -
          l1 * hertzPressure aMax pMax r - l2 * hertzPressure aMin pMax r) ^ 2) =
      ∫ r : ℝ, ((k1 - l1) * hertzPressure aMax pMax r +
        (k2 - l2) * hertzPressure aMin pMax r) ^ 2 := by
    intro k1 k2
    let uOpt : ℝ → ℝ := fun r ↦
      hertzPressure a p r - l1 * hertzPressure aMax pMax r - l2 * hertzPressure aMin pMax r
    let w : ℝ → ℝ := fun r ↦
      (k1 - l1) * hertzPressure aMax pMax r + (k2 - l2) * hertzPressure aMin pMax r
    have hpt : (fun r : ℝ ↦ (hertzPressure a p r -
          k1 * hertzPressure aMax pMax r - k2 * hertzPressure aMin pMax r) ^ 2) =
        fun r ↦ (uOpt r ^ 2 - 2 * uOpt r * w r) + w r ^ 2 := by
      ext r; dsimp [uOpt, w]; ring
    have huOpt_lp : MemLp uOpt 2 volume :=
      ((memLp_hertzPressure ha_pos p).sub
        ((memLp_hertzPressure haMax pMax).const_mul l1)).sub
        ((memLp_hertzPressure haMin pMax).const_mul l2)
    have hw_lp : MemLp w 2 volume :=
      ((memLp_hertzPressure haMax pMax).const_mul (k1 - l1)).add
        ((memLp_hertzPressure haMin pMax).const_mul (k2 - l2))
    have hu2_int : Integrable (fun r ↦ uOpt r ^ 2) volume := by
      simpa [sq] using huOpt_lp.integrable_sq
    have hw2_int : Integrable (fun r ↦ w r ^ 2) volume := by
      simpa [sq] using hw_lp.integrable_sq
    have huw_int : Integrable (fun r ↦ 2 * uOpt r * w r) volume := by
      simpa [mul_assoc] using (huOpt_lp.integrable_mul hw_lp).const_mul 2
    rw [hpt, integral_add_fn (integrable_sub_fn hu2_int huw_int) hw2_int,
      integral_sub_fn hu2_int huw_int]
    have hortho : (∫ r : ℝ, 2 * uOpt r * w r) = 0 := by
      have hint_a_max : Integrable (fun r ↦ hertzShape a r * hertzShape aMax r) volume :=
        (memLp_hertzShape ha_pos).integrable_mul (memLp_hertzShape haMax)
      have hint_a_min : Integrable (fun r ↦ hertzShape a r * hertzShape aMin r) volume :=
        (memLp_hertzShape ha_pos).integrable_mul (memLp_hertzShape haMin)
      have hint_max_max : Integrable (fun r ↦ hertzShape aMax r * hertzShape aMax r) volume :=
        (memLp_hertzShape haMax).integrable_mul (memLp_hertzShape haMax)
      have hint_min_max : Integrable (fun r ↦ hertzShape aMin r * hertzShape aMax r) volume :=
        (memLp_hertzShape haMin).integrable_mul (memLp_hertzShape haMax)
      have hint_min_min : Integrable (fun r ↦ hertzShape aMin r * hertzShape aMin r) volume :=
        (memLp_hertzShape haMin).integrable_mul (memLp_hertzShape haMin)
      let t1 : ℝ → ℝ := fun r ↦ (2 * p * pMax * (k1 - l1)) * (hertzShape a r * hertzShape aMax r)
      let t2 : ℝ → ℝ := fun r ↦ (2 * p * pMax * (k2 - l2)) * (hertzShape a r * hertzShape aMin r)
      let t3 : ℝ → ℝ := fun r ↦
        (-(2 * l1 * pMax ^ 2 * (k1 - l1))) * (hertzShape aMax r * hertzShape aMax r)
      let t4 : ℝ → ℝ := fun r ↦
        (-(2 * pMax ^ 2 * (l1 * (k2 - l2) + l2 * (k1 - l1)))) *
          (hertzShape aMin r * hertzShape aMax r)
      let t5 : ℝ → ℝ := fun r ↦
        (-(2 * l2 * pMax ^ 2 * (k2 - l2))) * (hertzShape aMin r * hertzShape aMin r)
      have ht1 : Integrable t1 volume := hint_a_max.const_mul _
      have ht2 : Integrable t2 volume := hint_a_min.const_mul _
      have ht3 : Integrable t3 volume := hint_max_max.const_mul _
      have ht4 : Integrable t4 volume := hint_min_max.const_mul _
      have ht5 : Integrable t5 volume := hint_min_min.const_mul _
      have hexp_uw : (fun r : ℝ ↦ 2 * uOpt r * w r) =
          fun r ↦ (((t1 r + t2 r) + t3 r) + t4 r) + t5 r := by
        ext r
        dsimp [uOpt, w, t1, t2, t3, t4, t5]
        simp only [hertzPressure_apply]
        ring
      rw [hexp_uw,
        integral_add_fn
          (integrable_add_fn (integrable_add_fn (integrable_add_fn ht1 ht2) ht3) ht4) ht5,
        integral_add_fn (integrable_add_fn (integrable_add_fn ht1 ht2) ht3) ht4,
        integral_add_fn (integrable_add_fn ht1 ht2) ht3,
        integral_add_fn ht1 ht2]
      dsimp [t1, t2, t3, t4, t5]
      rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
        MeasureTheory.integral_const_mul,
        ← hertzOverlapJ_def, ← hertzOverlapJ_def, ← hertzOverlapJ_def,
        ← hertzOverlapJ_def, ← hertzOverlapJ_def,
        hertzOverlapJ_comm a aMin, hertzOverlapJ_self haMax, hertzOverlapJ_self haMin,
        ← hertzScalarA_apply, ← hertzScalarB_apply, ← hertzScalarC_def aMin aMax,
        ← hertzScalarX_def aMax a, ← hertzScalarY_def aMin a]
      obtain ⟨hn1, hn2⟩ := hertz_normal_eqs (p := p) (A := hertzScalarA aMax)
        (B := hertzScalarB aMin) (C := hertzScalarC aMin aMax) (X := hertzScalarX aMax a)
        (Y := hertzScalarY aMin a) hpMax.ne' hdet_pos.ne'
      change _ = 0
      dsimp [l1, l2, hertzLambda1, hertzLambda2] at hn1 hn2 ⊢
      calc 2 * p * pMax * (k1 - hertzLambda1 aMin aMax pMax a p) * hertzScalarX aMax a +
            2 * p * pMax * (k2 - hertzLambda2 aMin aMax pMax a p) * hertzScalarY aMin a +
            -(2 * hertzLambda1 aMin aMax pMax a p * pMax ^ 2 *
              (k1 - hertzLambda1 aMin aMax pMax a p)) * hertzScalarA aMax +
            -(2 * pMax ^ 2 * (hertzLambda1 aMin aMax pMax a p *
              (k2 - hertzLambda2 aMin aMax pMax a p) +
              hertzLambda2 aMin aMax pMax a p * (k1 - hertzLambda1 aMin aMax pMax a p))) *
              hertzScalarC aMin aMax +
            -(2 * hertzLambda2 aMin aMax pMax a p * pMax ^ 2 *
              (k2 - hertzLambda2 aMin aMax pMax a p)) * hertzScalarB aMin
        _ = 2 * (k1 - hertzLambda1 aMin aMax pMax a p) *
              (p * pMax * hertzScalarX aMax a -
                hertzLambda1 aMin aMax pMax a p * pMax ^ 2 * hertzScalarA aMax -
                hertzLambda2 aMin aMax pMax a p * pMax ^ 2 * hertzScalarC aMin aMax) +
            2 * (k2 - hertzLambda2 aMin aMax pMax a p) *
              (p * pMax * hertzScalarY aMin a -
                hertzLambda1 aMin aMax pMax a p * pMax ^ 2 * hertzScalarC aMin aMax -
                hertzLambda2 aMin aMax pMax a p * pMax ^ 2 * hertzScalarB aMin) := by
          dsimp [hertzLambda1, hertzLambda2]; ring
        _ = 0 := by
          dsimp [hertzLambda1, hertzLambda2]
          rw [hn1, hn2]
          ring
    linarith
  refine ⟨hl1_nn, hl2_nn, fun k1 k2 ↦ ?_⟩
  let diffVec : Fin 2 → ℝ := fun i ↦ if i = 0 then k1 - l1 else k2 - l2
  have hgram_eq := dotProduct_hertzGramMatrix_mulVec haMin haLt pMax diffVec
  have hd0 : diffVec 0 = k1 - l1 := rfl
  have hd1 : diffVec 1 = k2 - l2 := rfl
  rw [hd0, hd1] at hgram_eq
  have hpd := posDef_hertzGramMatrix haMin haLt hpMax
  refine ⟨?_, ?_⟩
  · have hnn : 0 ≤ ∫ r : ℝ,
        ((k1 - l1) * hertzPressure aMax pMax r + (k2 - l2) * hertzPressure aMin pMax r) ^ 2 :=
      integral_nonneg fun _ ↦ sq_nonneg _
    linarith [hquad_diff k1 k2]
  · constructor
    · intro heq
      have hint0 : (∫ r : ℝ, ((k1 - l1) * hertzPressure aMax pMax r +
          (k2 - l2) * hertzPressure aMin pMax r) ^ 2) = 0 := by linarith [hquad_diff k1 k2]
      have hvec0 : diffVec = 0 := by
        by_contra hne
        have hpos := hpd.dotProduct_mulVec_pos hne
        simp only [star_trivial] at hpos
        linarith [hgram_eq]
      have h0 : k1 - l1 = 0 := by simpa [diffVec] using congr_fun hvec0 0
      have h1 : k2 - l2 = 0 := by simpa [diffVec] using congr_fun hvec0 1
      exact Prod.ext (by linarith) (by linarith)
    · rintro ⟨rfl, rfl⟩
      rfl

/-! ### Strict monotonicity of $R(a) = \lambda_1/\lambda_2$, limits, and identifiability -/

/-- Pressure-independent coordinate ratio
$R(a) := \frac{\mathcal{B}\mathcal{X}(a) - \mathcal{C}\mathcal{Y}(a)}
{\mathcal{A}\mathcal{Y}(a) - \mathcal{C}\mathcal{X}(a)}$. -/
noncomputable def hertzCoordRatio (aMin aMax a : ℝ) : ℝ :=
  (hertzScalarB aMin * hertzScalarX aMax a - hertzScalarC aMin aMax * hertzScalarY aMin a) /
    (hertzScalarA aMax * hertzScalarY aMin a - hertzScalarC aMin aMax * hertzScalarX aMax a)

/-- Pressure independence $\frac{\lambda_1(a,p)}{\lambda_2(a,p)} = R(a)$ for $p > 0$ and
$\overline{p} > 0$. -/
theorem hertzLambda_div_eq_hertzCoordRatio {aMin aMax pMax a p : ℝ}
    (haMin : 0 < aMin) (haLt : aMin < aMax) (hpMax : 0 < pMax) (hp : 0 < p) :
    hertzLambda1 aMin aMax pMax a p / hertzLambda2 aMin aMax pMax a p =
      hertzCoordRatio aMin aMax a := by
  have hdet_ne : (hertzScalarA aMax * hertzScalarB aMin - hertzScalarC aMin aMax ^ 2) ≠ 0 :=
    (hertzGramDet_pos haMin haLt).ne'
  have hp_ne : p / pMax ≠ 0 := (div_pos hp hpMax).ne'
  unfold hertzLambda1 hertzLambda2 hertzCoordRatio
  rw [mul_div_mul_left _ _ hp_ne, div_div_div_cancel_right₀ hdet_ne]

/-- Strict monotonicity and positive derivative of $a \mapsto R(a)$ on
$(\underline{a}, \overline{a})$ for $0 < \underline{a} < \overline{a}$. -/
theorem strictMonoOn_hertzCoordRatio {aMin aMax : ℝ}
    (haMin : 0 < aMin) (haLt : aMin < aMax) :
    (∀ a ∈ Set.Ioo aMin aMax, 0 < deriv (hertzCoordRatio aMin aMax) a) ∧
      StrictMonoOn (hertzCoordRatio aMin aMax) (Set.Ioo aMin aMax) := by
  have hderiv_pos : ∀ a ∈ Set.Ioo aMin aMax, 0 < deriv (hertzCoordRatio aMin aMax) a := by
    intro a ha
    obtain ⟨_, hdX, _⟩ := hasDerivAt_hertzScalarX haMin ha
    obtain ⟨hdY, _⟩ := hasDerivAt_hertzScalarY haMin ha
    obtain ⟨_, hden_pos⟩ := hertz_numerator1_and_numerator2_pos haMin ha
    have hdet_pos := hertzGramDet_pos haMin haLt
    have hw_pos := wronskian_hertzScalarXY_pos haMin ha
    have hd_num : HasDerivAt
        (fun x ↦ hertzScalarB aMin * hertzScalarX aMax x -
          hertzScalarC aMin aMax * hertzScalarY aMin x)
        (hertzScalarB aMin * deriv (hertzScalarX aMax) a -
          hertzScalarC aMin aMax * deriv (hertzScalarY aMin) a) a := by
      exact (hdX.deriv ▸ hdX.const_mul (hertzScalarB aMin)).sub
        (hdY.deriv ▸ hdY.const_mul (hertzScalarC aMin aMax))
    have hd_den : HasDerivAt
        (fun x ↦ hertzScalarA aMax * hertzScalarY aMin x -
          hertzScalarC aMin aMax * hertzScalarX aMax x)
        (hertzScalarA aMax * deriv (hertzScalarY aMin) a -
          hertzScalarC aMin aMax * deriv (hertzScalarX aMax) a) a := by
      exact (hdY.deriv ▸ hdY.const_mul (hertzScalarA aMax)).sub
        (hdX.deriv ▸ hdX.const_mul (hertzScalarC aMin aMax))
    have hd_R := (hd_num.div hd_den hden_pos.ne').congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ (rfl : hertzCoordRatio aMin aMax x = _))
    rw [hd_R.deriv]
    have hnum_id :
        (hertzScalarB aMin * deriv (hertzScalarX aMax) a -
            hertzScalarC aMin aMax * deriv (hertzScalarY aMin) a) *
          (hertzScalarA aMax * hertzScalarY aMin a -
            hertzScalarC aMin aMax * hertzScalarX aMax a) -
        (hertzScalarB aMin * hertzScalarX aMax a -
            hertzScalarC aMin aMax * hertzScalarY aMin a) *
          (hertzScalarA aMax * deriv (hertzScalarY aMin) a -
            hertzScalarC aMin aMax * deriv (hertzScalarX aMax) a) =
        (hertzScalarA aMax * hertzScalarB aMin - hertzScalarC aMin aMax ^ 2) *
          (deriv (hertzScalarX aMax) a * hertzScalarY aMin a -
            hertzScalarX aMax a * deriv (hertzScalarY aMin) a) := by
      ring
    rw [hnum_id]
    exact div_pos (mul_pos hdet_pos hw_pos) (sq_pos_of_pos hden_pos)
  have hcont_ioo : ContinuousOn (hertzCoordRatio aMin aMax) (Set.Ioo aMin aMax) := by
    unfold hertzCoordRatio
    refine ContinuousOn.div
      (((continuousOn_const.mul (continuousOn_hertzScalarX haMin haLt)).sub
        (continuousOn_const.mul (continuousOn_hertzScalarY haMin))).mono Set.Ioo_subset_Icc_self)
      (((continuousOn_const.mul (continuousOn_hertzScalarY haMin)).sub
        (continuousOn_const.mul (continuousOn_hertzScalarX haMin haLt))).mono
          Set.Ioo_subset_Icc_self) fun a ha ↦ ?_
    exact (hertz_numerator1_and_numerator2_pos haMin ha).2.ne'
  refine ⟨hderiv_pos, strictMonoOn_of_deriv_pos (convex_Ioo aMin aMax) hcont_ioo ?_⟩
  rw [interior_Ioo]
  exact hderiv_pos

/-- Strict monotonicity of $a \mapsto \frac{\lambda_1(a,p)}{\lambda_2(a,p)}$ on
$(\underline{a}, \overline{a})$ for all $p > 0$ and $\overline{p} > 0$. -/
theorem strictMonoOn_hertzLambda_ratio {aMin aMax pMax p : ℝ}
    (haMin : 0 < aMin) (haLt : aMin < aMax) (hpMax : 0 < pMax) (hp : 0 < p) :
    StrictMonoOn
      (fun a ↦ hertzLambda1 aMin aMax pMax a p / hertzLambda2 aMin aMax pMax a p)
      (Set.Ioo aMin aMax) := by
  simp_rw [hertzLambda_div_eq_hertzCoordRatio haMin haLt hpMax hp]
  exact (strictMonoOn_hertzCoordRatio haMin haLt).2

/-- Lower-endpoint right limit $\lim_{a \downarrow \underline{a}} \frac{\lambda_1(a,p)}
{\lambda_2(a,p)} = 0$ for $0 < \underline{a} < \overline{a}$, $\overline{p} > 0$, and $p > 0$. -/
theorem tendsto_hertzLambda_ratio_right_aMin {aMin aMax pMax p : ℝ}
    (haMin : 0 < aMin) (haLt : aMin < aMax) (hpMax : 0 < pMax) (hp : 0 < p) :
    Tendsto (fun a ↦ hertzLambda1 aMin aMax pMax a p / hertzLambda2 aMin aMax pMax a p)
      (nhdsWithin aMin (Set.Ioo aMin aMax)) (nhds 0) := by
  simp_rw [hertzLambda_div_eq_hertzCoordRatio haMin haLt hpMax hp]
  have hdet_pos := hertzGramDet_pos haMin haLt
  have hnum_cont : ContinuousOn
      (fun a ↦ hertzScalarB aMin * hertzScalarX aMax a -
        hertzScalarC aMin aMax * hertzScalarY aMin a) (Set.Icc aMin aMax) :=
    (continuousOn_const.mul (continuousOn_hertzScalarX haMin haLt)).sub
      (continuousOn_const.mul (continuousOn_hertzScalarY haMin))
  have hden_cont : ContinuousOn
      (fun a ↦ hertzScalarA aMax * hertzScalarY aMin a -
        hertzScalarC aMin aMax * hertzScalarX aMax a) (Set.Icc aMin aMax) :=
    (continuousOn_const.mul (continuousOn_hertzScalarY haMin)).sub
      (continuousOn_const.mul (continuousOn_hertzScalarX haMin haLt))
  have hX_min : hertzScalarX aMax aMin = hertzScalarC aMin aMax := by
    rw [hertzScalarX_def, hertzScalarC_def]
  have hY_min : hertzScalarY aMin aMin = hertzScalarB aMin := by
    rw [hertzScalarY_def, hertzOverlapJ_self haMin, hertzScalarB_apply]
  have hden_at_min : hertzScalarA aMax * hertzScalarY aMin aMin -
      hertzScalarC aMin aMax * hertzScalarX aMax aMin =
      hertzScalarA aMax * hertzScalarB aMin - hertzScalarC aMin aMax ^ 2 := by
    rw [hX_min, hY_min]; ring
  have hnum_at_min : hertzScalarB aMin * hertzScalarX aMax aMin -
      hertzScalarC aMin aMax * hertzScalarY aMin aMin = 0 := by
    rw [hX_min, hY_min]; ring
  have ht_num := (hnum_cont aMin ⟨le_rfl, haLt.le⟩).mono Set.Ioo_subset_Icc_self
  have ht_den := (hden_cont aMin ⟨le_rfl, haLt.le⟩).mono Set.Ioo_subset_Icc_self
  have hdiv := ht_num.tendsto.div ht_den.tendsto (by rw [hden_at_min]; exact hdet_pos.ne')
  have hlim0 : (hertzScalarB aMin * hertzScalarX aMax aMin -
        hertzScalarC aMin aMax * hertzScalarY aMin aMin) /
      (hertzScalarA aMax * hertzScalarY aMin aMin -
        hertzScalarC aMin aMax * hertzScalarX aMax aMin) = 0 := by
    rw [hnum_at_min, zero_div]
  rw [hlim0] at hdiv
  exact hdiv.congr fun a ↦ rfl

/-- Upper-endpoint left limit $\lim_{a \uparrow \overline{a}} \frac{\lambda_1(a,p)}
{\lambda_2(a,p)} = +\infty$ for $0 < \underline{a} < \overline{a}$, $\overline{p} > 0$, and
$p > 0$. -/
theorem tendsto_hertzLambda_ratio_left_aMax {aMin aMax pMax p : ℝ}
    (haMin : 0 < aMin) (haLt : aMin < aMax) (hpMax : 0 < pMax) (hp : 0 < p) :
    Tendsto (fun a ↦ hertzLambda1 aMin aMax pMax a p / hertzLambda2 aMin aMax pMax a p)
      (nhdsWithin aMax (Set.Ioo aMin aMax)) atTop := by
  simp_rw [hertzLambda_div_eq_hertzCoordRatio haMin haLt hpMax hp]
  have haMax : 0 < aMax := haMin.trans haLt
  have hdet_pos := hertzGramDet_pos haMin haLt
  let num : ℝ → ℝ := fun a ↦
    hertzScalarB aMin * hertzScalarX aMax a - hertzScalarC aMin aMax * hertzScalarY aMin a
  let den : ℝ → ℝ := fun a ↦
    hertzScalarA aMax * hertzScalarY aMin a - hertzScalarC aMin aMax * hertzScalarX aMax a
  have hnum_cont : ContinuousOn num (Set.Icc aMin aMax) :=
    (continuousOn_const.mul (continuousOn_hertzScalarX haMin haLt)).sub
      (continuousOn_const.mul (continuousOn_hertzScalarY haMin))
  have hden_cont : ContinuousOn den (Set.Icc aMin aMax) :=
    (continuousOn_const.mul (continuousOn_hertzScalarY haMin)).sub
      (continuousOn_const.mul (continuousOn_hertzScalarX haMin haLt))
  have hX_max : hertzScalarX aMax aMax = hertzScalarA aMax := by
    rw [hertzScalarX_def, hertzOverlapJ_self haMax, hertzScalarA_apply]
  have hY_max : hertzScalarY aMin aMax = hertzScalarC aMin aMax := by
    rw [hertzScalarY_def, hertzScalarC_def]
  have hnum_at_max : num aMax =
      hertzScalarA aMax * hertzScalarB aMin - hertzScalarC aMin aMax ^ 2 := by
    dsimp [num]; rw [hX_max, hY_max]; ring
  have hden_at_max : den aMax = 0 := by
    dsimp [den]; rw [hX_max, hY_max]; ring
  have ht_num : Tendsto num (nhdsWithin aMax (Set.Ioo aMin aMax)) (nhds (num aMax)) :=
    ((hnum_cont aMax ⟨haLt.le, le_rfl⟩).mono Set.Ioo_subset_Icc_self).tendsto
  have ht_den_ioi : Tendsto den (nhdsWithin aMax (Set.Ioo aMin aMax))
      (nhdsWithin 0 (Set.Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, eventually_nhdsWithin_of_forall fun a ha ↦
      (hertz_numerator1_and_numerator2_pos haMin ha).2⟩
    simpa [hden_at_max] using
      ((hden_cont aMax ⟨haLt.le, le_rfl⟩).mono Set.Ioo_subset_Icc_self).tendsto
  have ht_inv : Tendsto (fun a ↦ (den a)⁻¹) (nhdsWithin aMax (Set.Ioo aMin aMax)) atTop :=
    tendsto_inv_nhdsGT_zero.comp ht_den_ioi
  have hpos_lim : 0 < num aMax := by rwa [hnum_at_max]
  exact (Filter.Tendsto.pos_mul_atTop hpos_lim ht_num ht_inv).congr fun a ↦ by
    dsimp [hertzCoordRatio, num, den]
    rw [div_eq_mul_inv]

/-- Unique parameter identifiability: for $0 < \underline{a} < \overline{a}$ and
$\overline{p} > 0$, the reduced cone-projection map
$(a, p) \mapsto (\lambda_1(a,p), \lambda_2(a,p))$ is injective on
$[\underline{a}, \overline{a}] \times (0, \infty)$. -/
theorem injOn_hertzLambdas {aMin aMax pMax : ℝ}
    (haMin : 0 < aMin) (haLt : aMin < aMax) (hpMax : 0 < pMax) :
    Set.InjOn
      (fun x : ℝ × ℝ ↦
        (hertzLambda1 aMin aMax pMax x.1 x.2, hertzLambda2 aMin aMax pMax x.1 x.2))
      (Set.Icc aMin aMax ×ˢ Set.Ioi 0) := by
  rintro ⟨a₁, p₁⟩ ⟨ha₁, hp₁⟩ ⟨a₂, p₂⟩ ⟨ha₂, hp₂⟩ heq
  dsimp only at ha₁ hp₁ ha₂ hp₂
  simp only [Prod.mk.injEq] at heq
  obtain ⟨heq1, heq2⟩ := heq
  have hp₁_pos : 0 < p₁ := hp₁
  have hp₂_pos : 0 < p₂ := hp₂
  obtain ⟨_, _, hint₁⟩ := hertzLambdas_nonneg_and_interior_pos haMin haLt hpMax ha₁ hp₁_pos
  obtain ⟨_, _, hint₂⟩ := hertzLambdas_nonneg_and_interior_pos haMin haLt hpMax ha₂ hp₂_pos
  obtain ⟨he1_max, he2_max, he1_min, he2_min⟩ :=
    hertzLambdas_endpoints (aMin := aMin) (aMax := aMax) (pMax := pMax) (p := p₁) haMin haLt
  obtain ⟨hf1_max, hf2_max, hf1_min, hf2_min⟩ :=
    hertzLambdas_endpoints (aMin := aMin) (aMax := aMax) (pMax := pMax) (p := p₂) haMin haLt
  have hl1_zero_iff : ∀ {a p : ℝ}, a ∈ Set.Icc aMin aMax → 0 < p →
      (hertzLambda1 aMin aMax pMax a p = 0 ↔ a = aMin) := by
    intro a p ha hp
    obtain ⟨em1, _, emin1, _⟩ :=
      hertzLambdas_endpoints (aMin := aMin) (aMax := aMax) (pMax := pMax) (p := p) haMin haLt
    obtain ⟨_, _, hi⟩ := hertzLambdas_nonneg_and_interior_pos haMin haLt hpMax ha hp
    constructor
    · intro h0
      rcases eq_or_lt_of_le ha.1 with rfl | hgt
      · rfl
      · rcases eq_or_lt_of_le ha.2 with rfl | hlt
        · rw [em1] at h0
          exact ((div_pos hp hpMax).ne' h0).elim
        · exact ((hi ⟨hgt, hlt⟩).1.ne' h0).elim
    · rintro rfl
      exact emin1
  have hl2_zero_iff : ∀ {a p : ℝ}, a ∈ Set.Icc aMin aMax → 0 < p →
      (hertzLambda2 aMin aMax pMax a p = 0 ↔ a = aMax) := by
    intro a p ha hp
    obtain ⟨_, em2, _, emin2⟩ :=
      hertzLambdas_endpoints (aMin := aMin) (aMax := aMax) (pMax := pMax) (p := p) haMin haLt
    obtain ⟨_, _, hi⟩ := hertzLambdas_nonneg_and_interior_pos haMin haLt hpMax ha hp
    constructor
    · intro h0
      rcases eq_or_lt_of_le ha.2 with rfl | hlt
      · rfl
      · rcases eq_or_lt_of_le ha.1 with rfl | hgt
        · rw [emin2] at h0
          exact ((div_pos hp hpMax).ne' h0).elim
        · exact ((hi ⟨hgt, hlt⟩).2.ne' h0).elim
    · rintro rfl
      exact em2
  rcases eq_or_lt_of_le ha₁.1 with rfl | hgt₁
  · have ha₂_eq : a₂ = aMin :=
      (hl1_zero_iff ha₂ hp₂_pos).mp (heq1.symm.trans he1_min)
    subst ha₂_eq
    rw [he2_min, hf2_min] at heq2
    exact Prod.ext rfl ((div_left_inj₀ hpMax.ne').mp heq2)
  · rcases eq_or_lt_of_le ha₁.2 with ha₁_max | hlt₁
    · rw [ha₁_max] at heq1 heq2 ⊢
      have ha₂_eq : a₂ = aMax :=
        (hl2_zero_iff ha₂ hp₂_pos).mp (heq2.symm.trans he2_max)
      rw [ha₂_eq] at heq1 ⊢
      rw [he1_max, hf1_max] at heq1
      exact Prod.ext rfl ((div_left_inj₀ hpMax.ne').mp heq1)
    · have ha₁_ioo : a₁ ∈ Set.Ioo aMin aMax := ⟨hgt₁, hlt₁⟩
      obtain ⟨hpos1, hpos2⟩ := hint₁ ha₁_ioo
      have ha₂_ne_min : a₂ ≠ aMin := fun h ↦ by
        have h0 := (hl1_zero_iff ha₂ hp₂_pos).mpr h
        linarith
      have ha₂_ne_max : a₂ ≠ aMax := fun h ↦ by
        have h0 := (hl2_zero_iff ha₂ hp₂_pos).mpr h
        linarith
      have ha₂_ioo : a₂ ∈ Set.Ioo aMin aMax :=
        ⟨lt_of_le_of_ne ha₂.1 (Ne.symm ha₂_ne_min), lt_of_le_of_ne ha₂.2 ha₂_ne_max⟩
      have hratio_eq : hertzCoordRatio aMin aMax a₁ = hertzCoordRatio aMin aMax a₂ := by
        rw [← hertzLambda_div_eq_hertzCoordRatio haMin haLt hpMax hp₁_pos,
          ← hertzLambda_div_eq_hertzCoordRatio haMin haLt hpMax hp₂_pos, heq1, heq2]
      have ha_eq : a₁ = a₂ :=
        (strictMonoOn_hertzCoordRatio haMin haLt).2.injOn ha₁_ioo ha₂_ioo hratio_eq
      subst ha_eq
      have hL1_pos : 0 < (hertzScalarB aMin * hertzScalarX aMax a₁ -
            hertzScalarC aMin aMax * hertzScalarY aMin a₁) /
          (hertzScalarA aMax * hertzScalarB aMin - hertzScalarC aMin aMax ^ 2) :=
        div_pos (hertz_numerator1_and_numerator2_pos haMin ha₁_ioo).1
          (hertzGramDet_pos haMin haLt)
      unfold hertzLambda1 at heq1
      have hp_div_eq : p₁ / pMax = p₂ / pMax := mul_right_cancel₀ hL1_pos.ne' heq1
      exact Prod.ext rfl ((div_left_inj₀ hpMax.ne').mp hp_div_eq)

/-- Bijective parameter identifiability: for $0 < \underline{a} < \overline{a}$ and
$\overline{p} > 0$, the reduced cone-projection map
$(a, p) \mapsto (\lambda_1(a,p), \lambda_2(a,p))$ is a bijection from
$[\underline{a}, \overline{a}] \times (0, \infty)$ onto the punctured non-negative quadrant
$\{(y_1, y_2) \in \mathbb{R}^2 \mid y_1 \ge 0,\; y_2 \ge 0,\; (y_1 \ne 0 \vee y_2 \ne 0)\}$. -/
theorem bijOn_hertzLambdas_puncturedQuadrant {aMin aMax pMax : ℝ}
    (haMin : 0 < aMin) (haLt : aMin < aMax) (hpMax : 0 < pMax) :
    Set.BijOn
      (fun x : ℝ × ℝ ↦
        (hertzLambda1 aMin aMax pMax x.1 x.2, hertzLambda2 aMin aMax pMax x.1 x.2))
      (Set.Icc aMin aMax ×ˢ Set.Ioi 0)
      {y : ℝ × ℝ | 0 ≤ y.1 ∧ 0 ≤ y.2 ∧ (y.1 ≠ 0 ∨ y.2 ≠ 0)} := by
  refine ⟨?_, injOn_hertzLambdas haMin haLt hpMax, ?_⟩
  · rintro ⟨a, p⟩ ⟨ha, hp⟩
    dsimp only at ha hp ⊢
    obtain ⟨hl1, hl2, hint⟩ := hertzLambdas_nonneg_and_interior_pos haMin haLt hpMax ha hp
    refine ⟨hl1, hl2, ?_⟩
    rcases eq_or_lt_of_le ha.1 with rfl | hgt
    · obtain ⟨_, _, _, he2⟩ :=
        hertzLambdas_endpoints (aMin := aMin) (aMax := aMax) (pMax := pMax) (p := p) haMin haLt
      exact Or.inr (by rw [he2]; exact (div_pos hp hpMax).ne')
    · rcases eq_or_lt_of_le ha.2 with ha_max | hlt
      · obtain ⟨he1, _, _, _⟩ :=
          hertzLambdas_endpoints (aMin := aMin) (aMax := aMax) (pMax := pMax) (p := p) haMin haLt
        exact Or.inl (by rw [ha_max, he1]; exact (div_pos hp hpMax).ne')
      · exact Or.inl (hint ⟨hgt, hlt⟩).1.ne'
  · rintro ⟨y₁, y₂⟩ ⟨hy₁, hy₂, hne⟩
    by_cases hy₁0 : y₁ = 0
    · subst hy₁0
      have hy₂_pos : 0 < y₂ := lt_of_le_of_ne hy₂ (Ne.symm (hne.resolve_left (not_not.mpr rfl)))
      refine ⟨(aMin, pMax * y₂), ⟨⟨le_rfl, haLt.le⟩, mul_pos hpMax hy₂_pos⟩, ?_⟩
      obtain ⟨_, _, he1, he2⟩ :=
        hertzLambdas_endpoints (aMin := aMin) (aMax := aMax) (pMax := pMax) (p := pMax * y₂)
          haMin haLt
      ext <;> dsimp
      · exact he1
      · rw [he2, mul_div_cancel_left₀ _ hpMax.ne']
    · by_cases hy₂0 : y₂ = 0
      · subst hy₂0
        have hy₁_pos : 0 < y₁ := lt_of_le_of_ne hy₁ (Ne.symm hy₁0)
        refine ⟨(aMax, pMax * y₁), ⟨⟨haLt.le, le_rfl⟩, mul_pos hpMax hy₁_pos⟩, ?_⟩
        obtain ⟨he1, he2, _, _⟩ :=
          hertzLambdas_endpoints (aMin := aMin) (aMax := aMax) (pMax := pMax) (p := pMax * y₁)
            haMin haLt
        ext <;> dsimp
        · rw [he1, mul_div_cancel_left₀ _ hpMax.ne']
        · exact he2
      · have hy₁_pos : 0 < y₁ := lt_of_le_of_ne hy₁ (Ne.symm hy₁0)
        have hy₂_pos : 0 < y₂ := lt_of_le_of_ne hy₂ (Ne.symm hy₂0)
        let rTarget : ℝ := y₁ / y₂
        have hr_pos : 0 < rTarget := div_pos hy₁_pos hy₂_pos
        have ht0 := tendsto_hertzLambda_ratio_right_aMin haMin haLt hpMax one_pos
        simp_rw [hertzLambda_div_eq_hertzCoordRatio haMin haLt hpMax one_pos] at ht0
        have hti := tendsto_hertzLambda_ratio_left_aMax haMin haLt hpMax one_pos
        simp_rw [hertzLambda_div_eq_hertzCoordRatio haMin haLt hpMax one_pos] at hti
        have hlt_ev : ∀ᶠ a in nhdsWithin aMin (Set.Ioo aMin aMax),
            hertzCoordRatio aMin aMax a < rTarget := ht0.eventually (gt_mem_nhds hr_pos)
        have hgt_ev : ∀ᶠ a in nhdsWithin aMax (Set.Ioo aMin aMax),
            rTarget < hertzCoordRatio aMin aMax a := hti.eventually (eventually_gt_atTop rTarget)
        have : (nhdsWithin aMin (Set.Ioo aMin aMax)).NeBot :=
          mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo haLt.ne]; exact ⟨le_rfl, haLt.le⟩)
        have : (nhdsWithin aMax (Set.Ioo aMin aMax)).NeBot :=
          mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo haLt.ne]; exact ⟨haLt.le, le_rfl⟩)
        obtain ⟨b₁, hb₁_lt, hb₁_ioo⟩ := (hlt_ev.and self_mem_nhdsWithin).exists
        obtain ⟨b₂, hb₂_gt, hb₂_ioo⟩ := (hgt_ev.and self_mem_nhdsWithin).exists
        have hb₁₂ : b₁ < b₂ := by
          by_contra hge
          push Not at hge
          have hle_R := (strictMonoOn_hertzCoordRatio haMin haLt).2.monotoneOn hb₂_ioo hb₁_ioo hge
          linarith
        have hR_cont : ContinuousOn (hertzCoordRatio aMin aMax) (Set.Icc b₁ b₂) := by
          unfold hertzCoordRatio
          refine ContinuousOn.div
            (((continuousOn_const.mul (continuousOn_hertzScalarX haMin haLt)).sub
              (continuousOn_const.mul (continuousOn_hertzScalarY haMin))).mono
                (Set.Icc_subset_Icc hb₁_ioo.1.le hb₂_ioo.2.le))
            (((continuousOn_const.mul (continuousOn_hertzScalarY haMin)).sub
              (continuousOn_const.mul (continuousOn_hertzScalarX haMin haLt))).mono
                (Set.Icc_subset_Icc hb₁_ioo.1.le hb₂_ioo.2.le)) fun a ha ↦ ?_
          exact (hertz_numerator1_and_numerator2_pos haMin
            ⟨hb₁_ioo.1.trans_le ha.1, ha.2.trans_lt hb₂_ioo.2⟩).2.ne'
        obtain ⟨aStar, haStar_icc, haStar_eq⟩ := intermediate_value_Icc hb₁₂.le hR_cont
          ⟨hb₁_lt.le, hb₂_gt.le⟩
        have haStar_ioo : aStar ∈ Set.Ioo aMin aMax :=
          ⟨hb₁_ioo.1.trans_le haStar_icc.1, haStar_icc.2.trans_lt hb₂_ioo.2⟩
        let L₂ : ℝ :=
          (hertzScalarA aMax * hertzScalarY aMin aStar -
              hertzScalarC aMin aMax * hertzScalarX aMax aStar) /
            (hertzScalarA aMax * hertzScalarB aMin - hertzScalarC aMin aMax ^ 2)
        have hL₂_pos : 0 < L₂ :=
          div_pos (hertz_numerator1_and_numerator2_pos haMin haStar_ioo).2
            (hertzGramDet_pos haMin haLt)
        let pStar : ℝ := pMax * y₂ / L₂
        have hpStar_pos : 0 < pStar := div_pos (mul_pos hpMax hy₂_pos) hL₂_pos
        refine ⟨(aStar, pStar), ⟨⟨haStar_ioo.1.le, haStar_ioo.2.le⟩, hpStar_pos⟩, ?_⟩
        have hl2_eq : hertzLambda2 aMin aMax pMax aStar pStar = y₂ := by
          unfold hertzLambda2
          change (pStar / pMax) * L₂ = y₂
          dsimp [pStar]
          field_simp [hpMax.ne', hL₂_pos.ne']
        have hl1_eq : hertzLambda1 aMin aMax pMax aStar pStar = y₁ := by
          have hdiv := hertzLambda_div_eq_hertzCoordRatio (a := aStar) haMin haLt hpMax hpStar_pos
          rw [hl2_eq, haStar_eq] at hdiv
          dsimp [rTarget] at hdiv
          exact (div_left_inj₀ hy₂_pos.ne').mp hdiv
        exact Prod.ext hl1_eq hl2_eq

end Papers.arxiv_2605_04037
