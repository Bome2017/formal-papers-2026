module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rong-Sheng Hu, Ze-Chun Hu, Zhen Huang,
   Mu-Xuan Li, "The infimum values of three probability functions for the Laplace distribution
   and the student's $t$ distribution", arXiv:2602.06758v1, https://arxiv.org/abs/2602.06758v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_06758.Defs

import Mathlib.Analysis.SpecialFunctions.Exp
import TauCeti.Probability.Cdf

/-!
# Infimum Values of Three Probability Functions for the Laplace Distribution

Complete formalization of Theorem 1.1 (`\label{main-thm1}`) and Section 2 of `arXiv:2602.06758v1`,
evaluating the three probability infimum functions `laplaceC`, `laplaceT`, and `laplaceH` over the
two-parameter Laplace distribution family $\{X_{\mu, b}\}_{\mu \in \mathbb{R}, b > 0}$.

## Main declarations

- `Papers.arxiv_2602_06758.laplaceC_eq_zero`, `Papers.arxiv_2602_06758.laplaceC_one`:
  Theorem 1.1(i), covering all five sign/threshold regimes `(i.1)`–`(i.5)`.
- `Papers.arxiv_2602_06758.laplaceT_eq_one_sub_exp`: Theorem 1.1(ii),
  $T(y) = 1 - e^{-\sqrt{2} y}$ for all $y > 0$.
- `Papers.arxiv_2602_06758.laplaceH_eq_exp`: Theorem 1.1(iii),
  $H(y) = e^{-\sqrt{2} y}$ for all $y > 0$.
- `Papers.arxiv_2602_06758.laplace_theorem_1_1` and `HasLaw` variants: bundled statement of
  Theorem 1.1 and transfer to random variables on a probability space.

## Source correspondence

- Theorem 1.1 (`Hu-Hu-Huang-Li-2026-2-6.tex:135-140`, `\label{main-thm1}`) and Section 2
  (`Hu-Hu-Huang-Li-2026-2-6.tex:279-336`):
  - Case `(i.1)` ($\mu > 0, y \ge 1$, lines 291–295): `laplaceC_case_pos_ge_one`.
  - Case `(i.2)` ($\mu > 0, 0 < y < 1$, lines 296–300): `laplaceC_case_pos_lt_one`.
  - Case `(i.3)` ($\mu = 0$, lines 301–306): `laplaceC_case_zero`.
  - Case `(i.4)` ($\mu < 0, y > 1$, lines 307–311): `laplaceC_case_neg_gt_one`.
  - Case `(i.5)` ($\mu < 0, 0 < y \le 1$, lines 312–316): `laplaceC_case_neg_le_one`.
  - Part `(ii)` (lines 319–326): `laplaceMeasure_abs_sub_le`, `laplaceT_eq_one_sub_exp`.
  - Part `(iii)` (lines 328–335): `laplaceMeasure_le_abs_sub`, `laplaceH_eq_exp`.

## Formalization notes

- At `Hu-Hu-Huang-Li-2026-2-6.tex:330`, the left-hand side of the display for part (iii) has a
  typographical slip writing $T(y)$ instead of $H(y)$; the formula evaluates $H(y)$ as stated in
  Theorem 1.1(iii).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped Topology

namespace Papers.arxiv_2602_06758

private lemma nullSingletonClass_laplaceMeasure (μ b : ℝ) :
    NullSingletonClass (laplaceMeasure μ b) := by
  constructor
  intro x
  rw [laplaceMeasure_eq_withDensity]
  exact withDensity_absolutelyContinuous volume (laplacePDF μ b) (measure_singleton x)

private lemma measureReal_Iic_laplaceMeasure {μ b : ℝ} (hb : 0 < b) (x : ℝ) :
    (laplaceMeasure μ b).real (Iic x) =
      if x < μ then Real.exp ((x - μ) / b) / 2
      else 1 - Real.exp (-(x - μ) / b) / 2 := by
  let _ := isProbabilityMeasure_laplaceMeasure hb μ
  rw [← cdf_eq_real, cdf_laplaceMeasure_eq hb μ x]

private lemma bddBelow_range_laplaceC (y : ℝ) :
    BddBelow (Set.range fun p : ℝ × {b : ℝ // 0 < b} ↦
      (laplaceMeasure p.1 p.2).real (Iic (y * p.1))) :=
  ⟨0, fun _ ⟨_, hp⟩ ↦ hp ▸ measureReal_nonneg⟩

private lemma bddBelow_range_laplaceT (y : ℝ) :
    BddBelow (Set.range fun p : ℝ × {b : ℝ // 0 < b} ↦
      (laplaceMeasure p.1 p.2).real {x | |x - p.1| ≤ √2 * p.2 * y}) :=
  ⟨0, fun _ ⟨_, hp⟩ ↦ hp ▸ measureReal_nonneg⟩

private lemma bddBelow_range_laplaceH (y : ℝ) :
    BddBelow (Set.range fun p : ℝ × {b : ℝ // 0 < b} ↦
      (laplaceMeasure p.1 p.2).real {x | √2 * p.2 * y ≤ |x - p.1|}) :=
  ⟨0, fun _ ⟨_, hp⟩ ↦ hp ▸ measureReal_nonneg⟩

/-! ### Part (i): Cases (i.1)–(i.5) for `C(y)` -/

/-- Case (i.1) of Section 2 (`\mu > 0, y \ge 1`): exact CDF value and lower bound `1 / 2`,
together with convergence to `1 / 2` as `\mu / b → 0+`. -/
theorem laplaceC_case_pos_ge_one {y : ℝ} (hy : 1 ≤ y) :
    (∀ μ : ℝ, ∀ b : ℝ, 0 < μ → 0 < b →
      (laplaceMeasure μ b).real (Iic (y * μ)) = 1 - Real.exp (-((y - 1) * μ / b)) / 2 ∧
        (1 : ℝ) / 2 ≤ (laplaceMeasure μ b).real (Iic (y * μ))) ∧
      (⨅ p : {μ : ℝ // 0 < μ} × {b : ℝ // 0 < b},
        (laplaceMeasure p.1.1 p.2.1).real (Iic (y * p.1.1))) = 1 / 2 := by
  have hval : ∀ μ b : ℝ, 0 < μ → 0 < b →
      (laplaceMeasure μ b).real (Iic (y * μ)) = 1 - Real.exp (-((y - 1) * μ / b)) / 2 := by
    intro μ b hμ hb
    have hnot : ¬ y * μ < μ := not_lt.mpr (le_mul_of_one_le_left hμ.le hy)
    rw [measureReal_Iic_laplaceMeasure hb, ite_eq_right hnot]
    ring_nf
  have hge : ∀ μ b : ℝ, 0 < μ → 0 < b →
      (1 : ℝ) / 2 ≤ (laplaceMeasure μ b).real (Iic (y * μ)) := by
    intro μ b hμ hb
    rw [hval μ b hμ hb]
    have hexp_le : Real.exp (-((y - 1) * μ / b)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (mul_nonneg (sub_nonneg.mpr hy) hμ.le)
        hb.le))
    linarith
  refine ⟨fun μ b hμ hb ↦ ⟨hval μ b hμ hb, hge μ b hμ hb⟩, ?_⟩
  have : Nonempty ({μ : ℝ // 0 < μ} × {b : ℝ // 0 < b}) := ⟨⟨⟨1, one_pos⟩, ⟨1, one_pos⟩⟩⟩
  have hbdd : BddBelow (Set.range fun p : {μ : ℝ // 0 < μ} × {b : ℝ // 0 < b} ↦
      (laplaceMeasure p.1.1 p.2.1).real (Iic (y * p.1.1))) :=
    ⟨0, fun _ ⟨_, hp⟩ ↦ hp ▸ measureReal_nonneg⟩
  refine le_antisymm ?_ (le_ciInf fun p ↦ hge p.1.1 p.2.1 p.1.2 p.2.2)
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  have htend : Tendsto (fun t : ℝ ↦ 1 - Real.exp (-((y - 1) * t)) / 2) (𝓝 0)
      (𝓝 (1 - Real.exp (-((y - 1) * 0)) / 2)) :=
    tendsto_const_nhds.sub (((Real.continuous_exp.comp
      ((continuous_const.mul continuous_id).neg)).tendsto 0).div_const 2)
  rw [mul_zero, neg_zero, Real.exp_zero, show (1 : ℝ) - 1 / 2 = 1 / 2 by ring] at htend
  obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhds_nhds.mp htend ε hε
  let μ : ℝ := min (δ / 2) 1
  have hμ_pos : 0 < μ := lt_min (half_pos hδ) one_pos
  have hdist : dist μ 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hμ_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hlt := hball hdist
  rw [Real.dist_eq, abs_lt] at hlt
  have hle_wit : (laplaceMeasure μ 1).real (Iic (y * μ)) < 1 / 2 + ε := by
    rw [hval μ 1 hμ_pos one_pos, div_one]
    linarith [hlt.2]
  exact (ciInf_le hbdd ⟨⟨μ, hμ_pos⟩, ⟨1, one_pos⟩⟩).trans_lt hle_wit

/-- Case (i.2) of Section 2 (`\mu > 0, y < 1`): exact CDF value and vanishing infimum. -/
theorem laplaceC_case_pos_lt_one {y : ℝ} (hy1 : y < 1) :
    (∀ μ b : ℝ, 0 < μ → 0 < b →
      (laplaceMeasure μ b).real (Iic (y * μ)) = Real.exp (-((1 - y) * μ / b)) / 2) ∧
      (⨅ p : {μ : ℝ // 0 < μ} × {b : ℝ // 0 < b},
        (laplaceMeasure p.1.1 p.2.1).real (Iic (y * p.1.1))) = 0 := by
  have hval : ∀ μ b : ℝ, 0 < μ → 0 < b →
      (laplaceMeasure μ b).real (Iic (y * μ)) = Real.exp (-((1 - y) * μ / b)) / 2 := by
    intro μ b hμ hb
    have hlt : y * μ < μ := mul_lt_of_lt_one_left hμ hy1
    rw [measureReal_Iic_laplaceMeasure hb, ite_eq_left hlt]
    ring_nf
  refine ⟨hval, ?_⟩
  have : Nonempty ({μ : ℝ // 0 < μ} × {b : ℝ // 0 < b}) := ⟨⟨⟨1, one_pos⟩, ⟨1, one_pos⟩⟩⟩
  have hbdd : BddBelow (Set.range fun p : {μ : ℝ // 0 < μ} × {b : ℝ // 0 < b} ↦
      (laplaceMeasure p.1.1 p.2.1).real (Iic (y * p.1.1))) :=
    ⟨0, fun _ ⟨_, hp⟩ ↦ hp ▸ measureReal_nonneg⟩
  refine le_antisymm ?_ (le_ciInf fun _ ↦ measureReal_nonneg)
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  rw [zero_add]
  have htend : Tendsto (fun t : ℝ ↦ Real.exp (-((1 - y) * t)) / 2) atTop (𝓝 0) := by
    have hlin : Tendsto (fun t : ℝ ↦ -((1 - y) * t)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp ((tendsto_const_mul_atTop_of_pos (sub_pos.mpr hy1)).mpr
        tendsto_id)
    simpa using (Real.tendsto_exp_atBot.comp hlin).div_const 2
  obtain ⟨M, hM⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds hε))
  let μ : ℝ := max M 1
  have hμ_pos : 0 < μ := lt_of_lt_of_le one_pos (le_max_right M 1)
  have hlt_wit : (laplaceMeasure μ 1).real (Iic (y * μ)) < ε := by
    rw [hval μ 1 hμ_pos one_pos, div_one]
    exact hM μ (le_max_left M 1)
  exact (ciInf_le hbdd ⟨⟨μ, hμ_pos⟩, ⟨1, one_pos⟩⟩).trans_lt hlt_wit

/-- Case (i.3) of Section 2 (`\mu = 0`): constant probability `1 / 2` for every `b > 0, y : ℝ`. -/
theorem laplaceC_case_zero {b : ℝ} (hb : 0 < b) (y : ℝ) :
    (laplaceMeasure 0 b).real (Iic (y * 0)) = 1 / 2 := by
  rw [mul_zero, measureReal_Iic_laplaceMeasure hb, ite_eq_right (lt_irrefl (0 : ℝ))]
  norm_num

/-- Case (i.4) of Section 2 (`\mu < 0, y > 1`): exact CDF value and vanishing infimum. -/
theorem laplaceC_case_neg_gt_one {y : ℝ} (hy1 : 1 < y) :
    (∀ μ b : ℝ, μ < 0 → 0 < b →
      (laplaceMeasure μ b).real (Iic (y * μ)) = Real.exp ((y - 1) * μ / b) / 2) ∧
      (⨅ p : {μ : ℝ // μ < 0} × {b : ℝ // 0 < b},
        (laplaceMeasure p.1.1 p.2.1).real (Iic (y * p.1.1))) = 0 := by
  have hval : ∀ μ b : ℝ, μ < 0 → 0 < b →
      (laplaceMeasure μ b).real (Iic (y * μ)) = Real.exp ((y - 1) * μ / b) / 2 := by
    intro μ b hμ hb
    have hlt : y * μ < μ := by nlinarith
    rw [measureReal_Iic_laplaceMeasure hb, ite_eq_left hlt]
    ring_nf
  refine ⟨hval, ?_⟩
  have : Nonempty ({μ : ℝ // μ < 0} × {b : ℝ // 0 < b}) := ⟨⟨⟨-1, by norm_num⟩, ⟨1, one_pos⟩⟩⟩
  have hbdd : BddBelow (Set.range fun p : {μ : ℝ // μ < 0} × {b : ℝ // 0 < b} ↦
      (laplaceMeasure p.1.1 p.2.1).real (Iic (y * p.1.1))) :=
    ⟨0, fun _ ⟨_, hp⟩ ↦ hp ▸ measureReal_nonneg⟩
  refine le_antisymm ?_ (le_ciInf fun _ ↦ measureReal_nonneg)
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  rw [zero_add]
  have htend : Tendsto (fun t : ℝ ↦ Real.exp (-((y - 1) * t)) / 2) atTop (𝓝 0) := by
    have hlin : Tendsto (fun t : ℝ ↦ -((y - 1) * t)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp ((tendsto_const_mul_atTop_of_pos (sub_pos.mpr hy1)).mpr
        tendsto_id)
    simpa using (Real.tendsto_exp_atBot.comp hlin).div_const 2
  obtain ⟨M, hM⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds hε))
  let t : ℝ := max M 1
  have ht_pos : 0 < t := lt_of_lt_of_le one_pos (le_max_right M 1)
  have hμ_neg : -t < 0 := neg_lt_zero.mpr ht_pos
  have hlt_wit : (laplaceMeasure (-t) 1).real (Iic (y * (-t))) < ε := by
    rw [hval (-t) 1 hμ_neg one_pos, div_one, show (y - 1) * (-t) = -((y - 1) * t) by ring]
    exact hM t (le_max_left M 1)
  exact (ciInf_le hbdd ⟨⟨-t, hμ_neg⟩, ⟨1, one_pos⟩⟩).trans_lt hlt_wit

/-- Case (i.5) of Section 2 (`\mu < 0, 0 < y \le 1`): exact CDF value and infimum `1 / 2`. -/
theorem laplaceC_case_neg_le_one {y : ℝ} (hy1 : y ≤ 1) :
    (∀ μ b : ℝ, μ < 0 → 0 < b →
      (laplaceMeasure μ b).real (Iic (y * μ)) = 1 - Real.exp ((1 - y) * μ / b) / 2 ∧
        (1 : ℝ) / 2 ≤ (laplaceMeasure μ b).real (Iic (y * μ))) ∧
      (⨅ p : {μ : ℝ // μ < 0} × {b : ℝ // 0 < b},
        (laplaceMeasure p.1.1 p.2.1).real (Iic (y * p.1.1))) = 1 / 2 := by
  have hval : ∀ μ b : ℝ, μ < 0 → 0 < b →
      (laplaceMeasure μ b).real (Iic (y * μ)) = 1 - Real.exp ((1 - y) * μ / b) / 2 := by
    intro μ b hμ hb
    have hnot : ¬ y * μ < μ := not_lt.mpr (by nlinarith)
    rw [measureReal_Iic_laplaceMeasure hb, ite_eq_right hnot]
    ring_nf
  have hge : ∀ μ b : ℝ, μ < 0 → 0 < b →
      (1 : ℝ) / 2 ≤ (laplaceMeasure μ b).real (Iic (y * μ)) := by
    intro μ b hμ hb
    rw [hval μ b hμ hb]
    have hexp_le : Real.exp ((1 - y) * μ / b) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hy1) hμ.le) hb.le)
    linarith
  refine ⟨fun μ b hμ hb ↦ ⟨hval μ b hμ hb, hge μ b hμ hb⟩, ?_⟩
  have : Nonempty ({μ : ℝ // μ < 0} × {b : ℝ // 0 < b}) := ⟨⟨⟨-1, by norm_num⟩, ⟨1, one_pos⟩⟩⟩
  have hbdd : BddBelow (Set.range fun p : {μ : ℝ // μ < 0} × {b : ℝ // 0 < b} ↦
      (laplaceMeasure p.1.1 p.2.1).real (Iic (y * p.1.1))) :=
    ⟨0, fun _ ⟨_, hp⟩ ↦ hp ▸ measureReal_nonneg⟩
  refine le_antisymm ?_ (le_ciInf fun p ↦ hge p.1.1 p.2.1 p.1.2 p.2.2)
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  have htend : Tendsto (fun t : ℝ ↦ 1 - Real.exp (-((1 - y) * t)) / 2) (𝓝 0)
      (𝓝 (1 - Real.exp (-((1 - y) * 0)) / 2)) :=
    tendsto_const_nhds.sub (((Real.continuous_exp.comp
      ((continuous_const.mul continuous_id).neg)).tendsto 0).div_const 2)
  rw [mul_zero, neg_zero, Real.exp_zero, show (1 : ℝ) - 1 / 2 = 1 / 2 by ring] at htend
  obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhds_nhds.mp htend ε hε
  let t : ℝ := min (δ / 2) 1
  have ht_pos : 0 < t := lt_min (half_pos hδ) one_pos
  have hdist : dist t 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hlt := hball hdist
  rw [Real.dist_eq, abs_lt] at hlt
  have hμ_neg : -t < 0 := neg_lt_zero.mpr ht_pos
  have hlt_wit : (laplaceMeasure (-t) 1).real (Iic (y * (-t))) < 1 / 2 + ε := by
    rw [hval (-t) 1 hμ_neg one_pos, div_one, show (1 - y) * (-t) = -((1 - y) * t) by ring]
    linarith [hlt.2]
  exact (ciInf_le hbdd ⟨⟨-t, hμ_neg⟩, ⟨1, one_pos⟩⟩).trans_lt hlt_wit

/-- **Theorem 1.1(i)** (`\label{main-thm1}`, generalized to `y ≠ 1`): `laplaceC y = 0`. -/
theorem laplaceC_eq_zero {y : ℝ} (hy1 : y ≠ 1) : laplaceC y = 0 := by
  rw [laplaceC_eq]
  have hbdd := bddBelow_range_laplaceC y
  refine le_antisymm ?_ (le_ciInf fun _ ↦ measureReal_nonneg)
  rcases hy1.lt_or_gt with hlt | hgt
  · have hcase := (laplaceC_case_pos_lt_one hlt).2
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    rw [zero_add]
    have hle : (⨅ p : {μ : ℝ // 0 < μ} × {b : ℝ // 0 < b},
        (laplaceMeasure p.1.1 p.2.1).real (Iic (y * p.1.1))) < ε := by
      rw [hcase]; exact hε
    obtain ⟨_, ⟨⟨μ, b⟩, rfl⟩, hp⟩ := exists_lt_of_csInf_lt (Set.range_nonempty _) hle
    exact (ciInf_le hbdd ⟨μ.1, b⟩).trans_lt hp
  · have hcase := (laplaceC_case_neg_gt_one hgt).2
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    rw [zero_add]
    have hle : (⨅ p : {μ : ℝ // μ < 0} × {b : ℝ // 0 < b},
        (laplaceMeasure p.1.1 p.2.1).real (Iic (y * p.1.1))) < ε := by
      rw [hcase]; exact hε
    obtain ⟨_, ⟨⟨μ, b⟩, rfl⟩, hp⟩ := exists_lt_of_csInf_lt (Set.range_nonempty _) hle
    exact (ciInf_le hbdd ⟨μ.1, b⟩).trans_lt hp

/-- **Theorem 1.1(i)** (`\label{main-thm1}`): at `y = 1`, `laplaceC 1 = 1 / 2`. -/
theorem laplaceC_one : laplaceC 1 = 1 / 2 := by
  rw [laplaceC_eq]
  refine le_antisymm ?_ (le_ciInf fun p ↦ ?_)
  · have h := laplaceC_case_zero one_pos 1
    rw [mul_zero] at h
    simpa [h] using ciInf_le (bddBelow_range_laplaceC 1) (0, ⟨1, one_pos⟩)
  · rw [one_mul, measureReal_Iic_laplaceMeasure p.2.prop, ite_eq_right (lt_irrefl p.1)]
    norm_num

/-! ### Parts (ii) and (iii): Concentration `T(y)` and Anti-Concentration `H(y)` -/

/-- Exact concentration probability $P(|X_{\mu, b} - \mu| \le \sqrt{2} b y) = 1 - e^{-\sqrt{2} y}$
for any Laplace parameters $\mu \in \mathbb{R}$, $b > 0$, and $y > 0$. -/
theorem laplaceMeasure_abs_sub_le {μ b y : ℝ} (hb : 0 < b) (hy : 0 < y) :
    (laplaceMeasure μ b).real {x | |x - μ| ≤ √2 * b * y} = 1 - Real.exp (-√2 * y) := by
  let _ := isProbabilityMeasure_laplaceMeasure hb μ
  let _ := nullSingletonClass_laplaceMeasure μ b
  let r : ℝ := √2 * b * y
  have hr : 0 < r := by positivity
  have hset : {x : ℝ | |x - μ| ≤ r} = Icc (μ - r) (μ + r) := by
    ext x
    simp only [mem_ofPred_eq, mem_Icc, abs_le]
    constructor <;> intro h <;> constructor <;> linarith
  have hae : (Icc (μ - r) (μ + r) : Set ℝ) =ᵐ[laplaceMeasure μ b] Ioc (μ - r) (μ + r) :=
    Ioc_ae_eq_Icc.symm
  rw [show {x : ℝ | |x - μ| ≤ √2 * b * y} = Icc (μ - r) (μ + r) from hset,
    measureReal_congr hae,
    Measure.measureReal_Ioc_eq_cdf_sub (laplaceMeasure μ b) (by linarith : μ - r ≤ μ + r),
    cdf_laplaceMeasure_eq hb μ (μ + r), cdf_laplaceMeasure_eq hb μ (μ - r),
    ite_eq_right (not_lt.mpr (by linarith : μ ≤ μ + r)),
    ite_eq_left (by linarith : μ - r < μ)]
  have hplus : -(μ + r - μ) / b = -√2 * y := by
    simp only [r]
    field_simp [hb.ne']
    ring
  have hminus : (μ - r - μ) / b = -√2 * y := by
    simp only [r]
    field_simp [hb.ne']
    ring
  rw [hplus, hminus]
  ring

/-- **Theorem 1.1(ii)** (`\label{main-thm1}`): $T(y) = 1 - e^{-\sqrt{2} y}$ for all $y > 0$. -/
theorem laplaceT_eq_one_sub_exp {y : ℝ} (hy : 0 < y) :
    laplaceT y = 1 - Real.exp (-√2 * y) := by
  rw [laplaceT_eq]
  have : Nonempty (ℝ × {b : ℝ // 0 < b}) := ⟨⟨0, ⟨1, one_pos⟩⟩⟩
  refine le_antisymm ?_ (le_ciInf fun p ↦ (laplaceMeasure_abs_sub_le p.2.prop hy).ge)
  simpa only [laplaceMeasure_abs_sub_le one_pos hy] using
    ciInf_le (bddBelow_range_laplaceT y) (0, ⟨1, one_pos⟩)

/-- Exact anti-concentration probability $P(|X_{\mu, b} - \mu| \ge \sqrt{2} b y) = e^{-\sqrt{2} y}$
for any Laplace parameters $\mu \in \mathbb{R}$, $b > 0$, and $y > 0$. -/
theorem laplaceMeasure_le_abs_sub {μ b y : ℝ} (hb : 0 < b) (hy : 0 < y) :
    (laplaceMeasure μ b).real {x | √2 * b * y ≤ |x - μ|} = Real.exp (-√2 * y) := by
  let _ := isProbabilityMeasure_laplaceMeasure hb μ
  let _ := nullSingletonClass_laplaceMeasure μ b
  let r : ℝ := √2 * b * y
  have hr : 0 ≤ r := by positivity
  have hsub : {x : ℝ | |x - μ| = r} ⊆ ({μ - r} : Set ℝ) ∪ ({μ + r} : Set ℝ) := by
    intro x hx
    rcases (abs_eq hr).mp hx with h | h
    · right; simp only [mem_singleton_iff]; linarith
    · left; simp only [mem_singleton_iff]; linarith
  have hnull0 : (laplaceMeasure μ b) {x : ℝ | |x - μ| = r} = 0 := by
    refine measure_mono_null hsub (measure_union_null ?_ ?_) <;> exact measure_singleton _
  have hnull : (laplaceMeasure μ b).real {x : ℝ | |x - μ| = r} = 0 := by
    simp [Measure.real, hnull0]
  have hunion : {x : ℝ | r ≤ |x - μ|} =
      ({x : ℝ | |x - μ| ≤ r}ᶜ) ∪ {x : ℝ | |x - μ| = r} := by
    ext x
    simp only [mem_ofPred_eq, mem_union, mem_compl_iff, not_le]
    rcases lt_trichotomy |x - μ| r with h | h | h
    · simp [h.not_ge, h.le, h.ne]
    · simp [h]
    · simp [h.le, h]
  have hmeas : MeasurableSet {x : ℝ | |x - μ| ≤ r} :=
    measurableSet_le ((continuous_id.sub continuous_const).abs.measurable) measurable_const
  have heq : (laplaceMeasure μ b).real {x : ℝ | r ≤ |x - μ|} =
      (laplaceMeasure μ b).real ({x : ℝ | |x - μ| ≤ r}ᶜ) := by
    rw [hunion]
    exact le_antisymm ((measureReal_union_le _ _).trans (by rw [hnull, add_zero]))
      (measureReal_mono subset_union_left)
  change (laplaceMeasure μ b).real {x : ℝ | r ≤ |x - μ|} = Real.exp (-√2 * y)
  rw [heq, probReal_compl_eq_one_sub hmeas, laplaceMeasure_abs_sub_le hb hy]
  ring

/-- **Theorem 1.1(iii)** (`\label{main-thm1}`): $H(y) = e^{-\sqrt{2} y}$ for all $y > 0$. -/
theorem laplaceH_eq_exp {y : ℝ} (hy : 0 < y) :
    laplaceH y = Real.exp (-√2 * y) := by
  rw [laplaceH_eq]
  have : Nonempty (ℝ × {b : ℝ // 0 < b}) := ⟨⟨0, ⟨1, one_pos⟩⟩⟩
  refine le_antisymm ?_ (le_ciInf fun p ↦ (laplaceMeasure_le_abs_sub p.2.prop hy).ge)
  simpa only [laplaceMeasure_le_abs_sub one_pos hy] using
    ciInf_le (bddBelow_range_laplaceH y) (0, ⟨1, one_pos⟩)

/-- **Theorem 1.1** (`\label{main-thm1}`): bundled evaluation of `laplaceC`, `laplaceT`, and
`laplaceH` for the Laplace distribution family. -/
theorem laplace_theorem_1_1 :
    (∀ {y : ℝ}, 0 < y → y ≠ 1 → laplaceC y = 0) ∧
      laplaceC 1 = 1 / 2 ∧
      (∀ {y : ℝ}, 0 < y → laplaceT y = 1 - Real.exp (-√2 * y)) ∧
      (∀ {y : ℝ}, 0 < y → laplaceH y = Real.exp (-√2 * y)) :=
  ⟨fun _ hy1 ↦ laplaceC_eq_zero hy1, laplaceC_one,
    fun hy ↦ laplaceT_eq_one_sub_exp hy, fun hy ↦ laplaceH_eq_exp hy⟩

section HasLawVariants

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ × {b : ℝ // 0 < b} → Ω → ℝ}

/-- Random-variable (`HasLaw`) formulation of Theorem 1.1(i)–(iii). -/
theorem laplace_theorem_1_1_of_hasLaw
    (hX : ∀ p : ℝ × {b : ℝ // 0 < b}, HasLaw (X p) (laplaceMeasure p.1 p.2) P) :
    (∀ {y : ℝ}, 0 < y → y ≠ 1 →
      (⨅ p, P.real {ω | X p ω ≤ y * ∫ ω', X p ω' ∂P}) = 0) ∧
      ((⨅ p, P.real {ω | X p ω ≤ 1 * ∫ ω', X p ω' ∂P}) = 1 / 2) ∧
      (∀ {y : ℝ}, 0 < y →
        (⨅ p, P.real {ω | |X p ω - ∫ ω', X p ω' ∂P| ≤ y * √(variance (X p) P)}) =
          1 - Real.exp (-√2 * y)) ∧
      (∀ {y : ℝ}, 0 < y →
        (⨅ p, P.real {ω | y * √(variance (X p) P) ≤ |X p ω - ∫ ω', X p ω' ∂P|}) =
          Real.exp (-√2 * y)) := by
  refine ⟨fun _ hy1 ↦ ?_, ?_, fun hy ↦ ?_, fun hy ↦ ?_⟩
  · rw [probC_eq_of_hasLaw hX, ← laplaceC_def]
    exact laplaceC_eq_zero hy1
  · rw [probC_eq_of_hasLaw hX, ← laplaceC_def]
    exact laplaceC_one
  · rw [probT_eq_of_hasLaw hX, ← laplaceT_def]
    exact laplaceT_eq_one_sub_exp hy
  · rw [probH_eq_of_hasLaw hX, ← laplaceH_def]
    exact laplaceH_eq_exp hy

end HasLawVariants

end Papers.arxiv_2602_06758
