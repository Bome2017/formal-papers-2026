module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ning-An Lai, Cui Ren, Takiko Sasaki,
   Hiroyuki Takamura, "Lifespan estimate for one dimensional wave equation with semilinear terms
   of spatial derivative", arXiv:2605.07310, https://arxiv.org/abs/2605.07310. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_07310.Defs
import Papers.arxiv_2605_07310.PicardExistence
import Papers.arxiv_2605_07310.Representation

/-!
# Local and Global Existence Lower Bounds for the Lifespan (Theorem 2.3)

This module proves Theorem 2.3 and Remark 2.3 (`LRST_arXiv.tex:358-392`) by
combining the small-data $C^1$ Picard existence theorem for the $u_x$-closed characteristic
integral equation (`exists_c1_char_solution`) with Proposition 5.1 (`prop_system`).

## Main declarations

- `thm3_local_existence_subcritical`: classical existence up to $C \varepsilon^{-(p-1)/(1-a)}$
  when $a < 1$.
- `thm3_local_existence_critical`: classical existence up to $\exp(C \varepsilon^{-(p-1)})$
  when $a = 1$.
- `thm3_global_existence_supercritical`: global classical existence on $\mathbb{R} \times [0, T)$
  for every $T > 0$ when $a > 1$.
- `thm3_local_existence`: combined statement of Theorem 2.3 across all
  $a \in \mathbb{R}$.
- `thm3_lifespan_subcritical`, `thm3_lifespan_critical`, `thm3_lifespan_supercritical`: lower
  bounds on `lifespan p a ε f g` from Remark 2.3 (`LRST_arXiv.tex:377-392`).

## Source correspondence

- `arXiv:2605.07310`, Section 2, Theorem 2.3 (`\label{thm3}`, `LRST_arXiv.tex:358-375`) and
  Section 5 (`LRST_arXiv.tex:1457-1658`): `thm3_local_existence_subcritical`,
  `thm3_local_existence_critical`, `thm3_global_existence_supercritical`, `thm3_local_existence`.
- `arXiv:2605.07310`, Section 2, Remark 2.3 (`LRST_arXiv.tex:377-392`):
  `thm3_lifespan_subcritical`, `thm3_lifespan_critical`, `thm3_lifespan_supercritical`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_07310

open Set
open scoped ENNReal

private lemma exists_classicalSolution_of_apriori_small {p a R c₀ ε T : ℝ} {f g : ℝ → ℝ}
    (hp : 1 < p) (hdata : HasCompactInitialData f g R)
    (hchar : ∀ ε T : ℝ, 0 < ε → 0 < T →
      ε ^ (p - 1) * aprioriFactor a R T ≤ c₀ →
      ∃ w : ℝ → ℝ → ℝ,
        ContDiffOn ℝ 1 (Function.uncurry w) (univ ×ˢ Icc 0 T) ∧
        (∀ x, ∀ t ∈ Icc 0 T, t + R < |x| → w x t = 0) ∧
        (∀ x, ∀ t ∈ Icc 0 T,
          w x t = ε * freeWave1D_x f g x t +
            duhamelWave1DConjDeriv a (fun y s ↦ |w y s| ^ p) x t))
    (hε : 0 < ε) (hT : 0 < T) (hsmall : ε ^ (p - 1) * aprioriFactor a R T ≤ c₀) :
    ∃ u : ℝ → ℝ → ℝ, IsClassicalSolution p a ε T f g u := by
  obtain ⟨w, hw_c1, _, hw_eq⟩ := hchar ε T hε hT hsmall
  exact ⟨fun x t ↦ ∫ y in Iic x, w y t,
    (prop_system hp hT hdata hw_c1 hw_eq).1⟩

/-- **Theorem 2.3** (`\label{thm3}`, subcritical case $a < 1$): for compactly supported initial
data $(f, g) \in C_0^2(\mathbb{R}) \times C_0^1(\mathbb{R})$ and $p > 1$, there exist positive
constants $C, \varepsilon_2 > 0$ independent of $\varepsilon$ such that for all
$\varepsilon \in (0, \varepsilon_2]$ and every $T > 0$ with
$T < C \varepsilon^{-(p - 1) / (1 - a)}$, there exists a classical $C^2$ solution on
$\mathbb{R} \times [0, T)$. -/
theorem thm3_local_existence_subcritical {p a R : ℝ} {f g : ℝ → ℝ}
    (hp : 1 < p) (ha : a < 1) (hdata : HasCompactInitialData f g R) :
    ∃ C > 0, ∃ ε₂ > 0, ∀ ε T : ℝ, 0 < ε → ε ≤ ε₂ → 0 < T →
      T < C * ε ^ (-(p - 1) / (1 - a)) →
      ∃ u : ℝ → ℝ → ℝ, IsClassicalSolution p a ε T f g u := by
  obtain ⟨c₀, hc₀, hchar⟩ := exists_c1_char_solution a hp hdata
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have h1a : 0 < 1 - a := sub_pos.mpr ha
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one hdata.one_le_R
  let C : ℝ := (1 / 2) * c₀ ^ (1 / (1 - a))
  let ε₂ : ℝ := (c₀ / (4 * R) ^ (1 - a)) ^ (1 / (p - 1))
  have hC : 0 < C := mul_pos (by norm_num) (Real.rpow_pos_of_pos hc₀ _)
  have hε₂ : 0 < ε₂ := Real.rpow_pos_of_pos (div_pos hc₀ (Real.rpow_pos_of_pos (by linarith) _)) _
  refine ⟨C, hC, ε₂, hε₂, fun ε T hε hε_le hT hT_lt ↦ ?_⟩
  refine exists_classicalSolution_of_apriori_small hp hdata hchar hε hT ?_
  rw [aprioriFactor_of_lt_one ha]
  have hε_pow : ε ^ (p - 1) ≤ c₀ / (4 * R) ^ (1 - a) := by
    calc ε ^ (p - 1)
      _ ≤ ε₂ ^ (p - 1) := Real.rpow_le_rpow hε.le hε_le hp1.le
      _ = c₀ / (4 * R) ^ (1 - a) := by
          dsimp [ε₂]
          rw [← Real.rpow_mul (div_nonneg hc₀.le (Real.rpow_nonneg (by linarith) _)),
            one_div_mul_cancel hp1.ne', Real.rpow_one]
  by_cases hT2R : T ≤ 2 * R
  · have hbase : (T + 2 * R) ^ (1 - a) ≤ (4 * R) ^ (1 - a) :=
      Real.rpow_le_rpow (by linarith) (by linarith) h1a.le
    calc ε ^ (p - 1) * (T + 2 * R) ^ (1 - a)
      _ ≤ (c₀ / (4 * R) ^ (1 - a)) * (4 * R) ^ (1 - a) :=
          mul_le_mul hε_pow hbase (Real.rpow_nonneg (by linarith) _)
            (div_nonneg hc₀.le (Real.rpow_nonneg (by linarith) _))
      _ = c₀ := div_mul_cancel₀ c₀ (Real.rpow_pos_of_pos (by linarith) _).ne'
  · push Not at hT2R
    have hT2R_le : T + 2 * R ≤ c₀ ^ (1 / (1 - a)) * ε ^ (-(p - 1) / (1 - a)) := by
      have h1 : T + 2 * R ≤ 2 * T := by linarith
      have h2 : 2 * T ≤ 2 * (C * ε ^ (-(p - 1) / (1 - a))) := by linarith
      have h3 : 2 * (C * ε ^ (-(p - 1) / (1 - a))) =
          c₀ ^ (1 / (1 - a)) * ε ^ (-(p - 1) / (1 - a)) := by dsimp [C]; ring
      linarith
    have hpow_le : (T + 2 * R) ^ (1 - a) ≤ c₀ * ε ^ (-(p - 1)) := by
      calc (T + 2 * R) ^ (1 - a)
        _ ≤ (c₀ ^ (1 / (1 - a)) * ε ^ (-(p - 1) / (1 - a))) ^ (1 - a) :=
            Real.rpow_le_rpow (by linarith) hT2R_le h1a.le
        _ = (c₀ ^ (1 / (1 - a))) ^ (1 - a) * (ε ^ (-(p - 1) / (1 - a))) ^ (1 - a) :=
            Real.mul_rpow (Real.rpow_nonneg hc₀.le _) (Real.rpow_nonneg hε.le _)
        _ = c₀ * ε ^ (-(p - 1)) := by
            rw [← Real.rpow_mul hc₀.le, one_div_mul_cancel h1a.ne', Real.rpow_one,
              ← Real.rpow_mul hε.le, div_mul_cancel₀ _ h1a.ne']
    calc ε ^ (p - 1) * (T + 2 * R) ^ (1 - a)
      _ ≤ ε ^ (p - 1) * (c₀ * ε ^ (-(p - 1))) :=
          mul_le_mul_of_nonneg_left hpow_le (Real.rpow_nonneg hε.le _)
      _ = c₀ * (ε ^ (p - 1) * ε ^ (-(p - 1))) := by ring
      _ = c₀ := by rw [← Real.rpow_add hε, add_neg_cancel, Real.rpow_zero, mul_one]

/-- **Theorem 2.3** (`\label{thm3}`, critical case $a = 1$): for compactly supported initial data
$(f, g) \in C_0^2(\mathbb{R}) \times C_0^1(\mathbb{R})$ and $p > 1$, there exist positive
constants $C, \varepsilon_2 > 0$ independent of $\varepsilon$ such that for all
$\varepsilon \in (0, \varepsilon_2]$ and every $T > 0$ with
$T < \exp(C \varepsilon^{-(p - 1)})$, there exists a classical $C^2$ solution on
$\mathbb{R} \times [0, T)$. -/
theorem thm3_local_existence_critical {p R : ℝ} {f g : ℝ → ℝ}
    (hp : 1 < p) (hdata : HasCompactInitialData f g R) :
    ∃ C > 0, ∃ ε₂ > 0, ∀ ε T : ℝ, 0 < ε → ε ≤ ε₂ → 0 < T →
      T < Real.exp (C * ε ^ (-(p - 1))) →
      ∃ u : ℝ → ℝ → ℝ, IsClassicalSolution p 1 ε T f g u := by
  obtain ⟨c₀, hc₀, hchar⟩ := exists_c1_char_solution 1 hp hdata
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have h4R_gt_one : 1 < 4 * R := by linarith [hdata.one_le_R]
  have hlog4R : 0 < Real.log (4 * R) := Real.log_pos h4R_gt_one
  let C : ℝ := c₀ / 2
  let ε₂ : ℝ := min ((c₀ / Real.log (4 * R)) ^ (1 / (p - 1))) ((c₀ / 2) ^ (1 / (p - 1)))
  have hC : 0 < C := half_pos hc₀
  have hε₂ : 0 < ε₂ := lt_min
    (Real.rpow_pos_of_pos (div_pos hc₀ hlog4R) _)
    (Real.rpow_pos_of_pos (half_pos hc₀) _)
  refine ⟨C, hC, ε₂, hε₂, fun ε T hε hε_le hT hT_lt ↦ ?_⟩
  refine exists_classicalSolution_of_apriori_small hp hdata hchar hε hT ?_
  rw [aprioriFactor_of_eq_one]
  have hε_pow_1 : ε ^ (p - 1) ≤ c₀ / Real.log (4 * R) := by
    calc ε ^ (p - 1)
      _ ≤ ((c₀ / Real.log (4 * R)) ^ (1 / (p - 1))) ^ (p - 1) :=
          Real.rpow_le_rpow hε.le (hε_le.trans (min_le_left _ _)) hp1.le
      _ = c₀ / Real.log (4 * R) := by
          rw [← Real.rpow_mul (div_nonneg hc₀.le hlog4R.le), one_div_mul_cancel hp1.ne',
            Real.rpow_one]
  have hε_pow_2 : ε ^ (p - 1) ≤ c₀ / 2 := by
    calc ε ^ (p - 1)
      _ ≤ ((c₀ / 2) ^ (1 / (p - 1))) ^ (p - 1) :=
          Real.rpow_le_rpow hε.le (hε_le.trans (min_le_right _ _)) hp1.le
      _ = c₀ / 2 := by
          rw [← Real.rpow_mul (half_pos hc₀).le, one_div_mul_cancel hp1.ne', Real.rpow_one]
  by_cases hT2R : T ≤ 2 * R
  · have hlog_le : Real.log (T + 2 * R) ≤ Real.log (4 * R) :=
      Real.log_le_log (by linarith [hdata.one_le_R]) (by linarith)
    calc ε ^ (p - 1) * Real.log (T + 2 * R)
      _ ≤ (c₀ / Real.log (4 * R)) * Real.log (4 * R) :=
          mul_le_mul hε_pow_1 hlog_le (Real.log_nonneg (by linarith [hdata.one_le_R]))
            (div_nonneg hc₀.le hlog4R.le)
      _ = c₀ := div_mul_cancel₀ c₀ hlog4R.ne'
  · push Not at hT2R
    have h1_le_exp : 1 ≤ C * ε ^ (-(p - 1)) := by
      calc 1 = ε ^ (p - 1) * ε ^ (-(p - 1)) := by
            rw [← Real.rpow_add hε, add_neg_cancel, Real.rpow_zero]
        _ ≤ C * ε ^ (-(p - 1)) :=
            mul_le_mul_of_nonneg_right (by dsimp [C]; exact hε_pow_2) (Real.rpow_nonneg hε.le _)
    have h2_le_exp : (2 : ℝ) ≤ Real.exp (C * ε ^ (-(p - 1))) := by
      calc (2 : ℝ) ≤ Real.exp 1 := by
            have := Real.add_one_le_exp (1 : ℝ); linarith
        _ ≤ Real.exp (C * ε ^ (-(p - 1))) := Real.exp_le_exp.mpr h1_le_exp
    have hT2R_le : T + 2 * R ≤ Real.exp (c₀ * ε ^ (-(p - 1))) := by
      calc T + 2 * R
        _ ≤ 2 * T := by linarith
        _ ≤ 2 * Real.exp (C * ε ^ (-(p - 1))) := by linarith
        _ ≤ Real.exp (C * ε ^ (-(p - 1))) * Real.exp (C * ε ^ (-(p - 1))) :=
            mul_le_mul_of_nonneg_right h2_le_exp (Real.exp_pos _).le
        _ = Real.exp (C * ε ^ (-(p - 1)) + C * ε ^ (-(p - 1))) := (Real.exp_add _ _).symm
        _ = Real.exp (c₀ * ε ^ (-(p - 1))) := by dsimp [C]; ring_nf
    have hlog_le : Real.log (T + 2 * R) ≤ c₀ * ε ^ (-(p - 1)) :=
      (Real.log_le_log (by linarith [hdata.one_le_R]) hT2R_le).trans_eq (Real.log_exp _)
    calc ε ^ (p - 1) * Real.log (T + 2 * R)
      _ ≤ ε ^ (p - 1) * (c₀ * ε ^ (-(p - 1))) :=
          mul_le_mul_of_nonneg_left hlog_le (Real.rpow_nonneg hε.le _)
      _ = c₀ * (ε ^ (p - 1) * ε ^ (-(p - 1))) := by ring
      _ = c₀ := by rw [← Real.rpow_add hε, add_neg_cancel, Real.rpow_zero, mul_one]

/-- **Theorem 2.3** (`\label{thm3}`, supercritical case $a > 1$): for compactly supported initial
data $(f, g) \in C_0^2(\mathbb{R}) \times C_0^1(\mathbb{R})$ and $p > 1$, there exists
$\varepsilon_2 > 0$ such that for all $\varepsilon \in (0, \varepsilon_2]$ and every $T > 0$, there
exists a classical $C^2$ solution on $\mathbb{R} \times [0, T)$. -/
theorem thm3_global_existence_supercritical {p a R : ℝ} {f g : ℝ → ℝ}
    (hp : 1 < p) (ha : 1 < a) (hdata : HasCompactInitialData f g R) :
    ∃ ε₂ > 0, ∀ ε T : ℝ, 0 < ε → ε ≤ ε₂ → 0 < T →
      ∃ u : ℝ → ℝ → ℝ, IsClassicalSolution p a ε T f g u := by
  obtain ⟨c₀, hc₀, hchar⟩ := exists_c1_char_solution a hp hdata
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  let ε₂ : ℝ := c₀ ^ (1 / (p - 1))
  have hε₂ : 0 < ε₂ := Real.rpow_pos_of_pos hc₀ _
  refine ⟨ε₂, hε₂, fun ε T hε hε_le hT ↦ ?_⟩
  refine exists_classicalSolution_of_apriori_small hp hdata hchar hε hT ?_
  rw [aprioriFactor_of_gt_one ha, mul_one]
  calc ε ^ (p - 1)
    _ ≤ ε₂ ^ (p - 1) := Real.rpow_le_rpow hε.le hε_le hp1.le
    _ = c₀ := by
        dsimp [ε₂]
        rw [← Real.rpow_mul hc₀.le, one_div_mul_cancel hp1.ne', Real.rpow_one]

/-- **Theorem 2.3** (`\label{thm3}`, combined statement for all $a \in \mathbb{R}$): existence
of classical solutions up to the subcritical, critical, and supercritical thresholds. -/
theorem thm3_local_existence {p a R : ℝ} {f g : ℝ → ℝ}
    (hp : 1 < p) (hdata : HasCompactInitialData f g R) :
    ∃ C > 0, ∃ ε₂ > 0, ∀ ε T : ℝ, 0 < ε → ε ≤ ε₂ → 0 < T →
      (a < 1 → T < C * ε ^ (-(p - 1) / (1 - a))) →
      (a = 1 → T < Real.exp (C * ε ^ (-(p - 1)))) →
      ∃ u : ℝ → ℝ → ℝ, IsClassicalSolution p a ε T f g u := by
  by_cases ha1 : a < 1
  · obtain ⟨C, hC, ε₂, hε₂, hsub⟩ := thm3_local_existence_subcritical hp ha1 hdata
    exact ⟨C, hC, ε₂, hε₂, fun ε T hε hε_le hT hlt _ ↦ hsub ε T hε hε_le hT (hlt ha1)⟩
  · by_cases haeq : a = 1
    · subst haeq
      obtain ⟨C, hC, ε₂, hε₂, hcrit⟩ := thm3_local_existence_critical hp hdata
      exact ⟨C, hC, ε₂, hε₂, fun ε T hε hε_le hT _ heq ↦ hcrit ε T hε hε_le hT (heq rfl)⟩
    · have hagt : 1 < a := lt_of_le_of_ne (not_lt.mp ha1) (Ne.symm haeq)
      obtain ⟨ε₂, hε₂, hsup⟩ := thm3_global_existence_supercritical hp hagt hdata
      exact ⟨1, zero_lt_one, ε₂, hε₂, fun ε T hε hε_le hT _ _ ↦ hsup ε T hε hε_le hT⟩

/-- **Remark 2.3** (`LRST_arXiv.tex:377-392`, subcritical case $a < 1$): lifespan lower bound
$T(\varepsilon) \ge C \varepsilon^{-(p - 1) / (1 - a)}$. -/
theorem thm3_lifespan_subcritical {p a R : ℝ} {f g : ℝ → ℝ}
    (hp : 1 < p) (ha : a < 1) (hdata : HasCompactInitialData f g R) :
    ∃ C > 0, ∃ ε₂ > 0, ∀ ε : ℝ, 0 < ε → ε ≤ ε₂ →
      ENNReal.ofReal (C * ε ^ (-(p - 1) / (1 - a))) ≤ lifespan p a ε f g := by
  obtain ⟨C, hC, ε₂, hε₂, hsub⟩ := thm3_local_existence_subcritical hp ha hdata
  exact ⟨C, hC, ε₂, hε₂, fun ε hε hε_le ↦
    le_lifespan_of_exists fun T hT hT_lt ↦ hsub ε T hε hε_le hT hT_lt⟩

/-- **Remark 2.3** (`LRST_arXiv.tex:377-392`, critical case $a = 1$): lifespan lower bound
$T(\varepsilon) \ge \exp(C \varepsilon^{-(p - 1)})$. -/
theorem thm3_lifespan_critical {p R : ℝ} {f g : ℝ → ℝ}
    (hp : 1 < p) (hdata : HasCompactInitialData f g R) :
    ∃ C > 0, ∃ ε₂ > 0, ∀ ε : ℝ, 0 < ε → ε ≤ ε₂ →
      ENNReal.ofReal (Real.exp (C * ε ^ (-(p - 1)))) ≤ lifespan p 1 ε f g := by
  obtain ⟨C, hC, ε₂, hε₂, hcrit⟩ := thm3_local_existence_critical hp hdata
  exact ⟨C, hC, ε₂, hε₂, fun ε hε hε_le ↦
    le_lifespan_of_exists fun T hT hT_lt ↦ hcrit ε T hε hε_le hT hT_lt⟩

/-- **Remark 2.3** (`LRST_arXiv.tex:377-392`, supercritical case $a > 1$): global existence
$T(\varepsilon) = \infty$. -/
theorem thm3_lifespan_supercritical {p a R : ℝ} {f g : ℝ → ℝ}
    (hp : 1 < p) (ha : 1 < a) (hdata : HasCompactInitialData f g R) :
    ∃ ε₂ > 0, ∀ ε : ℝ, 0 < ε → ε ≤ ε₂ →
      lifespan p a ε f g = ⊤ := by
  obtain ⟨ε₂, hε₂, hsup⟩ := thm3_global_existence_supercritical hp ha hdata
  exact ⟨ε₂, hε₂, fun ε hε hε_le ↦
    lifespan_eq_top_of_forall_exists fun T hT ↦ hsup ε T hε hε_le hT⟩

end Papers.arxiv_2605_07310
