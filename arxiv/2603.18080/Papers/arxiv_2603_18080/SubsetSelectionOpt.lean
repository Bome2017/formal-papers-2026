module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Shvets, "Growing Alphabets in
   Canonical Shuffle Experiments: Likelihood-Ratio Laws, Estimation Bounds, and Low-Budget
   Equivariant Design", arXiv:2603.18080 (v2), https://arxiv.org/abs/2603.18080v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_18080.SubsetSelection

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# Unique Optimality of GRR within the Subset-Selection Family

Formalizes Theorem 12.1 (`\label{thm:ss-opt}`, `\label{eq:ss-lam}`–`\label{eq:ss-monotone}`) from
Section 12 of Alex Shvets, *"Growing Alphabets in Canonical Shuffle Experiments:
Likelihood-Ratio Laws, Estimation Bounds, and Low-Budget Equivariant Design"* (`arXiv:2603.18080v2`)
under standard Lean axioms:

1. Budget monotonicity `ssBudget_strictMonoOn`, unboundedness `tendsto_ssBudget_atTop`, and unique
   budget-matched parameter $\lambda_s(C) > 1$ (`ssMatchedLambda`, `existsUnique_ssBudget_eq`).
2. Identification of the $s = 1$ slice with `calibratedLambda` and `calibratedGRRRisk`, and
   algebraic simplification of matched-budget risk `ssMatchedRisk_eq_simple`.
3. Continuity (`continuousOn_ssMatchedLambda`) and implicit derivative
   (`hasDerivAt_ssMatchedLambda`), yielding the strictly positive
   derivative `hasDerivAt_ssMatchedRisk`, strict monotonicity
   `ssMatchedRisk_strictMonoOn`, and `theorem_ss_opt`.

## Main declarations

- `Papers.arxiv_2603_18080.ssBudgetDenPoly`, `Papers.arxiv_2603_18080.ssMatchedLambda`,
  `Papers.arxiv_2603_18080.ssMatchedRisk`, `Papers.arxiv_2603_18080.ssBudget_strictMonoOn`,
  `Papers.arxiv_2603_18080.existsUnique_ssBudget_eq`,
  `Papers.arxiv_2603_18080.ssMatchedRisk_one_eq_calibratedGRRRisk`,
  `Papers.arxiv_2603_18080.hasDerivAt_ssMatchedLambda`,
  `Papers.arxiv_2603_18080.hasDerivAt_ssMatchedRisk`,
  `Papers.arxiv_2603_18080.ssMatchedRisk_strictMonoOn`, `Papers.arxiv_2603_18080.theorem_ss_opt`

## Source correspondence

- `04__.tex` (`arXiv:2603.18080v2`), `\label{eq:ss-monotone}`.
-/

public section

open Filter
open scoped Topology

namespace Papers.arxiv_2603_18080

/-! ### Theorem 12.1: Monotonicity in Subset Size and Unique GRR Optimality -/

section SubsetSelectionOpt

/-- Denominator polynomial. -/
noncomputable def ssBudgetDenPoly (d : ℕ) (s lam : ℝ) : ℝ :=
  2 * (d : ℝ) * lam ^ 2 + (d : ℝ) * lam + (d : ℝ) +
    lam ^ 3 * s - lam ^ 2 * s + lam * s - s

/-- Unfolding formula for `ssBudgetDenPoly`. -/
lemma ssBudgetDenPoly_def (d : ℕ) (s lam : ℝ) :
    ssBudgetDenPoly d s lam =
      2 * (d : ℝ) * lam ^ 2 + (d : ℝ) * lam + (d : ℝ) +
        lam ^ 3 * s - lam ^ 2 * s + lam * s - s := by rfl

/-- Factored form of `ssBudgetDenPoly`. -/
lemma ssBudgetDenPoly_eq (d : ℕ) (s lam : ℝ) :
    ssBudgetDenPoly d s lam =
      2 * (d : ℝ) * lam ^ 2 + (d : ℝ) * lam + (d : ℝ) + s * (lam - 1) * (lam ^ 2 + 1) := by
  rw [ssBudgetDenPoly_def]; ring

/-- Strict positivity of `ssBudgetDenPoly d s lam` for $1 \le d$, $0 \le s$, and $1 \le \lambda$. -/
lemma ssBudgetDenPoly_pos {d : ℕ} (hd : 1 ≤ d) {s lam : ℝ} (hs : 0 ≤ s) (hlam : 1 ≤ lam) :
    0 < ssBudgetDenPoly d s lam := by
  rw [ssBudgetDenPoly_eq]
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  nlinarith [sq_nonneg lam,
    mul_nonneg (mul_nonneg hs (sub_nonneg.mpr hlam)) (by positivity : 0 ≤ lam ^ 2 + 1)]

/-- Explicit $\lambda$-derivative expression for `ssBudget d s`. -/
noncomputable def ssBudgetDerivLam (d : ℕ) (s lam : ℝ) : ℝ :=
  s * ((d : ℝ) - s) * (lam - 1) * ssBudgetDenPoly d s lam /
    (lam ^ 2 * ((d : ℝ) - 1) * (lam * s + (d : ℝ) - s) ^ 2)

/-- Unfolding formula for `ssBudgetDerivLam`. -/
lemma ssBudgetDerivLam_def (d : ℕ) (s lam : ℝ) :
    ssBudgetDerivLam d s lam =
      s * ((d : ℝ) - s) * (lam - 1) * ssBudgetDenPoly d s lam /
        (lam ^ 2 * ((d : ℝ) - 1) * (lam * s + (d : ℝ) - s) ^ 2) := by rfl

/-- Explicit $s$-derivative expression for `ssBudget d · lam`. -/
noncomputable def ssBudgetDerivS (d : ℕ) (s lam : ℝ) : ℝ :=
  (lam - 1) ^ 2 * (lam + 1) * ((d : ℝ) ^ 2 - 2 * (d : ℝ) * s - s ^ 2 * (lam - 1)) /
    (lam * ((d : ℝ) - 1) * (lam * s + (d : ℝ) - s) ^ 2)

/-- Unfolding formula for `ssBudgetDerivS`. -/
lemma ssBudgetDerivS_def (d : ℕ) (s lam : ℝ) :
    ssBudgetDerivS d s lam =
      (lam - 1) ^ 2 * (lam + 1) * ((d : ℝ) ^ 2 - 2 * (d : ℝ) * s - s ^ 2 * (lam - 1)) /
        (lam * ((d : ℝ) - 1) * (lam * s + (d : ℝ) - s) ^ 2) := by rfl

/-- Equation `\label{eq:ss-budget-derivative}`: $\lambda$-derivative of `ssBudget d s`. -/
theorem hasDerivAt_ssBudget_lam {d : ℕ} (hd : 2 ≤ d) {s lam : ℝ} (hlam : 0 < lam)
    (hden : lam * s + (d : ℝ) - s ≠ 0) :
    HasDerivAt (fun t ↦ ssBudget d s t) (ssBudgetDerivLam d s lam) lam := by
  have hd1 := (ssDim_sub_one_pos hd).ne'
  have hpoly : HasDerivAt (fun t : ℝ ↦ (t - 1) ^ 2 * (t + 1))
      ((2 * (lam - 1) * 1) * (lam + 1) + (lam - 1) ^ 2 * 1) lam := by
    convert (((hasDerivAt_id' lam).sub_const 1).fun_pow 2).fun_mul
      ((hasDerivAt_id' lam).add_const 1) using 1
    simp only [Nat.reduceSub, pow_one]; push_cast; ring
  have hd_lin : HasDerivAt (fun t : ℝ ↦ t * s + (d : ℝ) - s) (1 * s) lam :=
    (((hasDerivAt_id' lam).mul_const s).add_const (d : ℝ)).sub_const s
  have hden_at := ((hasDerivAt_id' lam).fun_mul hd_lin).const_mul ((d : ℝ) - 1)
  have hden0 : ((d : ℝ) - 1) * (lam * (lam * s + (d : ℝ) - s)) ≠ 0 :=
    mul_ne_zero hd1 (mul_ne_zero hlam.ne' hden)
  convert (hpoly.const_mul (s * ((d : ℝ) - s))).fun_div hden_at hden0 using 1
  · ext t; rw [ssBudget_def]; ring
  · rw [ssBudgetDerivLam_def, ssBudgetDenPoly_def]; field_simp [hlam.ne', hd1, hden]; ring

/-- Partial $s$-derivative of `ssBudget d s lam`. -/
theorem hasDerivAt_ssBudget_s {d : ℕ} (hd : 2 ≤ d) {s lam : ℝ} (hlam : 0 < lam)
    (hden : lam * s + (d : ℝ) - s ≠ 0) :
    HasDerivAt (fun t ↦ ssBudget d t lam) (ssBudgetDerivS d s lam) s := by
  have hd1 := (ssDim_sub_one_pos hd).ne'
  have hq : HasDerivAt (fun t : ℝ ↦ t * ((d : ℝ) - t)) (1 * ((d : ℝ) - s) + s * (0 - 1)) s :=
    (hasDerivAt_id' s).fun_mul ((hasDerivAt_const s (d : ℝ)).fun_sub (hasDerivAt_id' s))
  have hl : HasDerivAt (fun t : ℝ ↦ lam * t + (d : ℝ) - t) (lam * 1 - 1) s :=
    (((hasDerivAt_id' s).const_mul lam).add_const (d : ℝ)).sub (hasDerivAt_id' s)
  have hden0 : lam * ((d : ℝ) - 1) * (lam * s + (d : ℝ) - s) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hlam.ne' hd1) hden
  convert (hq.const_mul ((lam - 1) ^ 2 * (lam + 1))).fun_div
    (hl.const_mul (lam * ((d : ℝ) - 1))) hden0 using 1
  · ext t; rw [ssBudget_def]; ring
  · rw [ssBudgetDerivS_def]; field_simp [hlam.ne', hd1, hden]; ring

/-- Strict positivity of $\lambda s + d - s$ for $d \ge 2$, $s \ge 0$, and $\lambda \ge 1$. -/
lemma ssBudget_den_pos_of_mem {d : ℕ} (hd : 2 ≤ d) {s lam : ℝ}
    (hs0 : 0 ≤ s) (hlam : 1 ≤ lam) : 0 < lam * s + (d : ℝ) - s := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  nlinarith

/-- For $d \ge 2$ and $0 < s < d$, `ssBudget d s` is strictly increasing on $[1, \infty)$. -/
theorem ssBudget_strictMonoOn {d : ℕ} (hd : 2 ≤ d) {s : ℝ} (hs0 : 0 < s) (hsd : s < (d : ℝ)) :
    StrictMonoOn (ssBudget d s) (Set.Ici 1) := by
  have hd1 := ssDim_sub_one_pos hd
  have hderiv : ∀ x, 1 ≤ x → HasDerivAt (fun t ↦ ssBudget d s t) (ssBudgetDerivLam d s x) x :=
    fun x hx ↦ hasDerivAt_ssBudget_lam hd (by linarith) (ssBudget_den_pos_of_mem hd hs0.le hx).ne'
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 1)
    (fun x hx ↦ (hderiv x (Set.mem_Ici.mp hx)).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hderiv x (by rw [interior_Ici] at hx; exact le_of_lt hx)).hasDerivWithinAt)
    fun x hx ↦ ?_
  have hx1 : 1 < x := by rw [interior_Ici] at hx; exact hx
  rw [ssBudgetDerivLam_def]
  exact div_pos (mul_pos (mul_pos (mul_pos hs0 (sub_pos.mpr hsd)) (sub_pos.mpr hx1))
    (ssBudgetDenPoly_pos (by omega) hs0.le hx1.le))
    (mul_pos (mul_pos (sq_pos_of_pos (by linarith)) hd1)
      (sq_pos_of_pos (ssBudget_den_pos_of_mem hd hs0.le hx1.le)))

/-- Budget at $\lambda = 1$ vanishes. -/
@[simp]
lemma ssBudget_one (d : ℕ) (s : ℝ) : ssBudget d s 1 = 0 := by simp [ssBudget_def]

/-- `Tendsto (ssBudget d s) atTop atTop` for $d \ge 2$ and $0 < s < d$. -/
theorem tendsto_ssBudget_atTop {d : ℕ} (hd : 2 ≤ d) {s : ℝ} (hs0 : 0 < s) (hsd : s < (d : ℝ)) :
    Tendsto (ssBudget d s) atTop atTop := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd1_pos := ssDim_sub_one_pos hd
  let c : ℝ := s * ((d : ℝ) - s) / (4 * (d : ℝ) * (s + (d : ℝ)))
  have hc_pos : 0 < c := div_pos (mul_pos hs0 (sub_pos.mpr hsd)) (by positivity)
  refine tendsto_atTop_mono' atTop ?_ (Tendsto.const_mul_atTop hc_pos tendsto_id)
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with t ht2
  have hden1 : 0 < t * ((d : ℝ) - 1) * (t * s + (d : ℝ) - s) :=
    mul_pos (mul_pos (by linarith) hd1_pos) (ssBudget_den_pos_of_mem hd hs0.le (by linarith))
  have hden2 : 0 < 4 * (d : ℝ) * (s + (d : ℝ)) := by positivity
  change c * t ≤ ssBudget d s t
  rw [ssBudget_def, show c * t = (s * ((d : ℝ) - s) * t) / (4 * (d : ℝ) * (s + (d : ℝ))) by
    dsimp [c]; ring, div_le_div_iff₀ hden2 hden1]
  have h1 := mul_le_mul_of_nonneg_left (by nlinarith : t * s + (d : ℝ) - s ≤ t * (s + (d : ℝ)))
    (mul_nonneg (by linarith : 0 ≤ t) hd1_pos.le)
  have hstep1 := mul_le_mul_of_nonneg_left
    (h1.trans (show _ ≤ (d : ℝ) * (s + (d : ℝ)) * t ^ 2 by nlinarith))
    (mul_nonneg (mul_nonneg hs0.le (sub_nonneg.mpr hsd.le)) (by linarith : 0 ≤ t))
  have hmul := mul_le_mul_of_nonneg_left (by nlinarith : t ^ 3 / 4 ≤ (t - 1) ^ 2 * (t + 1))
    (mul_nonneg (mul_nonneg hs0.le (sub_nonneg.mpr hsd.le))
      (by positivity : 0 ≤ (d : ℝ) * (s + (d : ℝ))))
  linarith

/-- For $d \ge 2$, $0 < s < d$, and $C > 0$, there is a unique $\lambda > 1$ satisfying
$C_{d,s}(\lambda) = C$. -/
theorem existsUnique_ssBudget_eq {d : ℕ} (hd : 2 ≤ d) {s : ℝ} (hs0 : 0 < s) (hsd : s < (d : ℝ))
    {C : ℝ} (hC : 0 < C) : ∃! lam : ℝ, 1 < lam ∧ ssBudget d s lam = C := by
  obtain ⟨B₀, hB₀⟩ :=
    eventually_atTop.mp (tendsto_ssBudget_atTop hd hs0 hsd (eventually_ge_atTop C))
  have hcont : ContinuousOn (ssBudget d s) (Set.Icc 1 (max 2 B₀)) := fun x hx ↦
    (hasDerivAt_ssBudget_lam hd (by linarith [hx.1])
      (ssBudget_den_pos_of_mem hd hs0.le hx.1).ne').continuousAt.continuousWithinAt
  obtain ⟨lam, hmem, hlam_eq⟩ := intermediate_value_Icc (by linarith [le_max_left (2 : ℝ) B₀]) hcont
    ⟨by rw [ssBudget_one]; exact hC.le, hB₀ (max 2 B₀) (le_max_right 2 B₀)⟩
  have hlam1 : 1 < lam :=
    lt_of_le_of_ne hmem.1 fun h ↦ by rw [← h, ssBudget_one] at hlam_eq; linarith
  exact ⟨lam, ⟨hlam1, hlam_eq⟩, fun lam' ⟨h1, h2⟩ ↦
    (ssBudget_strictMonoOn hd hs0 hsd).injOn h1.le hlam1.le (h2.trans hlam_eq.symm)⟩

/-- Calibrated subset-selection parameter $\lambda_s(C) > 1$. -/
noncomputable def ssMatchedLambda (d : ℕ) (s C : ℝ) : ℝ :=
  Function.invFunOn (ssBudget d s) (Set.Ioi 1) C

/-- Unfolding formula for `ssMatchedLambda`. -/
lemma ssMatchedLambda_def (d : ℕ) (s C : ℝ) :
    ssMatchedLambda d s C = Function.invFunOn (ssBudget d s) (Set.Ioi 1) C := by rfl

/-- Strict inequality $1 < \lambda_s(C)$ for $d \ge 2$, $0 < s < d$, and $C > 0$. -/
lemma one_lt_ssMatchedLambda {d : ℕ} (hd : 2 ≤ d) {s : ℝ} (hs0 : 0 < s) (hsd : s < (d : ℝ))
    {C : ℝ} (hC : 0 < C) : 1 < ssMatchedLambda d s C := by
  obtain ⟨lam, ⟨h1, h2⟩, _⟩ := existsUnique_ssBudget_eq hd hs0 hsd hC
  exact Set.mem_Ioi.mp (Function.invFunOn_mem ⟨lam, Set.mem_Ioi.mpr h1, h2⟩)

/-- Budget calibration identity $C_{d,s}(\lambda_s(C)) = C$. -/
lemma ssBudget_ssMatchedLambda {d : ℕ} (hd : 2 ≤ d) {s : ℝ} (hs0 : 0 < s) (hsd : s < (d : ℝ))
    {C : ℝ} (hC : 0 < C) : ssBudget d s (ssMatchedLambda d s C) = C := by
  obtain ⟨lam, ⟨h1, h2⟩, _⟩ := existsUnique_ssBudget_eq hd hs0 hsd hC
  exact Function.invFunOn_eq ⟨lam, Set.mem_Ioi.mpr h1, h2⟩

/-- Inverse property of `ssMatchedLambda` on $(1, \infty)$. -/
lemma ssMatchedLambda_eq_of_ssBudget_eq {d : ℕ} (hd : 2 ≤ d) {s lam C : ℝ}
    (hs0 : 0 < s) (hsd : s < (d : ℝ)) (hlam : 1 < lam) (hC : ssBudget d s lam = C) :
    ssMatchedLambda d s C = lam := by
  have hd1 := ssDim_sub_one_pos hd
  have hpos : 0 < C := by
    rw [← hC, ssBudget_def]
    exact div_pos (mul_pos (mul_pos (mul_pos hs0 (sub_pos.mpr hsd)) (sq_pos_of_pos (by linarith)))
      (by linarith)) (mul_pos (mul_pos (by linarith) hd1)
      (ssBudget_den_pos_of_mem hd hs0.le hlam.le))
  exact (ssBudget_strictMonoOn hd hs0 hsd).injOn (one_lt_ssMatchedLambda hd hs0 hsd hpos).le
    hlam.le ((ssBudget_ssMatchedLambda hd hs0 hsd hpos).trans hC.symm)

/-- At $s = 1$, `ssBudget d 1 lam` coincides with `grrBudget d lam`. -/
lemma ssBudget_one_eq_grrBudget {d : ℕ} (hd : 2 ≤ d) (lam : ℝ) :
    ssBudget d 1 lam = grrBudget d lam := by
  have hd1 := (ssDim_sub_one_pos hd).ne'
  rw [ssBudget_def, grrBudget_def]; field_simp [hd1]

/-- At $s = 1$, `ssMatchedLambda d 1 C` coincides with `calibratedLambda d C`. -/
lemma ssMatchedLambda_one_eq_calibratedLambda {d : ℕ} (hd : 2 ≤ d) {C : ℝ} (hC : 0 < C) :
    ssMatchedLambda d 1 C = calibratedLambda d C := by
  refine ssMatchedLambda_eq_of_ssBudget_eq hd zero_lt_one (by exact_mod_cast (by omega : 1 < d))
    (one_lt_calibratedLambda (by omega) hC) ?_
  rw [ssBudget_one_eq_grrBudget hd]; exact grrBudget_calibratedLambda (by omega) hC

/-- Matched-budget subset-selection risk. -/
noncomputable def ssMatchedRisk (d n : ℕ) (s C : ℝ) : ℝ := ssRisk d n s (ssMatchedLambda d s C)

/-- Unfolding formula for `ssMatchedRisk`. -/
lemma ssMatchedRisk_def (d n : ℕ) (s C : ℝ) :
    ssMatchedRisk d n s C = ssRisk d n s (ssMatchedLambda d s C) := by rfl

/-- At $s = 1$, `ssMatchedRisk d n 1 C` coincides with `calibratedGRRRisk d n C`. -/
theorem ssMatchedRisk_one_eq_calibratedGRRRisk {d n : ℕ} (hd : 2 ≤ d) (hn : 1 ≤ n)
    {C : ℝ} (hC : 0 < C) : ssMatchedRisk d n 1 C = calibratedGRRRisk d n C := by
  have hd_pos : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn_pos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd1 := (ssDim_sub_one_pos hd).ne'
  have hlam := one_lt_calibratedLambda (by omega : 1 ≤ d) hC
  have hl1 : calibratedLambda d C - 1 ≠ 0 := sub_ne_zero.mpr hlam.ne'
  have hden : calibratedLambda d C + (d : ℝ) - 1 ≠ 0 :=
    (grrDen_pos (by omega : 1 ≤ d) (by linarith)).ne'
  rw [ssMatchedRisk_def, ssMatchedLambda_one_eq_calibratedLambda hd hC, ssRisk_def,
    calibratedGRRRisk_def, grrEta_def]
  field_simp [hd_pos, hn_pos, hd1, hl1, hden]; ring

/-- Equation `\label{eq:ss-risk-simple}`: algebraic simplification at budget $C = C_{d,s}(\lambda)$.
-/
theorem ssRisk_eq_simple_of_ssBudget_eq {d n : ℕ} (hd : 2 ≤ d) (hn : 1 ≤ n)
    {s lam C : ℝ} (hs0 : 0 < s) (hsd : s < (d : ℝ)) (hlam : 1 < lam)
    (hCeq : ssBudget d s lam = C) :
    ssRisk d n s lam = (((d : ℝ) - 1) / ((n : ℝ) * (d : ℝ) * C)) *
      ((lam + 1) * ((d : ℝ) + s * (lam - 1)) / lam - C) := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd1 := (ssDim_sub_one_pos hd).ne'
  have hden : lam * s + (d : ℝ) - s ≠ 0 := (ssBudget_den_pos_of_mem hd hs0.le hlam.le).ne'
  rw [← hCeq, ssRisk_def, ssBudget_def]
  field_simp [hd0, hn0, hd1, hs0.ne', (sub_pos.mpr hsd).ne', (by linarith : lam ≠ 0),
    (by linarith : lam - 1 ≠ 0), (by linarith : lam + 1 ≠ 0), hden]; ring

/-- Simplified formula for `ssMatchedRisk d n s C`. -/
theorem ssMatchedRisk_eq_simple {d n : ℕ} (hd : 2 ≤ d) (hn : 1 ≤ n)
    {s C : ℝ} (hs0 : 0 < s) (hsd : s < (d : ℝ)) (hC : 0 < C) :
    let lam := ssMatchedLambda d s C
    ssMatchedRisk d n s C = (((d : ℝ) - 1) / ((n : ℝ) * (d : ℝ) * C)) *
      ((lam + 1) * ((d : ℝ) + s * (lam - 1)) / lam - C) :=
  ssRisk_eq_simple_of_ssBudget_eq hd hn hs0 hsd
    (one_lt_ssMatchedLambda hd hs0 hsd hC) (ssBudget_ssMatchedLambda hd hs0 hsd hC)

private lemma ssMatchedLambda_mem_Ioo {d : ℕ} (hd : 3 ≤ d) {C : ℝ} (hC : 0 < C)
    {s : ℝ} (hs : s ∈ Set.Icc 1 ((d : ℝ) - 1)) :
    let lamMin := 1 + min (1 / 2 : ℝ) (C / 6)
    let lamMax := max 2 (8 * (d : ℝ) * C)
    1 < lamMin ∧ lamMin < ssMatchedLambda d s C ∧ ssMatchedLambda d s C < lamMax := by
  intro lamMin lamMax
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hs0 : 0 < s := by linarith [hs.1]
  have hsd : s < (d : ℝ) := by linarith [hs.2]
  have hmin_gt : 1 < lamMin := by
    dsimp [lamMin]; linarith [lt_min (by norm_num : (0 : ℝ) < 1 / 2) (by linarith : 0 < C / 6)]
  have hmin_le : lamMin ≤ 3 / 2 := by
    dsimp [lamMin]; linarith [min_le_left (1 / 2 : ℝ) (C / 6)]
  have hmin_sub : lamMin - 1 ≤ C / 6 := by
    dsimp [lamMin]; linarith [min_le_right (1 / 2 : ℝ) (C / 6)]
  have hmax_ge : 2 ≤ lamMax := le_max_left _ _
  have hlmax_pos : 0 < lamMax := by linarith
  have hmax_geC : 8 * (d : ℝ) * C ≤ lamMax := le_max_right _ _
  have hsd_ub : s * ((d : ℝ) - s) ≤ ((d : ℝ) - 1) * (d : ℝ) := by nlinarith [hs.1, hs.2]
  have hsd_lb : (d : ℝ) - 1 ≤ s * ((d : ℝ) - s) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hs.1) (sub_nonneg.mpr hs.2)]
  have hsd_nn : 0 ≤ s * ((d : ℝ) - s) := mul_nonneg hs0.le (sub_nonneg.mpr hsd.le)
  have hbudget_lo : ssBudget d s lamMin < C := by
    rw [ssBudget_def]
    have hden_ge : ((d : ℝ) - 1) * (d : ℝ) ≤
        lamMin * ((d : ℝ) - 1) * (lamMin * s + (d : ℝ) - s) :=
      mul_le_mul (by nlinarith) (by nlinarith [hs.1]) hd_pos.le
        (mul_nonneg (by linarith) hd1_pos.le)
    have hnum_le : s * ((d : ℝ) - s) * (lamMin - 1) ^ 2 * (lamMin + 1) ≤
        ((d : ℝ) - 1) * (d : ℝ) * (lamMin - 1) ^ 2 * 3 := mul_le_mul
      (mul_le_mul_of_nonneg_right hsd_ub (sq_nonneg _)) (by linarith) (by linarith) (by positivity)
    have hdiv := div_le_div₀ (by positivity) hnum_le (mul_pos hd1_pos hd_pos) hden_ge
    rw [show ((d : ℝ) - 1) * (d : ℝ) * (lamMin - 1) ^ 2 * 3 / (((d : ℝ) - 1) * (d : ℝ)) =
      3 * (lamMin - 1) ^ 2 by field_simp [hd_pos.ne', hd1_pos.ne']] at hdiv
    nlinarith [sq_nonneg (lamMin - 1)]
  have hbudget_hi : C < ssBudget d s lamMax := by
    rw [ssBudget_def]
    have hden_pos : 0 < lamMax * ((d : ℝ) - 1) * (lamMax * s + (d : ℝ) - s) :=
      mul_pos (mul_pos hlmax_pos hd1_pos) (ssBudget_den_pos_of_mem (by omega) hs0.le (by linarith))
    have hden_ub : lamMax * ((d : ℝ) - 1) * (lamMax * s + (d : ℝ) - s) ≤
        lamMax * ((d : ℝ) - 1) * ((d : ℝ) * lamMax) :=
      mul_le_mul_of_nonneg_left (by nlinarith [hs.2]) (mul_nonneg hlmax_pos.le hd1_pos.le)
    have hnum_lb : ((d : ℝ) - 1) * (lamMax / 2) ^ 2 * lamMax ≤
        s * ((d : ℝ) - s) * (lamMax - 1) ^ 2 * (lamMax + 1) :=
      mul_le_mul (mul_le_mul hsd_lb (by nlinarith) (sq_nonneg _) hsd_nn)
        (by linarith) hlmax_pos.le (mul_nonneg hsd_nn (sq_nonneg _))
    have hdiv := div_le_div₀ (mul_nonneg (mul_nonneg hsd_nn (sq_nonneg _)) (by linarith))
      hnum_lb hden_pos hden_ub
    rw [show ((d : ℝ) - 1) * (lamMax / 2) ^ 2 * lamMax /
      (lamMax * ((d : ℝ) - 1) * ((d : ℝ) * lamMax)) = lamMax / (4 * (d : ℝ)) by
      field_simp [hd_pos.ne', hd1_pos.ne', hlmax_pos.ne']; ring] at hdiv
    have hC_lt : C < lamMax / (4 * (d : ℝ)) := by rw [lt_div_iff₀ (by positivity)]; linarith
    linarith
  have hmono := ssBudget_strictMonoOn (by omega : 2 ≤ d) hs0 hsd
  have hlam_eq := ssBudget_ssMatchedLambda (by omega : 2 ≤ d) hs0 hsd hC
  have hlam1 := one_lt_ssMatchedLambda (by omega : 2 ≤ d) hs0 hsd hC
  refine ⟨hmin_gt, lt_of_not_ge fun hle ↦ ?_, lt_of_not_ge fun hge ↦ ?_⟩
  · have := hmono.monotoneOn hlam1.le hmin_gt.le hle; rw [hlam_eq] at this; linarith
  · have := hmono.monotoneOn (by linarith : 1 ≤ lamMax) hlam1.le hge; rw [hlam_eq] at this; linarith

private lemma ssBudgetDerivLam_pos_lb {d : ℕ} (hd : 3 ≤ d) {lamMin lamMax : ℝ}
    (hmin : 1 < lamMin) (hmax : lamMin ≤ lamMax) :
    ∃ m > 0, ∀ s ∈ Set.Icc 1 ((d : ℝ) - 1), ∀ u ∈ Set.Icc lamMin lamMax,
      m ≤ ssBudgetDerivLam d s u := by
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  let m : ℝ := (lamMin - 1) * (2 * (d : ℝ)) / (lamMax ^ 2 * (lamMax * (d : ℝ)) ^ 2)
  refine ⟨m, div_pos (mul_pos (sub_pos.mpr hmin) (by linarith))
    (mul_pos (sq_pos_of_pos (by linarith)) (sq_pos_of_pos (mul_pos (by linarith) (by linarith)))),
    fun s hs u hu ↦ ?_⟩
  have hsd_nn : 0 ≤ s * ((d : ℝ) - s) := mul_nonneg (by linarith [hs.1]) (by linarith [hs.2])
  have hsd_lb : (d : ℝ) - 1 ≤ s * ((d : ℝ) - s) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hs.1) (sub_nonneg.mpr hs.2)]
  have hden_poly : 2 * (d : ℝ) ≤ ssBudgetDenPoly d s u := by
    rw [ssBudgetDenPoly_eq]
    have h1 : 0 ≤ s * (u - 1) * (u ^ 2 + 1) :=
      mul_nonneg (mul_nonneg (by linarith [hs.1]) (by linarith [hu.1])) (by positivity)
    nlinarith [hu.1, sq_nonneg u]
  have hden_ub : u * s + (d : ℝ) - s ≤ lamMax * (d : ℝ) := by nlinarith [hs.1, hs.2, hu.1, hu.2]
  have hden_pos := ssBudget_den_pos_of_mem (d := d) (s := s) (lam := u)
    (by omega) (by linarith [hs.1]) (by linarith [hu.1])
  rw [ssBudgetDerivLam_def]
  have hden_full_pos : 0 < u ^ 2 * ((d : ℝ) - 1) * (u * s + (d : ℝ) - s) ^ 2 :=
    mul_pos (mul_pos (sq_pos_of_pos (by linarith [hu.1])) (by linarith)) (sq_pos_of_pos hden_pos)
  have hden_full_ub : u ^ 2 * ((d : ℝ) - 1) * (u * s + (d : ℝ) - s) ^ 2 ≤
      ((d : ℝ) - 1) * (lamMax ^ 2 * (lamMax * (d : ℝ)) ^ 2) := by
    have h1 : u ^ 2 ≤ lamMax ^ 2 := by nlinarith [hu.1, hu.2]
    have h2 : (u * s + (d : ℝ) - s) ^ 2 ≤ (lamMax * (d : ℝ)) ^ 2 := by nlinarith [hden_pos]
    linarith [mul_le_mul (mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ (d : ℝ) - 1)) h2
      (sq_nonneg _) (mul_nonneg (sq_nonneg _) (by linarith))]
  have hnum_lb : ((d : ℝ) - 1) * ((lamMin - 1) * (2 * (d : ℝ))) ≤
      s * ((d : ℝ) - s) * (u - 1) * ssBudgetDenPoly d s u := by
    have h1 : ((d : ℝ) - 1) * (lamMin - 1) ≤ s * ((d : ℝ) - s) * (u - 1) :=
      mul_le_mul hsd_lb (by linarith [hu.1]) (by linarith) hsd_nn
    linarith [mul_le_mul h1 hden_poly (by linarith) (mul_nonneg hsd_nn (by linarith [hu.1]))]
  have hdiv := div_le_div₀ (mul_nonneg (mul_nonneg hsd_nn (by linarith [hu.1]))
    (by linarith [hden_poly])) hnum_lb hden_full_pos hden_full_ub
  rwa [show ((d : ℝ) - 1) * ((lamMin - 1) * (2 * (d : ℝ))) /
    (((d : ℝ) - 1) * (lamMax ^ 2 * (lamMax * (d : ℝ)) ^ 2)) = m by
    dsimp [m]; field_simp [(by linarith : (d : ℝ) - 1 ≠ 0)]] at hdiv

private lemma abs_ssBudgetDerivS_ub {d : ℕ} (hd : 3 ≤ d) {lamMin lamMax : ℝ}
    (hmin : 1 < lamMin) (hmax : lamMin ≤ lamMax) :
    ∃ M > 0, ∀ s ∈ Set.Icc 1 ((d : ℝ) - 1), ∀ u ∈ Set.Icc lamMin lamMax,
      |ssBudgetDerivS d s u| ≤ M := by
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hlmax_pos : 0 < lamMax := by linarith
  let M : ℝ := lamMax ^ 2 * (lamMax + 1) * (3 + lamMax)
  refine ⟨M, mul_pos (mul_pos (sq_pos_of_pos hlmax_pos) (by linarith)) (by linarith),
    fun s hs u hu ↦ ?_⟩
  have hden_pos : (d : ℝ) ≤ u * s + (d : ℝ) - s := by nlinarith [hs.1, hu.1]
  have hden_full_pos : 0 < u * ((d : ℝ) - 1) * (u * s + (d : ℝ) - s) ^ 2 :=
    mul_pos (mul_pos (by linarith [hu.1]) (by linarith)) (sq_pos_of_pos (by linarith))
  have hden_full_lb : (d : ℝ) ^ 2 ≤ u * ((d : ℝ) - 1) * (u * s + (d : ℝ) - s) ^ 2 := by
    have h1 : (d : ℝ) ^ 2 ≤ (u * s + (d : ℝ) - s) ^ 2 := by nlinarith
    have h2 : 1 ≤ u * ((d : ℝ) - 1) := by nlinarith [hu.1]
    nlinarith
  have hnum_abs : |(u - 1) ^ 2 * (u + 1) * ((d : ℝ) ^ 2 - 2 * (d : ℝ) * s - s ^ 2 * (u - 1))| ≤
      lamMax ^ 2 * (lamMax + 1) * ((d : ℝ) ^ 2 * (3 + lamMax)) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (by linarith [hu.1])]
    have ha : (u - 1) ^ 2 * (u + 1) ≤ lamMax ^ 2 * (lamMax + 1) := mul_le_mul
      (by nlinarith [hu.1, hu.2]) (by linarith [hu.2]) (by linarith [hu.1]) (sq_nonneg _)
    have hb : |(d : ℝ) ^ 2 - 2 * (d : ℝ) * s - s ^ 2 * (u - 1)| ≤ (d : ℝ) ^ 2 * (3 + lamMax) := by
      rw [abs_le]
      have hsu : s ^ 2 * (u - 1) ≤ (d : ℝ) ^ 2 * lamMax := mul_le_mul
        (by nlinarith [hs.1, hs.2]) (by linarith [hu.2]) (by linarith [hu.1]) (sq_nonneg _)
      have hsu0 : 0 ≤ s ^ 2 * (u - 1) := mul_nonneg (sq_nonneg _) (by linarith [hu.1])
      constructor <;> nlinarith [hs.1, hs.2]
    exact mul_le_mul ha hb (abs_nonneg _) (mul_nonneg (sq_nonneg _) (by linarith))
  rw [ssBudgetDerivS_def, abs_div, abs_of_pos hden_full_pos]
  have hdiv := div_le_div₀ (by positivity) hnum_abs (sq_pos_of_pos hd_pos) hden_full_lb
  rwa [show lamMax ^ 2 * (lamMax + 1) * ((d : ℝ) ^ 2 * (3 + lamMax)) / (d : ℝ) ^ 2 = M by
    dsimp [M]; field_simp [hd_pos.ne']] at hdiv

private lemma ssBudget_s_mvt {d : ℕ} (hd : 3 ≤ d) {a b lam : ℝ} (ha : 1 ≤ a) (hlam : 1 < lam)
    (hlt : a < b) : ∃ ξ ∈ Set.Ioo a b,
      ssBudget d b lam - ssBudget d a lam = ssBudgetDerivS d ξ lam * (b - a) := by
  have hderiv : ∀ t, a ≤ t → HasDerivAt (fun t ↦ ssBudget d t lam) (ssBudgetDerivS d t lam) t :=
    fun t ht ↦ hasDerivAt_ssBudget_s (by omega) (by linarith)
      (ssBudget_den_pos_of_mem (by omega) (by linarith) hlam.le).ne'
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope _ _ hlt
    (fun t ht ↦ (hderiv t ht.1).continuousAt.continuousWithinAt)
    (fun t ht ↦ hderiv t ht.1.le)
  exact ⟨ξ, hξ, by rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]⟩

private lemma ssBudget_lam_mvt {d : ℕ} (hd : 3 ≤ d) {s a b : ℝ} (hs0 : 0 ≤ s) (ha : 1 < a)
    (hlt : a < b) : ∃ η ∈ Set.Ioo a b,
      ssBudget d s b - ssBudget d s a = ssBudgetDerivLam d s η * (b - a) := by
  have hderiv : ∀ u, a ≤ u → HasDerivAt (fun u ↦ ssBudget d s u) (ssBudgetDerivLam d s u) u :=
    fun u hu ↦ hasDerivAt_ssBudget_lam (by omega) (by linarith)
      (ssBudget_den_pos_of_mem (by omega) hs0 (by linarith)).ne'
  obtain ⟨η, hη, hslope⟩ := exists_hasDerivAt_eq_slope _ _ hlt
    (fun u hu ↦ (hderiv u hu.1).continuousAt.continuousWithinAt)
    (fun u hu ↦ hderiv u hu.1.le)
  exact ⟨η, hη, by rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]⟩

private lemma ssMatchedLambda_mvt_pair {d : ℕ} (hd : 3 ≤ d) {C : ℝ} (hC : 0 < C)
    {s₀ s : ℝ} (hs₀ : s₀ ∈ Set.Icc 1 ((d : ℝ) - 1)) (hs : s ∈ Set.Icc 1 ((d : ℝ) - 1)) :
    let lamMin := 1 + min (1 / 2 : ℝ) (C / 6)
    let lamMax := max 2 (8 * (d : ℝ) * C)
    ∃ ξ ∈ Set.Icc 1 ((d : ℝ) - 1), ∃ η ∈ Set.Icc lamMin lamMax,
      |ξ - s₀| ≤ |s - s₀| ∧
      |η - ssMatchedLambda d s₀ C| ≤ |ssMatchedLambda d s C - ssMatchedLambda d s₀ C| ∧
      ssBudgetDerivS d ξ (ssMatchedLambda d s C) * (s - s₀) +
        ssBudgetDerivLam d s₀ η * (ssMatchedLambda d s C - ssMatchedLambda d s₀ C) = 0 := by
  intro lamMin lamMax
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have h1 := ssMatchedLambda_mem_Ioo hd hC hs; have h0 := ssMatchedLambda_mem_Ioo hd hC hs₀
  set lam := ssMatchedLambda d s C; set lam₀ := ssMatchedLambda d s₀ C
  have hs₀_pos : 0 < s₀ := by linarith [hs₀.1]
  have hFs : ∃ ξ ∈ Set.Icc 1 ((d : ℝ) - 1), |ξ - s₀| ≤ |s - s₀| ∧
      ssBudget d s lam - ssBudget d s₀ lam = ssBudgetDerivS d ξ lam * (s - s₀) := by
    rcases lt_trichotomy s₀ s with hlt | rfl | hgt
    · obtain ⟨ξ, hξ, heq⟩ := ssBudget_s_mvt hd hs₀.1 (lam := lam) (by linarith [h1.1, h1.2.1]) hlt
      exact ⟨ξ, ⟨by linarith [hs₀.1, hξ.1], by linarith [hs.2, hξ.2]⟩,
        by rw [abs_of_pos (sub_pos.mpr hξ.1), abs_of_pos (sub_pos.mpr hlt)]; linarith [hξ.2], heq⟩
    · exact ⟨s₀, hs₀, by simp, by simp⟩
    · obtain ⟨ξ, hξ, heq⟩ := ssBudget_s_mvt hd hs.1 (lam := lam) (by linarith [h1.1, h1.2.1]) hgt
      exact ⟨ξ, ⟨by linarith [hs.1, hξ.1], by linarith [hs₀.2, hξ.2]⟩,
        by rw [abs_of_neg (sub_neg.mpr hξ.2), abs_of_neg (sub_neg.mpr hgt)]; linarith [hξ.1],
        by linarith⟩
  have hFlam : ∃ η ∈ Set.Icc lamMin lamMax, |η - lam₀| ≤ |lam - lam₀| ∧
      ssBudget d s₀ lam - ssBudget d s₀ lam₀ = ssBudgetDerivLam d s₀ η * (lam - lam₀) := by
    rcases lt_trichotomy lam₀ lam with hlt | heq | hgt
    · obtain ⟨η, hη, heq⟩ := ssBudget_lam_mvt hd hs₀_pos.le (by linarith [h0.1, h0.2.1]) hlt
      exact ⟨η, ⟨by linarith [h0.2.1, hη.1], by linarith [h1.2.2, hη.2]⟩,
        by rw [abs_of_pos (sub_pos.mpr hη.1), abs_of_pos (sub_pos.mpr hlt)]; linarith [hη.2], heq⟩
    · refine ⟨lam₀, ⟨h0.2.1.le, h0.2.2.le⟩, by simp [heq], by simp [heq]⟩
    · obtain ⟨η, hη, heq⟩ := ssBudget_lam_mvt hd hs₀_pos.le (by linarith [h1.1, h1.2.1]) hgt
      exact ⟨η, ⟨by linarith [h1.2.1, hη.1], by linarith [h0.2.2, hη.2]⟩,
        by rw [abs_of_neg (sub_neg.mpr hη.2), abs_of_neg (sub_neg.mpr hgt)]; linarith [hη.1],
        by linarith⟩
  rcases hFs with ⟨ξ, hξ, hξ_abs, hFs_eq⟩; rcases hFlam with ⟨η, hη, hη_abs, hFlam_eq⟩
  have hC1 := ssBudget_ssMatchedLambda (by omega : 2 ≤ d) (s := s) (by linarith [hs.1])
    (by linarith [hs.2]) hC
  have hC0 := ssBudget_ssMatchedLambda (by omega : 2 ≤ d) (s := s₀) hs₀_pos
    (by linarith [hs₀.2]) hC
  exact ⟨ξ, hξ, η, hη, hξ_abs, hη_abs, by linarith⟩

/-- Continuity of $s \mapsto \lambda_s(C)$ on $[1, d - 1]$ for $d \ge 3$ and $C > 0$. -/
theorem continuousOn_ssMatchedLambda {d : ℕ} (hd : 3 ≤ d) {C : ℝ} (hC : 0 < C) :
    ContinuousOn (fun s ↦ ssMatchedLambda d s C) (Set.Icc 1 ((d : ℝ) - 1)) := by
  let lamMin := 1 + min (1 / 2 : ℝ) (C / 6)
  let lamMax := max 2 (8 * (d : ℝ) * C)
  have hmin : 1 < lamMin := by
    dsimp [lamMin]; linarith [lt_min (by norm_num : (0 : ℝ) < 1 / 2) (by linarith : 0 < C / 6)]
  have hmax : lamMin ≤ lamMax := by
    have : lamMin ≤ 3 / 2 := by dsimp [lamMin]; linarith [min_le_left (1 / 2 : ℝ) (C / 6)]
    linarith [le_max_left 2 (8 * (d : ℝ) * C)]
  obtain ⟨m, hm, hml⟩ := ssBudgetDerivLam_pos_lb hd hmin hmax
  obtain ⟨M, hM, hMu⟩ := abs_ssBudgetDerivS_ub hd hmin hmax
  have hLip : ∀ s ∈ Set.Icc 1 ((d : ℝ) - 1), ∀ s₀ ∈ Set.Icc 1 ((d : ℝ) - 1),
      |ssMatchedLambda d s C - ssMatchedLambda d s₀ C| ≤ (M / m) * |s - s₀| := by
    intro s hs s₀ hs₀
    obtain ⟨ξ, hξ, η, hη, -, -, heq⟩ := ssMatchedLambda_mvt_pair hd hC hs₀ hs
    have hlam1 := ssMatchedLambda_mem_Ioo hd hC hs
    have hmη : m ≤ ssBudgetDerivLam d s₀ η := hml s₀ hs₀ η hη
    have hMξ : |ssBudgetDerivS d ξ (ssMatchedLambda d s C)| ≤ M :=
      hMu ξ hξ (ssMatchedLambda d s C) ⟨hlam1.2.1.le, hlam1.2.2.le⟩
    have hmul : ssBudgetDerivLam d s₀ η * |ssMatchedLambda d s C - ssMatchedLambda d s₀ C| =
        |ssBudgetDerivS d ξ (ssMatchedLambda d s C)| * |s - s₀| := by
      have heq' : ssBudgetDerivLam d s₀ η * (ssMatchedLambda d s C - ssMatchedLambda d s₀ C) =
          -(ssBudgetDerivS d ξ (ssMatchedLambda d s C) * (s - s₀)) := by linarith
      rw [← abs_of_pos (lt_of_lt_of_le hm hmη), ← abs_mul, heq', abs_neg, abs_mul]
    rw [show (M / m) * |s - s₀| = (M * |s - s₀|) / m by ring, le_div_iff₀ hm]
    nlinarith [hmη, hMξ, abs_nonneg (ssMatchedLambda d s C - ssMatchedLambda d s₀ C),
      abs_nonneg (s - s₀)]
  rw [Metric.continuousOn_iff]; intro s₀ hs₀ ε hε
  refine ⟨ε * m / (M + 1), div_pos (mul_pos hε hm) (by linarith), fun s hs hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  calc |ssMatchedLambda d s C - ssMatchedLambda d s₀ C| ≤ (M / m) * |s - s₀| := hLip s hs s₀ hs₀
    _ < (M / m) * (ε * m / (M + 1)) := mul_lt_mul_of_pos_left hdist (div_pos hM hm)
    _ = ε * (M / (M + 1)) := by field_simp [hm.ne']
    _ < ε := mul_lt_of_lt_one_right hε ((div_lt_one (by linarith)).mpr (by linarith))

/-- Equation `\label{eq:implicit-lambda}`: exact derivative $\frac{d\lambda_s(C)}{ds}$ on
$(1, d - 1)$ for $d \ge 3$ and $C > 0$. -/
theorem hasDerivAt_ssMatchedLambda {d : ℕ} (hd : 3 ≤ d) {C : ℝ} (hC : 0 < C)
    {s₀ : ℝ} (hs₀ : s₀ ∈ Set.Ioo 1 ((d : ℝ) - 1)) :
    let lam := ssMatchedLambda d s₀ C
    HasDerivAt (fun s ↦ ssMatchedLambda d s C)
      (-(lam * (lam - 1) * (lam + 1) * ((d : ℝ) ^ 2 - 2 * (d : ℝ) * s₀ - s₀ ^ 2 * (lam - 1))) /
        (s₀ * ((d : ℝ) - s₀) * ssBudgetDenPoly d s₀ lam)) s₀ := by
  intro lam
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hs₀_icc : s₀ ∈ Set.Icc 1 ((d : ℝ) - 1) := ⟨hs₀.1.le, hs₀.2.le⟩
  have hs₀_pos : 0 < s₀ := by linarith [hs₀.1]
  have hs₀_lt : s₀ < (d : ℝ) := by linarith [hs₀.2]
  have hlam1 := one_lt_ssMatchedLambda (by omega : 2 ≤ d) hs₀_pos hs₀_lt hC
  have hden₀ : lam * s₀ + (d : ℝ) - s₀ ≠ 0 :=
    (ssBudget_den_pos_of_mem (by omega) hs₀_pos.le hlam1.le).ne'
  have hdl_pos : ∀ {u : ℝ}, 1 < u → 0 < ssBudgetDerivLam d s₀ u := fun {u} hu ↦ by
    rw [ssBudgetDerivLam_def]
    exact div_pos (mul_pos (mul_pos (mul_pos hs₀_pos (sub_pos.mpr hs₀_lt)) (sub_pos.mpr hu))
      (ssBudgetDenPoly_pos (by omega) hs₀_pos.le hu.le))
      (mul_pos (mul_pos (sq_pos_of_pos (by linarith)) (by linarith))
        (sq_pos_of_pos (ssBudget_den_pos_of_mem (by omega) hs₀_pos.le hu.le)))
  have hcont : Tendsto (fun s ↦ ssMatchedLambda d s C) (𝓝[≠] s₀) (𝓝 lam) :=
    ((continuousOn_ssMatchedLambda hd hC).continuousAt
      (Icc_mem_nhds hs₀.1 hs₀.2)).tendsto.mono_left nhdsWithin_le_nhds
  let ξ : ℝ → ℝ := fun s ↦ if h : s ∈ Set.Icc 1 ((d : ℝ) - 1) then
    (ssMatchedLambda_mvt_pair hd hC hs₀_icc h).choose else s₀
  let η : ℝ → ℝ := fun s ↦ if h : s ∈ Set.Icc 1 ((d : ℝ) - 1) then
    (ssMatchedLambda_mvt_pair hd hC hs₀_icc h).choose_spec.2.choose else lam
  have hξ_spec : ∀ s ∈ Set.Icc 1 ((d : ℝ) - 1),
      η s ∈ Set.Icc (1 + min (1 / 2 : ℝ) (C / 6)) (max 2 (8 * (d : ℝ) * C)) ∧
      |ξ s - s₀| ≤ |s - s₀| ∧ |η s - lam| ≤ |ssMatchedLambda d s C - lam| ∧
      ssBudgetDerivS d (ξ s) (ssMatchedLambda d s C) * (s - s₀) +
        ssBudgetDerivLam d s₀ (η s) * (ssMatchedLambda d s C - lam) = 0 := fun s hs ↦ by
    simpa only [ξ, η, dite_eq_left hs] using
      (ssMatchedLambda_mvt_pair hd hC hs₀_icc hs).choose_spec.2.choose_spec
  have hIcc : Set.Icc 1 ((d : ℝ) - 1) ∈ 𝓝[≠] s₀ :=
    mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds hs₀.1 hs₀.2)
  have hξ_lim : Tendsto ξ (𝓝[≠] s₀) (𝓝 s₀) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (by filter_upwards [hIcc] with s hs; exact (hξ_spec s hs).2.1)
      (by simpa using ((tendsto_id : Tendsto id (𝓝 s₀) (𝓝 s₀)).sub
        (tendsto_const_nhds (x := s₀))).norm.mono_left nhdsWithin_le_nhds)
  have hη_lim : Tendsto η (𝓝[≠] s₀) (𝓝 lam) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (by filter_upwards [hIcc] with s hs; exact (hξ_spec s hs).2.2.1)
      (by simpa using (hcont.sub (tendsto_const_nhds (x := lam))).norm)
  have hS_cont : ContinuousAt (fun p : ℝ × ℝ ↦ ssBudgetDerivS d p.1 p.2) (s₀, lam) := by
    simp only [ssBudgetDerivS_def]
    exact ContinuousAt.div (by fun_prop) (by fun_prop)
      (mul_ne_zero (mul_ne_zero (by linarith) (by linarith)) (pow_ne_zero 2 hden₀))
  have hL_cont : ContinuousAt (fun u : ℝ ↦ ssBudgetDerivLam d s₀ u) lam := by
    simp only [ssBudgetDerivLam_def, ssBudgetDenPoly_def]
    exact ContinuousAt.div (by fun_prop) (by fun_prop)
      (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (by linarith)) (by linarith)) (pow_ne_zero 2 hden₀))
  have hratio_lim : Tendsto (fun s ↦ -ssBudgetDerivS d (ξ s) (ssMatchedLambda d s C) /
      ssBudgetDerivLam d s₀ (η s))
      (𝓝[≠] s₀) (𝓝 (-ssBudgetDerivS d s₀ lam / ssBudgetDerivLam d s₀ lam)) :=
    ((hS_cont.tendsto.comp (hξ_lim.prodMk_nhds hcont)).neg).div
      (hL_cont.tendsto.comp hη_lim) (hdl_pos hlam1).ne'
  have hslope_eq : slope (fun s ↦ ssMatchedLambda d s C) s₀ =ᶠ[𝓝[≠] s₀]
      fun s ↦ -ssBudgetDerivS d (ξ s) (ssMatchedLambda d s C) / ssBudgetDerivLam d s₀ (η s) := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hs₀.1 hs₀.2),
      self_mem_nhdsWithin] with s hs hne
    have hη1 : 1 < η s := lt_of_lt_of_le
      (by linarith [lt_min (by norm_num : (0 : ℝ) < 1 / 2) (by linarith : 0 < C / 6)])
      (hξ_spec s ⟨hs.1.le, hs.2.le⟩).1.1
    have heq0 := (hξ_spec s ⟨hs.1.le, hs.2.le⟩).2.2.2
    rw [slope_def_field]; field_simp [sub_ne_zero.mpr hne, (hdl_pos hη1).ne']; linarith
  have hderiv := hasDerivAt_iff_tendsto_slope.mpr (hratio_lim.congr' hslope_eq.symm)
  convert hderiv using 1
  have hdp : ssBudgetDenPoly d s₀ lam ≠ 0 :=
    (ssBudgetDenPoly_pos (by omega) hs₀_pos.le hlam1.le).ne'
  rw [ssBudgetDerivS_def, ssBudgetDerivLam_def]
  field_simp [hs₀_pos.ne', (sub_pos.mpr hs₀_lt).ne', hlam1.ne',
    (by linarith : (d : ℝ) - 1 ≠ 0), hden₀, (by linarith : lam - 1 ≠ 0), hdp]

/-- Equation `\label{eq:ss-partials}` (in $s$). -/
lemma hasDerivAt_ssRatioNum_s (d : ℕ) {s lam : ℝ} (hlam : lam ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ (lam + 1) * ((d : ℝ) + t * (lam - 1)) / lam)
      ((lam ^ 2 - 1) / lam) s := by
  have h1 : HasDerivAt (fun t : ℝ ↦ (d : ℝ) + t * (lam - 1)) (0 + 1 * (lam - 1)) s :=
    (hasDerivAt_const s (d : ℝ)).fun_add ((hasDerivAt_id' s).mul_const (lam - 1))
  convert (h1.const_mul (lam + 1)).div_const lam using 1; field_simp [hlam]; ring

/-- Equation `\label{eq:ss-partials}` (in $\lambda$). -/
lemma hasDerivAt_ssRatioNum_lam (d : ℕ) (s : ℝ) {lam : ℝ} (hlam : lam ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ (t + 1) * ((d : ℝ) + s * (t - 1)) / t)
      ((lam ^ 2 * s + s - (d : ℝ)) / lam ^ 2) lam := by
  have h2 : HasDerivAt (fun t : ℝ ↦ (d : ℝ) + s * (t - 1)) (0 + s * 1) lam :=
    (hasDerivAt_const lam (d : ℝ)).fun_add (((hasDerivAt_id' lam).sub_const 1).const_mul s)
  have hnum := ((hasDerivAt_id' lam).add_const 1).fun_mul h2
  convert hnum.fun_div (hasDerivAt_id' lam) hlam using 1; field_simp [hlam]; ring

/-- Equation `\label{eq:ss-derivative}`: explicit $s$-derivative of `ssMatchedRisk d n s C` on
$(1, d - 1)$ for $d \ge 3$, $n \ge 1$, $C > 0$. -/
theorem hasDerivAt_ssMatchedRisk {d n : ℕ} (hd : 3 ≤ d) (hn : 1 ≤ n) {C : ℝ} (hC : 0 < C)
    {s₀ : ℝ} (hs₀ : s₀ ∈ Set.Ioo 1 ((d : ℝ) - 1)) :
    let lam := ssMatchedLambda d s₀ C
    HasDerivAt (fun s ↦ ssMatchedRisk d n s C)
      ((((d : ℝ) - 1) / ((n : ℝ) * C)) *
        (((lam - 1) * (lam + 1) * ((d : ℝ) + lam * s₀ - s₀) *
          ((d : ℝ) + lam ^ 2 * s₀ - s₀)) /
          (lam * s₀ * ((d : ℝ) - s₀) * ssBudgetDenPoly d s₀ lam))) s₀ := by
  intro lam
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd0 : (d : ℝ) ≠ 0 := by linarith
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hs₀_pos : 0 < s₀ := by linarith [hs₀.1]
  have hs₀_lt : s₀ < (d : ℝ) := by linarith [hs₀.2]
  have hlam := one_lt_ssMatchedLambda (by omega : 2 ≤ d) hs₀_pos hs₀_lt hC
  have hdp : ssBudgetDenPoly d s₀ lam ≠ 0 :=
    (ssBudgetDenPoly_pos (by omega) hs₀_pos.le hlam.le).ne'
  have hL := hasDerivAt_ssMatchedLambda hd hC hs₀
  set L' := -(lam * (lam - 1) * (lam + 1) * ((d : ℝ) ^ 2 - 2 * (d : ℝ) * s₀ - s₀ ^ 2 * (lam - 1))) /
    (s₀ * ((d : ℝ) - s₀) * ssBudgetDenPoly d s₀ lam)
  have hB : HasDerivAt (fun s ↦ (d : ℝ) + s * (ssMatchedLambda d s C - 1))
      (0 + (1 * (lam - 1) + s₀ * L')) s₀ :=
    (hasDerivAt_const s₀ (d : ℝ)).fun_add ((hasDerivAt_id' s₀).fun_mul (hL.sub_const 1))
  have hscaled := (HasDerivAt.sub_const C (((hL.add_const 1).fun_mul hB).fun_div hL
    (by linarith))).const_mul (((d : ℝ) - 1) / ((n : ℝ) * (d : ℝ) * C))
  have hev : (fun s ↦ (((d : ℝ) - 1) / ((n : ℝ) * (d : ℝ) * C)) *
      ((ssMatchedLambda d s C + 1) * ((d : ℝ) + s * (ssMatchedLambda d s C - 1)) /
        ssMatchedLambda d s C - C)) =ᶠ[𝓝 s₀] fun s ↦ ssMatchedRisk d n s C := by
    filter_upwards [Ioo_mem_nhds hs₀.1 hs₀.2] with s hs
    exact (ssMatchedRisk_eq_simple (by omega) hn
      (by linarith [hs.1]) (by linarith [hs.2]) hC).symm
  convert hscaled.congr_of_eventuallyEq hev.symm using 1
  rw [show ssMatchedLambda d s₀ C = lam from rfl]; dsimp [L']
  field_simp [hd0, hn0, hC.ne', hs₀_pos.ne', (sub_pos.mpr hs₀_lt).ne',
    (by linarith : lam ≠ 0), hdp]
  rw [ssBudgetDenPoly_def]; ring

/-- For $d \ge 3$, $n \ge 1$, $C > 0$, `ssMatchedRisk d n · C` is strictly increasing on
$[1, d - 1]$. -/
theorem ssMatchedRisk_strictMonoOn {d n : ℕ} (hd : 3 ≤ d) (hn : 1 ≤ n) {C : ℝ} (hC : 0 < C) :
    StrictMonoOn (fun s ↦ ssMatchedRisk d n s C) (Set.Icc 1 ((d : ℝ) - 1)) := by
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hcont_lam := continuousOn_ssMatchedLambda hd hC
  have hcont : ContinuousOn (fun s ↦ ssMatchedRisk d n s C) (Set.Icc 1 ((d : ℝ) - 1)) := by
    have heq : Set.EqOn (fun s ↦ ssMatchedRisk d n s C)
        (fun s ↦ (((d : ℝ) - 1) / ((n : ℝ) * (d : ℝ) * C)) *
          ((ssMatchedLambda d s C + 1) * ((d : ℝ) + s * (ssMatchedLambda d s C - 1)) /
            ssMatchedLambda d s C - C)) (Set.Icc 1 ((d : ℝ) - 1)) := fun s hs ↦
      ssMatchedRisk_eq_simple (by omega) hn (by linarith [hs.1]) (by linarith [hs.2]) hC
    refine ContinuousOn.congr (ContinuousOn.mul continuousOn_const
      (ContinuousOn.sub (ContinuousOn.div ((hcont_lam.add continuousOn_const).mul
        (continuousOn_const.add (continuousOn_id.mul (hcont_lam.sub continuousOn_const))))
        hcont_lam fun s hs ↦ ?_) continuousOn_const)) heq
    linarith [one_lt_ssMatchedLambda (s := s) (by omega : 2 ≤ d)
      (by linarith [hs.1]) (by linarith [hs.2]) hC]
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _) hcont
    (fun s hs ↦ (hasDerivAt_ssMatchedRisk hd hn hC
      (by rwa [interior_Icc] at hs)).hasDerivWithinAt)
    fun s hs ↦ ?_
  rw [interior_Icc] at hs
  have hs_pos : 0 < s := by linarith [hs.1]
  have hs_lt : s < (d : ℝ) := by linarith [hs.2]
  have hlam := one_lt_ssMatchedLambda (by omega : 2 ≤ d) hs_pos hs_lt hC
  have hdp := ssBudgetDenPoly_pos (by omega : 1 ≤ d) hs_pos.le hlam.le
  exact mul_pos (div_pos (by linarith) (mul_pos (Nat.cast_pos.mpr hn) hC))
    (div_pos (mul_pos (mul_pos (mul_pos (sub_pos.mpr hlam) (by linarith)) (by nlinarith))
      (by nlinarith [sq_nonneg (ssMatchedLambda d s C)]))
      (mul_pos (mul_pos (mul_pos (by linarith) hs_pos) (sub_pos.mpr hs_lt)) hdp))

/-- **Theorem 12.1**: for every $d \ge 2$,
$n \ge 1$, and $C > 0$, the matched-budget risk is strictly increasing in the integer subset size
$\mathfrak{R}_{d,1}(C) < \mathfrak{R}_{d,2}(C) < \cdots < \mathfrak{R}_{d,d-1}(C)$,
making GRR ($s = 1$) the unique matched-budget minimizer in the entire subset-selection family. -/
theorem theorem_ss_opt {d n : ℕ} (hd : 2 ≤ d) (hn : 1 ≤ n) {C : ℝ} (hC : 0 < C) :
    (∀ s₁ s₂ : ℕ, 1 ≤ s₁ → s₁ < s₂ → s₂ ≤ d - 1 →
      ssMatchedRisk d n (s₁ : ℝ) C < ssMatchedRisk d n (s₂ : ℝ) C) ∧
    (∀ s : ℕ, 1 ≤ s → s ≤ d - 1 → calibratedGRRRisk d n C ≤ ssMatchedRisk d n (s : ℝ) C) ∧
    (∀ s : ℕ, 1 ≤ s → s ≤ d - 1 →
      (ssMatchedRisk d n (s : ℝ) C = calibratedGRRRisk d n C ↔ s = 1)) := by
  have hcast_le : ∀ t : ℕ, t ≤ d - 1 → (t : ℝ) ≤ (d : ℝ) - 1 := fun t ht ↦ by
    rw [← Nat.cast_one, ← Nat.cast_sub (by omega : 1 ≤ d)]; exact_mod_cast ht
  have hmono : ∀ s₁ s₂ : ℕ, 1 ≤ s₁ → s₁ < s₂ → s₂ ≤ d - 1 →
      ssMatchedRisk d n (s₁ : ℝ) C < ssMatchedRisk d n (s₂ : ℝ) C := fun s₁ s₂ hs₁ hlt hs₂ ↦
    ssMatchedRisk_strictMonoOn (by omega) hn hC ⟨by exact_mod_cast hs₁, hcast_le s₁ (by omega)⟩
      ⟨by exact_mod_cast (by omega : 1 ≤ s₂), hcast_le s₂ hs₂⟩ (by exact_mod_cast hlt)
  have hcal := ssMatchedRisk_one_eq_calibratedGRRRisk hd hn hC
  refine ⟨hmono, fun s hs1 hsd ↦ ?_, fun s hs1 hsd ↦ ?_⟩
  · rcases eq_or_lt_of_le hs1 with rfl | hgt
    · rw [Nat.cast_one, hcal]
    · exact le_of_lt (by simpa [hcal] using hmono 1 s le_rfl hgt hsd)
  · refine ⟨fun heq ↦ by_contra fun hne ↦ ?_, fun h ↦ by subst h; rw [Nat.cast_one, hcal]⟩
    have hlt := hmono 1 s le_rfl (by omega) hsd; rw [Nat.cast_one, hcal] at hlt; linarith

end SubsetSelectionOpt

end Papers.arxiv_2603_18080
