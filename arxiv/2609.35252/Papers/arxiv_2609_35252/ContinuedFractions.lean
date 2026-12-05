module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Laniewski, K. Müller, "Weak Hall's
   conjecture, approximation gains, and continued fractions", arXiv:2609.35252,
   https://arxiv.org/abs/2609.35252. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_35252/README.md.
-/

public import PaperLib.NumberTheory.DiophantineApproximation.BadlyApproximable
public import Papers.arxiv_2609_35252.Solutions
public import TauCeti.NumberTheory.AbcConjecture

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Continued Fractions, Small Residuals, and Gain Asymptotics

Formalizes §5 and §6 of arXiv:2609.35252 (*Weak
Hall's conjecture, approximation gains, and continued fractions* by R. Laniewski and K. Müller)
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_35252.completeQuotient`,
  `Papers.arxiv_2609_35252.complete_quotient_error_eq`: the complete quotients $\alpha_n$ of
  a real number and the exact convergent error formula
  $|\xi - p_n/q_n| = 1 / (q_n^2 (\alpha_{n+1} + q_{n-1}/q_n))$.
* `Papers.arxiv_2609_35252.abs_sub_convergent_lt_one_div_partialQuotient_mul_sq`: strict upper
  bound $|\xi - p_n/q_n| < 1 / (a_{n+1} q_n^2)$ for irrational $\xi$.
* `Papers.arxiv_2609_35252.Solution.cfU`,
  `Papers.arxiv_2609_35252.Solution.abs_sqrt_sub_div_eq`: the auxiliary quantity
  $u = (y + x^{3/2})/x$ and residual identity $|\sqrt{x} - y/x| = |k| / (u x^2)$.
* `Papers.arxiv_2609_35252.Solution.prop_convergent`: primitive solutions with $|k| < u/2$
  satisfy $\sqrt{x} \notin \mathbb{Q}$ and $y/x = p_n/q_n$ for a convergent of $\sqrt{x}$.
* `Papers.arxiv_2609_35252.Solution.prop_quotient`: two-sided strict bounds
  $u / (a + 2) < |k| < u / a$ along convergent primitive solutions.
* `Papers.arxiv_2609_35252.Solution.cfU_sub_two_mul_sqrt_bound`,
  `Papers.arxiv_2609_35252.Solution.partialQuotient_gt_rpow_of_abs_k_lt`,
  `Papers.arxiv_2609_35252.Solution.abs_k_lt_three_mul_rpow_of_partialQuotient_ge`,
  `Papers.arxiv_2609_35252.weakHall_primitive_iff_partialQuotients`,
  `Papers.arxiv_2609_35252.weakHall_primitive_iff_convergents`: asymptotic estimates
  $u = 2\sqrt{x} + O(x^{-2})$, equivalence between weak Hall on primitive solutions and large
  partial quotients of $\sqrt{x}$, and the explicit example $5234^3 + 17 = 378661^2$
  (`Solution.sol_5234`).
* `Papers.arxiv_2609_35252.Solution.log_P_sub_three_log_x_add_log_partialQuotient_lt`,
  `Papers.arxiv_2609_35252.Solution.P_lt_three_mul_x_pow_three`,
  `Papers.arxiv_2609_35252.Solution.approxGain_ge_one_sub_const_div_log_x`, and the
  `TauCeti.AbcConjecture`-conditional limits `quality_le_one_add_of_abc`,
  `approxGain_tendsto_one_of_abc`, `quality_tendsto_one_of_abc`,
  `powerGain_tendsto_one_of_abc`, `log_partialQuotient_div_log_x_tendsto_zero_of_abc`.

## Source correspondence

* `arXiv:2609.35252` (`Laniewski_Muller_hall_approximation_gain_Sep28_2026`):
  * `\label{prop:convergent}`, `\label{eq:residual}` (§5): `Solution.cfU`,
    `Solution.abs_sqrt_sub_div_eq`, `Solution.not_isSquare_of_abs_k_lt`,
    `Solution.irrational_sqrt_of_abs_k_lt`, `Solution.prop_convergent`,
    `Solution.convergent_den_num_of_primitive`.
  * `\label{prop:quotient}`, `\label{eq:quotient-bounds}`
    (§5): `completeQuotient`, `complete_quotient_error_eq`,
    `abs_sub_convergent_lt_one_div_partialQuotient_mul_sq`, `Solution.prop_quotient`.
  * §5 asymptotics and numerical example: `Solution.abs_sqrt_sub_div_lt_inv_sq`,
    `Solution.cfU_sub_two_mul_sqrt_bound`, `Solution.cfU_tendsto_ratio_sqrt`,
    `Solution.partialQuotient_gt_rpow_of_abs_k_lt`,
    `Solution.abs_k_lt_three_mul_rpow_of_partialQuotient_ge`,
    `Solution.abs_k_lt_rpow_half_sub_half_of_partialQuotient_ge`,
    `weakHall_primitive_iff_partialQuotients`, `weakHall_primitive_iff_convergents`,
    `Solution.sol_5234`, `Solution.sol_5234_spec`.
  * `\label{sec:questions}`, `\label{q:gpa}` (§6):
    `Solution.log_P_sub_three_log_x_add_log_partialQuotient_lt`,
    `Solution.P_lt_three_mul_x_pow_three`, `Solution.approxGain_ge_one_sub_const_div_log_x`,
    `Solution.quality_le_one_add_of_abc`, `Solution.approxGain_tendsto_one_of_abc`,
    `Solution.quality_tendsto_one_of_abc`, `Solution.powerGain_tendsto_one_of_abc`,
    `Solution.log_partialQuotient_div_log_x_tendsto_zero_of_abc`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_35252

open GenContFract

/-! ### Complete quotients and the convergent error identity -/

/-- The $n$-th complete quotient $\alpha_n$ of a real number $\xi$ along its regular continued
fraction expansion, with $\alpha_0 = \xi$ and $\alpha_{n+1} = (\mathrm{fract}(\alpha_n))^{-1}$. -/
noncomputable def completeQuotient : ℝ → ℕ → ℝ
  | ξ, 0 => ξ
  | ξ, n + 1 => (Int.fract (completeQuotient ξ n))⁻¹

/-- Definitional equality for `completeQuotient` at index `0`. -/
@[simp]
theorem completeQuotient_zero (ξ : ℝ) : completeQuotient ξ 0 = ξ :=
  (rfl)

/-- Definitional recurrence for `completeQuotient` at index `n + 1`. -/
@[simp]
theorem completeQuotient_succ (ξ : ℝ) (n : ℕ) :
    completeQuotient ξ (n + 1) = (Int.fract (completeQuotient ξ n))⁻¹ :=
  (rfl)

/-- Every complete quotient of an irrational real number is irrational. -/
theorem irrational_completeQuotient {ξ : ℝ} (hξ : Irrational ξ) (n : ℕ) :
    Irrational (completeQuotient ξ n) := by
  induction n with
  | zero => exact hξ
  | succ n ih =>
    rw [completeQuotient_succ, Int.fract]
    exact (ih.sub_intCast _).inv

/-- For irrational $\xi$, the $n$-th entry of `GenContFract.IntFractPair.stream ξ` is
`GenContFract.IntFractPair.of (completeQuotient ξ n)`. -/
theorem stream_eq_some_completeQuotient {ξ : ℝ} (hξ : Irrational ξ) (n : ℕ) :
    IntFractPair.stream ξ n = some (IntFractPair.of (completeQuotient ξ n)) := by
  induction n with
  | zero => exact IntFractPair.stream_zero ξ
  | succ n ih =>
    have hirr := irrational_completeQuotient hξ n
    have hne : (IntFractPair.of (completeQuotient ξ n)).fr ≠ 0 := by
      simp only [IntFractPair.of, Int.fract, ne_eq, sub_eq_zero]
      exact hirr.ne_int _
    rw [IntFractPair.stream_succ_of_some ih hne]
    simp only [IntFractPair.of, completeQuotient_succ]

/-- For irrational $\xi$, every shifted complete quotient satisfies
`1 < completeQuotient ξ (n + 1)`. -/
theorem one_lt_completeQuotient_succ {ξ : ℝ} (hξ : Irrational ξ) (n : ℕ) :
    1 < completeQuotient ξ (n + 1) := by
  have hirr := irrational_completeQuotient hξ n
  have hfr_pos : 0 < Int.fract (completeQuotient ξ n) :=
    (Int.fract_nonneg _).lt_of_ne' (by rw [Int.fract, sub_ne_zero]; exact hirr.ne_int _)
  rw [completeQuotient_succ, one_lt_inv₀ hfr_pos]
  exact Int.fract_lt_one _

/-- For irrational $\xi$, `⌊completeQuotient ξ (n + 1)⌋ = (ξ.partialQuotient n : ℤ)`. -/
theorem floor_completeQuotient_succ_eq_partialQuotient {ξ : ℝ} (hξ : Irrational ξ) (n : ℕ) :
    ⌊completeQuotient ξ (n + 1)⌋ = (ξ.partialQuotient n : ℤ) := by
  have hstream := stream_eq_some_completeQuotient hξ (n + 1)
  have hs := GenContFract.get?_of_eq_some_of_succ_get?_intFractPair_stream hstream
  have hpd := GenContFract.partDen_eq_s_b hs
  have hcast := Real.cast_partialQuotient_of_not_terminatedAt (hξ.not_of_terminatedAt n)
  rw [hpd, Option.getD_some] at hcast
  simp only [IntFractPair.of] at hcast
  exact_mod_cast hcast.symm

/-- For irrational $\xi$, the $(n+1)$-st complete quotient strictly lies between $a_{n+1}$ and
$a_{n+1} + 1$. -/
theorem partialQuotient_lt_completeQuotient_succ_lt {ξ : ℝ} (hξ : Irrational ξ) (n : ℕ) :
    (ξ.partialQuotient n : ℝ) < completeQuotient ξ (n + 1) ∧
      completeQuotient ξ (n + 1) < (ξ.partialQuotient n : ℝ) + 1 := by
  have hfl : (ξ.partialQuotient n : ℝ) = (⌊completeQuotient ξ (n + 1)⌋ : ℝ) := by
    exact_mod_cast (floor_completeQuotient_succ_eq_partialQuotient hξ n).symm
  rw [hfl]
  exact ⟨(Int.floor_le _).lt_of_ne ((irrational_completeQuotient hξ (n + 1)).ne_int _).symm,
    Int.lt_floor_add_one _⟩

/-- **Complete-quotient error identity**: for irrational
$\xi$ and any $n \in \mathbb{N}$,
$$|\xi - p_n/q_n| = \frac{1}{q_n^2 (\alpha_{n+1} + q_{n-1}/q_n)},$$
with the standard convention $q_{-1} = 0$ at $n = 0$. -/
theorem complete_quotient_error_eq {ξ : ℝ} (hξ : Irrational ξ) (n : ℕ) :
    |ξ - ξ.convergent n| =
      1 / (((ξ.convergent n).den : ℝ) ^ 2 *
        (completeQuotient ξ (n + 1) +
          (if n = 0 then (0 : ℝ) else ((ξ.convergent (n - 1)).den : ℝ)) /
            ((ξ.convergent n).den : ℝ))) := by
  have hstream := stream_eq_some_completeQuotient hξ n
  have hsub := GenContFract.sub_convs_eq hstream
  dsimp only at hsub
  have hfr_ne : (IntFractPair.of (completeQuotient ξ n)).fr ≠ 0 := by
    simp only [IntFractPair.of, Int.fract, ne_eq, sub_eq_zero]
    exact (irrational_completeQuotient hξ n).ne_int _
  rw [ite_eq_right hfr_ne, Real.convs_eq_convergent] at hsub
  have hB : ((GenContFract.of ξ).contsAux (n + 1)).b = ((ξ.convergent n).den : ℝ) := by
    rw [← GenContFract.nth_cont_eq_succ_nth_contAux, ← GenContFract.den_eq_conts_b,
      ← Real.den_convergent]
  have hpB : ((GenContFract.of ξ).contsAux n).b =
      if n = 0 then (0 : ℝ) else ((ξ.convergent (n - 1)).den : ℝ) := by
    cases n with
    | zero => simp [GenContFract.zeroth_contAux_eq_one_zero]
    | succ m =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      rw [← GenContFract.nth_cont_eq_succ_nth_contAux, ← GenContFract.den_eq_conts_b,
        ← Real.den_convergent]
  have hfr_inv : (IntFractPair.of (completeQuotient ξ n)).fr⁻¹ = completeQuotient ξ (n + 1) := by
    simp only [IntFractPair.of, completeQuotient_succ]
  rw [hB, hpB, hfr_inv] at hsub
  have hq_pos : (0 : ℝ) < ((ξ.convergent n).den : ℝ) := by exact_mod_cast (ξ.convergent n).pos
  have ha_pos : (0 : ℝ) < completeQuotient ξ (n + 1) :=
    zero_lt_one.trans (one_lt_completeQuotient_succ hξ n)
  have hprev_nonneg :
      (0 : ℝ) ≤ if n = 0 then (0 : ℝ) else ((ξ.convergent (n - 1)).den : ℝ) := by
    split_ifs <;> positivity
  have hden_pos :
      0 < ((ξ.convergent n).den : ℝ) *
        (completeQuotient ξ (n + 1) * ((ξ.convergent n).den : ℝ) +
          if n = 0 then (0 : ℝ) else ((ξ.convergent (n - 1)).den : ℝ)) := by
    positivity
  rw [hsub, abs_div, abs_neg_one_pow, abs_of_pos hden_pos]
  congr 1
  field_simp

/-- The ratio $q_{n-1} / q_n$ (with $q_{-1} = 0$) satisfies $0 \le q_{n-1} / q_n \le 1$. -/
theorem prev_den_div_den_mem_Icc (ξ : ℝ) (n : ℕ) :
    0 ≤ (if n = 0 then (0 : ℝ) else ((ξ.convergent (n - 1)).den : ℝ)) /
        ((ξ.convergent n).den : ℝ) ∧
      (if n = 0 then (0 : ℝ) else ((ξ.convergent (n - 1)).den : ℝ)) /
        ((ξ.convergent n).den : ℝ) ≤ 1 := by
  have hq_pos : (0 : ℝ) < ((ξ.convergent n).den : ℝ) := by exact_mod_cast (ξ.convergent n).pos
  cases n with
  | zero => simp
  | succ m =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    have hm_le : ((ξ.convergent m).den : ℝ) ≤ ((ξ.convergent (m + 1)).den : ℝ) := by
      exact_mod_cast Real.monotone_den_convergent ξ m.le_succ
    exact ⟨div_nonneg (Nat.cast_nonneg _) hq_pos.le, (div_le_one hq_pos).2 hm_le⟩

/-- **Strict convergent upper bound** for irrational $\xi$:
$$|\xi - p_n/q_n| < \frac{1}{a_{n+1} q_n^2}.$$ -/
theorem abs_sub_convergent_lt_one_div_partialQuotient_mul_sq {ξ : ℝ} (hξ : Irrational ξ) (n : ℕ) :
    |ξ - ξ.convergent n| <
      1 / ((ξ.partialQuotient n : ℝ) * ((ξ.convergent n).den : ℝ) ^ 2) := by
  rw [complete_quotient_error_eq hξ n]
  have ha_pos : (0 : ℝ) < (ξ.partialQuotient n : ℝ) := by
    exact_mod_cast hξ.one_le_partialQuotient n
  have hq_pos : (0 : ℝ) < ((ξ.convergent n).den : ℝ) := by exact_mod_cast (ξ.convergent n).pos
  have ha_lt := (partialQuotient_lt_completeQuotient_succ_lt hξ n).1
  have hprev := (prev_den_div_den_mem_Icc ξ n).1
  have hden_lt :
      (ξ.partialQuotient n : ℝ) * ((ξ.convergent n).den : ℝ) ^ 2 <
        ((ξ.convergent n).den : ℝ) ^ 2 *
          (completeQuotient ξ (n + 1) +
            (if n = 0 then (0 : ℝ) else ((ξ.convergent (n - 1)).den : ℝ)) /
              ((ξ.convergent n).den : ℝ)) := by
    rw [mul_comm (ξ.partialQuotient n : ℝ)]
    exact mul_lt_mul_of_pos_left (by linarith) (sq_pos_of_pos hq_pos)
  exact one_div_lt_one_div_of_lt (by positivity) hden_lt

/-- For irrational $\xi$, the convergent denominators `(ξ.convergent (n + 1)).den` are strictly
increasing in `n`. -/
theorem strictMono_den_convergent_succ {ξ : ℝ} (hξ : Irrational ξ) :
    StrictMono fun n : ℕ ↦ (ξ.convergent (n + 1)).den := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  obtain ⟨gp, hs⟩ := Option.ne_none_iff_exists'.1 (hξ.not_of_terminatedAt (n + 1))
  have ha : gp.a = 1 := (GenContFract.of_partNum_eq_one_and_exists_int_partDen_eq hs).1
  have hb : (1 : ℝ) ≤ gp.b :=
    GenContFract.of_one_le_get?_partDen (GenContFract.partDen_eq_s_b hs)
  have hrec := congrArg GenContFract.Pair.b
    (GenContFract.contsAux_recurrence (g := GenContFract.of ξ) hs rfl rfl)
  have hden : ∀ k : ℕ, ((GenContFract.of ξ).contsAux (k + 1)).b = ((ξ.convergent k).den : ℝ) :=
    fun k ↦ by
      rw [← GenContFract.nth_cont_eq_succ_nth_contAux, ← GenContFract.den_eq_conts_b,
        ← Real.den_convergent]
  have hrecR : ((ξ.convergent (n + 2)).den : ℝ) =
      gp.b * ((ξ.convergent (n + 1)).den : ℝ) + ((ξ.convergent n).den : ℝ) := by
    rw [← hden (n + 2), ← hden (n + 1), ← hden n]
    simpa [GenContFract.nextDen, ha] using hrec
  have hq0 : (1 : ℝ) ≤ ((ξ.convergent n).den : ℝ) := by exact_mod_cast (ξ.convergent n).pos
  have hq1 : (0 : ℝ) < ((ξ.convergent (n + 1)).den : ℝ) := by
    exact_mod_cast (ξ.convergent (n + 1)).pos
  have hmul : ((ξ.convergent (n + 1)).den : ℝ) ≤ gp.b * ((ξ.convergent (n + 1)).den : ℝ) :=
    le_mul_of_one_le_left hq1.le hb
  exact_mod_cast (by linarith : ((ξ.convergent (n + 1)).den : ℝ) < ((ξ.convergent (n + 2)).den : ℝ))

namespace Solution

/-! ### The auxiliary quantity `cfU` and the residual identity -/

/-- The auxiliary continued-fraction quantity $u = (y + x^{3/2}) / x$ associated to a solution
$(x, y, k)$. -/
noncomputable def cfU (s : Solution) : ℝ :=
  ((s.y : ℝ) + Real.sqrt (s.x : ℝ) ^ 3) / (s.x : ℝ)

/-- Definitional unfolding of `Solution.cfU`. -/
theorem cfU_def (s : Solution) :
    s.cfU = ((s.y : ℝ) + Real.sqrt (s.x : ℝ) ^ 3) / (s.x : ℝ) :=
  (rfl)

private lemma sqrt_pow_three_eq (s : Solution) :
    Real.sqrt (s.x : ℝ) ^ 3 = (s.x : ℝ) * Real.sqrt (s.x : ℝ) := by
  have hx0 : (0 : ℝ) ≤ (s.x : ℝ) := by exact_mod_cast s.x_pos.le
  rw [pow_succ, Real.sq_sqrt hx0]

/-- Formula $u = y/x + \sqrt{x}$. -/
theorem cfU_eq_div_add_sqrt (s : Solution) :
    s.cfU = (s.y : ℝ) / (s.x : ℝ) + Real.sqrt (s.x : ℝ) := by
  have hx : (s.x : ℝ) ≠ 0 := by exact_mod_cast s.x_pos.ne'
  rw [cfU_def, sqrt_pow_three_eq, add_div, mul_div_cancel_left₀ _ hx]

/-- Real-power formula $u = (y + x^{3/2}) / x$. -/
theorem cfU_eq_add_rpow (s : Solution) :
    s.cfU = ((s.y : ℝ) + (s.x : ℝ) ^ (3 / 2 : ℝ)) / (s.x : ℝ) := by
  have hx : (0 : ℝ) < (s.x : ℝ) := by exact_mod_cast s.x_pos
  have hrpow : (s.x : ℝ) ^ (3 / 2 : ℝ) = Real.sqrt (s.x : ℝ) ^ 3 := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hx, Real.rpow_one,
      ← Real.sqrt_eq_rpow, sqrt_pow_three_eq]
  rw [cfU_def, hrpow]

/-- Strict positivity `0 < s.cfU`. -/
theorem cfU_pos (s : Solution) : 0 < s.cfU := by
  rw [cfU_eq_div_add_sqrt]
  have hx : (0 : ℝ) < (s.x : ℝ) := by exact_mod_cast s.x_pos
  have hy : (0 : ℝ) < (s.y : ℝ) := by exact_mod_cast s.y_pos
  exact add_pos_of_pos_of_nonneg (div_pos hy hx) (Real.sqrt_nonneg _)

/-- Strict lower bound `Real.sqrt (s.x : ℝ) < s.cfU`. -/
theorem sqrt_lt_cfU (s : Solution) : Real.sqrt (s.x : ℝ) < s.cfU := by
  rw [cfU_eq_div_add_sqrt]
  have hx : (0 : ℝ) < (s.x : ℝ) := by exact_mod_cast s.x_pos
  have hy : (0 : ℝ) < (s.y : ℝ) := by exact_mod_cast s.y_pos
  linarith [div_pos hy hx]

/-- Identity $u - 2\sqrt{x} = y/x - \sqrt{x}$. -/
theorem cfU_sub_two_mul_sqrt_eq (s : Solution) :
    s.cfU - 2 * Real.sqrt (s.x : ℝ) = (s.y : ℝ) / (s.x : ℝ) - Real.sqrt (s.x : ℝ) := by
  rw [cfU_eq_div_add_sqrt]
  ring

/-- **Residual identity**:
$$|\sqrt{x} - y/x| = \frac{|k|}{u x^2}.$$ -/
theorem abs_sqrt_sub_div_eq (s : Solution) :
    |Real.sqrt (s.x : ℝ) - (s.y : ℝ) / (s.x : ℝ)| =
      ((|s.k| : ℤ) : ℝ) / (s.cfU * (s.x : ℝ) ^ 2) := by
  have hx : (0 : ℝ) < (s.x : ℝ) := by exact_mod_cast s.x_pos
  have hy : (0 : ℝ) < (s.y : ℝ) := by exact_mod_cast s.y_pos
  have hsum_pos : (0 : ℝ) < (s.y : ℝ) + Real.sqrt (s.x : ℝ) ^ 3 := by positivity
  have hdiff :
      Real.sqrt (s.x : ℝ) - (s.y : ℝ) / (s.x : ℝ) =
        (Real.sqrt (s.x : ℝ) ^ 3 - (s.y : ℝ)) / (s.x : ℝ) := by
    rw [sqrt_pow_three_eq]; field_simp
  have hk_real : (s.k : ℝ) = (s.y : ℝ) ^ 2 - (s.x : ℝ) ^ 3 := by
    exact_mod_cast (by linarith [s.eq] : s.k = s.y ^ 2 - s.x ^ 3)
  have hprod :
      (Real.sqrt (s.x : ℝ) ^ 3 - (s.y : ℝ)) * ((s.y : ℝ) + Real.sqrt (s.x : ℝ) ^ 3) =
        -(s.k : ℝ) := by
    have hsq : Real.sqrt (s.x : ℝ) ^ 2 = (s.x : ℝ) := Real.sq_sqrt hx.le
    calc
      (Real.sqrt (s.x : ℝ) ^ 3 - (s.y : ℝ)) * ((s.y : ℝ) + Real.sqrt (s.x : ℝ) ^ 3)
          = (Real.sqrt (s.x : ℝ) ^ 2) ^ 3 - (s.y : ℝ) ^ 2 := by ring
      _ = (s.x : ℝ) ^ 3 - (s.y : ℝ) ^ 2 := by rw [hsq]
      _ = -(s.k : ℝ) := by linarith [hk_real]
  have habs_eq :
      |Real.sqrt (s.x : ℝ) ^ 3 - (s.y : ℝ)| * ((s.y : ℝ) + Real.sqrt (s.x : ℝ) ^ 3) =
        ((|s.k| : ℤ) : ℝ) := by
    rw [← abs_of_pos hsum_pos, ← abs_mul, hprod, abs_neg, Int.cast_abs]
  have hdenom : s.cfU * (s.x : ℝ) ^ 2 = ((s.y : ℝ) + Real.sqrt (s.x : ℝ) ^ 3) * (s.x : ℝ) := by
    rw [cfU_def]; field_simp
  rw [hdiff, abs_div, abs_of_pos hx, hdenom]
  field_simp
  linarith [habs_eq]

/-! ### Reduced-fraction, non-squareness, and convergent propositions -/

/-- For a primitive solution, the reduced denominator of `(s.y : ℚ) / s.x` is `s.x.natAbs`. -/
theorem rat_den_of_isPrimitive {s : Solution} (hs : s.IsPrimitive) :
    ((s.y : ℚ) / (s.x : ℚ)).den = s.x.natAbs := by
  have hcop : Nat.Coprime s.y.natAbs s.x.natAbs :=
    (Int.isCoprime_iff_nat_coprime.1 hs.isCoprime_xy).symm
  have hden : (((s.y : ℚ) / (s.x : ℚ)).den : ℤ) = s.x := Rat.den_div_eq_of_coprime s.x_pos hcop
  have := s.hx
  omega

/-- For a primitive solution, the reduced numerator of `(s.y : ℚ) / s.x` is `s.y`. -/
theorem rat_num_of_isPrimitive {s : Solution} (hs : s.IsPrimitive) :
    ((s.y : ℚ) / (s.x : ℚ)).num = s.y := by
  have hcop : Nat.Coprime s.y.natAbs s.x.natAbs :=
    (Int.isCoprime_iff_nat_coprime.1 hs.isCoprime_xy).symm
  exact Rat.num_div_eq_of_coprime s.x_pos hcop

/-- For a convergent primitive solution, the convergent's reduced denominator and numerator are
`s.x.natAbs` and `s.y`. -/
theorem convergent_den_num_of_primitive {s : Solution} (hs : s.IsPrimitive) {n : ℕ}
    (hn : (s.y : ℚ) / (s.x : ℚ) = Real.convergent (Real.sqrt (s.x : ℝ)) n) :
    (Real.convergent (Real.sqrt (s.x : ℝ)) n).den = s.x.natAbs ∧
      (Real.convergent (Real.sqrt (s.x : ℝ)) n).num = s.y := by
  rw [← hn]
  exact ⟨rat_den_of_isPrimitive hs, rat_num_of_isPrimitive hs⟩

/-- Real cast of the convergent denominator for a convergent primitive solution. -/
theorem convergent_den_real_of_primitive {s : Solution} (hs : s.IsPrimitive) {n : ℕ}
    (hn : (s.y : ℚ) / (s.x : ℚ) = Real.convergent (Real.sqrt (s.x : ℝ)) n) :
    ((Real.convergent (Real.sqrt (s.x : ℝ)) n).den : ℝ) = (s.x : ℝ) := by
  rw [(convergent_den_num_of_primitive hs hn).1, ← Int.cast_natCast (R := ℝ),
    Int.natAbs_of_nonneg s.x_pos.le]

/-- If `((|s.k| : ℤ) : ℝ) < s.cfU / 2`, then `s.x` cannot be a perfect square. -/
theorem not_isSquare_of_abs_k_lt {s : Solution}
    (hk : ((|s.k| : ℤ) : ℝ) < s.cfU / 2) : ¬ IsSquare s.x := by
  rintro ⟨m, hm⟩
  have hx_sq : s.x = |m| ^ 2 := by rw [hm, ← sq, sq_abs]
  have hsqrt : Real.sqrt (s.x : ℝ) = ((|m| : ℤ) : ℝ) := by
    have hx_real : (s.x : ℝ) = ((|m| : ℤ) : ℝ) ^ 2 := by exact_mod_cast hx_sq
    rw [hx_real, Real.sqrt_sq (by exact_mod_cast abs_nonneg m)]
  have hne : |m| * s.x - s.y ≠ 0 := by
    intro h0
    have hy_eq : s.y = |m| * s.x := by linarith
    have heq := s.eq
    rw [hy_eq, mul_pow, show (|m| ^ 2 : ℤ) = s.x from hx_sq.symm] at heq
    exact s.hk (by linarith)
  have hx_pos : (0 : ℝ) < (s.x : ℝ) := by exact_mod_cast s.x_pos
  have hlow : 1 / (s.x : ℝ) ≤ |Real.sqrt (s.x : ℝ) - (s.y : ℝ) / (s.x : ℝ)| := by
    rw [hsqrt, show ((|m| : ℤ) : ℝ) - (s.y : ℝ) / (s.x : ℝ) =
      (((|m| : ℤ) : ℝ) * (s.x : ℝ) - (s.y : ℝ)) / (s.x : ℝ) by field_simp,
      abs_div, abs_of_pos hx_pos]
    exact div_le_div_of_nonneg_right (by exact_mod_cast Int.one_le_abs hne) hx_pos.le
  have hup : |Real.sqrt (s.x : ℝ) - (s.y : ℝ) / (s.x : ℝ)| < 1 / (2 * (s.x : ℝ) ^ 2) := by
    rw [abs_sqrt_sub_div_eq]
    have hu : 0 < s.cfU := s.cfU_pos
    calc
      ((|s.k| : ℤ) : ℝ) / (s.cfU * (s.x : ℝ) ^ 2)
          < (s.cfU / 2) / (s.cfU * (s.x : ℝ) ^ 2) := div_lt_div_of_pos_right hk (by positivity)
      _ = 1 / (2 * (s.x : ℝ) ^ 2) := by field_simp
  have hx1 : (1 : ℝ) ≤ (s.x : ℝ) := by exact_mod_cast s.hx
  have h12 : 1 / (2 * (s.x : ℝ) ^ 2) ≤ 1 / (s.x : ℝ) :=
    one_div_le_one_div_of_le hx_pos (by nlinarith)
  linarith

/-- If `((|s.k| : ℤ) : ℝ) < s.cfU / 2`, then `Real.sqrt (s.x : ℝ)` is irrational. -/
theorem irrational_sqrt_of_abs_k_lt {s : Solution}
    (hk : ((|s.k| : ℤ) : ℝ) < s.cfU / 2) : Irrational (Real.sqrt (s.x : ℝ)) :=
  (irrational_sqrt_intCast_iff_of_nonneg s.x_pos.le).2 (not_isSquare_of_abs_k_lt hk)

/-- If `(s.y : ℚ) / (s.x : ℚ)` is a convergent of `Real.sqrt (s.x : ℝ)`, then `s.x` cannot be a
perfect square. -/
theorem not_isSquare_of_convergent (s : Solution) {n : ℕ}
    (hn : (s.y : ℚ) / (s.x : ℚ) = Real.convergent (Real.sqrt (s.x : ℝ)) n) :
    ¬ IsSquare s.x := by
  rintro ⟨m, hm⟩
  have hx_sq : s.x = |m| ^ 2 := by rw [hm, ← sq, sq_abs]
  have hsqrt : Real.sqrt (s.x : ℝ) = ((|m| : ℤ) : ℝ) := by
    have hx_real : (s.x : ℝ) = ((|m| : ℤ) : ℝ) ^ 2 := by exact_mod_cast hx_sq
    rw [hx_real, Real.sqrt_sq (by exact_mod_cast abs_nonneg m)]
  rw [hsqrt, Real.convergent_of_int] at hn
  have hy_eq : s.y = |m| * s.x := by
    exact_mod_cast (div_eq_iff (by exact_mod_cast s.x_pos.ne' : (s.x : ℚ) ≠ 0)).1 hn
  have heq := s.eq
  rw [hy_eq, mul_pow, show (|m| ^ 2 : ℤ) = s.x from hx_sq.symm] at heq
  exact s.hk (by linarith)

/-- Whenever `(s.y : ℚ) / (s.x : ℚ)` is a convergent of `Real.sqrt (s.x : ℝ)`, `Real.sqrt (s.x : ℝ)`
is irrational. -/
theorem irrational_sqrt_of_convergent (s : Solution) {n : ℕ}
    (hn : (s.y : ℚ) / (s.x : ℚ) = Real.convergent (Real.sqrt (s.x : ℝ)) n) :
    Irrational (Real.sqrt (s.x : ℝ)) :=
  (irrational_sqrt_intCast_iff_of_nonneg s.x_pos.le).2 (not_isSquare_of_convergent s hn)

/-- Every convergent solution satisfies `2 ≤ s.x` (since `x = 1` is a square). -/
theorem two_le_x_of_convergent (s : Solution) {n : ℕ}
    (hn : (s.y : ℚ) / (s.x : ℚ) = Real.convergent (Real.sqrt (s.x : ℝ)) n) :
    2 ≤ s.x := by
  have hns := not_isSquare_of_convergent s hn
  have hne1 : s.x ≠ 1 := fun h1 ↦ hns ⟨1, by omega⟩
  have := s.hx
  omega

/-- The convergent index `n` realising `(s.y : ℚ) / s.x` for a primitive solution is unique. -/
theorem convergent_index_unique {s : Solution} (hs : s.IsPrimitive) {m n : ℕ}
    (hm : (s.y : ℚ) / (s.x : ℚ) = Real.convergent (Real.sqrt (s.x : ℝ)) m)
    (hn : (s.y : ℚ) / (s.x : ℚ) = Real.convergent (Real.sqrt (s.x : ℝ)) n) :
    m = n := by
  have hirr := irrational_sqrt_of_convergent s hm
  have hden_m := (convergent_den_num_of_primitive hs hm).1
  have hden_n := (convergent_den_num_of_primitive hs hn).1
  have hx2 : 2 ≤ s.x := two_le_x_of_convergent s hm
  have hnz : ∀ k : ℕ, (Real.convergent (Real.sqrt (s.x : ℝ)) k).den = s.x.natAbs → k ≠ 0 := by
    rintro k hk rfl
    rw [Real.convergent_zero, Rat.den_intCast] at hk
    omega
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (hnz m hden_m)
  obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (hnz n hden_n)
  have heq : (Real.convergent (Real.sqrt (s.x : ℝ)) (m' + 1)).den =
      (Real.convergent (Real.sqrt (s.x : ℝ)) (n' + 1)).den := by rw [hden_m, hden_n]
  exact congrArg Nat.succ ((strictMono_den_convergent_succ hirr).injective heq)

/-- **Legendre convergent criterion for Mordell solutions**: for a
primitive solution $(x, y, k)$ with $u = (y + x^{3/2})/x$, if $|k| < u/2$, then $y/x$ is a
convergent of the regular continued fraction of $\sqrt{x}$. -/
theorem prop_convergent {s : Solution} (hs : s.IsPrimitive)
    (hk : ((|s.k| : ℤ) : ℝ) < s.cfU / 2) :
    ∃ n : ℕ, (s.y : ℚ) / (s.x : ℚ) = Real.convergent (Real.sqrt (s.x : ℝ)) n := by
  refine Real.exists_rat_eq_convergent ?_
  have hx : (0 : ℝ) < (s.x : ℝ) := by exact_mod_cast s.x_pos
  have hu : 0 < s.cfU := s.cfU_pos
  have hden : (((s.y : ℚ) / (s.x : ℚ)).den : ℝ) = (s.x : ℝ) := by
    rw [rat_den_of_isPrimitive hs, ← Int.cast_natCast (R := ℝ), Int.natAbs_of_nonneg s.x_pos.le]
  rw [hden, Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast, abs_sqrt_sub_div_eq]
  calc
    ((|s.k| : ℤ) : ℝ) / (s.cfU * (s.x : ℝ) ^ 2)
        < (s.cfU / 2) / (s.cfU * (s.x : ℝ) ^ 2) := div_lt_div_of_pos_right hk (by positivity)
    _ = 1 / (2 * (s.x : ℝ) ^ 2) := by field_simp

/-- **Two-sided partial-quotient bounds**:
for a primitive solution $(x, y, k)$ with $y/x = p_n / q_n$ a convergent of $\sqrt{x}$ and next
partial quotient $a = a_{n+1}(\sqrt{x})$,
$$\frac{u}{a + 2} < |k| < \frac{u}{a}.$$ -/
theorem prop_quotient {s : Solution} (hs : s.IsPrimitive) {n : ℕ}
    (hn : (s.y : ℚ) / (s.x : ℚ) = Real.convergent (Real.sqrt (s.x : ℝ)) n) :
    s.cfU / (((Real.sqrt (s.x : ℝ)).partialQuotient n : ℝ) + 2) < ((|s.k| : ℤ) : ℝ) ∧
      ((|s.k| : ℤ) : ℝ) < s.cfU / ((Real.sqrt (s.x : ℝ)).partialQuotient n : ℝ) := by
  have hirr := irrational_sqrt_of_convergent s hn
  have hden := convergent_den_real_of_primitive hs hn
  have hlo := hirr.one_div_partialQuotient_add_two_mul_sq_lt_abs_sub_convergent n
  have hhi := abs_sub_convergent_lt_one_div_partialQuotient_mul_sq hirr n
  have hcast :
      ((Real.convergent (Real.sqrt (s.x : ℝ)) n : ℚ) : ℝ) = (s.y : ℝ) / (s.x : ℝ) := by
    rw [← hn, Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast]
  rw [hden, hcast, abs_sqrt_sub_div_eq] at hlo hhi
  have hx : (0 : ℝ) < (s.x : ℝ) := by exact_mod_cast s.x_pos
  have hu : 0 < s.cfU := s.cfU_pos
  have hux2 : 0 < s.cfU * (s.x : ℝ) ^ 2 := by positivity
  have ha_pos : (0 : ℝ) < ((Real.sqrt (s.x : ℝ)).partialQuotient n : ℝ) := by
    exact_mod_cast hirr.one_le_partialQuotient n
  refine ⟨?_, ?_⟩
  · have hmul := mul_lt_mul_of_pos_right hlo hux2
    rw [div_mul_cancel₀ _ hux2.ne'] at hmul
    refine lt_of_eq_of_lt ?_ hmul
    field_simp
  · have hmul := mul_lt_mul_of_pos_right hhi hux2
    rw [div_mul_cancel₀ _ hux2.ne'] at hmul
    refine lt_of_lt_of_eq hmul ?_
    field_simp

/-! ### Asymptotics and weak Hall equivalence for primitive solutions -/

/-- Along convergent primitive solutions, $|\sqrt{x} - y/x| < x^{-2}$. -/
theorem abs_sqrt_sub_div_lt_inv_sq {s : Solution} (hs : s.IsPrimitive) {n : ℕ}
    (hn : (s.y : ℚ) / (s.x : ℚ) = Real.convergent (Real.sqrt (s.x : ℝ)) n) :
    |Real.sqrt (s.x : ℝ) - (s.y : ℝ) / (s.x : ℝ)| < (s.x : ℝ) ^ (-2 : ℤ) := by
  have hirr := irrational_sqrt_of_convergent s hn
  have hden := convergent_den_real_of_primitive hs hn
  have hhi := abs_sub_convergent_lt_one_div_partialQuotient_mul_sq hirr n
  have hcast :
      ((Real.convergent (Real.sqrt (s.x : ℝ)) n : ℚ) : ℝ) = (s.y : ℝ) / (s.x : ℝ) := by
    rw [← hn, Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast]
  rw [hden, hcast] at hhi
  have ha1 : (1 : ℝ) ≤ ((Real.sqrt (s.x : ℝ)).partialQuotient n : ℝ) := by
    exact_mod_cast hirr.one_le_partialQuotient n
  have hx : (0 : ℝ) < (s.x : ℝ) := by exact_mod_cast s.x_pos
  have hle :
      1 / (((Real.sqrt (s.x : ℝ)).partialQuotient n : ℝ) * (s.x : ℝ) ^ 2) ≤
        1 / (s.x : ℝ) ^ 2 :=
    one_div_le_one_div_of_le (sq_pos_of_pos hx) (le_mul_of_one_le_left (sq_nonneg _) ha1)
  refine (hhi.trans_le hle).trans_eq ?_
  rw [zpow_neg, zpow_two, ← sq, one_div]

/-- Along convergent primitive solutions, $|u - 2\sqrt{x}| < x^{-2}$, giving
$u = 2\sqrt{x} + O(x^{-2})$. -/
theorem cfU_sub_two_mul_sqrt_bound {s : Solution} (hs : s.IsPrimitive) {n : ℕ}
    (hn : (s.y : ℚ) / (s.x : ℚ) = Real.convergent (Real.sqrt (s.x : ℝ)) n) :
    |s.cfU - 2 * Real.sqrt (s.x : ℝ)| < (s.x : ℝ) ^ (-2 : ℤ) := by
  rw [cfU_sub_two_mul_sqrt_eq, abs_sub_comm]
  exact abs_sqrt_sub_div_lt_inv_sq hs hn

/-- Two-sided bounds `(3/2) * √x < s.cfU < (5/2) * √x` along convergent primitive solutions. -/
theorem cfU_bounds_of_convergent {s : Solution} (hs : s.IsPrimitive) {n : ℕ}
    (hn : (s.y : ℚ) / (s.x : ℚ) = Real.convergent (Real.sqrt (s.x : ℝ)) n) :
    (3 / 2 : ℝ) * Real.sqrt (s.x : ℝ) < s.cfU ∧
      s.cfU < (5 / 2 : ℝ) * Real.sqrt (s.x : ℝ) := by
  have hx2 : (2 : ℝ) ≤ (s.x : ℝ) := by exact_mod_cast two_le_x_of_convergent s hn
  have hbd := cfU_sub_two_mul_sqrt_bound hs hn
  rw [zpow_neg, zpow_two, ← sq] at hbd
  have hinv_le : ((s.x : ℝ) ^ 2)⁻¹ ≤ (1 / 4 : ℝ) := by
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    nlinarith
  have hsqrt2 : (1 / 2 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hquarter : (1 / 4 : ℝ) < (1 / 2 : ℝ) * Real.sqrt (s.x : ℝ) := by
    linarith [Real.sqrt_le_sqrt hx2]
  have hlt := abs_lt.1 (hbd.trans_le hinv_le)
  constructor <;> linarith

/-- Relative error estimate `|u / (2√x) - 1| < 1 / (2 x^2)` along convergent primitive
solutions. -/
theorem cfU_div_two_sqrt_sub_one_bound {s : Solution} (hs : s.IsPrimitive) {n : ℕ}
    (hn : (s.y : ℚ) / (s.x : ℚ) = Real.convergent (Real.sqrt (s.x : ℝ)) n) :
    |s.cfU / (2 * Real.sqrt (s.x : ℝ)) - 1| < 1 / (2 * (s.x : ℝ) ^ 2) := by
  have hx1 : (1 : ℝ) ≤ Real.sqrt (s.x : ℝ) :=
    Real.one_le_sqrt.mpr (by exact_mod_cast s.hx)
  have hsqrt_pos : 0 < Real.sqrt (s.x : ℝ) := by linarith
  have hbd := cfU_sub_two_mul_sqrt_bound hs hn
  rw [zpow_neg, zpow_two, ← sq] at hbd
  have hdiv :
      |s.cfU / (2 * Real.sqrt (s.x : ℝ)) - 1| =
        |s.cfU - 2 * Real.sqrt (s.x : ℝ)| / (2 * Real.sqrt (s.x : ℝ)) := by
    rw [show s.cfU / (2 * Real.sqrt (s.x : ℝ)) - 1 =
      (s.cfU - 2 * Real.sqrt (s.x : ℝ)) / (2 * Real.sqrt (s.x : ℝ)) by field_simp,
      abs_div, abs_of_pos (by positivity : 0 < 2 * Real.sqrt (s.x : ℝ))]
  rw [hdiv]
  calc
    |s.cfU - 2 * Real.sqrt (s.x : ℝ)| / (2 * Real.sqrt (s.x : ℝ))
        < ((s.x : ℝ) ^ 2)⁻¹ / (2 * Real.sqrt (s.x : ℝ)) :=
      div_lt_div_of_pos_right hbd (by positivity)
    _ ≤ ((s.x : ℝ) ^ 2)⁻¹ / 2 :=
      div_le_div_of_nonneg_left (by positivity) zero_lt_two (by linarith)
    _ = 1 / (2 * (s.x : ℝ) ^ 2) := by ring

/-- As `x → ∞` along convergent primitive solutions, `u / (2√x) → 1`. -/
theorem cfU_tendsto_ratio_sqrt :
    ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℝ, ∀ s : Solution, s.IsPrimitive →
      (∃ n : ℕ, (s.y : ℚ) / (s.x : ℚ) = Real.convergent (Real.sqrt (s.x : ℝ)) n) →
      X₀ ≤ (s.x : ℝ) → |s.cfU / (2 * Real.sqrt (s.x : ℝ)) - 1| < ε := by
  intro ε hε
  refine ⟨max 1 (1 / Real.sqrt (2 * ε)), fun s hs ⟨n, hn⟩ hxX ↦ ?_⟩
  have hx_pos : (0 : ℝ) < (s.x : ℝ) := by exact_mod_cast s.x_pos
  have hbd := cfU_div_two_sqrt_sub_one_bound hs hn
  have hinv_gt : 1 / Real.sqrt (2 * ε) ≤ (s.x : ℝ) := (le_max_right _ _).trans hxX
  have hsqrt_pos : 0 < Real.sqrt (2 * ε) := Real.sqrt_pos.mpr (by positivity)
  have hsq : 1 / (2 * ε) ≤ (s.x : ℝ) ^ 2 := by
    have hmul : 1 ≤ (s.x : ℝ) * Real.sqrt (2 * ε) := (div_le_iff₀ hsqrt_pos).1 hinv_gt
    have hsq' := pow_le_pow_left₀ zero_le_one hmul 2
    rw [one_pow, mul_pow, Real.sq_sqrt (by positivity)] at hsq'
    exact (div_le_iff₀ (by positivity)).2 hsq'
  have hle : 1 / (2 * (s.x : ℝ) ^ 2) ≤ ε := by
    rw [div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 2 * ε)
    rw [mul_div_cancel₀ _ (by positivity)] at this
    linarith
  exact hbd.trans_le hle

/-- Two-sided ratio bounds placing $\sqrt{x}/|k|$ between $a/2$ and $(a+2)/2$ up to the factor
$2\sqrt{x}/u \to 1$. -/
theorem sqrt_div_abs_k_bounds {s : Solution} (hs : s.IsPrimitive) {n : ℕ}
    (hn : (s.y : ℚ) / (s.x : ℚ) = Real.convergent (Real.sqrt (s.x : ℝ)) n) :
    ((Real.sqrt (s.x : ℝ)).partialQuotient n : ℝ) / 2 * (2 * Real.sqrt (s.x : ℝ) / s.cfU) <
        Real.sqrt (s.x : ℝ) / ((|s.k| : ℤ) : ℝ) ∧
      Real.sqrt (s.x : ℝ) / ((|s.k| : ℤ) : ℝ) <
        (((Real.sqrt (s.x : ℝ)).partialQuotient n : ℝ) + 2) / 2 *
          (2 * Real.sqrt (s.x : ℝ) / s.cfU) := by
  have hirr := irrational_sqrt_of_convergent s hn
  have ha_pos : (0 : ℝ) < ((Real.sqrt (s.x : ℝ)).partialQuotient n : ℝ) := by
    exact_mod_cast hirr.one_le_partialQuotient n
  have hu : 0 < s.cfU := s.cfU_pos
  have hk_pos : (0 : ℝ) < ((|s.k| : ℤ) : ℝ) := by exact_mod_cast s.abs_k_pos
  have hsqrt_pos : 0 < Real.sqrt (s.x : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast s.x_pos)
  obtain ⟨hlo, hhi⟩ := prop_quotient hs hn
  refine ⟨?_, ?_⟩
  · refine lt_of_eq_of_lt ?_ (div_lt_div_of_pos_left hsqrt_pos hk_pos hhi)
    field_simp
  · refine lt_of_lt_of_eq (div_lt_div_of_pos_left hsqrt_pos (div_pos hu (by positivity)) hlo) ?_
    field_simp

/-- If a primitive solution satisfies $|k| < x^{1/2 - \delta}$ ($\delta > 0$) and
$4^{1/\delta} \le x$, then $y/x$ is a convergent of $\sqrt{x}$ with next partial quotient
$a > x^{\delta}$. -/
theorem partialQuotient_gt_rpow_of_abs_k_lt {s : Solution} (hs : s.IsPrimitive)
    {δ : ℝ} (hδ : 0 < δ) (hx : (4 : ℝ) ^ (1 / δ) ≤ (s.x : ℝ))
    (hk : ((|s.k| : ℤ) : ℝ) < (s.x : ℝ) ^ ((1 / 2 : ℝ) - δ)) :
    ∃ n : ℕ, (s.y : ℚ) / (s.x : ℚ) = Real.convergent (Real.sqrt (s.x : ℝ)) n ∧
      (s.x : ℝ) ^ δ < ((Real.sqrt (s.x : ℝ)).partialQuotient n : ℝ) := by
  have hx_pos : (0 : ℝ) < (s.x : ℝ) := by exact_mod_cast s.x_pos
  have hx_delta : (4 : ℝ) ≤ (s.x : ℝ) ^ δ := by
    have hpow := Real.rpow_le_rpow (by positivity) hx hδ.le
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hδ.ne', Real.rpow_one] at hpow
  have hx_delta_pos : 0 < (s.x : ℝ) ^ δ := by positivity
  have hrpow_div : (s.x : ℝ) ^ ((1 / 2 : ℝ) - δ) = Real.sqrt (s.x : ℝ) / (s.x : ℝ) ^ δ := by
    rw [Real.rpow_sub hx_pos, Real.sqrt_eq_rpow]
  have hk_lt_half_u : ((|s.k| : ℤ) : ℝ) < s.cfU / 2 := by
    have hlt_sqrt : (s.x : ℝ) ^ ((1 / 2 : ℝ) - δ) < Real.sqrt (s.x : ℝ) / 2 := by
      rw [hrpow_div]
      exact div_lt_div_of_pos_left (Real.sqrt_pos.mpr hx_pos) zero_lt_two (by linarith)
    linarith [s.sqrt_lt_cfU]
  obtain ⟨n, hn⟩ := prop_convergent hs hk_lt_half_u
  obtain ⟨hu_lo, -⟩ := cfU_bounds_of_convergent hs hn
  obtain ⟨hq_lo, -⟩ := prop_quotient hs hn
  have hirr := irrational_sqrt_of_convergent s hn
  have ha_pos : (0 : ℝ) < ((Real.sqrt (s.x : ℝ)).partialQuotient n : ℝ) := by
    exact_mod_cast hirr.one_le_partialQuotient n
  have hlt1 : s.cfU / (((Real.sqrt (s.x : ℝ)).partialQuotient n : ℝ) + 2) <
      Real.sqrt (s.x : ℝ) / (s.x : ℝ) ^ δ := hq_lo.trans (hrpow_div ▸ hk)
  have hlt2 : s.cfU * (s.x : ℝ) ^ δ <
      Real.sqrt (s.x : ℝ) * (((Real.sqrt (s.x : ℝ)).partialQuotient n : ℝ) + 2) := by
    have hm := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hlt1 hx_delta_pos)
      (by positivity : 0 < ((Real.sqrt (s.x : ℝ)).partialQuotient n : ℝ) + 2)
    have hL :
        s.cfU / (((Real.sqrt (s.x : ℝ)).partialQuotient n : ℝ) + 2) * (s.x : ℝ) ^ δ *
            (((Real.sqrt (s.x : ℝ)).partialQuotient n : ℝ) + 2) = s.cfU * (s.x : ℝ) ^ δ := by
      field_simp
    have hR :
        Real.sqrt (s.x : ℝ) / (s.x : ℝ) ^ δ * (s.x : ℝ) ^ δ *
            (((Real.sqrt (s.x : ℝ)).partialQuotient n : ℝ) + 2) =
          Real.sqrt (s.x : ℝ) * (((Real.sqrt (s.x : ℝ)).partialQuotient n : ℝ) + 2) := by
      field_simp
    linarith
  have hlt3 := mul_lt_mul_of_pos_right hu_lo hx_delta_pos
  have hsqrt_pos : 0 < Real.sqrt (s.x : ℝ) := Real.sqrt_pos.mpr hx_pos
  have hlt4 : (3 / 2 : ℝ) * (s.x : ℝ) ^ δ <
      ((Real.sqrt (s.x : ℝ)).partialQuotient n : ℝ) + 2 :=
    lt_of_mul_lt_mul_left (by linarith :
      Real.sqrt (s.x : ℝ) * ((3 / 2 : ℝ) * (s.x : ℝ) ^ δ) <
        Real.sqrt (s.x : ℝ) * (((Real.sqrt (s.x : ℝ)).partialQuotient n : ℝ) + 2)) hsqrt_pos.le
  exact ⟨n, hn, by linarith⟩

/-- Conversely, for any convergent primitive solution with $a \ge x^{\delta}$, one has
$|k| < 3 x^{1/2 - \delta}$. -/
theorem abs_k_lt_three_mul_rpow_of_partialQuotient_ge {s : Solution} (hs : s.IsPrimitive)
    {n : ℕ} (hn : (s.y : ℚ) / (s.x : ℚ) = Real.convergent (Real.sqrt (s.x : ℝ)) n)
    {δ : ℝ} (ha : (s.x : ℝ) ^ δ ≤ ((Real.sqrt (s.x : ℝ)).partialQuotient n : ℝ)) :
    ((|s.k| : ℤ) : ℝ) < 3 * (s.x : ℝ) ^ ((1 / 2 : ℝ) - δ) := by
  have hx_pos : (0 : ℝ) < (s.x : ℝ) := by exact_mod_cast s.x_pos
  have hx_delta_pos : 0 < (s.x : ℝ) ^ δ := by positivity
  obtain ⟨-, hu_hi⟩ := cfU_bounds_of_convergent hs hn
  obtain ⟨-, hq_hi⟩ := prop_quotient hs hn
  have hsqrt_pos : 0 < Real.sqrt (s.x : ℝ) := Real.sqrt_pos.mpr hx_pos
  have hdiv :
      s.cfU / ((Real.sqrt (s.x : ℝ)).partialQuotient n : ℝ) <
        3 * Real.sqrt (s.x : ℝ) / (s.x : ℝ) ^ δ := by
    calc
      s.cfU / ((Real.sqrt (s.x : ℝ)).partialQuotient n : ℝ)
          ≤ s.cfU / (s.x : ℝ) ^ δ := div_le_div_of_nonneg_left s.cfU_pos.le hx_delta_pos ha
      _ < 3 * Real.sqrt (s.x : ℝ) / (s.x : ℝ) ^ δ :=
        div_lt_div_of_pos_right (by linarith) hx_delta_pos
  refine (hq_hi.trans hdiv).trans_eq ?_
  rw [Real.sqrt_eq_rpow, Real.rpow_sub hx_pos, mul_div_assoc]

/-- For convergent primitive solutions with $a \ge x^{\delta}$ ($\delta > 0$) and
$9^{1/\delta} \le x$, one has $|k| < 3 x^{1/2 - \delta} \le x^{1/2 - \delta/2}$. -/
theorem abs_k_lt_rpow_half_sub_half_of_partialQuotient_ge {s : Solution} (hs : s.IsPrimitive)
    {n : ℕ} (hn : (s.y : ℚ) / (s.x : ℚ) = Real.convergent (Real.sqrt (s.x : ℝ)) n)
    {δ : ℝ} (hδ : 0 < δ) (hx : (9 : ℝ) ^ (1 / δ) ≤ (s.x : ℝ))
    (ha : (s.x : ℝ) ^ δ ≤ ((Real.sqrt (s.x : ℝ)).partialQuotient n : ℝ)) :
    ((|s.k| : ℤ) : ℝ) < (s.x : ℝ) ^ ((1 / 2 : ℝ) - δ / 2) := by
  have hx_pos : (0 : ℝ) < (s.x : ℝ) := by exact_mod_cast s.x_pos
  have h3 : (3 : ℝ) ≤ (s.x : ℝ) ^ (δ / 2) := by
    have hpow := Real.rpow_le_rpow (by positivity) hx (by positivity : 0 ≤ δ / 2)
    have hL : ((9 : ℝ) ^ (1 / δ)) ^ (δ / 2) = 3 := by
      rw [← Real.rpow_mul (by positivity), show (1 / δ) * (δ / 2) = 1 / 2 by field_simp,
        ← Real.sqrt_eq_rpow, show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rwa [hL] at hpow
  have hle :
      3 * (s.x : ℝ) ^ ((1 / 2 : ℝ) - δ) ≤ (s.x : ℝ) ^ ((1 / 2 : ℝ) - δ / 2) := by
    calc
      3 * (s.x : ℝ) ^ ((1 / 2 : ℝ) - δ)
          ≤ (s.x : ℝ) ^ (δ / 2) * (s.x : ℝ) ^ ((1 / 2 : ℝ) - δ) :=
        mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hx_pos.le _)
      _ = (s.x : ℝ) ^ ((1 / 2 : ℝ) - δ / 2) := by
        rw [← Real.rpow_add hx_pos]; congr 1; ring
  exact (abs_k_lt_three_mul_rpow_of_partialQuotient_ge hs hn ha).trans_le hle

private lemma finite_solution_of_x_y_le (Bx By : ℤ) :
    {s : Solution | s.x ≤ Bx ∧ s.y ≤ By}.Finite := by
  let g : Solution → ℤ × ℤ := fun s ↦ (s.x, s.y)
  have hinj : Function.Injective g := by
    intro s₁ s₂ h
    have hx : s₁.x = s₂.x := congrArg Prod.fst h
    have hy : s₁.y = s₂.y := congrArg Prod.snd h
    have h1 := s₁.eq
    have h2 := s₂.eq
    rw [hx, hy] at h1
    exact Solution.ext hx hy (by linarith)
  refine (((Set.finite_Icc (1 : ℤ) Bx).prod (Set.finite_Icc (1 : ℤ) By)).subset ?_).of_finite_image
    hinj.injOn
  rintro p ⟨s, ⟨hxB, hyB⟩, rfl⟩
  exact ⟨⟨s.hx, hxB⟩, ⟨s.hy, hyB⟩⟩

private lemma finite_solution_bounded_x_of_abs_k_lt (B e : ℝ) :
    {s : Solution | (s.x : ℝ) ≤ B ∧ ((|s.k| : ℤ) : ℝ) < (s.x : ℝ) ^ e}.Finite := by
  set Bx : ℤ := ⌈max B 1⌉
  set Bk : ℤ := ⌈(max B 1) ^ e⌉ + 1
  set By : ℤ := ⌈Real.sqrt ((Bx : ℝ) ^ 3 + (Bk : ℝ))⌉ + 1
  refine (finite_solution_of_x_y_le Bx By).subset ?_
  intro s ⟨hxB, hklt⟩
  have hx_pos : (0 : ℝ) < (s.x : ℝ) := by exact_mod_cast s.x_pos
  have hx_max : (s.x : ℝ) ≤ max B 1 := hxB.trans (le_max_left B 1)
  have hx_Bx : s.x ≤ Bx := by exact_mod_cast hx_max.trans (Int.le_ceil _)
  have hk_Bk : ((|s.k| : ℤ) : ℝ) < (Bk : ℝ) := by
    rcases le_or_gt 0 e with he0 | he0
    · have hpow := Real.rpow_le_rpow hx_pos.le hx_max he0
      have hceil := Int.le_ceil ((max B 1) ^ e)
      have h1 : ((⌈(max B 1) ^ e⌉ : ℤ) : ℝ) < (Bk : ℝ) := by
        simp only [Bk, Int.cast_add, Int.cast_one]; linarith
      linarith
    · have hpow1 := Real.rpow_le_one_of_one_le_of_nonpos
        (by exact_mod_cast s.hx : (1 : ℝ) ≤ (s.x : ℝ)) he0.le
      have hk1 : (1 : ℝ) ≤ ((|s.k| : ℤ) : ℝ) := by exact_mod_cast s.one_le_abs_k
      linarith
  have hk_le : (s.k : ℝ) ≤ (Bk : ℝ) := by
    have := le_abs_self (s.k : ℝ); rw [← Int.cast_abs] at this; linarith
  have hy_sq : (s.y : ℝ) ^ 2 ≤ (Bx : ℝ) ^ 3 + (Bk : ℝ) := by
    have heq : (s.y : ℝ) ^ 2 = (s.x : ℝ) ^ 3 + (s.k : ℝ) := by exact_mod_cast s.eq
    have hx3 : (s.x : ℝ) ^ 3 ≤ (Bx : ℝ) ^ 3 :=
      pow_le_pow_left₀ hx_pos.le (by exact_mod_cast hx_Bx) 3
    linarith
  have hy_By : s.y ≤ By := by
    have h1 : ((⌈Real.sqrt ((Bx : ℝ) ^ 3 + (Bk : ℝ))⌉ : ℤ) : ℝ) ≤ (By : ℝ) := by
      simp only [By, Int.cast_add, Int.cast_one]; linarith
    exact_mod_cast (Real.le_sqrt_of_sq_le hy_sq).trans ((Int.le_ceil _).trans h1)
  exact ⟨hx_Bx, hy_By⟩

private lemma finite_solution_bounded_x_of_convergent (B : ℝ) :
    {s : Solution | (s.x : ℝ) ≤ B ∧ s.IsPrimitive ∧
      ∃ n : ℕ, (s.y : ℚ) / (s.x : ℚ) = Real.convergent (Real.sqrt (s.x : ℝ)) n}.Finite := by
  set Bx : ℤ := ⌈max B 1⌉
  set By : ℤ := ⌈(3 / 2 : ℝ) * (max B 1) * Real.sqrt (max B 1)⌉ + 1
  refine (finite_solution_of_x_y_le Bx By).subset ?_
  rintro s ⟨hxB, hs, n, hn⟩
  have hx_pos : (0 : ℝ) < (s.x : ℝ) := by exact_mod_cast s.x_pos
  have hx_max : (s.x : ℝ) ≤ max B 1 := hxB.trans (le_max_left B 1)
  have hx_Bx : s.x ≤ Bx := by exact_mod_cast hx_max.trans (Int.le_ceil _)
  have hdiv : (s.y : ℝ) / (s.x : ℝ) < (3 / 2 : ℝ) * Real.sqrt (s.x : ℝ) := by
    have hsub := abs_sqrt_sub_div_lt_inv_sq hs hn
    have hx2 : (2 : ℝ) ≤ (s.x : ℝ) := by exact_mod_cast two_le_x_of_convergent s hn
    rw [zpow_neg, zpow_two, ← sq] at hsub
    have hinv_le : ((s.x : ℝ) ^ 2)⁻¹ ≤ (1 / 4 : ℝ) := by
      rw [inv_le_iff_one_le_mul₀ (by positivity)]; nlinarith
    have hsqrt2 : (1 / 2 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hquarter : (1 / 4 : ℝ) < (1 / 2 : ℝ) * Real.sqrt (s.x : ℝ) := by
      linarith [Real.sqrt_le_sqrt hx2]
    linarith [(abs_lt.1 (hsub.trans_le hinv_le)).1]
  have hy_le : (s.y : ℝ) < (3 / 2 : ℝ) * (max B 1) * Real.sqrt (max B 1) := by
    have hy1 : (s.y : ℝ) < (3 / 2 : ℝ) * (s.x : ℝ) * Real.sqrt (s.x : ℝ) := by
      have := mul_lt_mul_of_pos_right hdiv hx_pos
      rw [div_mul_cancel₀ _ hx_pos.ne'] at this
      linarith
    exact hy1.trans_le (by gcongr)
  have hy_By : s.y ≤ By := by
    have h1 : ((⌈(3 / 2 : ℝ) * (max B 1) * Real.sqrt (max B 1)⌉ : ℤ) : ℝ) ≤ (By : ℝ) := by
      simp only [By, Int.cast_add, Int.cast_one]; linarith
    exact_mod_cast hy_le.le.trans ((Int.le_ceil _).trans h1)
  exact ⟨hx_Bx, hy_By⟩

end Solution

/-- `PaperLib.Int.WeakHallConjecture` implies the primitive-solution finiteness form. -/
theorem weakHall_primitive_of_weakHallConjecture (H : PaperLib.Int.WeakHallConjecture) :
    ∀ δ : ℝ, 0 < δ →
      {s : Solution | s.IsPrimitive ∧
        ((|s.k| : ℤ) : ℝ) < (s.x : ℝ) ^ ((1 / 2 : ℝ) - δ)}.Finite := by
  intro δ hδ
  let f : Solution → ℤ × ℤ × ℤ := fun s ↦ (s.x, s.y, s.k)
  have hinj : Function.Injective f := fun s₁ s₂ h ↦
    Solution.ext (congrArg Prod.fst h) (congrArg (Prod.fst ∘ Prod.snd) h)
      (congrArg (Prod.snd ∘ Prod.snd) h)
  refine (((PaperLib.Int.weakHallConjecture_iff.1 H δ hδ).subset ?_).of_finite_image hinj.injOn)
  rintro p ⟨s, ⟨-, hk⟩, rfl⟩
  exact ⟨s.hx, s.hy, s.hk, s.isBachetMordellPoint, hk⟩

/-- **Weak Hall equivalence for primitive solutions (solution-index pairs)** (§5): for primitive
solutions, weak Hall's conjecture holds if and only if for every $\delta > 0$, only finitely many
convergent primitive pairs $(s, n)$ have $a_{n+1}(\sqrt{x}) \ge x^{\delta}$. -/
theorem weakHall_primitive_iff_partialQuotients :
    (∀ δ : ℝ, 0 < δ →
      {s : Solution | s.IsPrimitive ∧
        ((|s.k| : ℤ) : ℝ) < (s.x : ℝ) ^ ((1 / 2 : ℝ) - δ)}.Finite) ↔
    (∀ δ : ℝ, 0 < δ →
      {(s, n) : Solution × ℕ | s.IsPrimitive ∧
        (s.y : ℚ) / (s.x : ℚ) = Real.convergent (Real.sqrt (s.x : ℝ)) n ∧
        (s.x : ℝ) ^ δ ≤ ((Real.sqrt (s.x : ℝ)).partialQuotient n : ℝ)}.Finite) := by
  refine ⟨fun H δ hδ ↦ ?_, fun H δ hδ ↦ ?_⟩
  · set S_cf := {(s, n) : Solution × ℕ | s.IsPrimitive ∧
      (s.y : ℚ) / (s.x : ℚ) = Real.convergent (Real.sqrt (s.x : ℝ)) n ∧
      (s.x : ℝ) ^ δ ≤ ((Real.sqrt (s.x : ℝ)).partialQuotient n : ℝ)}
    have hU := (Solution.finite_solution_bounded_x_of_convergent ((9 : ℝ) ^ (1 / δ))).union
      (H (δ / 2) (half_pos hδ))
    have hinj : Set.InjOn Prod.fst S_cf := by
      rintro ⟨s₁, n₁⟩ h₁ ⟨s₂, n₂⟩ h₂ hfst
      simp only at hfst; subst hfst
      exact Prod.ext rfl (Solution.convergent_index_unique h₁.1 h₁.2.1 h₂.2.1)
    refine Set.Finite.of_finite_image (hU.subset ?_) hinj
    rintro s ⟨⟨s', n⟩, ⟨hs', hn, ha⟩, rfl⟩
    by_cases hx : (s'.x : ℝ) ≤ (9 : ℝ) ^ (1 / δ)
    · exact Or.inl ⟨hx, hs', n, hn⟩
    · push Not at hx
      exact Or.inr ⟨hs',
        Solution.abs_k_lt_rpow_half_sub_half_of_partialQuotient_ge hs' hn hδ hx.le ha⟩
  · have hsmall := Solution.finite_solution_bounded_x_of_abs_k_lt ((4 : ℝ) ^ (1 / δ))
      ((1 / 2 : ℝ) - δ)
    have hbig := (H δ hδ).image Prod.fst
    refine (hsmall.union hbig).subset ?_
    intro s ⟨hs, hk⟩
    by_cases hx : (s.x : ℝ) ≤ (4 : ℝ) ^ (1 / δ)
    · exact Or.inl ⟨hx, hk⟩
    · push Not at hx
      obtain ⟨n, hn, ha⟩ := Solution.partialQuotient_gt_rpow_of_abs_k_lt hs hδ hx.le hk
      exact Or.inr ⟨(s, n), ⟨hs, hn, ha.le⟩, rfl⟩

/-- **Weak Hall equivalence for primitive solutions (convergent triples `(x, y, n)`)** (§5):
weak Hall for primitive solutions holds if and only if for every $\delta > 0$, only finitely many
convergents $p_n / q_n$ of $\sqrt{x}$ with $q_n = x$, $p_n = y$, $\gcd(x, y) = 1$, and
$y^2 \ne x^3$ satisfy $a_{n+1}(\sqrt{x}) \ge x^\delta$. -/
theorem weakHall_primitive_iff_convergents :
    (∀ δ : ℝ, 0 < δ →
      {s : Solution | s.IsPrimitive ∧
        ((|s.k| : ℤ) : ℝ) < (s.x : ℝ) ^ ((1 / 2 : ℝ) - δ)}.Finite) ↔
    (∀ δ : ℝ, 0 < δ →
      {t : ℤ × ℤ × ℕ | 1 ≤ t.1 ∧ 1 ≤ t.2.1 ∧ Int.gcd t.1 t.2.1 = 1 ∧
        t.2.1 ^ 2 ≠ t.1 ^ 3 ∧
        (t.2.1 : ℚ) / (t.1 : ℚ) = Real.convergent (Real.sqrt (t.1 : ℝ)) t.2.2 ∧
        (t.1 : ℝ) ^ δ ≤ ((Real.sqrt (t.1 : ℝ)).partialQuotient t.2.2 : ℝ)}.Finite) := by
  rw [weakHall_primitive_iff_partialQuotients]
  refine forall₂_congr fun δ _ ↦ ?_
  let φ : Solution × ℕ → ℤ × ℤ × ℕ := fun p ↦ (p.1.x, p.1.y, p.2)
  have hinj : Function.Injective φ := by
    rintro ⟨s₁, n₁⟩ ⟨s₂, n₂⟩ h
    have hx : s₁.x = s₂.x := congrArg Prod.fst h
    have hy : s₁.y = s₂.y := congrArg (Prod.fst ∘ Prod.snd) h
    have hn : n₁ = n₂ := congrArg (Prod.snd ∘ Prod.snd) h
    have h1 := s₁.eq; have h2 := s₂.eq; rw [hx, hy] at h1
    exact Prod.ext (Solution.ext hx hy (by linarith)) hn
  constructor
  · intro hfin
    refine (hfin.image φ).subset ?_
    rintro ⟨x, y, n⟩ ⟨hx, hy, hgcd, hne, hn, ha⟩
    let s : Solution := ⟨x, y, y ^ 2 - x ^ 3, hx, hy, sub_ne_zero.2 hne, by ring⟩
    exact ⟨(s, n), ⟨Solution.isPrimitive_iff.2 hgcd, hn, ha⟩, rfl⟩
  · intro hfin
    refine (hfin.subset ?_).of_finite_image hinj.injOn
    rintro t ⟨⟨s, n⟩, ⟨hs, hn, ha⟩, rfl⟩
    have hne : s.y ^ 2 ≠ s.x ^ 3 := fun heq ↦ s.hk (by linarith [s.eq])
    exact ⟨s.hx, s.hy, Solution.isPrimitive_iff.1 hs, hne, hn, ha⟩

/-! ### Explicit numerical example: `5234^3 + 17 = 378661^2` -/

private lemma quad_step_5234 {i : ℕ} {P Q a P' Q' : ℤ}
    (hi : completeQuotient (Real.sqrt 5234) i = (((P : ℤ) : ℝ) + Real.sqrt 5234) / ((Q : ℤ) : ℝ))
    (hQ : 0 < Q) (hQ' : 0 < Q') (hlo : 0 ≤ a * Q - P) (hsq1 : (a * Q - P) ^ 2 < 5234)
    (hsq2 : 5234 < ((a + 1) * Q - P) ^ 2) (hP' : P' = a * Q - P) (hQQ' : Q * Q' = 5234 - P' ^ 2) :
    ⌊completeQuotient (Real.sqrt 5234) i⌋ = a ∧
      completeQuotient (Real.sqrt 5234) (i + 1) =
        (((P' : ℤ) : ℝ) + Real.sqrt 5234) / ((Q' : ℤ) : ℝ) := by
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  have hQ'_pos : (0 : ℝ) < (Q' : ℝ) := by exact_mod_cast hQ'
  have hsqrt5234 : Real.sqrt 5234 ^ 2 = 5234 := Real.sq_sqrt (by norm_num)
  have hlt1 : (a : ℝ) * Q - P < Real.sqrt 5234 :=
    Real.lt_sqrt_of_sq_lt (by exact_mod_cast hsq1)
  have hhi_pos : (0 : ℝ) < (a + 1 : ℝ) * Q - P := by
    have : (0 : ℝ) ≤ (a : ℝ) * Q - P := by exact_mod_cast hlo
    linarith
  have hlt2 : Real.sqrt 5234 < (a + 1 : ℝ) * Q - P :=
    (Real.sqrt_lt' hhi_pos).2 (by exact_mod_cast hsq2)
  have hfl : ⌊completeQuotient (Real.sqrt 5234) i⌋ = a := by
    rw [hi, Int.floor_eq_iff, le_div_iff₀ hQ_pos, div_lt_iff₀ hQ_pos]
    exact ⟨by linarith, by linarith⟩
  refine ⟨hfl, ?_⟩
  rw [completeQuotient_succ, Int.fract, hfl, hi]
  have hfr_eq :
      (((P : ℤ) : ℝ) + Real.sqrt 5234) / ((Q : ℤ) : ℝ) - (a : ℝ) =
        (Real.sqrt 5234 - P') / Q := by
    rw [show (P' : ℝ) = (a : ℝ) * Q - P by exact_mod_cast hP']; field_simp; ring
  have hdiff_ne : Real.sqrt 5234 - (P' : ℝ) ≠ 0 := by
    rw [show (P' : ℝ) = (a : ℝ) * Q - P by exact_mod_cast hP']; linarith
  have hQQ'R : (Q : ℝ) * Q' = 5234 - (P' : ℝ) ^ 2 := by exact_mod_cast hQQ'
  rw [hfr_eq, inv_div, div_eq_div_iff hdiff_ne hQ'_pos.ne']
  linear_combination hQQ'R - hsqrt5234

private lemma irrational_sqrt_5234 : Irrational (Real.sqrt 5234) := by
  have hns : ¬ IsSquare (5234 : ℕ) := by
    rintro ⟨m, hm⟩
    rcases le_or_gt m 72 with h72 | h73
    · have := Nat.mul_le_mul h72 h72; omega
    · have := Nat.mul_le_mul h73 h73; omega
  exact_mod_cast (irrational_sqrt_natCast_iff.2 hns)

private lemma cf_5234_steps :
    ⌊completeQuotient (Real.sqrt 5234) 0⌋ = 72 ∧
      ⌊completeQuotient (Real.sqrt 5234) 1⌋ = 2 ∧
      ⌊completeQuotient (Real.sqrt 5234) 2⌋ = 1 ∧
      ⌊completeQuotient (Real.sqrt 5234) 3⌋ = 7 ∧
      ⌊completeQuotient (Real.sqrt 5234) 4⌋ = 1 ∧
      ⌊completeQuotient (Real.sqrt 5234) 5⌋ = 5 ∧
      ⌊completeQuotient (Real.sqrt 5234) 6⌋ = 2 ∧
      ⌊completeQuotient (Real.sqrt 5234) 7⌋ = 2 ∧
      ⌊completeQuotient (Real.sqrt 5234) 8⌋ = 5 ∧
      ⌊completeQuotient (Real.sqrt 5234) 9⌋ = 1 ∧
      ⌊completeQuotient (Real.sqrt 5234) 10⌋ = 7 := by
  have h0 : completeQuotient (Real.sqrt 5234) 0 =
      (((0 : ℤ) : ℝ) + Real.sqrt 5234) / ((1 : ℤ) : ℝ) := by simp [completeQuotient_zero]
  obtain ⟨hf0, h1⟩ := quad_step_5234 h0 (P' := 72) (Q' := 50) (a := 72)
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide)
  obtain ⟨hf1, h2⟩ := quad_step_5234 h1 (P' := 28) (Q' := 89) (a := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide)
  obtain ⟨hf2, h3⟩ := quad_step_5234 h2 (P' := 61) (Q' := 17) (a := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide)
  obtain ⟨hf3, h4⟩ := quad_step_5234 h3 (P' := 58) (Q' := 110) (a := 7)
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide)
  obtain ⟨hf4, h5⟩ := quad_step_5234 h4 (P' := 52) (Q' := 23) (a := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide)
  obtain ⟨hf5, h6⟩ := quad_step_5234 h5 (P' := 63) (Q' := 55) (a := 5)
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide)
  obtain ⟨hf6, h7⟩ := quad_step_5234 h6 (P' := 47) (Q' := 55) (a := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide)
  obtain ⟨hf7, h8⟩ := quad_step_5234 h7 (P' := 63) (Q' := 23) (a := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide)
  obtain ⟨hf8, h9⟩ := quad_step_5234 h8 (P' := 52) (Q' := 110) (a := 5)
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide)
  obtain ⟨hf9, h10⟩ := quad_step_5234 h9 (P' := 58) (Q' := 17) (a := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide)
  obtain ⟨hf10, -⟩ := quad_step_5234 h10 (P' := 61) (Q' := 89) (a := 7)
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide)
  exact ⟨hf0, hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8, hf9, hf10⟩

namespace Solution

/-- The explicit numerical primitive solution $5234^3 + 17 = 378661^2$ (§5). -/
def sol_5234 : Solution where
  x := 5234
  y := 378661
  k := 17
  hx := by decide
  hy := by decide
  hk := by decide
  eq := by decide

/-- Continued fraction prefix `[72; 2, 1, 7, 1, 5, 2, 2, 5, 1, 7]` of $\sqrt{5234}$, convergent
$p_9 / q_9 = 378661 / 5234$, next partial quotient $a_{10} = 7$, and primitivity for
`sol_5234` (§5). -/
theorem sol_5234_spec :
    sol_5234.IsPrimitive ∧
      ⌊Real.sqrt (sol_5234.x : ℝ)⌋ = 72 ∧
      (Real.sqrt (sol_5234.x : ℝ)).partialQuotient 0 = 2 ∧
      (Real.sqrt (sol_5234.x : ℝ)).partialQuotient 1 = 1 ∧
      (Real.sqrt (sol_5234.x : ℝ)).partialQuotient 2 = 7 ∧
      (Real.sqrt (sol_5234.x : ℝ)).partialQuotient 3 = 1 ∧
      (Real.sqrt (sol_5234.x : ℝ)).partialQuotient 4 = 5 ∧
      (Real.sqrt (sol_5234.x : ℝ)).partialQuotient 5 = 2 ∧
      (Real.sqrt (sol_5234.x : ℝ)).partialQuotient 6 = 2 ∧
      (Real.sqrt (sol_5234.x : ℝ)).partialQuotient 7 = 5 ∧
      (Real.sqrt (sol_5234.x : ℝ)).partialQuotient 8 = 1 ∧
      (Real.sqrt (sol_5234.x : ℝ)).partialQuotient 9 = 7 ∧
      (sol_5234.y : ℚ) / (sol_5234.x : ℚ) = Real.convergent (Real.sqrt (sol_5234.x : ℝ)) 9 ∧
      (Real.convergent (Real.sqrt (sol_5234.x : ℝ)) 9).num = 378661 ∧
      (Real.convergent (Real.sqrt (sol_5234.x : ℝ)) 9).den = 5234 := by
  have hprim : sol_5234.IsPrimitive := by rw [isPrimitive_iff]; decide
  have h5234 : ((sol_5234.x : ℤ) : ℝ) = (5234 : ℝ) := by norm_num [sol_5234]
  obtain ⟨hf0, hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8, hf9, hf10⟩ := cf_5234_steps
  have hpq : ∀ i : ℕ, ⌊completeQuotient (Real.sqrt 5234) (i + 1)⌋ =
      ((Real.sqrt 5234).partialQuotient i : ℤ) :=
    floor_completeQuotient_succ_eq_partialQuotient irrational_sqrt_5234
  have hc9 : Real.convergent (Real.sqrt 5234) 9 = (378661 : ℚ) / 5234 := by
    have h9 : (completeQuotient (Real.sqrt 5234) 9).convergent 0 = 1 := by
      rw [Real.convergent_zero, hf9]; norm_num
    have h8 : (completeQuotient (Real.sqrt 5234) 8).convergent 1 = 6 := by
      rw [Real.convergent_succ, hf8, ← completeQuotient_succ, h9]; norm_num
    have h7 : (completeQuotient (Real.sqrt 5234) 7).convergent 2 = 13 / 6 := by
      rw [Real.convergent_succ, hf7, ← completeQuotient_succ, h8]; norm_num
    have h6 : (completeQuotient (Real.sqrt 5234) 6).convergent 3 = 32 / 13 := by
      rw [Real.convergent_succ, hf6, ← completeQuotient_succ, h7]; norm_num
    have h5 : (completeQuotient (Real.sqrt 5234) 5).convergent 4 = 173 / 32 := by
      rw [Real.convergent_succ, hf5, ← completeQuotient_succ, h6]; norm_num
    have h4 : (completeQuotient (Real.sqrt 5234) 4).convergent 5 = 205 / 173 := by
      rw [Real.convergent_succ, hf4, ← completeQuotient_succ, h5]; norm_num
    have h3 : (completeQuotient (Real.sqrt 5234) 3).convergent 6 = 1608 / 205 := by
      rw [Real.convergent_succ, hf3, ← completeQuotient_succ, h4]; norm_num
    have h2 : (completeQuotient (Real.sqrt 5234) 2).convergent 7 = 1813 / 1608 := by
      rw [Real.convergent_succ, hf2, ← completeQuotient_succ, h3]; norm_num
    have h1 : (completeQuotient (Real.sqrt 5234) 1).convergent 8 = 5234 / 1813 := by
      rw [Real.convergent_succ, hf1, ← completeQuotient_succ, h2]; norm_num
    have h0 : (completeQuotient (Real.sqrt 5234) 0).convergent 9 = (378661 : ℚ) / 5234 := by
      rw [Real.convergent_succ, hf0, ← completeQuotient_succ, h1]; norm_num
    simpa [completeQuotient_zero] using h0
  have hconv : (sol_5234.y : ℚ) / (sol_5234.x : ℚ) =
      Real.convergent (Real.sqrt (sol_5234.x : ℝ)) 9 := by
    rw [h5234, hc9]; norm_num [sol_5234]
  have hnumden := convergent_den_num_of_primitive hprim hconv
  refine ⟨hprim, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hconv, ?_, ?_⟩
  · simpa [h5234, completeQuotient_zero] using hf0
  · rw [h5234]; exact_mod_cast (hpq 0).symm.trans hf1
  · rw [h5234]; exact_mod_cast (hpq 1).symm.trans hf2
  · rw [h5234]; exact_mod_cast (hpq 2).symm.trans hf3
  · rw [h5234]; exact_mod_cast (hpq 3).symm.trans hf4
  · rw [h5234]; exact_mod_cast (hpq 4).symm.trans hf5
  · rw [h5234]; exact_mod_cast (hpq 5).symm.trans hf6
  · rw [h5234]; exact_mod_cast (hpq 6).symm.trans hf7
  · rw [h5234]; exact_mod_cast (hpq 7).symm.trans hf8
  · rw [h5234]; exact_mod_cast (hpq 8).symm.trans hf9
  · rw [h5234]; exact_mod_cast (hpq 9).symm.trans hf10
  · simpa [sol_5234] using hnumden.2
  · simpa [sol_5234] using hnumden.1

/-! ### Section 6: Product bounds and conditional `abc` asymptotics -/

private lemma div_mul_cfU_bounds {s : Solution} (hs : s.IsPrimitive) {n : ℕ}
    (hn : (s.y : ℚ) / (s.x : ℚ) = Real.convergent (Real.sqrt (s.x : ℝ)) n) :
    (s.x : ℝ) < (s.y : ℝ) / (s.x : ℝ) * s.cfU ∧
      (s.y : ℝ) / (s.x : ℝ) * s.cfU < 3 * (s.x : ℝ) := by
  have hx2 : (2 : ℝ) ≤ (s.x : ℝ) := by exact_mod_cast two_le_x_of_convergent s hn
  have hx_pos : (0 : ℝ) < (s.x : ℝ) := by linarith
  have hsub := abs_sqrt_sub_div_lt_inv_sq hs hn
  rw [zpow_neg, zpow_two, ← sq] at hsub
  have hyx_lt : (s.y : ℝ) / (s.x : ℝ) < Real.sqrt (s.x : ℝ) + ((s.x : ℝ) ^ 2)⁻¹ := by
    linarith [(abs_lt.1 hsub).1]
  have hyx_gt : Real.sqrt (s.x : ℝ) - ((s.x : ℝ) ^ 2)⁻¹ < (s.y : ℝ) / (s.x : ℝ) := by
    linarith [(abs_lt.1 hsub).2]
  have hu_lt : s.cfU < 2 * Real.sqrt (s.x : ℝ) + ((s.x : ℝ) ^ 2)⁻¹ := by
    rw [cfU_eq_div_add_sqrt]; linarith
  have hu_gt : 2 * Real.sqrt (s.x : ℝ) - ((s.x : ℝ) ^ 2)⁻¹ < s.cfU := by
    rw [cfU_eq_div_add_sqrt]; linarith
  have hinv_le : ((s.x : ℝ) ^ 2)⁻¹ ≤ (1 / 4 : ℝ) := by
    rw [inv_le_iff_one_le_mul₀ (sq_pos_of_pos hx_pos)]; nlinarith
  have hsqrt2 : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsqrt1 : (1 : ℝ) < Real.sqrt (s.x : ℝ) := hsqrt2.trans_le (Real.sqrt_le_sqrt hx2)
  have hsqrt_lt : Real.sqrt (s.x : ℝ) < (s.x : ℝ) := by rw [Real.sqrt_lt' hx_pos]; nlinarith
  have hrem1 : Real.sqrt (s.x : ℝ) / (s.x : ℝ) ^ 2 < 1 / 2 := by
    rw [div_lt_iff₀ (sq_pos_of_pos hx_pos)]; nlinarith
  have hsq : Real.sqrt (s.x : ℝ) ^ 2 = (s.x : ℝ) := Real.sq_sqrt hx_pos.le
  have hyx_pos : (0 : ℝ) < (s.y : ℝ) / (s.x : ℝ) :=
    div_pos (by exact_mod_cast s.y_pos) hx_pos
  have hlow1 : 0 < Real.sqrt (s.x : ℝ) - ((s.x : ℝ) ^ 2)⁻¹ := by linarith
  have hlow2 : 0 < 2 * Real.sqrt (s.x : ℝ) - ((s.x : ℝ) ^ 2)⁻¹ := by linarith
  have hmul_lo := mul_lt_mul'' hyx_gt hu_gt hlow1.le hlow2.le
  have hmul_hi := mul_lt_mul'' hyx_lt hu_lt hyx_pos.le s.cfU_pos.le
  have hexp_lo :
      (Real.sqrt (s.x : ℝ) - ((s.x : ℝ) ^ 2)⁻¹) *
          (2 * Real.sqrt (s.x : ℝ) - ((s.x : ℝ) ^ 2)⁻¹) =
        2 * (s.x : ℝ) - 3 * (Real.sqrt (s.x : ℝ) / (s.x : ℝ) ^ 2) + ((s.x : ℝ) ^ 2)⁻¹ ^ 2 := by
    linear_combination (2 : ℝ) * hsq
  have hexp_hi :
      (Real.sqrt (s.x : ℝ) + ((s.x : ℝ) ^ 2)⁻¹) *
          (2 * Real.sqrt (s.x : ℝ) + ((s.x : ℝ) ^ 2)⁻¹) =
        2 * (s.x : ℝ) + 3 * (Real.sqrt (s.x : ℝ) / (s.x : ℝ) ^ 2) + ((s.x : ℝ) ^ 2)⁻¹ ^ 2 := by
    linear_combination (2 : ℝ) * hsq
  have hrem3 : ((s.x : ℝ) ^ 2)⁻¹ ^ 2 ≤ (1 / 16 : ℝ) := by nlinarith
  have hsq_nonneg : 0 ≤ ((s.x : ℝ) ^ 2)⁻¹ ^ 2 := sq_nonneg _
  exact ⟨by linarith, by linarith⟩

/-- Upper bound `(s.P : ℝ) < 3 * (s.x : ℝ) ^ 3 / a` along convergent primitive solutions (§6). -/
theorem P_lt_three_mul_x_pow_three_div_partialQuotient {s : Solution} (hs : s.IsPrimitive)
    {n : ℕ} (hn : (s.y : ℚ) / (s.x : ℚ) = Real.convergent (Real.sqrt (s.x : ℝ)) n) :
    (s.P : ℝ) <
      3 * (s.x : ℝ) ^ 3 / ((Real.sqrt (s.x : ℝ)).partialQuotient n : ℝ) := by
  have hx_pos : (0 : ℝ) < (s.x : ℝ) := by exact_mod_cast s.x_pos
  have hy_pos : (0 : ℝ) < (s.y : ℝ) := by exact_mod_cast s.y_pos
  have hirr := irrational_sqrt_of_convergent s hn
  have ha_pos : (0 : ℝ) < ((Real.sqrt (s.x : ℝ)).partialQuotient n : ℝ) := by
    exact_mod_cast hirr.one_le_partialQuotient n
  obtain ⟨-, hprod_lt⟩ := div_mul_cfU_bounds hs hn
  obtain ⟨-, hq_hi⟩ := prop_quotient hs hn
  have hP_real : (s.P : ℝ) = (s.x : ℝ) * (s.y : ℝ) * ((|s.k| : ℤ) : ℝ) := by
    exact_mod_cast s.P_coe_int
  rw [hP_real]
  calc
    (s.x : ℝ) * (s.y : ℝ) * ((|s.k| : ℤ) : ℝ)
        < (s.x : ℝ) * (s.y : ℝ) * (s.cfU / ((Real.sqrt (s.x : ℝ)).partialQuotient n : ℝ)) :=
      mul_lt_mul_of_pos_left hq_hi (mul_pos hx_pos hy_pos)
    _ = (s.x : ℝ) ^ 2 * ((s.y : ℝ) / (s.x : ℝ) * s.cfU) /
          ((Real.sqrt (s.x : ℝ)).partialQuotient n : ℝ) := by field_simp
    _ < (s.x : ℝ) ^ 2 * (3 * (s.x : ℝ)) /
          ((Real.sqrt (s.x : ℝ)).partialQuotient n : ℝ) :=
      div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hprod_lt (sq_pos_of_pos hx_pos)) ha_pos
    _ = 3 * (s.x : ℝ) ^ 3 / ((Real.sqrt (s.x : ℝ)).partialQuotient n : ℝ) := by ring

/-- Lower bound `(s.x : ℝ) ^ 3 / (3 * a) < (s.P : ℝ)` along convergent primitive solutions (§6). -/
theorem x_pow_three_div_three_mul_partialQuotient_lt_P {s : Solution} (hs : s.IsPrimitive)
    {n : ℕ} (hn : (s.y : ℚ) / (s.x : ℚ) = Real.convergent (Real.sqrt (s.x : ℝ)) n) :
    (s.x : ℝ) ^ 3 / (3 * ((Real.sqrt (s.x : ℝ)).partialQuotient n : ℝ)) < (s.P : ℝ) := by
  have hx_pos : (0 : ℝ) < (s.x : ℝ) := by exact_mod_cast s.x_pos
  have hy_pos : (0 : ℝ) < (s.y : ℝ) := by exact_mod_cast s.y_pos
  have hirr := irrational_sqrt_of_convergent s hn
  have ha1 : (1 : ℝ) ≤ ((Real.sqrt (s.x : ℝ)).partialQuotient n : ℝ) := by
    exact_mod_cast hirr.one_le_partialQuotient n
  obtain ⟨hprod_gt, -⟩ := div_mul_cfU_bounds hs hn
  obtain ⟨hq_lo, -⟩ := prop_quotient hs hn
  have hP_real : (s.P : ℝ) = (s.x : ℝ) * (s.y : ℝ) * ((|s.k| : ℤ) : ℝ) := by
    exact_mod_cast s.P_coe_int
  rw [hP_real]
  calc
    (s.x : ℝ) ^ 3 / (3 * ((Real.sqrt (s.x : ℝ)).partialQuotient n : ℝ))
        ≤ (s.x : ℝ) ^ 3 / (((Real.sqrt (s.x : ℝ)).partialQuotient n : ℝ) + 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    _ = (s.x : ℝ) ^ 2 * (s.x : ℝ) /
          (((Real.sqrt (s.x : ℝ)).partialQuotient n : ℝ) + 2) := by ring
    _ < (s.x : ℝ) ^ 2 * ((s.y : ℝ) / (s.x : ℝ) * s.cfU) /
          (((Real.sqrt (s.x : ℝ)).partialQuotient n : ℝ) + 2) :=
      div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hprod_gt (sq_pos_of_pos hx_pos))
        (by positivity)
    _ = (s.x : ℝ) * (s.y : ℝ) *
          (s.cfU / (((Real.sqrt (s.x : ℝ)).partialQuotient n : ℝ) + 2)) := by field_simp
    _ < (s.x : ℝ) * (s.y : ℝ) * ((|s.k| : ℤ) : ℝ) :=
      mul_lt_mul_of_pos_left hq_lo (mul_pos hx_pos hy_pos)

/-- Explicit `$P = O(x^3)$` bound `(s.P : ℝ) < 3 * (s.x : ℝ) ^ 3` along convergent primitive
solutions (§6). -/
theorem P_lt_three_mul_x_pow_three {s : Solution} (hs : s.IsPrimitive) {n : ℕ}
    (hn : (s.y : ℚ) / (s.x : ℚ) = Real.convergent (Real.sqrt (s.x : ℝ)) n) :
    (s.P : ℝ) < 3 * (s.x : ℝ) ^ 3 := by
  have hirr := irrational_sqrt_of_convergent s hn
  have ha1 : (1 : ℝ) ≤ ((Real.sqrt (s.x : ℝ)).partialQuotient n : ℝ) := by
    exact_mod_cast hirr.one_le_partialQuotient n
  have hx_pos : (0 : ℝ) < (s.x : ℝ) := by exact_mod_cast s.x_pos
  exact (P_lt_three_mul_x_pow_three_div_partialQuotient hs hn).trans_le
    (div_le_self (by positivity) ha1)

/-- **Logarithmic product formula**: along convergent primitive solutions,
$$|\log P - (3\log x - \log a)| < \log 3,$$
giving $\log P = 3\log x - \log a + O(1)$. -/
theorem log_P_sub_three_log_x_add_log_partialQuotient_lt {s : Solution} (hs : s.IsPrimitive)
    {n : ℕ} (hn : (s.y : ℚ) / (s.x : ℚ) = Real.convergent (Real.sqrt (s.x : ℝ)) n) :
    |Real.log (s.P : ℝ) -
        (3 * Real.log (s.x : ℝ) -
          Real.log ((Real.sqrt (s.x : ℝ)).partialQuotient n : ℝ))| <
      Real.log 3 := by
  have hx_pos : (0 : ℝ) < (s.x : ℝ) := by exact_mod_cast s.x_pos
  have hP_pos : (0 : ℝ) < (s.P : ℝ) := by exact_mod_cast (by have := s.two_le_P; omega : 0 < s.P)
  have hirr := irrational_sqrt_of_convergent s hn
  have ha_pos : (0 : ℝ) < ((Real.sqrt (s.x : ℝ)).partialQuotient n : ℝ) := by
    exact_mod_cast hirr.one_le_partialQuotient n
  have hlog_up := Real.log_lt_log hP_pos (P_lt_three_mul_x_pow_three_div_partialQuotient hs hn)
  have hlog_lo := Real.log_lt_log (by positivity)
    (x_pow_three_div_three_mul_partialQuotient_lt_P hs hn)
  rw [Real.log_div (by positivity) ha_pos.ne', Real.log_mul (by norm_num) (pow_pos hx_pos 3).ne',
    Real.log_pow] at hlog_up
  rw [Real.log_div (pow_pos hx_pos 3).ne' (by positivity),
    Real.log_mul (by norm_num) ha_pos.ne', Real.log_pow] at hlog_lo
  push_cast at hlog_up hlog_lo
  rw [abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Explicit approximation-gain lower bound $G_a > 1 - \frac{\log 3}{3 \log x}$ along convergent
primitive solutions (§6). -/
theorem approxGain_ge_one_sub_const_div_log_x {s : Solution} (hs : s.IsPrimitive) {n : ℕ}
    (hn : (s.y : ℚ) / (s.x : ℚ) = Real.convergent (Real.sqrt (s.x : ℝ)) n) :
    1 - (Real.log 3 / 3) / Real.log (s.x : ℝ) < s.approxGain := by
  have hx2 : (2 : ℝ) ≤ (s.x : ℝ) := by exact_mod_cast two_le_x_of_convergent s hn
  have hx_pos : (0 : ℝ) < (s.x : ℝ) := by linarith
  have hlogx_pos : 0 < Real.log (s.x : ℝ) := Real.log_pos (by linarith)
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hP_pos : (0 : ℝ) < (s.P : ℝ) := by exact_mod_cast (by have := s.two_le_P; omega : 0 < s.P)
  have hlogP_lt : Real.log (s.P : ℝ) < 3 * Real.log (s.x : ℝ) + Real.log 3 := by
    have := Real.log_lt_log hP_pos (P_lt_three_mul_x_pow_three hs hn)
    rw [Real.log_mul (by norm_num) (pow_pos hx_pos 3).ne', Real.log_pow] at this
    push_cast at this; linarith
  have hlogM_ge : 3 * Real.log (s.x : ℝ) ≤ Real.log (s.M : ℝ) := by
    have hxm : (s.x : ℝ) ^ 3 ≤ (s.M : ℝ) := by exact_mod_cast s.x_pow_three_le_M
    have := Real.log_le_log (pow_pos hx_pos 3) hxm
    rw [Real.log_pow] at this; push_cast at this; exact this
  have hga_gt :
      (3 * Real.log (s.x : ℝ)) / (3 * Real.log (s.x : ℝ) + Real.log 3) < s.approxGain := by
    rw [approxGain_def]
    calc
      (3 * Real.log (s.x : ℝ)) / (3 * Real.log (s.x : ℝ) + Real.log 3)
          < (3 * Real.log (s.x : ℝ)) / Real.log (s.P : ℝ) :=
        div_lt_div_of_pos_left (by positivity) s.log_P_pos hlogP_lt
      _ ≤ Real.log (s.M : ℝ) / Real.log (s.P : ℝ) :=
        div_le_div_of_nonneg_right hlogM_ge s.log_P_pos.le
  have hdiff :
      1 - (Real.log 3 / 3) / Real.log (s.x : ℝ) <
        (3 * Real.log (s.x : ℝ)) / (3 * Real.log (s.x : ℝ) + Real.log 3) := by
    rw [show (3 * Real.log (s.x : ℝ)) / (3 * Real.log (s.x : ℝ) + Real.log 3) =
      1 - Real.log 3 / (3 * Real.log (s.x : ℝ) + Real.log 3) by field_simp; ring]
    have hden_lt : Real.log 3 / (3 * Real.log (s.x : ℝ) + Real.log 3) <
        (Real.log 3 / 3) / Real.log (s.x : ℝ) := by
      rw [show (Real.log 3 / 3) / Real.log (s.x : ℝ) =
        Real.log 3 / (3 * Real.log (s.x : ℝ)) by ring]
      exact div_lt_div_of_pos_left hlog3_pos (by positivity) (by linarith)
    linarith
  exact hdiff.trans hga_gt

/-- Under `TauCeti.AbcConjecture`, every primitive solution satisfies $X \le 1 + o(1)$ as
$x \to \infty$ (§6). -/
theorem quality_le_one_add_of_abc (habc : TauCeti.AbcConjecture) :
    ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℝ, ∀ s : Solution,
      s.IsPrimitive → X₀ ≤ (s.x : ℝ) → s.quality ≤ 1 + ε := by
  intro ε hε
  obtain ⟨C, hC⟩ := (TauCeti.abcConjecture_iff_nat.mp habc) (ε / 2) (half_pos hε)
  let C₁ : ℝ := max C 2
  have hC₁_pos : 0 < C₁ := by linarith [le_max_right C 2]
  refine ⟨max 1 (C₁ ^ ((2 + 2 / ε) / 3)), fun s hs hxX ↦ ?_⟩
  obtain ⟨ht1, ht2, -, hcop, hsum, hM, hrad⟩ := s.mordellTriple_spec hs
  have habc_s := hC s.mordellTriple.1 s.mordellTriple.2.1 s.mordellTriple.2.2 ht1 ht2 hcop hsum
  rw [hrad, hM] at habc_s
  have hM_pos : (0 : ℝ) < (s.M : ℝ) := by exact_mod_cast (by have := s.two_le_M; omega : 0 < s.M)
  have hN_pos : (0 : ℝ) < (s.N : ℝ) := by exact_mod_cast (by have := s.two_le_N; omega : 0 < s.N)
  have hM_le1 : (s.M : ℝ) ≤ C₁ * (s.N : ℝ) ^ (1 + ε / 2) :=
    habc_s.trans (mul_le_mul_of_nonneg_right (le_max_left C 2) (Real.rpow_nonneg hN_pos.le _))
  have hN_ge : C₁ ^ (2 / ε) ≤ (s.N : ℝ) := by
    by_contra hN_lt
    push Not at hN_lt
    have hrhs_eq : C₁ * (C₁ ^ (2 / ε)) ^ (1 + ε / 2) = C₁ ^ (2 + 2 / ε) := by
      rw [← Real.rpow_mul hC₁_pos.le,
        show (2 / ε) * (1 + ε / 2) = 1 + 2 / ε by field_simp; ring,
        ← Real.rpow_one_add' hC₁_pos.le (by positivity)]
      congr 1; ring
    have hx3_ge : C₁ ^ (2 + 2 / ε) ≤ (s.x : ℝ) ^ 3 := by
      have hp := pow_le_pow_left₀ (Real.rpow_nonneg hC₁_pos.le _)
        ((le_max_right _ _).trans hxX) 3
      rwa [← Real.rpow_natCast (C₁ ^ ((2 + 2 / ε) / 3)) 3, ← Real.rpow_mul hC₁_pos.le,
        show (2 + 2 / ε) / 3 * ((3 : ℕ) : ℝ) = 2 + 2 / ε by push_cast; ring] at hp
    have hM_strict : (s.M : ℝ) < C₁ * (C₁ ^ (2 / ε)) ^ (1 + ε / 2) :=
      hM_le1.trans_lt (mul_lt_mul_of_pos_left
        (Real.rpow_lt_rpow hN_pos.le hN_lt (by positivity)) hC₁_pos)
    have hxm : (s.x : ℝ) ^ 3 ≤ (s.M : ℝ) := by exact_mod_cast s.x_pow_three_le_M
    linarith
  have hlogM : Real.log (s.M : ℝ) ≤ Real.log C₁ + (1 + ε / 2) * Real.log (s.N : ℝ) := by
    have h := Real.log_le_log hM_pos hM_le1
    rwa [Real.log_mul hC₁_pos.ne' (Real.rpow_pos_of_pos hN_pos _).ne', Real.log_rpow hN_pos] at h
  have hlogC₁ : Real.log C₁ ≤ (ε / 2) * Real.log (s.N : ℝ) := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hC₁_pos _) hN_ge
    rw [Real.log_rpow hC₁_pos] at h
    have := mul_le_mul_of_nonneg_left h (half_pos hε).le
    rwa [← mul_assoc, show ε / 2 * (2 / ε) = 1 by field_simp, one_mul] at this
  rw [quality_def, div_le_iff₀ s.log_N_pos]
  linarith

/-- Under `TauCeti.AbcConjecture`, along convergent primitive solutions one has $G_a \to 1$ as
$x \to \infty$ (§6). -/
theorem approxGain_tendsto_one_of_abc (habc : TauCeti.AbcConjecture) :
    ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℝ, ∀ s : Solution, s.IsPrimitive →
      (∃ n : ℕ, (s.y : ℚ) / (s.x : ℚ) = Real.convergent (Real.sqrt (s.x : ℝ)) n) →
      X₀ ≤ (s.x : ℝ) → |s.approxGain - 1| < ε := by
  intro ε hε
  obtain ⟨X₁, hX₁⟩ := quality_le_one_add_of_abc habc (ε / 2) (half_pos hε)
  let X₂ : ℝ := Real.exp ((Real.log 3 / 3) / (ε / 2))
  refine ⟨max X₁ (X₂ + 1), fun s hs ⟨n, hn⟩ hxX ↦ ?_⟩
  have hga_le : s.approxGain ≤ 1 + ε / 2 :=
    s.approxGain_le_quality.trans (hX₁ s hs ((le_max_left _ _).trans hxX))
  have hlogx_gt : (Real.log 3 / 3) / (ε / 2) < Real.log (s.x : ℝ) := by
    have := Real.log_lt_log (Real.exp_pos _) (by linarith [(le_max_right _ _).trans hxX] : X₂ < s.x)
    rwa [Real.log_exp] at this
  have hlogx_pos : 0 < Real.log (s.x : ℝ) :=
    Real.log_pos (by exact_mod_cast (by have := two_le_x_of_convergent s hn; omega : 1 < s.x))
  have hconst_lt : (Real.log 3 / 3) / Real.log (s.x : ℝ) < ε / 2 :=
    (div_lt_iff₀ hlogx_pos).2 (by nlinarith [(div_lt_iff₀ (half_pos hε)).1 hlogx_gt])
  have hga_gt : 1 - ε / 2 < s.approxGain := by
    linarith [approxGain_ge_one_sub_const_div_log_x hs hn]
  rw [abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Under `TauCeti.AbcConjecture`, along convergent primitive solutions one has $X \to 1$ as
$x \to \infty$ (§6). -/
theorem quality_tendsto_one_of_abc (habc : TauCeti.AbcConjecture) :
    ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℝ, ∀ s : Solution, s.IsPrimitive →
      (∃ n : ℕ, (s.y : ℚ) / (s.x : ℚ) = Real.convergent (Real.sqrt (s.x : ℝ)) n) →
      X₀ ≤ (s.x : ℝ) → |s.quality - 1| < ε := by
  intro ε hε
  obtain ⟨X₁, hX₁⟩ := quality_le_one_add_of_abc habc (ε / 2) (half_pos hε)
  obtain ⟨X₂, hX₂⟩ := approxGain_tendsto_one_of_abc habc (ε / 2) (half_pos hε)
  refine ⟨max X₁ X₂, fun s hs hc hxX ↦ ?_⟩
  have hq_up : s.quality ≤ 1 + ε / 2 := hX₁ s hs ((le_max_left _ _).trans hxX)
  have hga := (abs_lt.1 (hX₂ s hs hc ((le_max_right _ _).trans hxX))).1
  have hq_lo : 1 - ε / 2 < s.quality := by linarith [s.approxGain_le_quality]
  rw [abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Under `TauCeti.AbcConjecture`, along convergent primitive solutions the product formula
$X = G_a G_p$ yields $G_p \to 1$ as $x \to \infty$ (§6). -/
theorem powerGain_tendsto_one_of_abc (habc : TauCeti.AbcConjecture) :
    ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℝ, ∀ s : Solution, s.IsPrimitive →
      (∃ n : ℕ, (s.y : ℚ) / (s.x : ℚ) = Real.convergent (Real.sqrt (s.x : ℝ)) n) →
      X₀ ≤ (s.x : ℝ) → |s.powerGain - 1| < ε := by
  intro ε hε
  let η : ℝ := min (1 / 2 : ℝ) (ε / 4)
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  obtain ⟨X₁, hX₁⟩ := quality_tendsto_one_of_abc habc η hη
  obtain ⟨X₂, hX₂⟩ := approxGain_tendsto_one_of_abc habc η hη
  refine ⟨max X₁ X₂, fun s hs hc hxX ↦ ?_⟩
  have hq := (abs_lt.1 (hX₁ s hs hc ((le_max_left _ _).trans hxX))).2
  have hga := (abs_lt.1 (hX₂ s hs hc ((le_max_right _ _).trans hxX))).1
  have hη_half : η ≤ 1 / 2 := min_le_left _ _
  have hη_eps : η ≤ ε / 4 := min_le_right _ _
  have hgp_lo : 1 ≤ s.powerGain := s.one_le_powerGain
  have hnum : s.powerGain - 1 < 2 * η / (1 - η) := by
    have h1 : s.approxGain * (s.powerGain - 1) = s.quality - s.approxGain := by
      linarith [s.product_formula]
    have h4 : (1 - η) * (s.powerGain - 1) ≤ s.approxGain * (s.powerGain - 1) :=
      mul_le_mul_of_nonneg_right (by linarith : 1 - η ≤ s.approxGain) (by linarith)
    exact (lt_div_iff₀ (by linarith : 0 < 1 - η)).2 (by linarith)
  have h2η : 2 * η / (1 - η) ≤ ε := by
    rw [div_le_iff₀ (by linarith : 0 < 1 - η)]
    nlinarith
  rw [abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Under `TauCeti.AbcConjecture`, along convergent primitive solutions one has
$\log a = o(\log x)$ as $x \to \infty$ (§6). -/
theorem log_partialQuotient_div_log_x_tendsto_zero_of_abc (habc : TauCeti.AbcConjecture) :
    ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℝ, ∀ s : Solution, ∀ n : ℕ, s.IsPrimitive →
      (s.y : ℚ) / (s.x : ℚ) = Real.convergent (Real.sqrt (s.x : ℝ)) n →
      X₀ ≤ (s.x : ℝ) →
      |Real.log ((Real.sqrt (s.x : ℝ)).partialQuotient n : ℝ) / Real.log (s.x : ℝ)| < ε := by
  intro ε hε
  obtain ⟨X₁, hX₁⟩ := approxGain_tendsto_one_of_abc habc (ε / 6) (by positivity)
  let X₂ : ℝ := Real.exp (2 * Real.log 3 / ε)
  refine ⟨max X₁ (X₂ + 1), fun s n hs hn hxX ↦ ?_⟩
  have hga : s.approxGain < 1 + ε / 6 := by
    have := (abs_lt.1 (hX₁ s hs ⟨n, hn⟩ ((le_max_left _ _).trans hxX))).2
    linarith
  have hx2 : (2 : ℝ) ≤ (s.x : ℝ) := by exact_mod_cast two_le_x_of_convergent s hn
  have hx_pos : (0 : ℝ) < (s.x : ℝ) := by linarith
  have hlogx_pos : 0 < Real.log (s.x : ℝ) := Real.log_pos (by linarith)
  have hirr := irrational_sqrt_of_convergent s hn
  have hloga_nonneg : 0 ≤ Real.log ((Real.sqrt (s.x : ℝ)).partialQuotient n : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hirr.one_le_partialQuotient n)
  have hlogM_ge : 3 * Real.log (s.x : ℝ) ≤ Real.log (s.M : ℝ) := by
    have h := Real.log_le_log (pow_pos hx_pos 3)
      (by exact_mod_cast s.x_pow_three_le_M : (s.x : ℝ) ^ 3 ≤ (s.M : ℝ))
    rw [Real.log_pow] at h; push_cast at h; exact h
  have hlogP_lt :
      Real.log (s.P : ℝ) <
        3 * Real.log (s.x : ℝ) -
          Real.log ((Real.sqrt (s.x : ℝ)).partialQuotient n : ℝ) + Real.log 3 := by
    linarith [(abs_lt.1 (log_P_sub_three_log_x_add_log_partialQuotient_lt hs hn)).2]
  have hlogM_le_P : Real.log (s.M : ℝ) ≤ (1 + ε / 6) * Real.log (s.P : ℝ) := by
    rw [approxGain_def] at hga
    exact ((div_lt_iff₀ s.log_P_pos).1 hga).le
  have hmain :
      (1 + ε / 6) * Real.log ((Real.sqrt (s.x : ℝ)).partialQuotient n : ℝ) ≤
        (ε / 2) * Real.log (s.x : ℝ) + (1 + ε / 6) * Real.log 3 := by
    have := mul_le_mul_of_nonneg_left hlogP_lt.le (by positivity : (0 : ℝ) ≤ 1 + ε / 6)
    linarith
  have hdiv_le :
      Real.log ((Real.sqrt (s.x : ℝ)).partialQuotient n : ℝ) / Real.log (s.x : ℝ) ≤
        (ε / 2) / (1 + ε / 6) + Real.log 3 / Real.log (s.x : ℝ) := by
    rw [div_le_iff₀ hlogx_pos]
    have hdiv1 := (le_div_iff₀' (by positivity : 0 < 1 + ε / 6)).2 hmain
    have hrewrite :
        ((ε / 2) * Real.log (s.x : ℝ) + (1 + ε / 6) * Real.log 3) / (1 + ε / 6) =
          ((ε / 2) / (1 + ε / 6) + Real.log 3 / Real.log (s.x : ℝ)) * Real.log (s.x : ℝ) := by
      field_simp
    linarith
  have hlogx_gt : 2 * Real.log 3 / ε < Real.log (s.x : ℝ) := by
    have := Real.log_lt_log (Real.exp_pos _) (by linarith [(le_max_right _ _).trans hxX] : X₂ < s.x)
    rwa [Real.log_exp] at this
  have hterm1 : (ε / 2) / (1 + ε / 6) < ε / 2 := div_lt_self (half_pos hε) (by linarith)
  have hterm2 : Real.log 3 / Real.log (s.x : ℝ) < ε / 2 := by
    rw [div_lt_iff₀ hlogx_pos]
    linarith [(div_lt_iff₀ hε).1 hlogx_gt]
  rw [abs_of_nonneg (div_nonneg hloga_nonneg hlogx_pos.le)]
  linarith

end Solution

end Papers.arxiv_2609_35252

end
