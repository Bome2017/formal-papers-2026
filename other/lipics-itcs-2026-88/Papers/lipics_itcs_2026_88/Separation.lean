module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vaibhav Krishan, Sundar Vishwanathan,
   "Lower Bounds and Separations for Torus Polynomials", lipics-itcs-2026-88, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2026.88. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Order.Filter.Basic
public import Papers.lipics_itcs_2026_88.Defs
public import Papers.lipics_itcs_2026_88.MajorityPlan

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.lipics_itcs_2026_88.AndBounds
import Papers.lipics_itcs_2026_88.Duality
import Papers.lipics_itcs_2026_88.SymmetricLowerBounds

/-!
# Separation Between Symmetric and Asymmetric Torus Polynomials & Non-Vacuity Witnesses

Formalization of Corollary 23 (the separation between symmetric and asymmetric torus polynomial
degree for $\mathrm{AND}_n$), the Section 4.1 conditional answer to Problem 6 of [4] under
`Conjecture5`, and non-vacuity witnesses for the paper's core definitions and theorem hypotheses.

## Main results

- `theorem_7_symTorusDeg`: degree version of Theorem 7 in terms of `symTorusDegree`.
- `corollary_23`, `corollary_23_strict_lt`, `corollary_23_ratio_tendsto`: **Corollary 23**,
  showing $\overline{\deg}_{1/(20n)}(\mathrm{AND}_n) \le O(\log^2 n)$ while symmetric torus
  polynomials require degree $\Omega(\sqrt{n / \log n})$, hence strictly larger degree for all
  sufficiently large $n$ and vanishing degree ratio as $n \to \infty$.
- `error_reduction_separation_of_conjecture5`: conditional answer to [4, Problem 6] in the
  $\varepsilon < 2^{-(n+1)}$ regime assuming `Conjecture5` (§4.1).
- `nonvacuity_torusApprox_sym`, `nonvacuity_isGood`, `nonvacuity_isGoodSym`,
  `nonvacuity_theorem_11`, `nonvacuity_theorem_12`: unconditional non-degenerate joint-hypothesis
  witnesses on $n \ge 2$.
-/

public section

namespace Papers.lipics_itcs_2026_88

open PaperLib PaperLib.TorusPolynomial Cslib Cslib.BitString
open scoped BigOperators Matrix

/-! ### Section 1: Corollary 23 — Symmetric vs. Asymmetric Torus Separation -/

/-- **Theorem 7 (`symTorusDegree` form)**: there exist $c > 0$ and $N \in \mathbb{N}$ such that
for all $n \ge N$, `symTorusDegree (1 / (20 * n)) (andBool n)` is at least
$c \sqrt{n / \log n}$. -/
theorem theorem_7_symTorusDeg :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ (n : ℕ), N ≤ n →
      c * Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) ≤
        (symTorusDegree (1 / (20 * (n : ℝ))) (andBool n) : ℝ) := by
  rcases theorem_7 with ⟨c, hc, N, h7⟩
  refine ⟨c, hc, max N 1, fun n hn ↦ ?_⟩
  have hN : N ≤ n := le_trans (le_max_left _ _) hn
  have hε0 : (0 : ℝ) ≤ 1 / (20 * (n : ℝ)) := by positivity
  obtain ⟨P, hPdeg, hP⟩ := exists_isSymTorusApprox_symTorusDegree hε0 (isSymmetric_andBool n)
  have hlb := h7 n hN P hP
  have hdeg_le : (P.totalDegree : ℝ) ≤ (symTorusDegree (1 / (20 * (n : ℝ))) (andBool n) : ℝ) := by
    exact_mod_cast hPdeg
  exact le_trans hlb hdeg_le

private lemma tendsto_log_five_halves_div_sqrt_atTop :
    Filter.Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ (5 / 2 : ℝ) / Real.sqrt (n : ℝ))
      Filter.atTop (nhds 0) := by
  have hlim : Filter.Tendsto
      (fun n : ℕ ↦ (12 : ℝ) ^ (5 / 2 : ℝ) * (n : ℝ) ^ (-(7 / 24 : ℝ)))
      Filter.atTop (nhds 0) := by
    have ht : Filter.Tendsto (fun x : ℝ ↦ x ^ (-(7 / 24 : ℝ))) Filter.atTop (nhds 0) :=
      tendsto_rpow_neg_atTop (by norm_num)
    simpa using Filter.Tendsto.const_mul ((12 : ℝ) ^ (5 / 2 : ℝ))
      (ht.comp tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    have : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
    positivity
  · refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
    have hlog_le : Real.log (n : ℝ) ≤ (12 : ℝ) * (n : ℝ) ^ (1 / 12 : ℝ) := by
      have h := Real.log_le_rpow_div hn_pos.le (by norm_num : (0 : ℝ) < 1 / 12)
      linarith
    have hrpow : (Real.log (n : ℝ)) ^ (5 / 2 : ℝ) ≤
        (12 : ℝ) ^ (5 / 2 : ℝ) * (n : ℝ) ^ (5 / 24 : ℝ) := by
      calc (Real.log (n : ℝ)) ^ (5 / 2 : ℝ)
          ≤ ((12 : ℝ) * (n : ℝ) ^ (1 / 12 : ℝ)) ^ (5 / 2 : ℝ) :=
            Real.rpow_le_rpow hlog_nn hlog_le (by norm_num)
        _ = (12 : ℝ) ^ (5 / 2 : ℝ) * ((n : ℝ) ^ (1 / 12 : ℝ)) ^ (5 / 2 : ℝ) :=
            Real.mul_rpow (by norm_num) (by positivity)
        _ = (12 : ℝ) ^ (5 / 2 : ℝ) * (n : ℝ) ^ (5 / 24 : ℝ) := by
            rw [← Real.rpow_mul hn_pos.le]; norm_num
    have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    calc (Real.log (n : ℝ)) ^ (5 / 2 : ℝ) / Real.sqrt (n : ℝ)
        ≤ ((12 : ℝ) ^ (5 / 2 : ℝ) * (n : ℝ) ^ (5 / 24 : ℝ)) / (n : ℝ) ^ (1 / 2 : ℝ) := by
          rw [← Real.sqrt_eq_rpow]
          exact div_le_div_of_nonneg_right hrpow hsqrt_pos.le
      _ = (12 : ℝ) ^ (5 / 2 : ℝ) * ((n : ℝ) ^ (5 / 24 : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ))) := by
          rw [mul_div_assoc, div_eq_mul_inv, Real.rpow_neg hn_pos.le]
          ring
      _ = (12 : ℝ) ^ (5 / 2 : ℝ) * (n : ℝ) ^ (-(7 / 24 : ℝ)) := by
          rw [← Real.rpow_add hn_pos]; norm_num

/-- **Corollary 23 (Quantitative Bounds & Strict Separation)**: for all sufficiently large $n$,
$\overline{\deg}_{1/(20n)}(\mathrm{AND}_n) \le C \log^2 n$ while every symmetric torus polynomial
$\frac{1}{20n}$-approximating $\mathrm{AND}_n$ has degree at least $c \sqrt{n / \log n}$, so
$\overline{\deg}_{1/(20n)}(\mathrm{AND}_n) < \mathrm{symTorusDegree}_{1/(20n)}(\mathrm{AND}_n)$. -/
theorem corollary_23 :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ N : ℕ, ∀ (n : ℕ), N ≤ n →
      (torusDegree (1 / (20 * (n : ℝ))) (andBool n) : ℝ) ≤ C * (Real.log (n : ℝ)) ^ 2 ∧
      c * Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) ≤
        (symTorusDegree (1 / (20 * (n : ℝ))) (andBool n) : ℝ) ∧
      torusDegree (1 / (20 * (n : ℝ))) (andBool n) <
        symTorusDegree (1 / (20 * (n : ℝ))) (andBool n) := by
  rcases lemma_17_inv_20n with ⟨C, hC, hupper⟩
  rcases theorem_7_symTorusDeg with ⟨c, hc, N₀, hlower⟩
  have hlim := tendsto_log_five_halves_div_sqrt_atTop
  have hev := (hlim.eventually (gt_mem_nhds (by positivity : 0 < c / (2 * C)))).and
    (Filter.eventually_atTop.mpr ⟨max N₀ 2, fun _ hn ↦ hn⟩)
  rcases Filter.eventually_atTop.mp hev with ⟨N, hN⟩
  refine ⟨C, c, hC, hc, N, fun n hn ↦ ?_⟩
  rcases hN n hn with ⟨hratio, hn_ge⟩
  have hnN₀ : N₀ ≤ n := le_trans (le_max_left _ _) hn_ge
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn_ge
  have hu := hupper n hn2
  have hl := hlower n hnN₀
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hpow_eq : (Real.log (n : ℝ)) ^ (5 / 2 : ℝ) =
      (Real.log (n : ℝ)) ^ 2 * Real.sqrt (Real.log (n : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (Real.log (n : ℝ)) 2,
      ← Real.rpow_add hlog_pos]
    norm_num
  have hlt_real : C * (Real.log (n : ℝ)) ^ 2 < c * Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) := by
    have h1 : (Real.log (n : ℝ)) ^ (5 / 2 : ℝ) < (c / (2 * C)) * Real.sqrt (n : ℝ) :=
      (div_lt_iff₀ hsqrt_pos).mp hratio
    rw [hpow_eq] at h1
    have h2 : 2 * C * ((Real.log (n : ℝ)) ^ 2 * Real.sqrt (Real.log (n : ℝ))) <
        c * Real.sqrt (n : ℝ) := by
      have := mul_lt_mul_of_pos_left h1 (by positivity : 0 < 2 * C)
      have hmul : 2 * C * ((c / (2 * C)) * Real.sqrt (n : ℝ)) = c * Real.sqrt (n : ℝ) := by
        field_simp [hC.ne']
      linarith
    have hsqrt_log_pos : 0 < Real.sqrt (Real.log (n : ℝ)) := Real.sqrt_pos.mpr hlog_pos
    have hdiv := (lt_div_iff₀ hsqrt_log_pos).mpr (by linarith :
      2 * (C * (Real.log (n : ℝ)) ^ 2) * Real.sqrt (Real.log (n : ℝ)) < c * Real.sqrt (n : ℝ))
    rw [Real.sqrt_div hn_pos.le, mul_div_assoc']
    linarith
  have hstrict_nat : torusDegree (1 / (20 * (n : ℝ))) (andBool n) <
      symTorusDegree (1 / (20 * (n : ℝ))) (andBool n) := by
    exact_mod_cast lt_of_le_of_lt hu (lt_of_lt_of_le hlt_real hl)
  exact ⟨hu, hl, hstrict_nat⟩

/-- **Corollary 23 (Strict Asymptotic Degree Separation)**: eventually
$\overline{\deg}_{1/(20n)}(\mathrm{AND}_n) < \mathrm{symTorusDegree}_{1/(20n)}(\mathrm{AND}_n)$. -/
theorem corollary_23_strict_lt :
    ∃ N : ℕ, ∀ n ≥ N,
      torusDegree (1 / (20 * (n : ℝ))) (andBool n) <
        symTorusDegree (1 / (20 * (n : ℝ))) (andBool n) := by
  rcases corollary_23 with ⟨_, _, _, _, N, h⟩
  exact ⟨N, fun n hn ↦ (h n hn).2.2⟩

/-- **Corollary 23 (Asymptotic Ratio Zero)**: the ratio of asymmetric to symmetric
$\frac{1}{20n}$-approximate torus degree of $\mathrm{AND}_n$ converges to $0$ as $n \to \infty$. -/
theorem corollary_23_ratio_tendsto :
    Filter.Tendsto
      (fun n : ℕ ↦ (torusDegree (1 / (20 * (n : ℝ))) (andBool n) : ℝ) /
        (symTorusDegree (1 / (20 * (n : ℝ))) (andBool n) : ℝ))
      Filter.atTop (nhds 0) := by
  rcases lemma_17_inv_20n with ⟨C, hC, hupper⟩
  rcases theorem_7_symTorusDeg with ⟨c, hc, N₀, hlower⟩
  have hlim : Filter.Tendsto
      (fun n : ℕ ↦ (C / c) * ((Real.log (n : ℝ)) ^ (5 / 2 : ℝ) / Real.sqrt (n : ℝ)))
      Filter.atTop (nhds 0) := by
    simpa using Filter.Tendsto.const_mul (C / c) tendsto_log_five_halves_div_sqrt_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · refine Filter.eventually_atTop.mpr ⟨0, fun n _ ↦ by positivity⟩
  · refine Filter.eventually_atTop.mpr ⟨max N₀ 2, fun n hn ↦ ?_⟩
    have hnN₀ : N₀ ≤ n := le_trans (le_max_left _ _) hn
    have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
    have hu := hupper n hn2
    have hl := hlower n hnN₀
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
    have hsqrt_pos : 0 < Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) :=
      Real.sqrt_pos.mpr (div_pos hn_pos hlog_pos)
    have hpow_eq : (Real.log (n : ℝ)) ^ (5 / 2 : ℝ) / Real.sqrt (n : ℝ) =
        (Real.log (n : ℝ)) ^ 2 / Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) := by
      have h52 : (Real.log (n : ℝ)) ^ (5 / 2 : ℝ) =
          (Real.log (n : ℝ)) ^ 2 * Real.sqrt (Real.log (n : ℝ)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (Real.log (n : ℝ)) 2,
          ← Real.rpow_add hlog_pos]
        norm_num
      rw [h52, Real.sqrt_div hn_pos.le]
      have hsq : Real.sqrt (Real.log (n : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr hlog_pos).ne'
      have hsn : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
      field_simp [hsq, hsn]
    rw [hpow_eq]
    calc (torusDegree (1 / (20 * (n : ℝ))) (andBool n) : ℝ) /
          (symTorusDegree (1 / (20 * (n : ℝ))) (andBool n) : ℝ)
        ≤ (C * (Real.log (n : ℝ)) ^ 2) / (c * Real.sqrt ((n : ℝ) / Real.log (n : ℝ))) :=
          div_le_div₀ (by positivity) hu (mul_pos hc hsqrt_pos) hl
      _ = (C / c) * ((Real.log (n : ℝ)) ^ 2 / Real.sqrt ((n : ℝ) / Real.log (n : ℝ))) := by
          ring

/-! ### Section 2: Conditional Answer to [4, Problem 6] (§4.1) -/

/-- **Conditional Error-Reduction Separation (§4.1)**: assuming `Conjecture5`, there exist
$C, c > 0$ and $N \in \mathbb{N}$ such that for all $n \ge N$, at error $\frac{1}{20n}$ we have
$\overline{\deg}_{1/(20n)}(\mathrm{AND}_n) \le C \log^2 n < c \sqrt{n / \log n} \le
\overline{\deg}_{1/(20n)}(\mathrm{MAJORITY}_n)$, whereas for infinitely many $n$ and every
$0 \le \varepsilon' < 2^{-(n+1)}$ both degrees coincide at full degree $n$. -/
theorem error_reduction_separation_of_conjecture5 (hConj : Conjecture5) :
    (∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N,
      (torusDegree (1 / (20 * (n : ℝ))) (andBool n) : ℝ) ≤ C * (Real.log (n : ℝ)) ^ 2 ∧
      c * Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) ≤
        (torusDegree (1 / (20 * (n : ℝ))) (Cslib.majority n) : ℝ) ∧
      torusDegree (1 / (20 * (n : ℝ))) (andBool n) <
        torusDegree (1 / (20 * (n : ℝ))) (Cslib.majority n)) ∧
    (∀ N : ℕ, ∃ n ≥ N, ∀ {ε' : ℝ}, 0 ≤ ε' → ε' < 1 / (2 : ℝ) ^ (n + 1) →
      torusDegree ε' (andBool n) = n ∧ torusDegree ε' (Cslib.majority n) = n) := by
  constructor
  · rcases lemma_17_inv_20n with ⟨C, hC, hupper⟩
    rcases hConj with ⟨c, hc, N₀, hmaj⟩
    have hlim := tendsto_log_five_halves_div_sqrt_atTop
    have hev := (hlim.eventually (gt_mem_nhds (by positivity : 0 < c / (2 * C)))).and
      (Filter.eventually_atTop.mpr ⟨max N₀ 2, fun _ hn ↦ hn⟩)
    rcases Filter.eventually_atTop.mp hev with ⟨N, hN⟩
    refine ⟨C, c, hC, hc, N, fun n hn ↦ ?_⟩
    rcases hN n hn with ⟨hratio, hn_ge⟩
    have hnN₀ : N₀ ≤ n := le_trans (le_max_left _ _) hn_ge
    have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn_ge
    have hu := hupper n hn2
    have hε0 : (0 : ℝ) ≤ 1 / (20 * (n : ℝ)) := by positivity
    obtain ⟨P, hPdeg, hP⟩ := exists_isTorusApprox_torusDegree hε0 (Cslib.majority n)
    have hl : c * Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) ≤
        (torusDegree (1 / (20 * (n : ℝ))) (Cslib.majority n) : ℝ) :=
      le_trans (hmaj n hnN₀ P hP) (by exact_mod_cast hPdeg)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
    have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hpow_eq : (Real.log (n : ℝ)) ^ (5 / 2 : ℝ) =
        (Real.log (n : ℝ)) ^ 2 * Real.sqrt (Real.log (n : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (Real.log (n : ℝ)) 2,
        ← Real.rpow_add hlog_pos]
      norm_num
    have hlt_real : C * (Real.log (n : ℝ)) ^ 2 < c * Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) := by
      have h1 : (Real.log (n : ℝ)) ^ (5 / 2 : ℝ) < (c / (2 * C)) * Real.sqrt (n : ℝ) :=
        (div_lt_iff₀ hsqrt_pos).mp hratio
      rw [hpow_eq] at h1
      have h2 : 2 * C * ((Real.log (n : ℝ)) ^ 2 * Real.sqrt (Real.log (n : ℝ))) <
          c * Real.sqrt (n : ℝ) := by
        have := mul_lt_mul_of_pos_left h1 (by positivity : 0 < 2 * C)
        have hmul : 2 * C * ((c / (2 * C)) * Real.sqrt (n : ℝ)) = c * Real.sqrt (n : ℝ) := by
          field_simp [hC.ne']
        linarith
      have hsqrt_log_pos : 0 < Real.sqrt (Real.log (n : ℝ)) := Real.sqrt_pos.mpr hlog_pos
      have hdiv := (lt_div_iff₀ hsqrt_log_pos).mpr (by linarith :
        2 * (C * (Real.log (n : ℝ)) ^ 2) * Real.sqrt (Real.log (n : ℝ)) < c * Real.sqrt (n : ℝ))
      rw [Real.sqrt_div hn_pos.le, mul_div_assoc']
      linarith
    have hstrict_nat : torusDegree (1 / (20 * (n : ℝ))) (andBool n) <
        torusDegree (1 / (20 * (n : ℝ))) (Cslib.majority n) := by
      exact_mod_cast lt_of_le_of_lt hu (lt_of_lt_of_le hlt_real hl)
    exact ⟨hu, hl, hstrict_nat⟩
  · intro N
    rcases theorem_18_maj_infinitely_many (max N 1) with ⟨n, hn, hmaj⟩
    refine ⟨n, le_trans (le_max_left _ _) hn, fun hε0 hε ↦ ?_⟩
    exact ⟨(theorem_18_and (le_trans (le_max_right _ _) hn) hε0 hε).2, (hmaj hε0 hε).2⟩

/-! ### Section 3: Non-Degenerate Joint-Hypothesis Witnesses -/

/-- Non-degenerate witness for `IsSymTorusApprox` and `IsTorusApproxWith`: on $n = 2$ variables,
the symmetric degree-$1$ polynomial $P(x_0, x_1) = \frac{1}{4}(x_0 + x_1)$ is a symmetric
torus $\frac{1}{4}$-approximation to $\mathrm{AND}_2$ with $Z = 0$. -/
theorem nonvacuity_torusApprox_sym :
    ∃ P : MvPolynomial (Fin 2) ℝ,
      P.totalDegree ≤ 1 ∧
      IsSymTorusApprox P (1 / 4) (andBool 2) ∧
      IsTorusApproxWith P (1 / 4) (andBool 2) 0 := by
  let P : MvPolynomial (Fin 2) ℝ :=
    MvPolynomial.C (1 / 4 : ℝ) * (MvPolynomial.X 0 + MvPolynomial.X 1)
  have hdeg : P.totalDegree ≤ 1 := by
    refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact le_trans (MvPolynomial.totalDegree_add _ _)
      (max_le (le_of_eq (MvPolynomial.totalDegree_X 0)) (le_of_eq (MvPolynomial.totalDegree_X 1)))
  have hsym : P.IsSymmetric := by
    intro σ
    have hsum : MvPolynomial.rename σ
          ((MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ)) =
        (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) := by
      simp only [map_add, MvPolynomial.rename_X]
      have h01 : σ 0 = 0 ∧ σ 1 = 1 ∨ σ 0 = 1 ∧ σ 1 = 0 := by
        have hne : (σ 0).val ≠ (σ 1).val := fun h ↦
          (by decide : (0 : Fin 2) ≠ 1) (σ.injective (Fin.ext h))
        have h0 : (σ 0).val = 0 ∨ (σ 0).val = 1 := by omega
        have h1 : (σ 1).val = 0 ∨ (σ 1).val = 1 := by omega
        rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
        · exact absurd (h0.trans h1.symm) hne
        · exact Or.inl ⟨Fin.ext h0, Fin.ext h1⟩
        · exact Or.inr ⟨Fin.ext h0, Fin.ext h1⟩
        · exact absurd (h0.trans h1.symm) hne
      rcases h01 with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · rw [h0, h1]
      · rw [h0, h1, add_comm]
    simp only [P, map_mul, MvPolynomial.rename_C, hsum]
  have hwith : IsTorusApproxWith P (1 / 4) (andBool 2) 0 := by
    intro a
    have heval : evalBool P a = (1 / 4 : ℝ) * (bitVal ℝ (a 0) + bitVal ℝ (a 1)) := by
      simp [P]
    rw [heval, ← setToBitString_bitStringToSet a, andBool_setToBitString]
    have huniv : bitStringToSet a = Finset.univ ↔ a 0 = true ∧ a 1 = true := by
      rw [Finset.eq_univ_iff_forall]
      constructor
      · intro h
        have h0 := (setToBitString_eq_true_iff (bitStringToSet a) 0).mpr (h 0)
        have h1 := (setToBitString_eq_true_iff (bitStringToSet a) 1).mpr (h 1)
        rw [setToBitString_bitStringToSet] at h0 h1
        exact ⟨h0, h1⟩
      · rintro ⟨h0, h1⟩ i
        rw [← setToBitString_eq_true_iff, setToBitString_bitStringToSet]
        have hi : i = 0 ∨ i = 1 := by
          have := i.isLt
          rcases (show i.val = 0 ∨ i.val = 1 by omega) with h | h
          · exact Or.inl (Fin.ext h)
          · exact Or.inr (Fin.ext h)
        rcases hi with rfl | rfl <;> assumption
    rw [show decide (bitStringToSet a = Finset.univ) = decide (a 0 = true ∧ a 1 = true) by
      simp [huniv]]
    cases h0 : a 0 <;> cases h1 : a 1 <;> simp [h0, h1, bitVal]
    norm_num
  exact ⟨P, hdeg, ⟨hsym, ⟨0, hwith⟩⟩, hwith⟩

/-- Non-degenerate witness for `IsGood` (and joint hypotheses of `lemma_14`): on $n = 2$, $d = 0$,
$\varepsilon = 1/8$, $Z = 0$, $\mathrm{AND}_2$ satisfies `IsGood 0 (andBool 2) (1 / 8) 0`. -/
theorem nonvacuity_isGood :
    IsGood 0 (andBool 2) (1 / 8) 0 := by
  have hlt := theorem_6_exact (n := 2) (d := 0) (ε := 1 / 8) (by omega) (by norm_num)
    (by norm_num)
  exact (theorem_8 (by norm_num) (andBool 2)).mp hlt 0

/-- Non-degenerate witness for `IsGoodSym` (and joint hypotheses of `lemma_20`): on $n = 2$,
$d = 0$, $\varepsilon = 1/10$, $Z = 0$, `andSym 2` satisfies `IsGoodSym 0 (andSym 2) (1 / 10) 0`
witnessed by $\psi = (1, -2, 1)$. -/
theorem nonvacuity_isGoodSym :
    IsGoodSym 0 (andSym 2) (1 / 10) 0 := by
  let ψ : Fin 3 → ℤ := ![1, -2, 1]
  have hnull : binomialMatrix 2 0 *ᵥ (fun i ↦ (ψ i : ℝ)) = 0 := by
    funext j
    rw [Fin.eq_zero j]
    rw [binomialMatrix_mulVec_apply]
    simp [Fin.sum_univ_three, ψ]
    norm_num
  have hodd : Odd (∑ i : Fin 3, ((andSym 2 i).toNat : ℤ) * ψ i) := by
    have hsum : (∑ i : Fin 3, ((andSym 2 i).toNat : ℤ) * ψ i) = 1 := by decide
    rw [hsum]
    exact odd_one
  have hl1 : l1Norm (fun i ↦ (ψ i : ℝ)) = 4 := by
    change ∑ i : Fin 3, |(ψ i : ℝ)| = 4
    simp [Fin.sum_univ_three, ψ]
    norm_num
  have hε : (1 / 10 : ℝ) < 1 / (2 * l1Norm (fun i ↦ (ψ i : ℝ))) := by
    rw [hl1]; norm_num
  exact isGoodSym_of_lemma_20 hnull hodd 0 hε

/-- Non-degenerate joint-hypothesis witness for repaired `theorem_11`: on $n = 2$, $d = 1$,
$f = \mathrm{AND}_2$, $\varepsilon = 1/4$, the polynomial $P(x_0, x_1) = \frac{1}{4}(x_0 + x_1)$
and $Z = 0$ satisfy all hypotheses of `theorem_11` simultaneously. -/
theorem nonvacuity_theorem_11 :
    ∃ (P : MvPolynomial (Fin 2) ℝ) (Z : BitString 2 → ℤ),
      P.totalDegree ≤ 1 ∧
      IsTorusApproxWith P (1 / 4) (andBool 2) Z ∧
      (∀ b : BitString 2, weight b ≤ 1 → Z b = 0 ∧ andBool 2 b = false) := by
  rcases nonvacuity_torusApprox_sym with ⟨P, hdeg, _, hwith⟩
  refine ⟨P, 0, hdeg, hwith, fun b hb ↦ ⟨rfl, ?_⟩⟩
  rw [← setToBitString_bitStringToSet b, andBool_setToBitString, decide_eq_false_iff_not]
  intro huniv
  have hcard : weight b = 2 := by
    rw [← card_bitStringToSet, huniv, Finset.card_univ, Fintype.card_fin]
  omega

/-- Non-degenerate joint-hypothesis witness for `theorem_12`: on $n = 2$, $d = 0$,
$f = \mathrm{AND}_2$, $a = \{0, 1\}$, $a' = \{0\}$, and $Z(1, 1) = 1$ (zero elsewhere), all
hypotheses of `theorem_12` hold simultaneously (and hence `IsGood 0 (andBool 2) (1 / 40) Z`). -/
theorem nonvacuity_theorem_12 :
    let a : Finset (Fin 2) := Finset.univ
    let a' : Finset (Fin 2) := {0}
    let Z : BitString 2 → ℤ := fun b ↦ if b = setToBitString Finset.univ then 1 else 0
    (1 ≤ (2 : ℕ)) ∧
    ((0 : ℝ) < Real.sqrt (2 : ℝ) - 1) ∧
    ((0 + 1) ^ 2 ≤ a.card) ∧
    (a' ⊆ a) ∧
    (a'.card = a.card - (0 + 1) ^ 2) ∧
    (1 / Real.sqrt (2 : ℝ) <
      |(Z (setToBitString a) : ℝ) + theorem12R 0 (andBool 2) Z a a' +
        bitVal ℝ (andBool 2 (setToBitString a)) / 2|) := by
  intro a a' Z
  have hsqrt : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hR : theorem12R 0 (andBool 2) Z a a' = 0 := by
    refine theorem12R_eq_zero_of_forall_zero (by simp [a]) fun b _ _ hblt ↦ ?_
    change (Z (setToBitString b) : ℝ) + bitVal ℝ (andBool 2 (setToBitString b)) / 2 = 0
    have hne_set : b ≠ Finset.univ := fun h ↦ by subst h; simp [a] at hblt
    have hne : setToBitString b ≠ setToBitString Finset.univ := fun h ↦ by
      have := congrArg bitStringToSet h
      simp only [bitStringToSet_setToBitString] at this
      exact hne_set this
    have hf : andBool 2 (setToBitString b) = false := by
      rw [andBool_setToBitString, decide_eq_false_iff_not]; exact hne_set
    simp [Z, hne, hf, bitVal]
  have hf : andBool 2 (setToBitString a) = true := by
    rw [andBool_setToBitString]; simp [a]
  have hZa : Z (setToBitString a) = 1 := by simp [Z, a]
  have hval : 1 / Real.sqrt (2 : ℝ) <
      |(Z (setToBitString a) : ℝ) + theorem12R 0 (andBool 2) Z a a' +
        bitVal ℝ (andBool 2 (setToBitString a)) / 2| := by
    rw [hR, hf, hZa]
    simp only [bitVal, ↓reduceIte, Int.cast_one]
    have hdiv : 1 / Real.sqrt (2 : ℝ) < 1 := (div_lt_one (by positivity)).mpr hsqrt
    have habs : |(1 : ℝ) + 0 + 1 / 2| = 3 / 2 := by norm_num
    rw [habs]
    linarith
  exact ⟨by omega, by linarith, by simp [a], Finset.subset_univ _, by simp [a, a'], hval⟩

end Papers.lipics_itcs_2026_88

end
