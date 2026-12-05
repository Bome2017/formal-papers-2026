module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jay Jorgenson, Anders Karlsson, Lejla
   Smajlović, "Resultants, Recursive Formulas and Binet Formulas for $\textrm{SU}(N)$ Verlinde
   Sums", arXiv:2609.36088, https://arxiv.org/abs/2609.36088. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.LinearRecurrence.Lucas
public import Papers.arxiv_2609_36088.ReductionBounds
public import Papers.arxiv_2609_36088.Resultant

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Main Theorem, Classical Binet Formula, and Algorithm Synthesis

This module packages the four parts of the Main Theorem (`thm:main`), the classical Binet formula
for the Fibonacci numbers (`eq:Classical_Binet`), and the end-to-end algorithmic pipeline
(`sec:algorithm`) from Jorgenson, Karlsson, and Smajlović, *Resultants, Recursive Formulas and
Binet Formulas for $\mathrm{SU}(N)$ Verlinde Sums* (`arXiv:2609.36088`, `v1`), verified under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2609.36088».classical_fib_binet`: classical Binet formula `eq:Classical_Binet`
  for `Nat.fib`, proved via `LinearRecurrence.sub_mul_lucasU_eq_sub_pow` and
  `LinearRecurrence.lucasU_one_neg_one_eq_fib`.
* `Papers.«arxiv-2609.36088».main_theorem_part1`, `main_theorem_part2`, `main_theorem_part3`,
  `main_theorem_part4`, `main_theorem`: the four parts of `thm:main` (resultant decomposition and
  root extraction, formal and analytic generating function with uniform/absolute convergence,
  unreduced linear recursion of order at most $M_N(m)$, and Binet formula).
* `Papers.«arxiv-2609.36088».eq_of_isSolution_eq_lt_order`,
  `Papers.«arxiv-2609.36088».verlinde_algorithm`: synthesis of the four-step evaluation algorithm
  (`sec:algorithm`) together with the minimal rational recurrence of order $K_{\min}(N, m)$
  (`thm:minrec`) and seed uniqueness.

## Source correspondence

* `JKS_SUN_26Sep_AK.tex`, Section 1 (`thm:main`, `eq:resultant`, `eq:Classical_Binet`,
  `sec:algorithm`, lines 155–234), `arXiv:2609.36088`.
-/

public section

namespace Papers.arxiv_2609_36088

open Complex Polynomial

/-! ### Classical Binet formula (`eq:Classical_Binet`) -/

/-- Classical Binet formula for the Fibonacci sequence (`eq:Classical_Binet`): for all $n \ge 0$,
$F_n = \frac{1}{\sqrt{5}}\bigl[(\frac{1+\sqrt{5}}{2})^n - (\frac{1-\sqrt{5}}{2})^n\bigr]$. -/
theorem classical_fib_binet (n : ℕ) :
    (Nat.fib n : ℝ) =
      (1 / Real.sqrt 5) * (((1 + Real.sqrt 5) / 2) ^ n - ((1 - Real.sqrt 5) / 2) ^ n) := by
  let α : ℝ := (1 + Real.sqrt 5) / 2
  let β : ℝ := (1 - Real.sqrt 5) / 2
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsum : α + β = 1 := by simp only [α, β]; ring
  have hprod : α * β = -1 := by simp only [α, β]; linear_combination -(1 / 4 : ℝ) * hsq
  have hdiff : α - β = Real.sqrt 5 := by simp only [α, β]; ring
  have hsqrt_ne : Real.sqrt 5 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hbin := LinearRecurrence.sub_mul_lucasU_eq_sub_pow α β n
  rw [hsum, hprod, hdiff, LinearRecurrence.lucasU_one_neg_one_eq_fib] at hbin
  calc
    (Nat.fib n : ℝ) = (Real.sqrt 5)⁻¹ * (Real.sqrt 5 * (Nat.fib n : ℝ)) := by
      rw [← mul_assoc, inv_mul_cancel₀ hsqrt_ne, one_mul]
    _ = (1 / Real.sqrt 5) * (((1 + Real.sqrt 5) / 2) ^ n - ((1 - Real.sqrt 5) / 2) ^ n) := by
      rw [hbin, one_div]

/-! ### Main Theorem (`thm:main`) -/

/-- Algebraic integrality helper: every rescaled Binet base $y_a = c_{N, m} / a$ is algebraic
over $\mathbb{Q}$. -/
theorem isAlgebraic_binetBase {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) {a : ℝ}
    (ha : a ∈ distinctRoots m N) : IsAlgebraic ℚ (binetBase m N a) := by
  obtain ⟨Q, hQmon, hQmap⟩ := exists_ratPoly_minimalVerlindePoly hN hm
  refine ⟨Q, hQmon.ne_zero, ?_⟩
  rw [Polynomial.aeval_def, ← Polynomial.eval_map, hQmap, minimalVerlindePoly_def,
    Polynomial.eval_prod]
  exact Finset.prod_eq_zero ha (by simp)

/-- Part (i) of the Main Theorem (`thm:main`, `eq:resultant`): resultant decomposition of
$\widetilde{D}_N(w)$, sign formula for $\varepsilon_{N, m}$, and root extraction of
$D_N(w)^{(N-1)!}$ for $w \ne 0$. -/
theorem main_theorem_part1 {N m : ℕ} (hN : 2 ≤ N) (hm : N < m) :
    let f : ℝ[X] :=
      C (resultantSign N m : ℝ) * X ^ (m ^ (N - 1) - alcoveCard N m * (N - 1).factorial)
    widetildeD m N ℝ = f * verlindePoly m N ^ (N - 1).factorial ∧
      (3 ≤ N → resultantSign N m = 1) ∧
      (N = 2 → resultantSign N m = (-1 : ℤ) ^ (m - 1)) ∧
      ∀ w : ℝ, w ≠ 0 →
        (verlindePoly m N).eval w ^ (N - 1).factorial =
          (f.eval w)⁻¹ * (widetildeD m N ℝ).eval w := by
  have hm1 : 1 ≤ m := by omega
  intro f
  have hsign_ne : (resultantSign N m : ℝ) ≠ 0 := by
    rw [resultantSign_def]
    split_ifs <;> simp
  refine ⟨widetildeD_eq hN hm1, fun hN3 ↦ resultantSign_of_three_le hN3 m,
    fun hN2 ↦ hN2 ▸ resultantSign_two m, fun w hw ↦ ?_⟩
  have hf_ne :
      (resultantSign N m : ℝ) * w ^ (m ^ (N - 1) - alcoveCard N m * (N - 1).factorial) ≠ 0 :=
    mul_ne_zero hsign_ne (pow_ne_zero _ hw)
  rw [widetildeD_eq hN hm1]
  simp only [f, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  rw [← mul_assoc, inv_mul_cancel₀ hf_ne, one_mul]

/-- Part (ii) of the Main Theorem (`thm:main`): formal power series generating function, uniform
and absolute convergence on every closed ball $|\tau| \le R < \min_x r_x / c_{N, m}$ and every
compact subset of the open disk, and analytic agreement on $|\tau| < \min_x r_x / c_{N, m}$. -/
theorem main_theorem_part2 {N m : ℕ} (hN : 2 ≤ N) (hm : N < m) :
    verlindeSum 0 N m = 2 * (alcoveCard N m : ℝ) ∧
      verlindePowerSeries N m =
        2 * (PowerSeries.C (alcoveCard N m : ℝ) -
          PowerSeries.C (verlindeScale N m : ℝ) * PowerSeries.X *
            (((verlindePoly m N).derivative.comp
              (C (verlindeScale N m : ℝ) * X) : ℝ[X]) : PowerSeries ℝ) *
            (verlindeDenomPoly m N : PowerSeries ℝ)⁻¹) ∧
      0 < minAlcoveRoot m N (by omega) (by omega) / (verlindeScale N m : ℝ) ∧
      (∀ R : ℝ, R < minAlcoveRoot m N (by omega) (by omega) / (verlindeScale N m : ℝ) →
        TendstoUniformlyOn
          (fun k τ ↦ ∑ n ∈ Finset.range k, (verlindeSum n N m : ℂ) * τ ^ n)
          (fun τ ↦ ∑' n : ℕ, (verlindeSum n N m : ℂ) * τ ^ n)
          Filter.atTop {τ : ℂ | ‖τ‖ ≤ R} ∧
        TendstoUniformlyOn
          (fun k τ ↦ ∑ n ∈ Finset.range k, ‖(verlindeSum n N m : ℂ) * τ ^ n‖)
          (fun τ ↦ ∑' n : ℕ, ‖(verlindeSum n N m : ℂ) * τ ^ n‖)
          Filter.atTop {τ : ℂ | ‖τ‖ ≤ R}) ∧
      (∀ K : Set ℂ, IsCompact K →
        K ⊆ {τ : ℂ | ‖τ‖ < minAlcoveRoot m N (by omega) (by omega) / (verlindeScale N m : ℝ)} →
        TendstoUniformlyOn
          (fun k τ ↦ ∑ n ∈ Finset.range k, (verlindeSum n N m : ℂ) * τ ^ n)
          (fun τ ↦ ∑' n : ℕ, (verlindeSum n N m : ℂ) * τ ^ n)
          Filter.atTop K) ∧
      (∀ τ : ℂ, ‖τ‖ < minAlcoveRoot m N (by omega) (by omega) / (verlindeScale N m : ℝ) →
        Summable (fun n : ℕ ↦ ‖(verlindeSum n N m : ℂ) * τ ^ n‖) ∧
        ∑' n : ℕ, (verlindeSum n N m : ℂ) * τ ^ n =
          2 * ((alcoveCard N m : ℂ) - ((verlindeScale N m : ℂ) * τ) *
            (Polynomial.aeval ((verlindeScale N m : ℂ) * τ) (verlindePoly m N).derivative /
              Polynomial.aeval ((verlindeScale N m : ℂ) * τ) (verlindePoly m N)))) :=
  ⟨verlindeSum_zero N m,
   verlindePowerSeries_eq_formal (by omega) N,
   minAlcoveRoot_div_scale_pos (by omega) (by omega),
   fun _ hR ↦ ⟨verlindeSeries_tendstoUniformlyOn_closedBall (by omega) (by omega) hR,
     verlindeSeries_norm_tendstoUniformlyOn_closedBall (by omega) (by omega) hR⟩,
   fun _ hK hKsub ↦ verlindeSeries_tendstoUniformlyOn_compact (by omega) (by omega) hK hKsub,
   fun _ hτ ↦ ⟨summable_norm_verlindeSeries_term (by omega) (by omega) hτ,
     tsum_verlindeSum_eq (by omega) (by omega) hτ⟩⟩

/-- Part (iii) of the Main Theorem (`thm:main`): for $Q_N(\tau) = D_N(c_{N, m} \tau)$ and
$P_N(\tau) = 2(M_N(m) Q_N(\tau) - c_{N, m} \tau D_N'(c_{N, m} \tau))$, the sequence
$(V_n(N, m))_{n \ge 0}$ satisfies the fixed-$(N, m)$ constant-coefficient linear recursion of order
at most $M_N(m)$. -/
theorem main_theorem_part3 {N m : ℕ} (hN : 2 ≤ N) (hm : N < m) :
    (verlindeDenomPoly m N).natDegree = alcoveCard N m ∧
      (verlindeNumerPoly m N).natDegree ≤ alcoveCard N m - 1 ∧
      ∀ n : ℕ, ∑ k ∈ Finset.Icc 0 (min n (alcoveCard N m)),
        (verlindeDenomPoly m N).coeff k * verlindeSum (n - k) N m =
          if n ≤ alcoveCard N m then (verlindeNumerPoly m N).coeff n else 0 :=
  ⟨natDegree_verlindeDenomPoly (by omega) (by omega),
   natDegree_verlindeNumerPoly_le (by omega) (by omega),
   verlindeSum_unreduced_recursion (by omega) (by omega)⟩

/-- Part (iv) of the Main Theorem (`thm:main`): Binet formula
$V_n(N, m) = 2 \sum_a \mu(a) y_a^n$ for all $n \ge 1$ over distinct algebraic roots
$a \in \{r_x\}$ and algebraic rescaled reciprocals $y_a = c_{N, m} / a$. -/
theorem main_theorem_part4 {N m : ℕ} (hN : 2 ≤ N) (hm : N < m) :
    (∀ a ∈ distinctRoots m N,
      binetBase m N a = (verlindeScale N m : ℝ) / a ∧
        0 < a ∧ IsIntegral ℤ a ∧ IsAlgebraic ℚ (binetBase m N a)) ∧
      (∀ n : ℕ, 1 ≤ n →
        verlindeSum n N m =
          2 * ∑ a ∈ distinctRoots m N, (rootMult m N a : ℝ) * binetBase m N a ^ n) :=
  ⟨fun _ ha ↦ ⟨binetBase_def m N _, distinctRoots_pos m N _ ha,
    let ⟨_, hx, hxa⟩ := mem_distinctRoots_iff.mp ha
    hxa ▸ isIntegral_alcoveRoot hx, isAlgebraic_binetBase (by omega) (by omega) ha⟩,
   fun _ hn ↦ verlindeSum_eq_binet hn N m⟩

/-- Complete Main Theorem (`thm:main`, parts (i)–(iv)) for $N \ge 2$ and $m > N$. -/
theorem main_theorem {N m : ℕ} (hN : 2 ≤ N) (hm : N < m) :
    (let f : ℝ[X] :=
        C (resultantSign N m : ℝ) * X ^ (m ^ (N - 1) - alcoveCard N m * (N - 1).factorial);
      widetildeD m N ℝ = f * verlindePoly m N ^ (N - 1).factorial ∧
        (3 ≤ N → resultantSign N m = 1) ∧
        (N = 2 → resultantSign N m = (-1 : ℤ) ^ (m - 1)) ∧
        ∀ w : ℝ, w ≠ 0 →
          (verlindePoly m N).eval w ^ (N - 1).factorial =
            (f.eval w)⁻¹ * (widetildeD m N ℝ).eval w) ∧
      (verlindeSum 0 N m = 2 * (alcoveCard N m : ℝ) ∧
        verlindePowerSeries N m =
          2 * (PowerSeries.C (alcoveCard N m : ℝ) -
            PowerSeries.C (verlindeScale N m : ℝ) * PowerSeries.X *
              (((verlindePoly m N).derivative.comp
                (C (verlindeScale N m : ℝ) * X) : ℝ[X]) : PowerSeries ℝ) *
              (verlindeDenomPoly m N : PowerSeries ℝ)⁻¹) ∧
        (∀ R : ℝ, R < minAlcoveRoot m N (by omega) (by omega) / (verlindeScale N m : ℝ) →
          TendstoUniformlyOn
            (fun k τ ↦ ∑ n ∈ Finset.range k, (verlindeSum n N m : ℂ) * τ ^ n)
            (fun τ ↦ ∑' n : ℕ, (verlindeSum n N m : ℂ) * τ ^ n)
            Filter.atTop {τ : ℂ | ‖τ‖ ≤ R}) ∧
        (∀ τ : ℂ, ‖τ‖ < minAlcoveRoot m N (by omega) (by omega) / (verlindeScale N m : ℝ) →
          Summable (fun n : ℕ ↦ ‖(verlindeSum n N m : ℂ) * τ ^ n‖) ∧
          ∑' n : ℕ, (verlindeSum n N m : ℂ) * τ ^ n =
            2 * ((alcoveCard N m : ℂ) - ((verlindeScale N m : ℂ) * τ) *
              (Polynomial.aeval ((verlindeScale N m : ℂ) * τ) (verlindePoly m N).derivative /
                Polynomial.aeval ((verlindeScale N m : ℂ) * τ) (verlindePoly m N))))) ∧
      ((verlindeDenomPoly m N).natDegree = alcoveCard N m ∧
        (verlindeNumerPoly m N).natDegree ≤ alcoveCard N m - 1 ∧
        ∀ n : ℕ, ∑ k ∈ Finset.Icc 0 (min n (alcoveCard N m)),
          (verlindeDenomPoly m N).coeff k * verlindeSum (n - k) N m =
            if n ≤ alcoveCard N m then (verlindeNumerPoly m N).coeff n else 0) ∧
      (∀ n : ℕ, 1 ≤ n →
        verlindeSum n N m =
          2 * ∑ a ∈ distinctRoots m N, (rootMult m N a : ℝ) * binetBase m N a ^ n) :=
  let p1 := main_theorem_part1 hN hm
  let p2 := main_theorem_part2 hN hm
  let p3 := main_theorem_part3 hN hm
  let p4 := main_theorem_part4 hN hm
  ⟨p1, ⟨p2.1, p2.2.1, fun R hR ↦ (p2.2.2.2.1 R hR).1, p2.2.2.2.2.2⟩, p3, p4.2⟩

/-! ### Seed uniqueness and end-to-end algorithm (`sec:algorithm`) -/

/-- Two solutions of a linear recurrence over a commutative ring that agree on the initial
`E.order` terms coincide everywhere. -/
theorem eq_of_isSolution_eq_lt_order {R : Type*} [CommRing R] {E : LinearRecurrence R}
    {u v : ℕ → R} (hu : E.IsSolution u) (hv : E.IsSolution v)
    (hinit : ∀ i < E.order, u i = v i) (n : ℕ) : u n = v n := by
  induction n using Nat.strong_induction_on with | _ n ih =>
    by_cases hn : n < E.order
    · exact hinit n hn
    · have hsub : n - E.order + E.order = n := Nat.sub_add_cancel (by omega)
      rw [← hsub, hu (n - E.order), hv (n - E.order)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [ih (n - E.order + i.1) (by omega)]

/-- End-to-end algorithmic evaluation theorem (`sec:algorithm`, combining `thm:resultant`,
`cor:extract`, `thm:binet`, `lem:galois`, `cor:kmin-bound`, and `thm:minrec`): from the resultant
of $Q(u) = u^m - 1$ and $W_N$ one extracts the integral polynomial $D_N(w)$ whose rational
irreducible factors have degree dividing $\varphi(m)/2$, yielding the Binet formula for all
$n \ge 1$ and the unique rational minimal linear recurrence of order $K_{\min}(N, m) \le B(N, m)$
determined by the first $K_{\min}(N, m)$ seeds $V_1(N, m), \dots, V_{K_{\min}(N, m)}(N, m)$. -/
theorem verlinde_algorithm {N m : ℕ} (hN : 2 ≤ N) (hm : N < m) :
    (widetildeD m N ℝ =
      C (resultantSign N m : ℝ) * X ^ (m ^ (N - 1) - alcoveCard N m * (N - 1).factorial) *
        verlindePoly m N ^ (N - 1).factorial) ∧
      (verlindePoly m N = (verlindeIntPoly m N).map (Int.castRingHom ℝ) ∧
        verlindePoly m N = ∏ a ∈ distinctRoots m N, (X - C a) ^ rootMult m N a ∧
        ∀ q : ℚ[X], Irreducible q → q ∣ (verlindeIntPoly m N).map (Int.castRingHom ℚ) →
          q.natDegree ∣ Nat.totient m / 2) ∧
      (∀ n : ℕ, 1 ≤ n →
        verlindeSum n N m =
          2 * ∑ a ∈ distinctRoots m N, (rootMult m N a : ℝ) * binetBase m N a ^ n) ∧
      (IsLeast
          {d : ℕ | ∃ E : LinearRecurrence ℝ, E.order = d ∧ E.IsSolution (verlindeShiftSeq N m)}
          (kMin N m) ∧
        kMin N m ≤ braceletCount N m ∧
        (∃ E : LinearRecurrence ℚ,
          E.order = kMin N m ∧ E.map (algebraMap ℚ ℝ) = minimalVerlindeRecurrence N m) ∧
        ∀ u : ℕ → ℝ, (minimalVerlindeRecurrence N m).IsSolution u →
          (∀ i < kMin N m, u i = verlindeSum (i + 1) N m) →
          ∀ n : ℕ, 1 ≤ n → verlindeSum n N m = u (n - 1)) := by
  refine ⟨widetildeD_eq hN (by omega),
    ⟨(map_verlindeIntPoly (by omega) (by omega)).symm, verlindePoly_eq_prod_distinctRoots m N,
     fun q hq hdvd ↦ natDegree_dvd_totient_div_two_of_irreducible_dvd_verlindePoly (by omega)
       (by omega) hq hdvd⟩,
    fun _ hn ↦ verlindeSum_eq_binet hn N m,
    isLeast_verlindeShiftSeq_recurrence_order (by omega) (by omega),
    kMin_le_braceletCount (by omega) (by omega),
    exists_rat_minimalVerlindeRecurrence (by omega) (by omega),
    fun u hu hinit n hn ↦ ?_⟩
  have hshift := eq_of_isSolution_eq_lt_order (minimalVerlindeRecurrence_isSolution N m) hu
    (fun i hi ↦ by
      rw [verlindeShiftSeq_def]
      exact (hinit i (minimalVerlindeRecurrence_order N m ▸ hi)).symm)
    (n - 1)
  have hn1 : n - 1 + 1 = n := Nat.sub_add_cancel hn
  simpa [verlindeShiftSeq_def, hn1] using hshift

end Papers.arxiv_2609_36088
