module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Chen, Wenxiang Zhu, "A Snail Race
   Problem", arXiv:2607.02085, https://arxiv.org/abs/2607.02085. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_02085/README.md.
-/

public import Papers.arxiv_2607_02085.GeneratingFunctions
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Remark 8 and Example 9 ($m = 3$) for Exponential Generating Functions (Section 3)

Formalization of Remark 8 (parts (1)–(2)) and Example 9 ($m = 3$, `\eqref{gf1}` and
`\eqref{gf2}`) from `SnailRaceProblem_with_author_details.tex` (`lines 272–317`) of Yu Chen and
Wenxiang Zhu, *A Snail Race Problem* (`arXiv:2607.02085`).

## Main declarations

- `Papers.arxiv_2607_02085.remark_sum_snailRaceEGFFun`: $\sum_{k=0}^\infty g_{m,k}(x) = (2 -
  e^x)^{-1}$ for $|x| < \log 2$.
- `Papers.arxiv_2607_02085.hasSum_orderedBell_egf`,
  `Papers.arxiv_2607_02085.remark_tsum_snailRaceEGFFun_eq_tsum_orderedBell`: $\sum_{n=0}^\infty
  J_n x^n / n! = (2 - e^x)^{-1}$ and $\sum_{k=0}^\infty g_{m,k}(x) = \sum_{n=0}^\infty J_n x^n /
  n!$ for $|x| < \log 2$ and $m \ge 1$.
- `Papers.arxiv_2607_02085.remark_tendsto_expTaylorPoly`,
  `Papers.arxiv_2607_02085.remark_tendsto_snailRaceEGFFun_zero`: $\lim_{m \to \infty}
  T_{m-1}(x) = e^x$ and $\lim_{m \to \infty} g_{m,0}(x) = (2 - e^x)^{-1}$.
- `Papers.arxiv_2607_02085.example_m3_taylorPoly`, `Papers.arxiv_2607_02085.example_m3_formula`,
  `Papers.arxiv_2607_02085.example_m3_k0`, `Papers.arxiv_2607_02085.example_m3_k0_egf`,
  `Papers.arxiv_2607_02085.example_m3_k1`, `Papers.arxiv_2607_02085.example_m3_k1_egf`:
  explicit $m = 3$ generating functions, coefficients ($r_3(5,0) = 450$, $r_3(5,1) = 91$,
  $r_3(6,1) = 973$), and Taylor remainders $O(x^6)$ and $O(x^7)$ for both the closed-form
  formulas and `snailRaceEGFFun 3 0`, `snailRaceEGFFun 3 1`.

## Source correspondence

- `SnailRaceProblem_with_author_details.tex` (`arXiv:2607.02085`):
  - Remark 8 (`lines 272–287`): `remark_sum_snailRaceEGFFun`, `hasSum_orderedBell_egf`,
    `remark_tsum_snailRaceEGFFun_eq_tsum_orderedBell`, `remark_tendsto_expTaylorPoly`,
    `remark_tendsto_snailRaceEGFFun_zero`.
  - Example 9 (`lines 289–317`, `\eqref{gf1}`, `\eqref{gf2}`): `example_m3_taylorPoly`,
    `example_m3_formula`, `example_m3_k0`, `example_m3_k0_egf`, `example_m3_k1`,
    `example_m3_k1_egf`.

## Formalization notes

None.
-/

public section

open Finset Filter Topology

namespace Papers.arxiv_2607_02085

/-- For $|x| < \log 2$ and $m \ge 1$, the generating functions $g_{m, k}(x)$ sum over $k \ge 0$
to $(2 - e^x)^{-1}$. -/
theorem remark_sum_snailRaceEGFFun {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : |x| < Real.log 2) :
    HasSum (fun k : ℕ ↦ snailRaceEGFFun m k x) (1 / (2 - Real.exp x)) := by
  have hconv := abs_sum_taylor_lt_one_of_lt_log_two (m := m) hx
  have hden_pos : 0 < 2 - expTaylorPoly (m - 1) x := two_sub_expTaylorPoly_pos hconv
  have hden_ne : 2 - expTaylorPoly (m - 1) x ≠ 0 := hden_pos.ne'
  have hexp_lt : Real.exp |x| < 2 := by
    calc Real.exp |x| < Real.exp (Real.log 2) := Real.exp_strictMono hx
    _ = 2 := Real.exp_log (by norm_num)
  have hexp_x_lt : Real.exp x < 2 := (Real.exp_le_exp.mpr (le_abs_self x)).trans_lt hexp_lt
  let q := (Real.exp x - expTaylorPoly (m - 1) x) / (2 - expTaylorPoly (m - 1) x)
  have hq_norm : ‖q‖ < 1 := by
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hden_pos, div_lt_one hden_pos]
    have htail := hasSum_exp_tail_real hm x
    have htail_abs : |Real.exp x - expTaylorPoly (m - 1) x| ≤
        Real.exp |x| - expTaylorPoly (m - 1) |x| := by
      have hdiff : Real.exp x - expTaylorPoly (m - 1) x =
          ∑' i : ℕ, if m ≤ i then x ^ i / (i.factorial : ℝ) else 0 := htail.tsum_eq.symm
      have hdiff_abs : Real.exp |x| - expTaylorPoly (m - 1) |x| =
          ∑' i : ℕ, if m ≤ i then |x| ^ i / (i.factorial : ℝ) else 0 :=
        (hasSum_exp_tail_real hm |x|).tsum_eq.symm
      rw [hdiff, hdiff_abs]
      have hs1 : Summable fun i : ℕ ↦ ‖if m ≤ i then x ^ i / (i.factorial : ℝ) else 0‖ := by
        refine (hasSum_exp_tail_real hm |x|).summable.congr fun i ↦ ?_
        by_cases hi : m ≤ i
        · simp [hi, Real.norm_eq_abs]
        · simp [hi]
      refine (norm_tsum_le_tsum_norm hs1).trans_eq (tsum_congr fun i ↦ ?_)
      by_cases hi : m ≤ i
      · simp [hi, Real.norm_eq_abs]
      · simp [hi]
    have hm1_abs : |expTaylorPoly (m - 1) x - 1| ≤ expTaylorPoly (m - 1) |x| - 1 := by
      have hpoly : ∀ y : ℝ, expTaylorPoly (m - 1) y - 1 =
          ∑ i ∈ Finset.Icc 1 (m - 1), y ^ i / (i.factorial : ℝ) := fun y ↦ by
        cases m with
        | zero => simp
        | succ m =>
          rw [expTaylorPoly_def, Nat.add_sub_cancel]
          have h0 : Finset.range (m + 1) = insert 0 (Finset.Icc 1 m) := by
            ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
          rw [h0, Finset.sum_insert (by simp)]; simp
      rw [hpoly x, hpoly |x|]
      refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
      rw [abs_div, abs_pow, Nat.abs_cast]
    have htri : |Real.exp x - expTaylorPoly (m - 1) x| + |expTaylorPoly (m - 1) x - 1| < 1 := by
      linarith
    have h2 : 1 - |expTaylorPoly (m - 1) x - 1| ≤ 2 - expTaylorPoly (m - 1) x := by
      linarith [le_abs_self (expTaylorPoly (m - 1) x - 1)]
    linarith
  have hgeom :=
    (hasSum_geometric_of_norm_lt_one hq_norm).mul_left (1 / (2 - expTaylorPoly (m - 1) x))
  have hcongr : (fun k : ℕ ↦ (1 / (2 - expTaylorPoly (m - 1) x)) * q ^ k) =
      fun k : ℕ ↦ snailRaceEGFFun m k x := by
    ext k
    rw [snailRaceEGFFun_eq hm k hconv]
    dsimp only [q]
    rw [div_pow, div_mul_div_comm, one_mul, ← pow_succ']
  rw [hcongr] at hgeom
  have hval : (1 / (2 - expTaylorPoly (m - 1) x)) * (1 - q)⁻¹ = 1 / (2 - Real.exp x) := by
    dsimp only [q]
    have h1mq : 1 - (Real.exp x - expTaylorPoly (m - 1) x) / (2 - expTaylorPoly (m - 1) x) =
        (2 - Real.exp x) / (2 - expTaylorPoly (m - 1) x) := by
      field_simp [hden_ne]; ring
    have h2e : 2 - Real.exp x ≠ 0 := by linarith
    rw [h1mq, inv_div]
    field_simp [hden_ne, h2e]
  exact hval ▸ hgeom

/-- Ordered Bell exponential generating function: for $|x| < \log 2$,
$\sum_{n=0}^\infty J_n x^n / n! = \frac{1}{2 - e^x}$. -/
theorem hasSum_orderedBell_egf {x : ℝ} (hx : |x| < Real.log 2) :
    HasSum (fun n : ℕ ↦ (Nat.orderedBell n : ℝ) * x ^ n / (n.factorial : ℝ))
      (1 / (2 - Real.exp x)) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hq : |x| / Real.log 2 < 1 := (div_lt_one hlog).mpr hx
  have hgeom : Summable fun n : ℕ ↦ (|x| / Real.log 2) ^ n :=
    (hasSum_geometric_of_lt_one (div_nonneg (abs_nonneg x) hlog.le) hq).summable
  have hle : ∀ n : ℕ, ‖(Nat.orderedBell n : ℝ) * x ^ n / (n.factorial : ℝ)‖ ≤
      (|x| / Real.log 2) ^ n := fun n ↦ by
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, Nat.abs_cast, Nat.abs_cast, div_pow]
    have hnfac : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    have hlogpow : (0 : ℝ) < (Real.log 2) ^ n := pow_pos hlog n
    have h1 : (Nat.orderedBell n : ℝ) / (n.factorial : ℝ) ≤ ((Real.log 2) ^ n)⁻¹ := by
      rw [div_le_iff₀ hnfac, inv_mul_eq_div, le_div_iff₀ hlogpow]
      have h2 := Nat.orderedBell_le_div_log_two_pow_mul_factorial n
      rw [one_div, inv_pow, mul_comm, ← div_eq_mul_inv, le_div_iff₀ hlogpow] at h2
      linarith
    calc
      (Nat.orderedBell n : ℝ) * |x| ^ n / (n.factorial : ℝ)
          = ((Nat.orderedBell n : ℝ) / (n.factorial : ℝ)) * |x| ^ n := by ring
      _ ≤ ((Real.log 2) ^ n)⁻¹ * |x| ^ n :=
          mul_le_mul_of_nonneg_right h1 (pow_nonneg (abs_nonneg x) n)
      _ = |x| ^ n / (Real.log 2) ^ n := by rw [inv_mul_eq_div]
  have hs_bell_norm : Summable fun n : ℕ ↦ ‖(Nat.orderedBell n : ℝ) * x ^ n / (n.factorial : ℝ)‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle hgeom
  have hs_bell : Summable fun n : ℕ ↦ (Nat.orderedBell n : ℝ) * x ^ n / (n.factorial : ℝ) :=
    Summable.of_norm hs_bell_norm
  let f : ℕ → ℕ → ℝ := fun n k ↦ (snailRaceCount 1 n k : ℝ) * x ^ n / (n.factorial : ℝ)
  have hnorm_f : ∀ n k,
      ‖f n k‖ = (snailRaceCount 1 n k : ℝ) * |x| ^ n / (n.factorial : ℝ) := fun n k ↦ by
    dsimp only [f]
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, Nat.abs_cast, Nat.abs_cast]
  have hrow_norm : ∀ n : ℕ,
      HasSum (fun k ↦ ‖f n k‖) ‖(Nat.orderedBell n : ℝ) * x ^ n / (n.factorial : ℝ)‖ := by
    intro n
    have hr := (hasSum_snailRaceCount_eq_orderedBell (m := 1) le_rfl n).mul_right
      (|x| ^ n / (n.factorial : ℝ))
    have heq1 : (fun k ↦ (snailRaceCount 1 n k : ℝ) * (|x| ^ n / (n.factorial : ℝ))) =
        fun k ↦ ‖f n k‖ := by
      ext k; rw [hnorm_f, mul_div_assoc]
    have heq2 : (Nat.orderedBell n : ℝ) * (|x| ^ n / (n.factorial : ℝ)) =
        ‖(Nat.orderedBell n : ℝ) * x ^ n / (n.factorial : ℝ)‖ := by
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, Nat.abs_cast, Nat.abs_cast, mul_div_assoc]
    rw [heq1, heq2] at hr
    exact hr
  have hs_prod_norm : Summable fun p : ℕ × ℕ ↦ ‖f p.1 p.2‖ := by
    rw [summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)]
    refine ⟨fun n ↦ (hrow_norm n).summable, ?_⟩
    simpa only [fun n ↦ (hrow_norm n).tsum_eq] using hs_bell_norm
  have hs_prod : Summable (Function.uncurry f) := Summable.of_norm hs_prod_norm
  have hcomm : ∑' (n : ℕ) (k : ℕ), f n k = ∑' (k : ℕ) (n : ℕ), f n k := hs_prod.tsum_comm.symm
  have hbell_tsum : ∑' (n : ℕ) (k : ℕ), f n k =
      ∑' n : ℕ, (Nat.orderedBell n : ℝ) * x ^ n / (n.factorial : ℝ) := by
    refine tsum_congr fun n ↦ ?_
    have hr := (hasSum_snailRaceCount_eq_orderedBell (m := 1) le_rfl n).mul_right
      (x ^ n / (n.factorial : ℝ))
    simpa [f, mul_div_assoc] using hr.tsum_eq
  have hegf_tsum : ∑' (k : ℕ) (n : ℕ), f n k = 1 / (2 - Real.exp x) := by
    have h1 : ∀ k : ℕ, ∑' n : ℕ, f n k = snailRaceEGFFun 1 k x :=
      fun k ↦ (snailRaceEGFFun_def 1 k x).symm
    simp_rw [h1]
    exact (remark_sum_snailRaceEGFFun (m := 1) le_rfl hx).tsum_eq
  have htsum_eq : ∑' n : ℕ, (Nat.orderedBell n : ℝ) * x ^ n / (n.factorial : ℝ) =
      1 / (2 - Real.exp x) := by
    rw [← hbell_tsum, hcomm, hegf_tsum]
  rw [← htsum_eq]
  exact hs_bell.hasSum

/-- For $|x| < \log 2$ and $m \ge 1$, the sum $\sum_{k=0}^\infty g_{m, k}(x)$ coincides with
the ordered Bell exponential generating function $\sum_{n=0}^\infty J_n x^n / n!$. -/
theorem remark_tsum_snailRaceEGFFun_eq_tsum_orderedBell
    {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : |x| < Real.log 2) :
    ∑' k : ℕ, snailRaceEGFFun m k x =
      ∑' n : ℕ, (Nat.orderedBell n : ℝ) * x ^ n / (n.factorial : ℝ) := by
  rw [(remark_sum_snailRaceEGFFun hm hx).tsum_eq, (hasSum_orderedBell_egf hx).tsum_eq]

/-- Pointwise convergence $\lim_{m \to \infty} T_{m-1}(x) = e^x$ for every $x \in \mathbb{R}$. -/
theorem remark_tendsto_expTaylorPoly (x : ℝ) :
    Tendsto (fun m : ℕ ↦ expTaylorPoly (m - 1) x) atTop (𝓝 (Real.exp x)) := by
  have hexp := (hasSum_exp_real x).tendsto_sum_nat
  have hcomp : Tendsto (fun m : ℕ ↦ (m - 1) + 1) atTop atTop :=
    tendsto_atTop_mono (fun m ↦ show id m ≤ m - 1 + 1 by dsimp; omega) tendsto_id
  simpa [Function.comp_def, expTaylorPoly_def] using hexp.comp hcomp

/-- Convergence $\lim_{m \to \infty} g_{m, 0}(x) = \frac{1}{2 - e^x}$ for $|x| < \log 2$. -/
theorem remark_tendsto_snailRaceEGFFun_zero {x : ℝ} (hx : |x| < Real.log 2) :
    Tendsto (fun m : ℕ ↦ snailRaceEGFFun m 0 x) atTop (𝓝 (1 / (2 - Real.exp x))) := by
  have hexp_lt : Real.exp |x| < 2 := by
    calc Real.exp |x| < Real.exp (Real.log 2) := Real.exp_strictMono hx
    _ = 2 := Real.exp_log (by norm_num)
  have hexp_x_lt : Real.exp x < 2 := (Real.exp_le_exp.mpr (le_abs_self x)).trans_lt hexp_lt
  have hden : 2 - Real.exp x ≠ 0 := by linarith
  have hlim : Tendsto (fun m : ℕ ↦ 1 / (2 - expTaylorPoly (m - 1) x)) atTop
      (𝓝 (1 / (2 - Real.exp x))) :=
    tendsto_const_nhds.div ((tendsto_const_nhds.sub (remark_tendsto_expTaylorPoly x))) hden
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have h := snailRaceEGFFun_eq hm 0 (abs_sum_taylor_lt_one_of_lt_log_two hx)
  simpa using h.symm

/-- Explicit degree-2 Taylor polynomial: $T_2(x) = 1 + x + x^2 / 2$. -/
theorem example_m3_taylorPoly (x : ℝ) :
    expTaylorPoly 2 x = 1 + x + x ^ 2 / 2 := by
  rw [expTaylorPoly_def]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num

/-- Closed-form analytic generating function at $m = 3$: for $|x| + |x|^2 / 2 < 1$,
$g_{3, k}(x) = (e^x - 1 - x - x^2 / 2)^k / (1 - x - x^2 / 2)^{k+1}$. -/
theorem example_m3_formula (k : ℕ) {x : ℝ} (hx : |x| + |x| ^ 2 / 2 < 1) :
    snailRaceEGFFun 3 k x =
      (Real.exp x - 1 - x - x ^ 2 / 2) ^ k / (1 - x - x ^ 2 / 2) ^ (k + 1) := by
  have hconv : ∑ i ∈ Finset.Ico 1 3, |x| ^ i / (i.factorial : ℝ) < 1 := by
    have hI : Finset.Ico 1 3 = {1, 2} := by decide
    rw [hI, Finset.sum_pair (by decide)]
    norm_num
    rw [sq_abs x] at hx
    linarith
  have h := snailRaceEGFFun_eq (m := 3) (by omega) k hconv
  rw [h, show (3 : ℕ) - 1 = 2 from rfl, example_m3_taylorPoly]
  ring

private lemma example_m3_k0_counts :
    snailRaceCount 3 0 0 = 1 ∧ snailRaceCount 3 1 0 = 1 ∧ snailRaceCount 3 2 0 = 3 ∧
      snailRaceCount 3 3 0 = 12 ∧ snailRaceCount 3 4 0 = 66 ∧ snailRaceCount 3 5 0 = 450 := by
  have r0 : snailRaceCount 3 0 0 = 1 := snailRaceCount_zero_zero 3
  have hI : Finset.Icc 1 (3 - 1) = {1, 2} := by decide
  have r1 : snailRaceCount 3 1 0 = 1 := by
    rw [snailRaceCount_recurrence_zero (by omega) (by omega), hI, Finset.sum_pair (by decide), r0]
    decide
  have r2 : snailRaceCount 3 2 0 = 3 := by
    rw [snailRaceCount_recurrence_zero (by omega) (by omega), hI,
      Finset.sum_pair (by decide), r1, r0]
    decide
  have r3 : snailRaceCount 3 3 0 = 12 := by
    rw [snailRaceCount_recurrence_zero (by omega) (by omega), hI,
      Finset.sum_pair (by decide), r2, r1]
    decide
  have r4 : snailRaceCount 3 4 0 = 66 := by
    rw [snailRaceCount_recurrence_zero (by omega) (by omega), hI,
      Finset.sum_pair (by decide), r3, r2]
    decide
  have r5 : snailRaceCount 3 5 0 = 450 := by
    rw [snailRaceCount_recurrence_zero (by omega) (by omega), hI,
      Finset.sum_pair (by decide), r4, r3]
    decide
  exact ⟨r0, r1, r2, r3, r4, r5⟩

private lemma example_m3_k1_counts :
    snailRaceCount 3 0 1 = 0 ∧ snailRaceCount 3 1 1 = 0 ∧ snailRaceCount 3 2 1 = 0 ∧
      snailRaceCount 3 3 1 = 1 ∧ snailRaceCount 3 4 1 = 9 ∧ snailRaceCount 3 5 1 = 91 ∧
      snailRaceCount 3 6 1 = 973 := by
  have c0 := example_m3_k0_counts
  have r0 : snailRaceCount 3 0 1 = 0 := snailRaceCount_eq_zero_of_mul_lt (by omega)
  have r1 : snailRaceCount 3 1 1 = 0 := snailRaceCount_eq_zero_of_mul_lt (by omega)
  have r2 : snailRaceCount 3 2 1 = 0 := snailRaceCount_eq_zero_of_mul_lt (by omega)
  have hI1 : Finset.Icc 1 (3 - 1) = {1, 2} := by decide
  have r3 : snailRaceCount 3 3 1 = 1 := by
    rw [snailRaceCount_recurrence_succ (by omega) (by omega) 0, hI1, Finset.sum_pair (by decide),
      Finset.Icc_self, Finset.sum_singleton, r2, r1, c0.1]
    decide
  have r4 : snailRaceCount 3 4 1 = 9 := by
    rw [snailRaceCount_recurrence_succ (by omega) (by omega) 0, hI1, Finset.sum_pair (by decide),
      show Finset.Icc 3 4 = {3, 4} by decide, Finset.sum_pair (by decide), r3, r2, c0.2.1, c0.1]
    decide
  have r5 : snailRaceCount 3 5 1 = 91 := by
    rw [snailRaceCount_recurrence_succ (by omega) (by omega) 0, hI1, Finset.sum_pair (by decide),
      show Finset.Icc 3 5 = {3, 4, 5} by decide,
      Finset.sum_insert (by decide), Finset.sum_pair (by decide), r4, r3, c0.2.2.1, c0.2.1, c0.1]
    decide
  have r6 : snailRaceCount 3 6 1 = 973 := by
    rw [snailRaceCount_recurrence_succ (by omega) (by omega) 0, hI1, Finset.sum_pair (by decide),
      show Finset.Icc 3 6 = {3, 4, 5, 6} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide),
      r5, r4, c0.2.2.2.1, c0.2.2.1, c0.2.1, c0.1]
    decide
  exact ⟨r0, r1, r2, r3, r4, r5, r6⟩

private lemma partialSum_m3_k0 (y : ℝ) :
    (FormalMultilinearSeries.ofScalars ℝ
        fun n ↦ (snailRaceCount 3 n 0 : ℝ) / (n.factorial : ℝ)).partialSum 6 y =
      1 + y + 3 * (y ^ 2 / 2) + 12 * (y ^ 3 / 6) + 66 * (y ^ 4 / 24) +
        450 * (y ^ 5 / 120) := by
  have hc := example_m3_k0_counts
  rw [FormalMultilinearSeries.partialSum]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
  rw [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2]
  norm_num
  ring

private lemma partialSum_m3_k1 (y : ℝ) :
    (FormalMultilinearSeries.ofScalars ℝ
        fun n ↦ (snailRaceCount 3 n 1 : ℝ) / (n.factorial : ℝ)).partialSum 7 y =
      y ^ 3 / 6 + 9 * (y ^ 4 / 24) + 91 * (y ^ 5 / 120) + 973 * (y ^ 6 / 720) := by
  have hc := example_m3_k1_counts
  rw [FormalMultilinearSeries.partialSum]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
  rw [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2]
  norm_num
  ring

/-- Taylor expansion of $g_{3, 0}(x)$ near $x = 0$ to $O(x^6)$ and evaluation $r_3(5, 0) = 450$.
-/
theorem example_m3_k0 :
    snailRaceCount 3 5 0 = 450 ∧
      (fun x : ℝ ↦
        (1 : ℝ) / (1 - x - x ^ 2 / 2) -
          (1 + x + 3 * (x ^ 2 / 2) + 12 * (x ^ 3 / 6) + 66 * (x ^ 4 / 24) +
            450 * (x ^ 5 / 120))) =O[𝓝 0] (· ^ 6) := by
  refine ⟨example_m3_k0_counts.2.2.2.2.2, ?_⟩
  have hp := (hasFPowerSeriesOnBall_snailRaceEGFFun (m := 3) (by omega) 0).hasFPowerSeriesAt
  have hO := hp.isBigO_sub_partialSum_pow 6
  have hcongr_l :
      (fun y : ℝ ↦
        (Real.exp (0 + y) - expTaylorPoly (3 - 1) (0 + y)) ^ 0 /
            (2 - expTaylorPoly (3 - 1) (0 + y)) ^ (0 + 1) -
          (FormalMultilinearSeries.ofScalars ℝ
            fun n ↦ (snailRaceCount 3 n 0 : ℝ) / (n.factorial : ℝ)).partialSum 6 y) =
        fun x : ℝ ↦
          (1 : ℝ) / (1 - x - x ^ 2 / 2) -
            (1 + x + 3 * (x ^ 2 / 2) + 12 * (x ^ 3 / 6) + 66 * (x ^ 4 / 24) +
              450 * (x ^ 5 / 120)) := by
    ext y
    rw [zero_add, show (3 : ℕ) - 1 = 2 from rfl, example_m3_taylorPoly, pow_zero, pow_one,
      partialSum_m3_k0]
    ring
  rw [hcongr_l] at hO
  exact hO.trans (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun y ↦ by
    simp [Real.norm_eq_abs]))

/-- Direct Taylor expansion of `snailRaceEGFFun 3 0` near $x = 0$ to $O(x^6)$. -/
theorem example_m3_k0_egf :
    (fun x : ℝ ↦
      snailRaceEGFFun 3 0 x -
        (1 + x + 3 * (x ^ 2 / 2) + 12 * (x ^ 3 / 6) + 66 * (x ^ 4 / 24) +
          450 * (x ^ 5 / 120))) =O[𝓝 0] (· ^ 6) := by
  have hp := (hasFPowerSeriesOnBall_snailRaceEGFFun_fun (m := 3) (by omega) 0).hasFPowerSeriesAt
  have hO := hp.isBigO_sub_partialSum_pow 6
  have hcongr_l :
      (fun y : ℝ ↦
        snailRaceEGFFun 3 0 (0 + y) -
          (FormalMultilinearSeries.ofScalars ℝ
            fun n ↦ (snailRaceCount 3 n 0 : ℝ) / (n.factorial : ℝ)).partialSum 6 y) =
        fun x : ℝ ↦
          snailRaceEGFFun 3 0 x -
            (1 + x + 3 * (x ^ 2 / 2) + 12 * (x ^ 3 / 6) + 66 * (x ^ 4 / 24) +
              450 * (x ^ 5 / 120)) := by
    ext y
    rw [zero_add, partialSum_m3_k0]
  rw [hcongr_l] at hO
  exact hO.trans (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun y ↦ by
    simp [Real.norm_eq_abs]))

/-- Taylor expansion of $g_{3, 1}(x)$ near $x = 0$ to $O(x^7)$ together with $r_3(5, 1) = 91$ and
$r_3(6, 1) = 973$. -/
theorem example_m3_k1 :
    snailRaceCount 3 5 1 = 91 ∧ snailRaceCount 3 6 1 = 973 ∧
      (fun x : ℝ ↦
        (Real.exp x - 1 - x - x ^ 2 / 2) / (1 - x - x ^ 2 / 2) ^ 2 -
          (x ^ 3 / 6 + 9 * (x ^ 4 / 24) + 91 * (x ^ 5 / 120) + 973 * (x ^ 6 / 720)))
        =O[𝓝 0] (· ^ 7) := by
  have hc := example_m3_k1_counts
  refine ⟨hc.2.2.2.2.2.1, hc.2.2.2.2.2.2, ?_⟩
  have hp := (hasFPowerSeriesOnBall_snailRaceEGFFun (m := 3) (by omega) 1).hasFPowerSeriesAt
  have hO := hp.isBigO_sub_partialSum_pow 7
  have hcongr_l :
      (fun y : ℝ ↦
        (Real.exp (0 + y) - expTaylorPoly (3 - 1) (0 + y)) ^ 1 /
            (2 - expTaylorPoly (3 - 1) (0 + y)) ^ (1 + 1) -
          (FormalMultilinearSeries.ofScalars ℝ
            fun n ↦ (snailRaceCount 3 n 1 : ℝ) / (n.factorial : ℝ)).partialSum 7 y) =
        fun x : ℝ ↦
          (Real.exp x - 1 - x - x ^ 2 / 2) / (1 - x - x ^ 2 / 2) ^ 2 -
            (x ^ 3 / 6 + 9 * (x ^ 4 / 24) + 91 * (x ^ 5 / 120) + 973 * (x ^ 6 / 720)) := by
    ext y
    rw [zero_add, show (3 : ℕ) - 1 = 2 from rfl, example_m3_taylorPoly, pow_one,
      partialSum_m3_k1]
    ring
  rw [hcongr_l] at hO
  exact hO.trans (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun y ↦ by
    simp [Real.norm_eq_abs]))

/-- Direct Taylor expansion of `snailRaceEGFFun 3 1` near $x = 0$ to $O(x^7)$. -/
theorem example_m3_k1_egf :
    (fun x : ℝ ↦
      snailRaceEGFFun 3 1 x -
        (x ^ 3 / 6 + 9 * (x ^ 4 / 24) + 91 * (x ^ 5 / 120) + 973 * (x ^ 6 / 720)))
      =O[𝓝 0] (· ^ 7) := by
  have hp := (hasFPowerSeriesOnBall_snailRaceEGFFun_fun (m := 3) (by omega) 1).hasFPowerSeriesAt
  have hO := hp.isBigO_sub_partialSum_pow 7
  have hcongr_l :
      (fun y : ℝ ↦
        snailRaceEGFFun 3 1 (0 + y) -
          (FormalMultilinearSeries.ofScalars ℝ
            fun n ↦ (snailRaceCount 3 n 1 : ℝ) / (n.factorial : ℝ)).partialSum 7 y) =
        fun x : ℝ ↦
          snailRaceEGFFun 3 1 x -
            (x ^ 3 / 6 + 9 * (x ^ 4 / 24) + 91 * (x ^ 5 / 120) + 973 * (x ^ 6 / 720)) := by
    ext y
    rw [zero_add, partialSum_m3_k1]
  rw [hcongr_l] at hO
  exact hO.trans (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun y ↦ by
    simp [Real.norm_eq_abs]))

end Papers.arxiv_2607_02085
