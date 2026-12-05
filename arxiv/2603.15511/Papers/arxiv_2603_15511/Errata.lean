module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claudia Fassino, Pierpaolo Uberti, "Some
   general results on risk budgeting portfolios", arXiv:2603.15511 (v1),
   https://arxiv.org/abs/2603.15511. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Card
public import Papers.arxiv_2603_15511.StdDevRiskBudgeting

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counterexamples to Literal Statements in `arXiv:2603.15511v1`

Formalization of explicit counterexamples under all standing assumptions of Claudia Fassino and
Pierpaolo Uberti, *Some general results on risk budgeting portfolios* (`arXiv:2603.15511v1`),
disproving the literal false statements appearing in `fassino_uberti_manuscript.tex` under
standard Lean axioms:

1. **Theorem 1 (line 221) & Remark 2 (line 262)**:
   `Papers.arxiv_2603_15511.erratum_main_reversed_inequality_counterexample` exhibits a
   continuous risk-contribution map $\mathrm{RC} = \mathrm{id}$, interior risk budget
   $\mathbf{x}^b = (\frac{1}{2}, \frac{1}{2}) \in \mathring{S}$ with unique risk budgeting
   portfolio $\mathbf{x}^b$, constant continuous step $k = -2$, and initial portfolio
   $\mathbf{x}_0 = (1, 0) \in S$ such that every iterate stays in $S$,
   $\|\Delta(\mathbf{x}_n)\|_2 \ge L \|\Delta(\mathbf{x}_{n+1})\|_2$ holds for $L = \frac{1}{2}$
   and all $n$, yet $\Delta(\mathbf{x}_n) \not\to \mathbf{0}$ and $\{\mathbf{x}_n\}$ is not
   Cauchy. `Papers.arxiv_2603_15511.erratum_remark_reversed_inequality_counterexample`
   further disproves the Remark 2 inequality
   $\|\Delta(\mathbf{x}_n)\|_2 \le L \|\Delta(\mathbf{x}_{n+1})\|_2$ via $k = 1$.
2. **Line 451 (cubic equivalence before Theorem 4)**:
   `Papers.arxiv_2603_15511.erratum_cubic_sign_counterexample` disproves both directions of
   $C(k_n) < 0 \iff \|\Delta(\mathbf{x}_{n+1})\|_2^2 \le \|\Delta(\mathbf{x}_n)\|_2^2$ on
   $V = I_2$ with $\mathbf{x}^b, \mathbf{x} \in \mathring{S}$ (and updated iterates in $S$), and
   `Papers.arxiv_2603_15511.erratum_cubic_sign_no_quartic_roots_counterexample` confirms both
   directions also fail in $N = 3$ when $Q(k)$ has no real roots.
   `Papers.arxiv_2603_15511.erratum_quartic_strict_boundary_counterexample` witnesses the strict
   boundary mismatch $Q(k_n) < 0 \iff \|\Delta(\mathbf{x}_{n+1})\|_2^2 \le
   L^2 \|\Delta(\mathbf{x}_n)\|_2^2$.
3. **Theorem 7 (line 539) & Corollary 1 (line 548)**:
   `Papers.arxiv_2603_15511.erratum_oleary_boundary_and_negative_counterexamples` proves:
   (a) zero solutions for $N = 1$, $V = [1]$, $\mathbf{x}^b = [-1] \in \mathbb{R}^1$;
   (b) cardinality $2 \ne 2^2$ for $N = 2$, $V = I_2$, $\mathbf{x}^b = (1, 0) \in S$; and
   (c) two distinct fixed points $(1, 0) \in S$ and $(\frac{5}{7}, \frac{2}{7}) \in \mathring{S}$
   for $V = \left[\begin{smallmatrix} 1 & -2 \\ -2 & 5 \end{smallmatrix}\right] \succ 0$ and
   boundary target $\mathbf{x}^b = (1, 0) \in S \setminus \mathring{S}$, disproving literal
   Corollary 1 without $\mathbf{x}^b \in \mathring{S}$.
-/

public section

namespace Papers.arxiv_2603_15511

open Filter Topology
open scoped Matrix

section SharedWitnessHelpers

private lemma posDef_one (N : ℕ) : (1 : Matrix (Fin N) (Fin N) ℝ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos Matrix.isHermitian_one fun z hz ↦ ?_
  rw [star_trivial, Matrix.one_mulVec, dotProduct]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
  exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (z j))
    ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩

private lemma twoVec_mem_interiorSimplex_half :
    WithLp.toLp 2 ![(1 / 2 : ℝ), 1 / 2] ∈ interiorPortfolioSimplex 2 := by
  rw [mem_interiorPortfolioSimplex_iff]
  refine ⟨fun i ↦ by fin_cases i <;> norm_num, ?_⟩
  simp [Fin.sum_univ_two]
  norm_num

private lemma twoVec_mem_simplex_one_zero :
    WithLp.toLp 2 ![(1 : ℝ), 0] ∈ portfolioSimplex 2 := by
  rw [mem_portfolioSimplex_iff]
  refine ⟨fun i ↦ by fin_cases i <;> norm_num, ?_⟩
  simp [Fin.sum_univ_two]

private lemma twoVec_mem_simplex_zero_one :
    WithLp.toLp 2 ![(0 : ℝ), 1] ∈ portfolioSimplex 2 := by
  rw [mem_portfolioSimplex_iff]
  refine ⟨fun i ↦ by fin_cases i <;> norm_num, ?_⟩
  simp [Fin.sum_univ_two]

private lemma twoVec_id_xb_unique :
    ∃! x_star : EuclideanSpace ℝ (Fin 2),
      IsRiskBudgetingPortfolio id (WithLp.toLp 2 ![(1 / 2 : ℝ), 1 / 2]) x_star := by
  let xb : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 / 2 : ℝ), 1 / 2]
  refine ⟨xb, ?_, fun y hy ↦ ?_⟩
  · dsimp only
    rw [isRiskBudgetingPortfolio_iff]
    refine ⟨interiorPortfolioSimplex_subset 2 twoVec_mem_interiorSimplex_half, ?_⟩
    ext i
    fin_cases i <;> simp [xb, Fin.sum_univ_two] <;> norm_num
  · dsimp only at hy
    rw [isRiskBudgetingPortfolio_iff] at hy
    have hy_sum := ((mem_portfolioSimplex_iff 2 y).mp hy.1).2
    simpa [xb, hy_sum] using hy.2

end SharedWitnessHelpers

section ErratumOneMainReversedInequality

/-- **Theorem 1 (line 221)**: under all standing assumptions of
Subsection 2.2 (continuous $\mathrm{RC} = \mathrm{id}$, $\mathbf{x}^b \in \mathring{S}$ with
unique risk budgeting portfolio $\mathbf{x}^* = \mathbf{x}^b$, $\mathbf{x}_0 \in S$, continuous
bounded step multiplier $k$, and even with every iterate $\mathbf{x}_n \in S$), the reversed
contraction inequality $L \|\Delta(\mathbf{x}_{n+1})\|_2 \le \|\Delta(\mathbf{x}_n)\|_2$ with
$0 < L < 1$ implies neither $\Delta(\mathbf{x}_n) \to \mathbf{0}$ nor that $\{\mathbf{x}_n\}$
is Cauchy. -/
theorem erratum_main_reversed_inequality_counterexample :
    ∃ (RC : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (xb x₀ : EuclideanSpace ℝ (Fin 2)) (k : EuclideanSpace ℝ (Fin 2) → ℝ) (L K : ℝ),
      Continuous RC ∧
      Continuous k ∧
      xb ∈ interiorPortfolioSimplex 2 ∧
      (∃! x_star : EuclideanSpace ℝ (Fin 2), IsRiskBudgetingPortfolio RC xb x_star) ∧
      x₀ ∈ portfolioSimplex 2 ∧
      0 < L ∧ L < 1 ∧ 0 < K ∧
      (∀ n : ℕ, rbIterate RC xb k x₀ n ∈ portfolioSimplex 2) ∧
      (∀ n : ℕ, L * ‖riskDelta RC xb (rbIterate RC xb k x₀ (n + 1))‖ ≤
        ‖riskDelta RC xb (rbIterate RC xb k x₀ n)‖) ∧
      (∀ n : ℕ, |k (rbIterate RC xb k x₀ n)| < K) ∧
      ¬ Tendsto (fun n ↦ riskDelta RC xb (rbIterate RC xb k x₀ n)) atTop (𝓝 0) ∧
      ¬ CauchySeq (rbIterate RC xb k x₀) := by
  let RC : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := id
  let xb : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 / 2 : ℝ), 1 / 2]
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 0]
  let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(0 : ℝ), 1]
  let k : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ -2
  set x := rbIterate RC xb k x₀
  have hxb : xb ∈ interiorPortfolioSimplex 2 := twoVec_mem_interiorSimplex_half
  have hx₀ : x₀ ∈ portfolioSimplex 2 := twoVec_mem_simplex_one_zero
  have hx₁ : x₁ ∈ portfolioSimplex 2 := twoVec_mem_simplex_zero_one
  have hx_eq (n : ℕ) : x n = if Even n then x₀ else x₁ := by
    induction n with
    | zero => simp [x]
    | succ n ih =>
      have hsucc : x (n + 1) = x n + k (x n) • riskDelta RC xb (x n) :=
        rbIterate_succ RC xb k x₀ n
      by_cases hn : Even n
      · have hn1 : ¬ Even (n + 1) := by rwa [Nat.even_add_one, not_not]
        rw [hsucc, ih]
        simp only [hn, hn1, ↓reduceIte]
        ext i
        fin_cases i <;> simp [RC, xb, x₀, x₁, k, Fin.sum_univ_two]
        norm_num
      · have hn1 : Even (n + 1) := by rwa [Nat.even_add_one]
        rw [hsucc, ih]
        simp only [hn, hn1, ↓reduceIte]
        ext i
        fin_cases i <;> simp [RC, xb, x₀, x₁, k, Fin.sum_univ_two]
        norm_num
  have hΔ₀ : riskDelta RC xb x₀ = WithLp.toLp 2 ![(1 / 2 : ℝ), -1 / 2] := by
    ext i
    fin_cases i <;> (simp [RC, xb, x₀, Fin.sum_univ_two]; norm_num)
  have hΔ₁ : riskDelta RC xb x₁ = -riskDelta RC xb x₀ := by
    rw [hΔ₀]
    ext i
    fin_cases i <;> simp [RC, xb, x₁, Fin.sum_univ_two]
    norm_num
  have hnorm_eq (n : ℕ) : ‖riskDelta RC xb (x n)‖ = ‖riskDelta RC xb x₀‖ := by
    rw [hx_eq n]
    split_ifs
    · rfl
    · rw [hΔ₁, norm_neg]
  refine ⟨RC, xb, x₀, k, 1 / 2, 3, continuous_id, continuous_const, hxb,
    twoVec_id_xb_unique, hx₀, by norm_num, by norm_num, by norm_num,
    fun n ↦ ?_, fun n ↦ ?_, fun n ↦ ?_, ?_, ?_⟩
  · change x n ∈ portfolioSimplex 2
    rw [hx_eq n]
    split_ifs <;> assumption
  · change 1 / 2 * ‖riskDelta RC xb (x (n + 1))‖ ≤ ‖riskDelta RC xb (x n)‖
    rw [hnorm_eq (n + 1), hnorm_eq n]
    nlinarith [norm_nonneg (riskDelta RC xb x₀)]
  · simp [k]; norm_num
  · intro hlim
    have hproj : Continuous (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
    have h2 : Tendsto (fun n : ℕ ↦ 2 * n) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩
    have hlim0 : Tendsto (fun n ↦ (riskDelta RC xb (x (2 * n))).ofLp 0) atTop (𝓝 0) :=
      ((hproj.tendsto 0).comp hlim).comp h2
    have hconst : (fun n : ℕ ↦ (riskDelta RC xb (x (2 * n))).ofLp 0) = fun _ ↦ (1 / 2 : ℝ) := by
      funext n
      rw [hx_eq (2 * n)]
      simp [even_two_mul n, hΔ₀]
    rw [hconst, tendsto_const_nhds_iff] at hlim0
    norm_num at hlim0
  · intro hcauchy
    rw [Metric.cauchySeq_iff] at hcauchy
    obtain ⟨N₀, hN₀⟩ := hcauchy 1 zero_lt_one
    have hdist : dist (x (2 * N₀)) (x (2 * N₀ + 1)) < 1 :=
      hN₀ (2 * N₀) (by omega) (2 * N₀ + 1) (by omega)
    have h2N : Even (2 * N₀) := even_two_mul N₀
    have h2N1 : ¬ Even (2 * N₀ + 1) := by rwa [Nat.even_add_one, not_not]
    change dist (x (2 * N₀)) (x (2 * N₀ + 1)) < 1 at hdist
    rw [hx_eq (2 * N₀), hx_eq (2 * N₀ + 1)] at hdist
    simp only [h2N, h2N1, ↓reduceIte] at hdist
    have hge : 1 ≤ dist x₀ x₁ := by
      have hsq : 1 ^ 2 < dist x₀ x₁ ^ 2 := by
        rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [WithLp.ofLp_sub, Pi.sub_apply, Real.norm_eq_abs, sq_abs, x₀, x₁]
        norm_num
      nlinarith [dist_nonneg (x := x₀) (y := x₁)]
    linarith

/-- **Remark 2 (line 262) & Theorem 1 (line 221)**: with $k \equiv 1$,
$\|\Delta(\mathbf{x}_n)\|_2 = \frac{1}{2} \|\Delta(\mathbf{x}_{n+1})\|_2$, so both the literal
Theorem 1 inequality
$L \|\Delta(\mathbf{x}_{n+1})\|_2 \le \|\Delta(\mathbf{x}_n)\|_2$ and the Remark 2 inequality
$\|\Delta(\mathbf{x}_n)\|_2 \le L \|\Delta(\mathbf{x}_{n+1})\|_2$ hold at $L = \frac{1}{2}$,
yet $\Delta(\mathbf{x}_n) \not\to \mathbf{0}$ and $\{\mathbf{x}_n\}$ is not Cauchy. -/
theorem erratum_remark_reversed_inequality_counterexample :
    ∃ (RC : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (xb x₀ : EuclideanSpace ℝ (Fin 2)) (k : EuclideanSpace ℝ (Fin 2) → ℝ) (L K : ℝ),
      Continuous RC ∧
      Continuous k ∧
      xb ∈ interiorPortfolioSimplex 2 ∧
      (∃! x_star : EuclideanSpace ℝ (Fin 2), IsRiskBudgetingPortfolio RC xb x_star) ∧
      x₀ ∈ portfolioSimplex 2 ∧
      0 < L ∧ L < 1 ∧ 0 < K ∧
      (∀ n : ℕ, ‖riskDelta RC xb (rbIterate RC xb k x₀ n)‖ =
        L * ‖riskDelta RC xb (rbIterate RC xb k x₀ (n + 1))‖) ∧
      (∀ n : ℕ, |k (rbIterate RC xb k x₀ n)| < K) ∧
      ¬ Tendsto (fun n ↦ riskDelta RC xb (rbIterate RC xb k x₀ n)) atTop (𝓝 0) ∧
      ¬ CauchySeq (rbIterate RC xb k x₀) := by
  let RC : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := id
  let xb : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 / 2 : ℝ), 1 / 2]
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 0]
  let k : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1
  set x := rbIterate RC xb k x₀
  have hxb : xb ∈ interiorPortfolioSimplex 2 := twoVec_mem_interiorSimplex_half
  have hx₀ : x₀ ∈ portfolioSimplex 2 := twoVec_mem_simplex_one_zero
  have hx_eq (n : ℕ) :
      x n = WithLp.toLp 2 ![(1 / 2 : ℝ) + (2 : ℝ) ^ n / 2, 1 / 2 - (2 : ℝ) ^ n / 2] := by
    induction n with
    | zero =>
      ext i
      fin_cases i <;> simp [x, x₀]
      norm_num
    | succ n ih =>
      have hsucc : x (n + 1) = x n + k (x n) • riskDelta RC xb (x n) :=
        rbIterate_succ RC xb k x₀ n
      rw [hsucc, ih]
      ext i
      fin_cases i <;>
        simp [RC, xb, k, Fin.sum_univ_two, pow_succ] <;> ring
  have hΔ_eq (n : ℕ) :
      riskDelta RC xb (x n) = (2 : ℝ) ^ n • WithLp.toLp 2 ![(1 / 2 : ℝ), -1 / 2] := by
    rw [hx_eq n]
    ext i
    fin_cases i <;> simp [RC, xb, Fin.sum_univ_two] <;> ring
  refine ⟨RC, xb, x₀, k, 1 / 2, 2, continuous_id, continuous_const, hxb,
    twoVec_id_xb_unique, hx₀, by norm_num, by norm_num, by norm_num,
    fun n ↦ ?_, fun n ↦ ?_, ?_, ?_⟩
  · change ‖riskDelta RC xb (x n)‖ = 1 / 2 * ‖riskDelta RC xb (x (n + 1))‖
    rw [hΔ_eq (n + 1), hΔ_eq n, norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity), pow_succ]
    ring
  · simp [k]
  · intro hlim
    have hproj : Continuous (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
    have hlim0 : Tendsto (fun n ↦ (riskDelta RC xb (x n)).ofLp 0) atTop (𝓝 0) :=
      (hproj.tendsto 0).comp hlim
    have hge : ∀ n : ℕ, (1 / 2 : ℝ) ≤ (riskDelta RC xb (x n)).ofLp 0 := fun n ↦ by
      rw [hΔ_eq n]
      simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
      have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      linarith
    have hle : (1 / 2 : ℝ) ≤ 0 := ge_of_tendsto' hlim0 hge
    norm_num at hle
  · intro hcauchy
    rw [Metric.cauchySeq_iff] at hcauchy
    obtain ⟨N₀, hN₀⟩ := hcauchy (1 / 2) (by norm_num)
    have hdist : dist (x N₀) (x (N₀ + 1)) < 1 / 2 :=
      hN₀ N₀ le_rfl (N₀ + 1) (Nat.le_succ N₀)
    have hdiff : x (N₀ + 1) - x N₀ = riskDelta RC xb (x N₀) := by
      have hsucc : x (N₀ + 1) = x N₀ + k (x N₀) • riskDelta RC xb (x N₀) :=
        rbIterate_succ RC xb k x₀ N₀
      rw [hsucc]
      simp [k]
    have hge : 1 / 2 ≤ dist (x N₀) (x (N₀ + 1)) := by
      rw [dist_comm, dist_eq_norm, hdiff, hΔ_eq N₀, norm_smul,
        Real.norm_of_nonneg (by positivity)]
      have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ N₀ := one_le_pow₀ (by norm_num)
      have hnorm_ge : 1 / 2 ≤ ‖WithLp.toLp 2 ![(1 / 2 : ℝ), -1 / 2]‖ := by
        have hsq : (1 / 2 : ℝ) ^ 2 ≤ ‖WithLp.toLp 2 ![(1 / 2 : ℝ), -1 / 2]‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp only [Real.norm_eq_abs, sq_abs]
          norm_num
        nlinarith [norm_nonneg (WithLp.toLp 2 ![(1 / 2 : ℝ), -1 / 2])]
      nlinarith
    linarith

end ErratumOneMainReversedInequality

section ErratumTwoCubicSign

/-- **Line 451 (cubic equivalence)**: on $N = 2$ with $V = I_2 \succ 0$,
$\mathbf{x}^b = (\frac{1}{2}, \frac{1}{2}) \in \mathring{S}$, and
$\mathbf{x} = (\frac{3}{4}, \frac{1}{4}) \in \mathring{S}$, the cubic polynomial is
$C(k) = \frac{k + 2}{8}$. Both directions of line 451's literal equivalence
$C(k) < 0 \iff \|\Delta(\mathbf{x} + k\Delta(\mathbf{x}))\|_2^2 \le \|\Delta(\mathbf{x})\|_2^2$
fail (even while keeping the updated iterates inside $S$):
- At $k_1 = -3$, $C(-3) = -\frac{1}{8} < 0$, yet
  $\|\Delta(\mathbf{x} + (-3)\Delta(\mathbf{x}))\|_2^2 = \frac{1}{2} > \frac{1}{8} =
  \|\Delta(\mathbf{x})\|_2^2$.
- At $k_2 = -1$, $C(-1) = \frac{1}{8} > 0$, yet
  $\|\Delta(\mathbf{x} + (-1)\Delta(\mathbf{x}))\|_2^2 = 0 \le \frac{1}{8} =
  \|\Delta(\mathbf{x})\|_2^2$. -/
theorem erratum_cubic_sign_counterexample :
    ∃ (V : Matrix (Fin 2) (Fin 2) ℝ) (xb x : EuclideanSpace ℝ (Fin 2)) (k₁ k₂ : ℝ),
      V.PosDef ∧
      xb ∈ interiorPortfolioSimplex 2 ∧
      x ∈ interiorPortfolioSimplex 2 ∧
      k₁ < 0 ∧
      x + k₁ • riskDelta (stdDevRiskContrib V) xb x ∈ portfolioSimplex 2 ∧
      stdDevCubic V xb x k₁ < 0 ∧
      ‖riskDelta (stdDevRiskContrib V) xb x‖ ^ 2 <
        ‖riskDelta (stdDevRiskContrib V) xb
          (x + k₁ • riskDelta (stdDevRiskContrib V) xb x)‖ ^ 2 ∧
      k₂ < 0 ∧
      x + k₂ • riskDelta (stdDevRiskContrib V) xb x ∈ portfolioSimplex 2 ∧
      0 < stdDevCubic V xb x k₂ ∧
      ‖riskDelta (stdDevRiskContrib V) xb
        (x + k₂ • riskDelta (stdDevRiskContrib V) xb x)‖ ^ 2 ≤
        ‖riskDelta (stdDevRiskContrib V) xb x‖ ^ 2 := by
  let V : Matrix (Fin 2) (Fin 2) ℝ := 1
  let xb : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 / 2 : ℝ), 1 / 2]
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(3 / 4 : ℝ), 1 / 4]
  have hV : V.PosDef := posDef_one 2
  have hxb : xb ∈ interiorPortfolioSimplex 2 := twoVec_mem_interiorSimplex_half
  have hx : x ∈ interiorPortfolioSimplex 2 := by
    rw [mem_interiorPortfolioSimplex_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [x], ?_⟩
    simp [x, Fin.sum_univ_two]
    norm_num
  have hΔ : riskDelta (stdDevRiskContrib V) xb x = WithLp.toLp 2 ![(1 / 4 : ℝ), -1 / 4] := by
    ext i
    fin_cases i <;>
      simp [V, xb, x, Matrix.one_mulVec, Fin.sum_univ_two] <;> norm_num
  have hΔ_sq : ‖riskDelta (stdDevRiskContrib V) xb x‖ ^ 2 = 1 / 8 := by
    rw [hΔ, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    norm_num
  have hstep1 : x + (-3 : ℝ) • riskDelta (stdDevRiskContrib V) xb x =
      WithLp.toLp 2 ![(0 : ℝ), 1] := by
    rw [hΔ]
    ext i
    fin_cases i <;> simp [x] <;> norm_num
  have hstep1_sq :
      ‖riskDelta (stdDevRiskContrib V) xb
        (x + (-3 : ℝ) • riskDelta (stdDevRiskContrib V) xb x)‖ ^ 2 = 1 / 2 := by
    rw [hstep1, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [V, xb, Matrix.one_mulVec, Fin.sum_univ_two, Real.norm_eq_abs]
    norm_num
  have hC1 : stdDevCubic V xb x (-3) < 0 := by
    have hid := norm_sq_riskDelta_step_sub_eq_mul_stdDevCubic V xb x (-3)
    rw [hstep1_sq, hΔ_sq] at hid
    linarith
  have hstep2 : x + (-1 : ℝ) • riskDelta (stdDevRiskContrib V) xb x = xb := by
    rw [hΔ]
    ext i
    fin_cases i <;> simp [x, xb] <;> norm_num
  have hstep2_sq :
      ‖riskDelta (stdDevRiskContrib V) xb
        (x + (-1 : ℝ) • riskDelta (stdDevRiskContrib V) xb x)‖ ^ 2 = 0 := by
    rw [hstep2, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [V, xb, Matrix.one_mulVec, Fin.sum_univ_two, Real.norm_eq_abs]
    norm_num
  have hC2 : 0 < stdDevCubic V xb x (-1) := by
    have hid := norm_sq_riskDelta_step_sub_eq_mul_stdDevCubic V xb x (-1)
    rw [hstep2_sq, hΔ_sq] at hid
    linarith
  refine ⟨V, xb, x, -3, -1, hV, hxb, hx, by norm_num, ?_, hC1, by linarith, by norm_num, ?_,
    hC2, by linarith⟩
  · rw [hstep1]
    exact twoVec_mem_simplex_zero_one
  · rw [hstep2]
    exact interiorPortfolioSimplex_subset 2 hxb

/-- **Line 451 (quartic strict inequality)**: at $L = \frac{1}{2}$ on the same
$V = I_2$ instance, $k = -\frac{1}{2}$ is a root of $Q(k) = \frac{(k + 1/2)(k + 3/2)}{8}$, so
$\neg (Q(k) < 0)$ yet $\|\Delta(\mathbf{x} + k\Delta(\mathbf{x}))\|_2^2 \le L^2
\|\Delta(\mathbf{x})\|_2^2$ holds with equality. -/
theorem erratum_quartic_strict_boundary_counterexample :
    ∃ (V : Matrix (Fin 2) (Fin 2) ℝ) (xb x : EuclideanSpace ℝ (Fin 2)) (L k : ℝ),
      V.PosDef ∧
      xb ∈ interiorPortfolioSimplex 2 ∧
      x ∈ interiorPortfolioSimplex 2 ∧
      0 < L ∧ L < 1 ∧
      stdDevQuartic V xb L x k = 0 ∧
      ‖riskDelta (stdDevRiskContrib V) xb
        (x + k • riskDelta (stdDevRiskContrib V) xb x)‖ ^ 2 ≤
        L ^ 2 * ‖riskDelta (stdDevRiskContrib V) xb x‖ ^ 2 := by
  let V : Matrix (Fin 2) (Fin 2) ℝ := 1
  let xb : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 / 2 : ℝ), 1 / 2]
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(3 / 4 : ℝ), 1 / 4]
  have hV : V.PosDef := posDef_one 2
  have hxb : xb ∈ interiorPortfolioSimplex 2 := twoVec_mem_interiorSimplex_half
  have hx : x ∈ interiorPortfolioSimplex 2 := by
    rw [mem_interiorPortfolioSimplex_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [x], ?_⟩
    simp [x, Fin.sum_univ_two]
    norm_num
  have hΔ : riskDelta (stdDevRiskContrib V) xb x = WithLp.toLp 2 ![(1 / 4 : ℝ), -1 / 4] := by
    ext i
    fin_cases i <;>
      simp [V, xb, x, Matrix.one_mulVec, Fin.sum_univ_two] <;> norm_num
  have hΔ_sq : ‖riskDelta (stdDevRiskContrib V) xb x‖ ^ 2 = 1 / 8 := by
    rw [hΔ, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    norm_num
  have hstep_sq :
      ‖riskDelta (stdDevRiskContrib V) xb
        (x + (-1 / 2 : ℝ) • riskDelta (stdDevRiskContrib V) xb x)‖ ^ 2 = 1 / 32 := by
    rw [hΔ, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [V, xb, x, Matrix.one_mulVec, Fin.sum_univ_two, Real.norm_eq_abs]
    norm_num
  have hQ : stdDevQuartic V xb (1 / 2) x (-1 / 2) = 0 := by
    rw [← norm_sq_riskDelta_step_sub_eq_stdDevQuartic, hstep_sq, hΔ_sq]
    norm_num
  refine ⟨V, xb, x, 1 / 2, -1 / 2, hV, hxb, hx, by norm_num, by norm_num, hQ, ?_⟩
  rw [hstep_sq, hΔ_sq]
  norm_num

private lemma three_var_quartic_lower (t : ℝ) :
    (1 / 43200 : ℝ) ≤
      (((1 / 2 + 13 * t) ^ 2 - (1 / 3 - 2 * t) ^ 2) ^ 2 +
        ((1 / 3 - 2 * t) ^ 2 - (1 / 6 - 11 * t) ^ 2) ^ 2 +
        ((1 / 6 - 11 * t) ^ 2 - (1 / 2 + 13 * t) ^ 2) ^ 2) / 3 := by
  set u₀ : ℝ := (1 / 2 + 13 * t) ^ 2
  set u₁ : ℝ := (1 / 3 - 2 * t) ^ 2
  set u₂ : ℝ := (1 / 6 - 11 * t) ^ 2
  have hu01 : u₀ - u₁ = (1 / 6 + 15 * t) * (5 / 6 + 11 * t) := by
    dsimp [u₀, u₁]; ring
  have hu12 : u₁ - u₂ = (1 / 6 + 9 * t) * (1 / 2 - 13 * t) := by
    dsimp [u₁, u₂]; ring
  have hpair : (1 / 120 : ℝ) ^ 2 ≤ (u₀ - u₁) ^ 2 + (u₁ - u₂) ^ 2 := by
    by_cases h1 : -1 / 100 ≤ t
    · have ha : 1 / 60 ≤ 1 / 6 + 15 * t := by linarith
      have hb : 1 / 2 ≤ 5 / 6 + 11 * t := by linarith
      have hdiff : (1 / 120 : ℝ) ≤ u₀ - u₁ := by rw [hu01]; nlinarith
      nlinarith [sq_nonneg (u₁ - u₂), hdiff]
    · by_cases h2 : -1 / 65 ≤ t
      · have ha : 11 / 390 ≤ 1 / 6 + 9 * t := by linarith
        have hb : 1 / 2 ≤ 1 / 2 - 13 * t := by linarith
        have hdiff : (1 / 120 : ℝ) ≤ u₁ - u₂ := by rw [hu12]; nlinarith
        nlinarith [sq_nonneg (u₀ - u₁), hdiff]
      · by_cases h3 : -1 / 20 ≤ t
        · have ha : 5 / 78 ≤ -(1 / 6 + 15 * t) := by linarith
          have hb : 17 / 60 ≤ 5 / 6 + 11 * t := by linarith
          have hdiff : (1 / 120 : ℝ) ≤ -(u₀ - u₁) := by rw [hu01]; nlinarith
          nlinarith [sq_nonneg (u₁ - u₂), hdiff]
        · by_cases h4 : -1 / 10 ≤ t
          · have ha : 17 / 60 ≤ -(1 / 6 + 9 * t) := by linarith
            have hb : 1 / 2 ≤ 1 / 2 - 13 * t := by linarith
            have hdiff : (1 / 120 : ℝ) ≤ -(u₁ - u₂) := by rw [hu12]; nlinarith
            nlinarith [sq_nonneg (u₀ - u₁), hdiff]
          · have ha : 4 / 3 ≤ -(1 / 6 + 15 * t) := by linarith
            have hb : 4 / 15 ≤ -(5 / 6 + 11 * t) := by linarith
            have hdiff : (1 / 120 : ℝ) ≤ u₀ - u₁ := by rw [hu01]; nlinarith
            nlinarith [sq_nonneg (u₁ - u₂), hdiff]
  have hsq20 : 0 ≤ (u₂ - u₀) ^ 2 := sq_nonneg (u₂ - u₀)
  linarith

/-- **Line 451 (genuine no-real-roots quartic branch)**: in dimension $N = 3$ with
$V = I_3 \succ 0$, $\mathbf{x}^b = (\frac{1}{3}, \frac{1}{3}, \frac{1}{3}) \in \mathring{S}$,
$\mathbf{x} = (\frac{1}{2}, \frac{1}{3}, \frac{1}{6}) \in \mathring{S}$, and $L = \frac{1}{100}$,
the quartic polynomial $Q(k)$ has strictly positive values (hence no real roots) everywhere on
$\mathbb{R}$, and both directions of
$C(k) < 0 \iff \|\Delta(\mathbf{x} + k\Delta(\mathbf{x}))\|_2^2 \le \|\Delta(\mathbf{x})\|_2^2$
still fail. -/
theorem erratum_cubic_sign_no_quartic_roots_counterexample :
    ∃ (V : Matrix (Fin 3) (Fin 3) ℝ) (xb x : EuclideanSpace ℝ (Fin 3)) (L k₁ k₂ : ℝ),
      V.PosDef ∧
      xb ∈ interiorPortfolioSimplex 3 ∧
      x ∈ interiorPortfolioSimplex 3 ∧
      0 < L ∧ L < 1 ∧
      (∀ k : ℝ, 0 < stdDevQuartic V xb L x k) ∧
      k₁ < 0 ∧
      stdDevCubic V xb x k₁ < 0 ∧
      ‖riskDelta (stdDevRiskContrib V) xb x‖ ^ 2 <
        ‖riskDelta (stdDevRiskContrib V) xb
          (x + k₁ • riskDelta (stdDevRiskContrib V) xb x)‖ ^ 2 ∧
      k₂ < 0 ∧
      0 < stdDevCubic V xb x k₂ ∧
      ‖riskDelta (stdDevRiskContrib V) xb
        (x + k₂ • riskDelta (stdDevRiskContrib V) xb x)‖ ^ 2 ≤
        ‖riskDelta (stdDevRiskContrib V) xb x‖ ^ 2 := by
  let V : Matrix (Fin 3) (Fin 3) ℝ := 1
  let xb : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![(1 / 3 : ℝ), 1 / 3, 1 / 3]
  let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![(1 / 2 : ℝ), 1 / 3, 1 / 6]
  have hV : V.PosDef := posDef_one 3
  have hxb : xb ∈ interiorPortfolioSimplex 3 := by
    rw [mem_interiorPortfolioSimplex_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [xb], ?_⟩
    simp [xb, Fin.sum_univ_three]
    norm_num
  have hx : x ∈ interiorPortfolioSimplex 3 := by
    rw [mem_interiorPortfolioSimplex_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [x], ?_⟩
    simp [x, Fin.sum_univ_three]
    norm_num
  have hΔ : riskDelta (stdDevRiskContrib V) xb x =
      WithLp.toLp 2 ![(13 / 108 : ℝ), -2 / 108, -11 / 108] := by
    ext i
    fin_cases i <;>
      simp [V, xb, x, Matrix.one_mulVec, Fin.sum_univ_three] <;> norm_num
  have hΔ_sq : ‖riskDelta (stdDevRiskContrib V) xb x‖ ^ 2 = 49 / 1944 := by
    rw [hΔ, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    norm_num
  have hQ_pos (k : ℝ) : 0 < stdDevQuartic V xb (1 / 100) x k := by
    rw [← norm_sq_riskDelta_step_sub_eq_stdDevQuartic, hΔ_sq]
    set t : ℝ := k / 108
    set y := x + k • riskDelta (stdDevRiskContrib V) xb x
    have hy0 : y.ofLp 0 = 1 / 2 + 13 * t := by
      dsimp only [y, t]; rw [hΔ]; simp [x]; ring
    have hy1 : y.ofLp 1 = 1 / 3 - 2 * t := by
      dsimp only [y, t]; rw [hΔ]; simp [x]; ring
    have hy2 : y.ofLp 2 = 1 / 6 - 11 * t := by
      dsimp only [y, t]; rw [hΔ]; simp [x]; ring
    have hnorm_y : ‖riskDelta (stdDevRiskContrib V) xb y‖ ^ 2 =
        ((y.ofLp 0 ^ 2 - y.ofLp 1 ^ 2) ^ 2 + (y.ofLp 1 ^ 2 - y.ofLp 2 ^ 2) ^ 2 +
          (y.ofLp 2 ^ 2 - y.ofLp 0 ^ 2) ^ 2) / 3 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp [V, xb, Matrix.one_mulVec, Fin.sum_univ_three, Real.norm_eq_abs]
      ring
    have hlow := three_var_quartic_lower t
    rw [← hy0, ← hy1, ← hy2, ← hnorm_y] at hlow
    linarith
  have hstep1_gt :
      ‖riskDelta (stdDevRiskContrib V) xb x‖ ^ 2 <
        ‖riskDelta (stdDevRiskContrib V) xb
          (x + (-100 : ℝ) • riskDelta (stdDevRiskContrib V) xb x)‖ ^ 2 := by
    rw [hΔ_sq, hΔ, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [V, xb, x, Matrix.one_mulVec, Fin.sum_univ_three, Real.norm_eq_abs]
    norm_num
  have hC1 : stdDevCubic V xb x (-100) < 0 := by
    have hid := norm_sq_riskDelta_step_sub_eq_mul_stdDevCubic V xb x (-100)
    linarith
  have hstep2_lt :
      ‖riskDelta (stdDevRiskContrib V) xb
        (x + (-1 / 10 : ℝ) • riskDelta (stdDevRiskContrib V) xb x)‖ ^ 2 <
        ‖riskDelta (stdDevRiskContrib V) xb x‖ ^ 2 := by
    rw [hΔ_sq, hΔ, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [V, xb, x, Matrix.one_mulVec, Fin.sum_univ_three, Real.norm_eq_abs]
    norm_num
  have hC2 : 0 < stdDevCubic V xb x (-1 / 10) := by
    have hid := norm_sq_riskDelta_step_sub_eq_mul_stdDevCubic V xb x (-1 / 10)
    linarith
  exact ⟨V, xb, x, 1 / 100, -100, -1 / 10, hV, hxb, hx, by norm_num, by norm_num, hQ_pos,
    by norm_num, hC1, hstep1_gt, by norm_num, hC2, hstep2_lt.le⟩

end ErratumTwoCubicSign

section ErratumThreeOLearyAndCorollaryOne

private noncomputable def twoAssetBoundaryMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of (fun i j : Fin 2 ↦
    if i = 0 ∧ j = 0 then (1 : ℝ) else if i = 1 ∧ j = 1 then 5 else -2)

private lemma twoAssetBoundaryMatrix_isSymm : twoAssetBoundaryMatrix.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [twoAssetBoundaryMatrix]

private lemma twoAssetBoundaryMatrix_posDef : twoAssetBoundaryMatrix.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr twoAssetBoundaryMatrix_isSymm) fun z hz ↦ ?_
  rw [star_trivial]
  have hquad : z ⬝ᵥ (twoAssetBoundaryMatrix *ᵥ z) = (z 0 - 2 * z 1) ^ 2 + z 1 ^ 2 := by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, twoAssetBoundaryMatrix]
    ring
  rw [hquad]
  by_cases hz1 : z 1 = 0
  · have hz0 : z 0 ≠ 0 := fun h0 ↦ hz (by ext i; fin_cases i <;> assumption)
    simp only [hz1, mul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero]
    exact sq_pos_of_ne_zero hz0
  · positivity

/-- **Theorem 7 (line 539) & Corollary 1 (line 548)**: literal strict
positivity $\mathbf{x}^b \in \mathring{S}$ cannot be relaxed to $\mathbf{x}^b \in \mathbb{R}^N$ or
$\mathbf{x}^b \in S$:
- (a) For $N = 1$, $V = [1] \succ 0$, and $\mathbf{x}^b = [-1] \in \mathbb{R}^1$, the system
  $\mathrm{diag}(\mathbf{y})V\mathbf{y} = \mathbf{x}^b$ has zero solutions.
- (b) For $N = 2$, $V = I_2 \succ 0$, and $\mathbf{x}^b = (1, 0) \in S$, the solution set
  $\{\mathbf{y} : \mathrm{diag}(\mathbf{y})V\mathbf{y} = \mathbf{x}^b\}$ has cardinality
  $2 \ne 2^2$.
- (c) For $N = 2$, $V = \left[\begin{smallmatrix} 1 & -2 \\ -2 & 5 \end{smallmatrix}\right]
  \succ 0$, and boundary target $\mathbf{x}^b = (1, 0) \in S \setminus \mathring{S}$, both
  $\mathbf{x}_1 = (1, 0) \in S$ and $\mathbf{x}_2 = (\frac{5}{7}, \frac{2}{7}) \in \mathring{S}$
  are distinct risk budgeting portfolios and fixed points of
  $G(\mathbf{x}) = \mathbf{x} - (\mathrm{diag}(\mathbf{x})V\mathbf{x} -
  (\mathbf{x}^t V \mathbf{x})\mathbf{x}^b)$ in $S$. -/
theorem erratum_oleary_boundary_and_negative_counterexamples :
    (∃ (V₁ : Matrix (Fin 1) (Fin 1) ℝ) (xb₁ : EuclideanSpace ℝ (Fin 1)),
      V₁.PosDef ∧ ¬ ∃ y : EuclideanSpace ℝ (Fin 1), stdDevRiskContrib V₁ y = xb₁) ∧
    (∃ (V₂ : Matrix (Fin 2) (Fin 2) ℝ) (xb₂ : EuclideanSpace ℝ (Fin 2)),
      V₂.PosDef ∧ xb₂ ∈ portfolioSimplex 2 ∧
      ({y : EuclideanSpace ℝ (Fin 2) | stdDevRiskContrib V₂ y = xb₂} :
          Set (EuclideanSpace ℝ (Fin 2))).ncard = 2 ∧
      ({y : EuclideanSpace ℝ (Fin 2) | stdDevRiskContrib V₂ y = xb₂} :
          Set (EuclideanSpace ℝ (Fin 2))).ncard ≠ 2 ^ 2) ∧
    (∃ (V₃ : Matrix (Fin 2) (Fin 2) ℝ) (xb₃ x₁ x₂ : EuclideanSpace ℝ (Fin 2)),
      V₃.PosDef ∧ xb₃ ∈ portfolioSimplex 2 \ interiorPortfolioSimplex 2 ∧
      x₁ ∈ portfolioSimplex 2 ∧ x₂ ∈ interiorPortfolioSimplex 2 ∧ x₁ ≠ x₂ ∧
      IsRiskBudgetingPortfolio (stdDevRiskContrib V₃) xb₃ x₁ ∧
      IsRiskBudgetingPortfolio (stdDevRiskContrib V₃) xb₃ x₂ ∧
      Function.IsFixedPt (fixedPointOpMinus (stdDevRiskContrib V₃) xb₃ (fun _ ↦ 1)) x₁ ∧
      Function.IsFixedPt (fixedPointOpMinus (stdDevRiskContrib V₃) xb₃ (fun _ ↦ 1)) x₂ ∧
      ¬ ∃! x : EuclideanSpace ℝ (Fin 2),
        x ∈ portfolioSimplex 2 ∧
        Function.IsFixedPt (fixedPointOpMinus (stdDevRiskContrib V₃) xb₃ (fun _ ↦ 1)) x) := by
  refine ⟨?_, ?_, ?_⟩
  · let V₁ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let xb₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![(-1 : ℝ)]
    refine ⟨V₁, xb₁, posDef_one 1, ?_⟩
    rintro ⟨y, hy⟩
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) hy
    simp only [stdDevRiskContrib_apply, V₁, xb₁, Matrix.one_mulVec, Matrix.cons_val_zero] at h0
    nlinarith [sq_nonneg (y.ofLp 0)]
  · let V₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let xb₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 0]
    let y₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 0]
    let y₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(-1 : ℝ), 0]
    have hset : {y : EuclideanSpace ℝ (Fin 2) | stdDevRiskContrib V₂ y = xb₂} = {y₁, y₂} := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · intro hy
        have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) hy
        have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) hy
        simp only [stdDevRiskContrib_apply, V₂, xb₂, Matrix.one_mulVec,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
        have hy1 : y.ofLp 1 = 0 := by nlinarith
        have hy0_sq : (y.ofLp 0) ^ 2 = 1 := by nlinarith
        rcases sq_eq_one_iff.mp hy0_sq with hy0 | hy0
        · left
          ext i
          fin_cases i <;> simp [y₁, hy0, hy1]
        · right
          ext i
          fin_cases i <;> simp [y₂, hy0, hy1]
      · rintro (rfl | rfl)
        · ext i
          fin_cases i <;> simp [stdDevRiskContrib_apply, V₂, xb₂, y₁, Matrix.one_mulVec]
        · ext i
          fin_cases i <;> simp [stdDevRiskContrib_apply, V₂, xb₂, y₂, Matrix.one_mulVec]
    have hne : y₁ ≠ y₂ := by
      intro heq
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) heq
      simp [y₁, y₂] at h0
      norm_num at h0
    have hcard : ({y : EuclideanSpace ℝ (Fin 2) | stdDevRiskContrib V₂ y = xb₂} :
        Set (EuclideanSpace ℝ (Fin 2))).ncard = 2 := by
      rw [hset, Set.ncard_pair hne]
    refine ⟨V₂, xb₂, posDef_one 2, twoVec_mem_simplex_one_zero, hcard, ?_⟩
    rw [hcard]
    norm_num
  · let xb₃ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 0]
    let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 0]
    let x₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(5 / 7 : ℝ), 2 / 7]
    have hxb₃ : xb₃ ∈ portfolioSimplex 2 \ interiorPortfolioSimplex 2 := by
      refine ⟨twoVec_mem_simplex_one_zero, ?_⟩
      intro hmem
      have h1 := ((mem_interiorPortfolioSimplex_iff 2 xb₃).mp hmem).1 1
      simp [xb₃] at h1
    have hx₁ : x₁ ∈ portfolioSimplex 2 := twoVec_mem_simplex_one_zero
    have hx₂ : x₂ ∈ interiorPortfolioSimplex 2 := by
      rw [mem_interiorPortfolioSimplex_iff]
      refine ⟨fun i ↦ by fin_cases i <;> norm_num [x₂], ?_⟩
      simp [x₂, Fin.sum_univ_two]
      norm_num
    have hne : x₁ ≠ x₂ := by
      intro heq
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) heq
      simp [x₁, x₂] at h0
      norm_num at h0
    have hΔ₁ : riskDelta (stdDevRiskContrib twoAssetBoundaryMatrix) xb₃ x₁ = 0 := by
      ext i
      fin_cases i <;>
        simp [twoAssetBoundaryMatrix, xb₃, x₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hΔ₂ : riskDelta (stdDevRiskContrib twoAssetBoundaryMatrix) xb₃ x₂ = 0 := by
      ext i
      fin_cases i <;>
        simp [twoAssetBoundaryMatrix, xb₃, x₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
        norm_num
    have hrb₁ : IsRiskBudgetingPortfolio (stdDevRiskContrib twoAssetBoundaryMatrix) xb₃ x₁ :=
      (isRiskBudgetingPortfolio_iff_riskDelta_eq_zero _ xb₃ x₁).mpr ⟨hx₁, hΔ₁⟩
    have hrb₂ : IsRiskBudgetingPortfolio (stdDevRiskContrib twoAssetBoundaryMatrix) xb₃ x₂ :=
      (isRiskBudgetingPortfolio_iff_riskDelta_eq_zero _ xb₃ x₂).mpr
        ⟨interiorPortfolioSimplex_subset 2 hx₂, hΔ₂⟩
    have hfp₁ : Function.IsFixedPt
        (fixedPointOpMinus (stdDevRiskContrib twoAssetBoundaryMatrix) xb₃ (fun _ ↦ 1)) x₁ :=
      isFixedPt_fixedPointOpMinus_of_riskDelta _ xb₃ (fun _ ↦ 1) hΔ₁
    have hfp₂ : Function.IsFixedPt
        (fixedPointOpMinus (stdDevRiskContrib twoAssetBoundaryMatrix) xb₃ (fun _ ↦ 1)) x₂ :=
      isFixedPt_fixedPointOpMinus_of_riskDelta _ xb₃ (fun _ ↦ 1) hΔ₂
    have hnotuniq : ¬ ∃! x : EuclideanSpace ℝ (Fin 2),
        x ∈ portfolioSimplex 2 ∧
        Function.IsFixedPt
          (fixedPointOpMinus (stdDevRiskContrib twoAssetBoundaryMatrix) xb₃ (fun _ ↦ 1)) x := by
      rintro ⟨x_star, _, hx_uniq⟩
      have e₁ := hx_uniq x₁ ⟨hx₁, hfp₁⟩
      have e₂ := hx_uniq x₂ ⟨interiorPortfolioSimplex_subset 2 hx₂, hfp₂⟩
      exact hne (e₁.trans e₂.symm)
    exact ⟨twoAssetBoundaryMatrix, xb₃, x₁, x₂, twoAssetBoundaryMatrix_posDef, hxb₃, hx₁, hx₂,
      hne, hrb₁, hrb₂, hfp₁, hfp₂, hnotuniq⟩

end ErratumThreeOLearyAndCorollaryOne

end Papers.arxiv_2603_15511
