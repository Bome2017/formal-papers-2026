module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Puyu Zeng, "A summation rule for the
   four-coupling beta function of four-dimensional nonplanar Euclidean scalar $φ^{4}$ theory
   under factorial coefficient bounds, and a domain on which the summed beta function is well
   defined", arXiv:2609.29605 (v1), https://arxiv.org/abs/2609.29605. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Analytic.PartialDeriv
public import PaperLib.Data.Finset.MultiIndex
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.UniformSpace.UniformConvergence

import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Analytic.InfiniteSum
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.UniformLimit

/-!
# Appendix A: Elementary Analytical and Asymptotic Lemmas

This module formalizes the elementary analytical, complex-analytic, and asymptotic lemmas of
Appendix A of Puyu Zeng, *"A summation rule for the four-coupling beta function of
four-dimensional nonplanar Euclidean scalar $\varphi^{4}$ theory under factorial coefficient bounds,
and a domain on which the summed beta function is well defined"* (`arXiv:2609.29605v1`), under
standard Lean axioms:

1. **Elementary Stirling bounds**: `stirling_lower`, `stirling_lower_nat`, `stirling_upper`.
2. **Least-term bounds**: `exp_neg_inv_le_factorial_mul_pow`, `leastTerm_lower`,
   `leastTerm_lower_forall`, `leastTerm_upper`, `leastTerm_upper_exists`.
3. **Weierstrass convergence theorem in $\mathbb{C}^n$**: `weierstrass_convergence`,
   `weierstrass_convergence_analyticOnNhd`, `differentiableOn_of_tendstoLocallyUniformlyOn`,
   `analyticOnNhd_of_tendstoLocallyUniformlyOn`, `weierstrass_tsum_of_tendstoUniformlyOn`,
   `weierstrass_tsum_analyticOnNhd_of_tendstoUniformlyOn`, `weierstrass_tsum_of_summable_norm`,
   `weierstrass_tsum_analyticOnNhd_of_summable_norm`, `weierstrass_tsum_nat_of_tendstoUniformlyOn`,
   `weierstrass_tsum_nat_analyticOnNhd_of_tendstoUniformlyOn`,
   `analyticAt_tsum_of_hasFPowerSeriesOnBall`.
4. **Cauchy polydisc inequalities**: `closedBall_eq_polydisc`, `cauchy_polydisc_ineq`,
   `cauchy_closedBall_ineq`, `cauchy_polydisc_real_ineq`, `cauchy_closedBall_real_ineq`.
5. **Flatness lemma on punctured balls**: `flatness_smooth_of_punctured`,
   `flatness_smooth_of_punctured_exists`, `flatness_smooth_global`,
   `flatness_partialDerivVec_zero_eq`, `flatness_smooth_global_of_analytic`,
   `flatness_partialDerivVec_zero_eq_of_analytic`.
6. **Uniqueness of graded asymptotic expansions**: `sum_monomial_smul`,
   `unique_graded_asymptotic_expansion`, `unique_graded_asymptotic_expansion_analyticAt`,
   `unique_graded_asymptotic_expansion_analyticAt_punctured`.
-/

@[expose] public section

open Filter Finset Function Metric Set Topology
open scoped Asymptotics

namespace Papers.arxiv_2609_29605

/-! ### Section 1: Elementary Stirling Bounds -/

section StirlingBounds

/-- Elementary Stirling lower bound: for every integer $n \ge 1$, $(n / e)^n \le n!$. -/
theorem stirling_lower {n : ℕ} (hn : 1 ≤ n) :
    ((n : ℝ) / Real.exp 1) ^ n ≤ (n.factorial : ℝ) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h := Real.pow_div_factorial_le_exp (n : ℝ) hn0.le n
  rw [← mul_one (n : ℝ), Real.exp_nat_mul, mul_one] at h
  have hfac : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hexp : (0 : ℝ) < Real.exp 1 ^ n := pow_pos (Real.exp_pos 1) n
  rw [div_le_iff₀ hfac, mul_comm, ← div_le_iff₀ hexp, ← div_pow] at h
  exact h

/-- Elementary Stirling lower bound for all natural numbers $n \in \mathbb{N}$:
$(n / e)^n \le n!$. -/
theorem stirling_lower_nat (n : ℕ) :
    ((n : ℝ) / Real.exp 1) ^ n ≤ (n.factorial : ℝ) := by
  rcases n with _ | n
  · simp
  · exact stirling_lower (Nat.succ_pos n)

/-- Elementary Stirling upper bound: for every integer $n \ge 1$,
$n! \le e \, n^{n + 1/2} e^{-n}$. -/
theorem stirling_upper {n : ℕ} (hn : 1 ≤ n) :
    (n.factorial : ℝ) ≤ Real.exp 1 * (n : ℝ) ^ ((n : ℝ) + 1 / 2) * Real.exp (-(n : ℝ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hanti : Stirling.stirlingSeq (m + 1) ≤ Stirling.stirlingSeq 1 :=
    Stirling.stirlingSeq'_antitone (Nat.zero_le m)
  rw [Stirling.stirlingSeq_one, Stirling.stirlingSeq] at hanti
  set x : ℝ := ((m + 1 : ℕ) : ℝ)
  have hx : 0 < x := Nat.cast_pos.mpr (Nat.succ_pos m)
  have hden : 0 < √(2 * x) * (x / Real.exp 1) ^ (m + 1) := by positivity
  rw [div_le_iff₀ hden] at hanti
  have hexp_eq : Real.exp 1 ^ (m + 1) = Real.exp x := by
    rw [← Real.exp_nat_mul, mul_one]
  calc
    ((m + 1).factorial : ℝ)
        ≤ Real.exp 1 / √2 * (√(2 * x) * (x / Real.exp 1) ^ (m + 1)) := hanti
    _ = Real.exp 1 * (x ^ (m + 1) * √x) * (Real.exp 1 ^ (m + 1))⁻¹ := by
        rw [Real.sqrt_mul zero_le_two x, div_pow]
        have hs2 : √2 ≠ 0 := Real.sqrt_ne_zero'.mpr two_pos
        field_simp [hs2]
    _ = Real.exp 1 * x ^ (x + 1 / 2) * Real.exp (-x) := by
        rw [← Real.rpow_natCast x (m + 1), Real.sqrt_eq_rpow, ← Real.rpow_add hx,
          hexp_eq, ← Real.exp_neg]

end StirlingBounds

/-! ### Section 2: Least-Term Lemma -/

section LeastTerm

/-- Global factorial lower bound for all $y > 0$ and all integers $N \ge 1$:
$e^{-1/y} \le N! \, y^N$. -/
theorem exp_neg_inv_le_factorial_mul_pow {y : ℝ} (hy : 0 < y) {N : ℕ} (hN : 1 ≤ N) :
    Real.exp (-1 / y) ≤ (N.factorial : ℝ) * y ^ N := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set u : ℝ := (N : ℝ) * y
  have hu : 0 < u := mul_pos hNpos hy
  have hlog : -1 / y ≤ (N : ℝ) * Real.log (u / Real.exp 1) := by
    have h1 : -Real.log u + 1 ≤ Real.exp (-Real.log u) := Real.add_one_le_exp (-Real.log u)
    rw [Real.exp_neg, Real.exp_log hu, ← one_div] at h1
    have h2 : -1 / u ≤ Real.log (u / Real.exp 1) := by
      rw [Real.log_div hu.ne' (Real.exp_pos 1).ne', Real.log_exp, neg_div]
      linarith
    have h3 := mul_le_mul_of_nonneg_left h2 hNpos.le
    have h4 : (N : ℝ) * (-1 / u) = -1 / y := by
      dsimp [u]
      field_simp [hNpos.ne', hy.ne']
    linarith
  calc
    Real.exp (-1 / y) ≤ Real.exp ((N : ℝ) * Real.log (u / Real.exp 1)) :=
      Real.exp_le_exp.mpr hlog
    _ = (u / Real.exp 1) ^ N := by
      rw [Real.exp_nat_mul, Real.exp_log (div_pos hu (Real.exp_pos 1))]
    _ = ((N : ℝ) / Real.exp 1) ^ N * y ^ N := by
      dsimp [u]
      rw [mul_div_right_comm, mul_pow]
    _ ≤ (N.factorial : ℝ) * y ^ N :=
      mul_le_mul_of_nonneg_right (stirling_lower hN) (pow_nonneg hy.le N)

/-- Pointwise lower bound in the least-term lemma: for $0 < y \le 1$ and all $N \ge 1$,
$e^{-1/y} \le N! \, y^N$. -/
theorem leastTerm_lower_forall {y : ℝ} (hy₀ : 0 < y) (_hy₁ : y ≤ 1) :
    ∀ N : ℕ, 1 ≤ N → Real.exp (-1 / y) ≤ (N.factorial : ℝ) * y ^ N :=
  fun _ hN ↦ exp_neg_inv_le_factorial_mul_pow hy₀ hN

/-- Infimum lower bound in the least-term lemma: for $0 < y \le 1$,
$e^{-1/y} \le \inf_{N \ge 1} N! \, y^N$. -/
theorem leastTerm_lower {y : ℝ} (hy₀ : 0 < y) (hy₁ : y ≤ 1) :
    Real.exp (-1 / y) ≤ ⨅ N : {N : ℕ // 1 ≤ N}, (N.1.factorial : ℝ) * y ^ N.1 :=
  le_ciInf fun N ↦ leastTerm_lower_forall hy₀ hy₁ N.1 N.2

/-- Witnessed upper bound in the least-term lemma: for $0 < y \le 1$, there exists an integer
$N \ge 1$ (namely $N = \lfloor 1/y \rfloor$) such that
$N! \, y^N \le e^2 \, y^{-1/2} \, e^{-1/y}$. -/
theorem leastTerm_upper_exists {y : ℝ} (hy₀ : 0 < y) (hy₁ : y ≤ 1) :
    ∃ N : ℕ, 1 ≤ N ∧
      (N.factorial : ℝ) * y ^ N ≤ Real.exp 1 ^ 2 * y ^ (-(1 / 2 : ℝ)) * Real.exp (-1 / y) := by
  have h1y : 1 ≤ 1 / y := (one_le_div hy₀).mpr hy₁
  have hN : 1 ≤ Nat.floor (1 / y) := Nat.floor_pos.mpr h1y
  set N : ℕ := Nat.floor (1 / y)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hNy_le : (N : ℝ) ≤ 1 / y := Nat.floor_le (by positivity)
  have hNy_mul : (N : ℝ) * y ≤ 1 := (le_div_iff₀ hy₀).mp hNy_le
  have hlt : 1 / y < (N : ℝ) + 1 := Nat.lt_floor_add_one (1 / y)
  have hexp_le : Real.exp (-(N : ℝ)) ≤ Real.exp 1 * Real.exp (-1 / y) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [neg_div y 1])
  have hrpow_le : (N : ℝ) ^ (1 / 2 : ℝ) ≤ y ^ (-(1 / 2 : ℝ)) := by
    calc
      (N : ℝ) ^ (1 / 2 : ℝ) ≤ (1 / y) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow hNpos.le hNy_le (by norm_num)
      _ = y ^ (-(1 / 2 : ℝ)) := by
        rw [one_div, Real.inv_rpow hy₀.le, ← Real.rpow_neg hy₀.le]
  have hpow_le : ((N : ℝ) * y) ^ N ≤ 1 := pow_le_one₀ (by positivity) hNy_mul
  refine ⟨N, hN, ?_⟩
  calc
    (N.factorial : ℝ) * y ^ N
        ≤ (Real.exp 1 * (N : ℝ) ^ ((N : ℝ) + 1 / 2) * Real.exp (-(N : ℝ))) * y ^ N :=
          mul_le_mul_of_nonneg_right (stirling_upper hN) (pow_nonneg hy₀.le N)
    _ = Real.exp 1 * (((N : ℝ) * y) ^ N * (N : ℝ) ^ (1 / 2 : ℝ)) * Real.exp (-(N : ℝ)) := by
          rw [Real.rpow_add hNpos, Real.rpow_natCast, mul_pow]
          ring
    _ ≤ Real.exp 1 * (1 * y ^ (-(1 / 2 : ℝ))) * (Real.exp 1 * Real.exp (-1 / y)) := by
          gcongr
    _ = Real.exp 1 ^ 2 * y ^ (-(1 / 2 : ℝ)) * Real.exp (-1 / y) := by ring

/-- Infimum upper bound in the least-term lemma: for $0 < y \le 1$,
$\inf_{N \ge 1} N! \, y^N \le e^2 \, y^{-1/2} \, e^{-1/y}$. -/
theorem leastTerm_upper {y : ℝ} (hy₀ : 0 < y) (hy₁ : y ≤ 1) :
    ⨅ N : {N : ℕ // 1 ≤ N}, (N.1.factorial : ℝ) * y ^ N.1 ≤
      Real.exp 1 ^ 2 * y ^ (-(1 / 2 : ℝ)) * Real.exp (-1 / y) := by
  obtain ⟨N, hN, hle⟩ := leastTerm_upper_exists hy₀ hy₁
  have hbdd : BddBelow (Set.range fun M : {M : ℕ // 1 ≤ M} ↦ (M.1.factorial : ℝ) * y ^ M.1) :=
    ⟨0, fun _ ⟨M, hM⟩ ↦ hM ▸ by positivity⟩
  exact (ciInf_le hbdd ⟨N, hN⟩).trans hle

end LeastTerm

/-! ### Section 3: Weierstrass Convergence Theorem in $\mathbb{C}^n$ -/

section WeierstrassConvergence

/-- **Weierstrass convergence theorem in $\mathbb{C}^n$ (general filter form).** If
$U \subseteq \mathbb{C}^n$ is open and $f_j \to f$ locally uniformly on $U$ along a nontrivial
filter $\varphi$ with $f_j$ holomorphic on $U$ eventually along $\varphi$, then $f$ is holomorphic
on $U$. -/
theorem differentiableOn_of_tendstoLocallyUniformlyOn {n : ℕ} {ι : Type*} {φ : Filter ι}
    [φ.NeBot] {U : Set (Fin n → ℂ)} (hU : IsOpen U) {fSeq : ι → (Fin n → ℂ) → ℂ}
    {f : (Fin n → ℂ) → ℂ} (hfSeq : ∀ᶠ j in φ, DifferentiableOn ℂ (fSeq j) U)
    (hloc : TendstoLocallyUniformlyOn fSeq f φ U) :
    DifferentiableOn ℂ f U := by
  have hunif := (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp hloc
  intro a ha
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU a ha
  have hr2 : 0 < r / 2 := half_pos hr
  have hcb : Metric.closedBall a (r / 2) ⊆ U :=
    (Metric.closedBall_subset_ball (half_lt_self hr)).trans hball
  have hunif_b : TendstoUniformlyOn fSeq f φ (Metric.ball a (r / 2)) :=
    (hunif _ hcb (isCompact_closedBall a (r / 2))).mono Metric.ball_subset_closedBall
  have hfSeq_b : ∀ᶠ j in φ, DifferentiableOn ℂ (fSeq j) (Metric.ball a (r / 2)) :=
    hfSeq.mono fun j hj ↦ hj.mono (Metric.ball_subset_closedBall.trans hcb)
  exact ((hunif_b.differentiableOn hfSeq_b Metric.isOpen_ball).differentiableAt
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr2))).differentiableWithinAt

/-- **Weierstrass convergence theorem in $\mathbb{C}^n$ (analyticity, general filter form).** -/
theorem analyticOnNhd_of_tendstoLocallyUniformlyOn {n : ℕ} {ι : Type*} {φ : Filter ι}
    [φ.NeBot] {U : Set (Fin n → ℂ)} (hU : IsOpen U) {fSeq : ι → (Fin n → ℂ) → ℂ}
    {f : (Fin n → ℂ) → ℂ} (hfSeq : ∀ᶠ j in φ, DifferentiableOn ℂ (fSeq j) U)
    (hloc : TendstoLocallyUniformlyOn fSeq f φ U) :
    AnalyticOnNhd ℂ f U :=
  (differentiableOn_of_tendstoLocallyUniformlyOn hU hfSeq hloc).analyticOnNhd_of_finiteDimensional
    hU

/-- **Weierstrass convergence theorem in $\mathbb{C}^n$.** If $U \subseteq \mathbb{C}^n$ is open
and $f_j$ are holomorphic on $U$ converging uniformly on compact subsets of $U$ to $f$, then $f$ is
holomorphic on $U$. -/
theorem weierstrass_convergence {n : ℕ} {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    {fSeq : ℕ → (Fin n → ℂ) → ℂ} {f : (Fin n → ℂ) → ℂ}
    (hfSeq : ∀ j, DifferentiableOn ℂ (fSeq j) U)
    (hunif : ∀ K : Set (Fin n → ℂ), K ⊆ U → IsCompact K →
      TendstoUniformlyOn fSeq f Filter.atTop K) :
    DifferentiableOn ℂ f U :=
  differentiableOn_of_tendstoLocallyUniformlyOn hU (Filter.Eventually.of_forall hfSeq)
    ((tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mpr hunif)

/-- **Weierstrass convergence theorem in $\mathbb{C}^n$ (analyticity form).** -/
theorem weierstrass_convergence_analyticOnNhd {n : ℕ} {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    {fSeq : ℕ → (Fin n → ℂ) → ℂ} {f : (Fin n → ℂ) → ℂ}
    (hfSeq : ∀ j, DifferentiableOn ℂ (fSeq j) U)
    (hunif : ∀ K : Set (Fin n → ℂ), K ⊆ U → IsCompact K →
      TendstoUniformlyOn fSeq f Filter.atTop K) :
    AnalyticOnNhd ℂ f U :=
  (weierstrass_convergence hU hfSeq hunif).analyticOnNhd_of_finiteDimensional hU

/-- **Weierstrass convergence theorem for infinite series (uniform partial-sum form).** -/
theorem weierstrass_tsum_of_tendstoUniformlyOn {n : ℕ} {ι : Type*}
    {U : Set (Fin n → ℂ)} (hU : IsOpen U) {g : ι → (Fin n → ℂ) → ℂ}
    (hg : ∀ i, DifferentiableOn ℂ (g i) U)
    (hunif : ∀ K : Set (Fin n → ℂ), K ⊆ U → IsCompact K →
      TendstoUniformlyOn (fun s : Finset ι ↦ fun z ↦ ∑ i ∈ s, g i z)
        (fun z ↦ ∑' i, g i z) Filter.atTop K) :
    DifferentiableOn ℂ (fun z ↦ ∑' i, g i z) U := by
  have hdiff : ∀ s : Finset ι, DifferentiableOn ℂ (fun z ↦ ∑ i ∈ s, g i z) U :=
    fun s ↦ DifferentiableOn.fun_sum fun i _ ↦ hg i
  have hloc : TendstoLocallyUniformlyOn (fun s : Finset ι ↦ fun z ↦ ∑ i ∈ s, g i z)
      (fun z ↦ ∑' i, g i z) Filter.atTop U :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mpr hunif
  exact differentiableOn_of_tendstoLocallyUniformlyOn hU (Filter.Eventually.of_forall hdiff) hloc

/-- **Weierstrass convergence theorem for infinite series (analyticity, uniform partial-sum
form).** -/
theorem weierstrass_tsum_analyticOnNhd_of_tendstoUniformlyOn {n : ℕ} {ι : Type*}
    {U : Set (Fin n → ℂ)} (hU : IsOpen U) {g : ι → (Fin n → ℂ) → ℂ}
    (hg : ∀ i, DifferentiableOn ℂ (g i) U)
    (hunif : ∀ K : Set (Fin n → ℂ), K ⊆ U → IsCompact K →
      TendstoUniformlyOn (fun s : Finset ι ↦ fun z ↦ ∑ i ∈ s, g i z)
        (fun z ↦ ∑' i, g i z) Filter.atTop K) :
    AnalyticOnNhd ℂ (fun z ↦ ∑' i, g i z) U :=
  (weierstrass_tsum_of_tendstoUniformlyOn hU hg hunif).analyticOnNhd_of_finiteDimensional hU

/-- **Weierstrass convergence theorem for infinite series (compact Weierstrass M-test form).** -/
theorem weierstrass_tsum_of_summable_norm {n : ℕ} {ι : Type*}
    {U : Set (Fin n → ℂ)} (hU : IsOpen U) {g : ι → (Fin n → ℂ) → ℂ}
    (hg : ∀ i, DifferentiableOn ℂ (g i) U)
    (hmaj : ∀ K : Set (Fin n → ℂ), K ⊆ U → IsCompact K →
      ∃ u : ι → ℝ, Summable u ∧ ∀ i, ∀ z ∈ K, ‖g i z‖ ≤ u i) :
    DifferentiableOn ℂ (fun z ↦ ∑' i, g i z) U := by
  refine weierstrass_tsum_of_tendstoUniformlyOn hU hg fun K hKU hK ↦ ?_
  obtain ⟨u, hu, hle⟩ := hmaj K hKU hK
  exact tendstoUniformlyOn_tsum hu hle

/-- **Weierstrass convergence theorem for infinite series (analyticity, compact Weierstrass
M-test form).** -/
theorem weierstrass_tsum_analyticOnNhd_of_summable_norm {n : ℕ} {ι : Type*}
    {U : Set (Fin n → ℂ)} (hU : IsOpen U) {g : ι → (Fin n → ℂ) → ℂ}
    (hg : ∀ i, DifferentiableOn ℂ (g i) U)
    (hmaj : ∀ K : Set (Fin n → ℂ), K ⊆ U → IsCompact K →
      ∃ u : ι → ℝ, Summable u ∧ ∀ i, ∀ z ∈ K, ‖g i z‖ ≤ u i) :
    AnalyticOnNhd ℂ (fun z ↦ ∑' i, g i z) U :=
  (weierstrass_tsum_of_summable_norm hU hg hmaj).analyticOnNhd_of_finiteDimensional hU

/-- **Weierstrass convergence theorem for `ℕ`-indexed series (uniform partial-sum form).** -/
theorem weierstrass_tsum_nat_of_tendstoUniformlyOn {n : ℕ}
    {U : Set (Fin n → ℂ)} (hU : IsOpen U) {g : ℕ → (Fin n → ℂ) → ℂ}
    (hg : ∀ j, DifferentiableOn ℂ (g j) U)
    (hunif : ∀ K : Set (Fin n → ℂ), K ⊆ U → IsCompact K →
      TendstoUniformlyOn (fun N : ℕ ↦ fun z ↦ ∑ j ∈ Finset.range N, g j z)
        (fun z ↦ ∑' j, g j z) Filter.atTop K) :
    DifferentiableOn ℂ (fun z ↦ ∑' j, g j z) U := by
  have hdiff : ∀ N : ℕ, DifferentiableOn ℂ (fun z ↦ ∑ j ∈ Finset.range N, g j z) U :=
    fun N ↦ DifferentiableOn.fun_sum fun j _ ↦ hg j
  exact weierstrass_convergence hU hdiff hunif

/-- **Weierstrass convergence theorem for `ℕ`-indexed series (analyticity, uniform partial-sum
form).** -/
theorem weierstrass_tsum_nat_analyticOnNhd_of_tendstoUniformlyOn {n : ℕ}
    {U : Set (Fin n → ℂ)} (hU : IsOpen U) {g : ℕ → (Fin n → ℂ) → ℂ}
    (hg : ∀ j, DifferentiableOn ℂ (g j) U)
    (hunif : ∀ K : Set (Fin n → ℂ), K ⊆ U → IsCompact K →
      TendstoUniformlyOn (fun N : ℕ ↦ fun z ↦ ∑ j ∈ Finset.range N, g j z)
        (fun z ↦ ∑' j, g j z) Filter.atTop K) :
    AnalyticOnNhd ℂ (fun z ↦ ∑' j, g j z) U :=
  (weierstrass_tsum_nat_of_tendstoUniformlyOn hU hg hunif).analyticOnNhd_of_finiteDimensional hU

/-- **Analyticity of a normally convergent sum of power series on a ball.** -/
theorem analyticAt_tsum_of_hasFPowerSeriesOnBall {n : ℕ} {ι : Type*}
    {g : ι → (Fin n → ℂ) → ℂ} {p : ι → FormalMultilinearSeries ℂ (Fin n → ℂ) ℂ}
    {a : Fin n → ℂ} {r : NNReal} (hr : 0 < r)
    (hg : ∀ i, HasFPowerSeriesOnBall (g i) (p i) a r)
    (hsum : Summable fun ki : ℕ × ι ↦ ‖p ki.2 ki.1‖ * (r : ℝ) ^ ki.1) :
    AnalyticAt ℂ (fun z ↦ ∑' i, g i z) a :=
  (TauCeti.hasFPowerSeriesOnBall_tsum hr hg hsum).analyticAt

end WeierstrassConvergence

/-! ### Section 4: Cauchy Inequalities on Polydiscs -/

section CauchyPolydisc

/-- In `Fin n → ℂ` equipped with the sup norm, the closed ball `Metric.closedBall a r` coincides
with the closed polydisc $\{z \in \mathbb{C}^n \mid \forall i, \|z_i - a_i\| \le r\}$. -/
theorem closedBall_eq_polydisc {n : ℕ} (a : Fin n → ℂ) {r : ℝ} (hr : 0 ≤ r) :
    Metric.closedBall a r = {z : Fin n → ℂ | ∀ i, ‖z i - a i‖ ≤ r} := by
  ext z
  simp only [Metric.mem_closedBall, dist_eq_norm, Set.mem_ofPred_eq]
  exact pi_norm_le_iff_of_nonneg hr

private lemma closedBall_eq_univ_pi {n : ℕ} (a : Fin n → ℂ) {r : ℝ} (hr : 0 ≤ r) :
    Metric.closedBall a r = Set.univ.pi fun j : Fin n ↦ Metric.closedBall (a j) r := by
  ext z
  simp only [Metric.mem_closedBall, dist_eq_norm, Set.mem_univ_pi]
  exact pi_norm_le_iff_of_nonneg hr

/-- **Cauchy's inequalities on a closed ball in $\mathbb{C}^n$.** If $F$ is holomorphic on an
open set $U$ containing $\overline{B}(a, r)$ ($r > 0$) and $\|F(z)\| \le M$ on
$\overline{B}(a, r)$, then $\|\partial^\alpha F(a)\| \le \alpha! \, r^{-|\alpha|} M$. -/
theorem cauchy_closedBall_ineq {n : ℕ} {F : (Fin n → ℂ) → ℂ} {U : Set (Fin n → ℂ)}
    {a : Fin n → ℂ} {r M : ℝ} (hU : IsOpen U) (hF : DifferentiableOn ℂ F U)
    (hr : 0 < r) (hsub : Metric.closedBall a r ⊆ U)
    (hb : ∀ z ∈ Metric.closedBall a r, ‖F z‖ ≤ M) (α : MultiIndex n) :
    ‖partialDerivVec ℂ α F a‖ ≤ (α.factorial : ℝ) * r⁻¹ ^ α.degree * M := by
  have hF_an : AnalyticAt ℂ F a :=
    hF.analyticAt_of_finiteDimensional (hU.mem_nhds (hsub (Metric.mem_closedBall_self hr.le)))
  rw [partialDerivVec_eq_factorial_smul_holomorphicTaylorCoeff hF_an α, norm_smul,
    Complex.norm_natCast]
  have hpi : (Set.univ.pi fun j : Fin n ↦ Metric.closedBall (a j) r) ⊆ U := by
    rwa [← closedBall_eq_univ_pi a hr.le]
  have hcauchy := Complex.norm_holomorphicTaylorCoeff_le hU hF (R := fun _ ↦ r) (fun _ ↦ hr) hpi
    (fun ζ hζ ↦ hb ζ ((closedBall_eq_univ_pi a hr.le).symm ▸
      Set.pi_mono (fun _ _ ↦ Metric.sphere_subset_closedBall) hζ)) α
  rw [show (∏ _ : Fin n, r⁻¹ ^ α _) = r⁻¹ ^ α.degree by
    rw [MultiIndex.degree_def, Finset.prod_pow_eq_pow_sum]] at hcauchy
  calc
    (α.factorial : ℝ) * ‖Complex.holomorphicTaylorCoeff F a α‖
        ≤ (α.factorial : ℝ) * (M * r⁻¹ ^ α.degree) :=
          mul_le_mul_of_nonneg_left hcauchy (Nat.cast_nonneg _)
    _ = (α.factorial : ℝ) * r⁻¹ ^ α.degree * M := by ring

/-- **Cauchy's inequalities on a closed polydisc in $\mathbb{C}^n$.** If $F$ is holomorphic on an
open neighborhood $U$ of the closed polydisc $\overline{\Delta}(a, (r, \dots, r))$ ($r > 0$) and
$\|F(z)\| \le M$ on $\overline{\Delta}(a, (r, \dots, r))$, then
$\|\partial^\alpha F(a)\| \le \alpha! \, r^{-|\alpha|} M$. -/
theorem cauchy_polydisc_ineq {n : ℕ} {F : (Fin n → ℂ) → ℂ} {U : Set (Fin n → ℂ)}
    {a : Fin n → ℂ} {r M : ℝ} (hU : IsOpen U) (hF : DifferentiableOn ℂ F U)
    (hr : 0 < r)
    (hsub : {z : Fin n → ℂ | ∀ i, ‖z i - a i‖ ≤ r} ⊆ U)
    (hb : ∀ z ∈ {z : Fin n → ℂ | ∀ i, ‖z i - a i‖ ≤ r}, ‖F z‖ ≤ M)
    (α : MultiIndex n) :
    ‖partialDerivVec ℂ α F a‖ ≤ (α.factorial : ℝ) * r⁻¹ ^ α.degree * M := by
  rw [← closedBall_eq_polydisc a hr.le] at hsub hb
  exact cauchy_closedBall_ineq hU hF hr hsub hb α

/-- **Real Cauchy derivative bound on a closed ball via holomorphic extension.** -/
theorem cauchy_closedBall_real_ineq {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    {F : (Fin n → ℂ) → ℂ} {U : Set (Fin n → ℂ)} {a : Fin n → ℝ} {r M : ℝ}
    (hU : IsOpen U) (hF : DifferentiableOn ℂ F U) (hr : 0 < r)
    (hsub : Metric.closedBall (ofRealPi a) r ⊆ U)
    (hb : ∀ z ∈ Metric.closedBall (ofRealPi a) r, ‖F z‖ ≤ M)
    (hFf : ∀ᶠ y in 𝓝 a, F (ofRealPi y) = (f y : ℂ)) (α : MultiIndex n) :
    ‖partialDerivVec ℝ α f a‖ ≤ (α.factorial : ℝ) * r⁻¹ ^ α.degree * M := by
  have hF_an : AnalyticAt ℂ F (ofRealPi a) :=
    hF.analyticAt_of_finiteDimensional (hU.mem_nhds (hsub (Metric.mem_closedBall_self hr.le)))
  have hFf' : ∀ᶠ y in 𝓝 a, F (ofRealPi y) = cplxEmbed ℝ (f y) :=
    hFf.mono fun y hy ↦ by rw [hy, cplxEmbed_apply]; simp
  have h_eq := partialDerivVec_eq_ofReal (𝕜 := ℝ) hF_an hFf' α
  have hnorm : ‖partialDerivVec ℝ α f a‖ = ‖partialDerivVec ℂ α F (ofRealPi a)‖ := by
    rw [h_eq]
    simp
  rw [hnorm]
  exact cauchy_closedBall_ineq hU hF hr hsub hb α

/-- **Real Cauchy derivative bound on a closed polydisc via holomorphic extension.** -/
theorem cauchy_polydisc_real_ineq {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    {F : (Fin n → ℂ) → ℂ} {U : Set (Fin n → ℂ)} {a : Fin n → ℝ} {r M : ℝ}
    (hU : IsOpen U) (hF : DifferentiableOn ℂ F U) (hr : 0 < r)
    (hsub : {z : Fin n → ℂ | ∀ i, ‖z i - ofRealPi a i‖ ≤ r} ⊆ U)
    (hb : ∀ z ∈ {z : Fin n → ℂ | ∀ i, ‖z i - ofRealPi a i‖ ≤ r}, ‖F z‖ ≤ M)
    (hFf : ∀ᶠ y in 𝓝 a, F (ofRealPi y) = (f y : ℂ)) (α : MultiIndex n) :
    ‖partialDerivVec ℝ α f a‖ ≤ (α.factorial : ℝ) * r⁻¹ ^ α.degree * M := by
  rw [← closedBall_eq_polydisc (ofRealPi a) hr.le] at hsub hb
  exact cauchy_closedBall_real_ineq hU hF hr hsub hb hFf α

/-- **Real Cauchy derivative bound when $F$ extends $f$ on the real ball `Metric.ball a r`.** -/
theorem cauchy_polydisc_real_ineq_of_eqOn {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    {F : (Fin n → ℂ) → ℂ} {U : Set (Fin n → ℂ)} {a : Fin n → ℝ} {r M : ℝ}
    (hU : IsOpen U) (hF : DifferentiableOn ℂ F U) (hr : 0 < r)
    (hsub : {z : Fin n → ℂ | ∀ i, ‖z i - ofRealPi a i‖ ≤ r} ⊆ U)
    (hb : ∀ z ∈ {z : Fin n → ℂ | ∀ i, ‖z i - ofRealPi a i‖ ≤ r}, ‖F z‖ ≤ M)
    (hFf : ∀ y ∈ Metric.ball a r, F (ofRealPi y) = (f y : ℂ)) (α : MultiIndex n) :
    ‖partialDerivVec ℝ α f a‖ ≤ (α.factorial : ℝ) * r⁻¹ ^ α.degree * M :=
  cauchy_polydisc_real_ineq hU hF hr hsub hb
    (Filter.eventually_of_mem (Metric.ball_mem_nhds a hr) hFf) α

end CauchyPolydisc

/-! ### Section 5: Flatness Lemma on Punctured Balls -/

section FlatnessLemma

private lemma partialDerivVec_contDiffAt {d : ℕ} {f : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    {k : ℕ} (β : MultiIndex d) (hf : ContDiffAt ℝ (k + β.degree : ℕ) f x) :
    ContDiffAt ℝ k (partialDerivVec ℝ β f) x := by
  let v : Fin β.degree → Fin d → ℝ := fun m ↦ Pi.single (β.coordFun m) 1
  let evalCLM : ((Fin d → ℝ) [×β.degree]→L[ℝ] ℝ) →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun L ↦ L v
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      (∏ m, ‖v m‖)
      fun L ↦ by
        rw [Real.norm_eq_abs, mul_comm]
        exact L.le_opNorm v
  have hit : ContDiffAt ℝ k (iteratedFDeriv ℝ β.degree f) x :=
    hf.iteratedFDeriv_right (m := k) (by norm_cast)
  exact evalCLM.contDiff.contDiffAt.comp x hit

private lemma partialDerivVec_add_index {d : ℕ} {f : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (α β : MultiIndex d) (hf : ContDiffAt ℝ (α.degree + β.degree : ℕ) f x) :
    partialDerivVec ℝ α (partialDerivVec ℝ β f) x = partialDerivVec ℝ (α + β) f x := by
  suffices h : ∀ (m : ℕ) (α : MultiIndex d) (x : Fin d → ℝ),
      α.degree = m → ContDiffAt ℝ (m + β.degree : ℕ) f x →
      partialDerivVec ℝ α (partialDerivVec ℝ β f) x = partialDerivVec ℝ (α + β) f x from
    h α.degree α x rfl hf
  intro m
  induction m with
  | zero =>
    intro α x hdeg _
    have hα : α = 0 := MultiIndex.eq_zero_of_degree_eq_zero hdeg
    subst hα
    simp
  | succ m ih =>
    intro α x hdeg hf'
    have hne : α ≠ 0 := fun h0 ↦ by simp [h0] at hdeg
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    have hi1 : 1 ≤ α i := Nat.pos_of_ne_zero hi
    let α' : MultiIndex d := α - Pi.single i 1
    have hα_eq : Pi.single i 1 + α' = α := by
      ext j
      by_cases hji : j = i
      · subst hji; simp [α']; omega
      · simp [α', hji]
    have hdeg' : α'.degree = m := by
      have hd := congrArg MultiIndex.degree hα_eq
      rw [MultiIndex.degree_add, MultiIndex.degree_single] at hd
      omega
    have hcd_pd : ContDiffAt ℝ (α'.degree + 1 : ℕ) (partialDerivVec ℝ β f) x := by
      rw [hdeg']
      exact partialDerivVec_contDiffAt β
        (hf'.of_le (mod_cast (by omega : m + 1 + β.degree ≤ m + 1 + β.degree)))
    have hne_top : (↑m + 1 + ↑β.degree : WithTop ℕ∞) ≠ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
      rw [← Nat.cast_one, ← Nat.cast_add, ← Nat.cast_add]
      exact WithTop.coe_injective.ne (ENat.natCast_ne_top _)
    have hev : partialDerivVec ℝ α' (partialDerivVec ℝ β f) =ᶠ[𝓝 x]
        partialDerivVec ℝ (α' + β) f := by
      refine (hf'.eventually hne_top).mono fun y hy ↦ ih α' y hdeg' ?_
      exact hy.of_le (mod_cast (by omega : m + β.degree ≤ m + 1 + β.degree))
    rw [← hα_eq, partialDerivVec_single_add i α' hcd_pd, Filter.EventuallyEq.fderiv_eq hev,
      ← partialDerivVec_single_add i (α' + β) (by
        rw [MultiIndex.degree_add, hdeg']
        exact hf'.of_le (mod_cast (by omega : m + β.degree + 1 ≤ m + 1 + β.degree))),
      ← add_assoc, hα_eq]

private lemma continuousOn_finset_sum_set {α ι : Type*} [TopologicalSpace α]
    (u : Finset ι) (s : Set α) (F : ι → α → ℝ)
    (hF : ∀ j ∈ u, ContinuousOn (F j) s) :
    ContinuousOn (fun x ↦ ∑ j ∈ u, F j x) s := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a u ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self a u)).add
      (ih fun j hj ↦ hF j (Finset.mem_insert_of_mem hj))

private lemma flatness_contDiffOn_one {n : ℕ} {r : ℝ} (hr : 0 < r)
    {g : (Fin n → ℝ) → ℝ} {g₁ : Fin n → (Fin n → ℝ) → ℝ}
    (hg_cont : ContinuousOn g (Metric.ball 0 r))
    (hg_c1 : ContDiffOn ℝ 1 g (Metric.ball 0 r \ {0}))
    (hg₁_cont : ∀ j, ContinuousOn (g₁ j) (Metric.ball 0 r))
    (hg₁_eq : ∀ j, Set.EqOn (partialDerivVec ℝ (Pi.single j 1) g) (g₁ j)
      (Metric.ball 0 r \ {0})) :
    ContDiffOn ℝ 1 g (Metric.ball 0 r) ∧
      ∀ x ∈ Metric.ball 0 r, ∀ j, fderiv ℝ g x (Pi.single j 1) = g₁ j x := by
  have hU₀ : IsOpen (Metric.ball (0 : Fin n → ℝ) r \ {0}) :=
    Metric.isOpen_ball.sdiff isClosed_singleton
  have hpunc : ∀ x ∈ Metric.ball (0 : Fin n → ℝ) r \ {0},
      DifferentiableAt ℝ g x ∧ ∀ j, fderiv ℝ g x (Pi.single j 1) = g₁ j x := by
    intro x hx
    have hx_cd1 : ContDiffAt ℝ 1 g x := hg_c1.contDiffAt (hU₀.mem_nhds hx)
    refine ⟨hx_cd1.differentiableAt one_ne_zero, fun j ↦ ?_⟩
    have hpd0 : partialDerivVec ℝ (0 : MultiIndex n) g = g := by
      ext y; exact partialDerivVec_zero g y
    have hsing := partialDerivVec_single_add j (0 : MultiIndex n) (by simpa using hx_cd1)
    rw [add_zero, hpd0] at hsing
    exact hsing.symm.trans (hg₁_eq j hx)
  let L : (Fin n → ℝ) →L[ℝ] ℝ := ∑ j : Fin n, (g₁ j 0) • ContinuousLinearMap.proj j
  have hL_apply (c : Fin n → ℝ) : L c = ∑ j : Fin n, c j * g₁ j 0 := by
    simp [L, mul_comm]
  have hsmul_mem : ∀ c ∈ Metric.ball (0 : Fin n → ℝ) r, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      t • c ∈ Metric.ball (0 : Fin n → ℝ) r := by
    intro c hc t ht
    rw [mem_ball_zero_iff] at hc ⊢
    rw [norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg c) ht.2).trans_lt hc
  have hint_eq : ∀ c ∈ Metric.ball (0 : Fin n → ℝ) r,
      g c - g 0 = ∫ t in (0 : ℝ)..1, ∑ j : Fin n, c j * g₁ j (t • c) := by
    intro c hc
    by_cases hc0 : c = 0
    · subst hc0; simp
    · let φ : ℝ → ℝ := fun t ↦ g (t • c)
      let ψ : ℝ → ℝ := fun t ↦ ∑ j : Fin n, c j * g₁ j (t • c)
      have hφ_cont : ContinuousOn φ (Set.Icc 0 1) :=
        hg_cont.comp (continuous_id.smul continuous_const).continuousOn
          fun t ht ↦ hsmul_mem c hc t ht
      have hψ_cont : ContinuousOn ψ (Set.Icc 0 1) :=
        continuousOn_finset_sum_set Finset.univ (Set.Icc 0 1) _ fun j _ ↦
          continuousOn_const.mul ((hg₁_cont j).comp
            (continuous_id.smul continuous_const).continuousOn fun t ht ↦ hsmul_mem c hc t ht)
      have hψ_int : IntervalIntegrable ψ MeasureTheory.volume 0 1 :=
        hψ_cont.intervalIntegrable_of_Icc zero_le_one
      have hφ_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt φ (ψ t) t := by
        intro t ht
        have htc_mem : t • c ∈ Metric.ball (0 : Fin n → ℝ) r \ {0} :=
          ⟨hsmul_mem c hc t (Set.Ioo_subset_Icc_self ht), smul_ne_zero ht.1.ne' hc0⟩
        obtain ⟨hdiff, hfd⟩ := hpunc (t • c) htc_mem
        have hline : HasDerivAt (fun s : ℝ ↦ s • c) c t := by
          simpa using (hasDerivAt_id t).smul_const c
        have hcomp := hdiff.hasFDerivAt.comp_hasDerivAt t hline
        have hval : fderiv ℝ g (t • c) c = ψ t := by
          calc
            fderiv ℝ g (t • c) c = fderiv ℝ g (t • c) (∑ j : Fin n, c j • Pi.single j 1) :=
              congrArg _ (pi_eq_sum_univ' c)
            _ = ψ t := by simp only [map_sum, map_smul, smul_eq_mul, hfd, ψ]
        simpa only [Function.comp_def, φ, hval] using hcomp
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
        zero_le_one hφ_cont hφ_deriv hψ_int
      simpa [φ, ψ] using hftc.symm
  have hhas_0 : HasFDerivAt g L 0 := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro ε hε
    have hcont0 : ∀ j : Fin n, ContinuousAt (g₁ j) 0 := fun j ↦
      (hg₁_cont j).continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
    have hδj_ex : ∀ j : Fin n, ∃ δj > 0, ∀ x : Fin n → ℝ,
        ‖x‖ < δj → ‖g₁ j x - g₁ j 0‖ ≤ ε / ((n : ℝ) + 1) := by
      intro j
      obtain ⟨δj, hδj, hj⟩ :=
        Metric.continuousAt_iff.mp (hcont0 j) (ε / ((n : ℝ) + 1)) (by positivity)
      exact ⟨δj, hδj, fun x hx ↦ (hj (by simpa [dist_zero_right] using hx)).le⟩
    choose δj hδj_pos hδj_spec using hδj_ex
    let S : Finset ℝ := insert r (Finset.univ.image δj)
    have hS_ne : S.Nonempty := Finset.insert_nonempty _ _
    let δ : ℝ := S.min' hS_ne
    have hδ_pos : 0 < δ := by
      rw [Finset.lt_min'_iff]
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact hr
      · rcases Finset.mem_image.mp hy' with ⟨j, _, rfl⟩
        exact hδj_pos j
    have hδ_le_r : δ ≤ r := Finset.min'_le _ _ (Finset.mem_insert_self _ _)
    have hδ_le_j : ∀ j, δ ≤ δj j := fun j ↦
      Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
    refine Metric.eventually_nhds_iff_ball.mpr ⟨δ, hδ_pos, fun c hc ↦ ?_⟩
    rw [mem_ball_zero_iff] at hc
    have hc_ball : c ∈ Metric.ball (0 : Fin n → ℝ) r :=
      mem_ball_zero_iff.mpr (hc.trans_le hδ_le_r)
    have h1 : IntervalIntegrable (fun t : ℝ ↦ ∑ j : Fin n, c j * g₁ j (t • c))
        MeasureTheory.volume 0 1 :=
      (continuousOn_finset_sum_set Finset.univ (Set.Icc 0 1) _ fun j _ ↦
        continuousOn_const.mul ((hg₁_cont j).comp
          (continuous_id.smul continuous_const).continuousOn
          fun t ht ↦ hsmul_mem c hc_ball t ht)).intervalIntegrable_of_Icc zero_le_one
    have h2 : IntervalIntegrable (fun _ : ℝ ↦ L c) MeasureTheory.volume 0 1 :=
      intervalIntegrable_const
    have hsub_int : g (0 + c) - g 0 - L c =
        ∫ t in (0 : ℝ)..1, ∑ j : Fin n, c j * (g₁ j (t • c) - g₁ j 0) := by
      have hLc : L c = ∫ _ in (0 : ℝ)..1, L c := by simp
      calc
        g (0 + c) - g 0 - L c
            = (∫ t in (0 : ℝ)..1, ∑ j : Fin n, c j * g₁ j (t • c)) - ∫ _ in (0 : ℝ)..1, L c := by
              rw [zero_add, hint_eq c hc_ball, ← hLc]
        _ = ∫ t in (0 : ℝ)..1, (∑ j : Fin n, c j * g₁ j (t • c)) - L c :=
              (intervalIntegral.integral_sub h1 h2).symm
        _ = ∫ t in (0 : ℝ)..1, ∑ j : Fin n, c j * (g₁ j (t • c) - g₁ j 0) := by
              refine intervalIntegral.integral_congr fun t _ ↦ ?_
              rw [hL_apply, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              ring
    have hnorm_le : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        ‖∑ j : Fin n, c j * (g₁ j (t • c) - g₁ j 0)‖ ≤ ε * ‖c‖ := by
      intro t ht
      rw [Set.uIcc_of_le zero_le_one] at ht
      have htc : ‖t • c‖ < δ := by
        rw [norm_smul, Real.norm_of_nonneg ht.1]
        exact (mul_le_of_le_one_left (norm_nonneg c) ht.2).trans_lt hc
      calc
        ‖∑ j : Fin n, c j * (g₁ j (t • c) - g₁ j 0)‖
            ≤ ∑ j : Fin n, ‖c j * (g₁ j (t • c) - g₁ j 0)‖ := norm_sum_le _ _
        _ = ∑ j : Fin n, ‖c j‖ * ‖g₁ j (t • c) - g₁ j 0‖ := by simp_rw [norm_mul]
        _ ≤ ∑ _j : Fin n, ‖c‖ * (ε / ((n : ℝ) + 1)) :=
              Finset.sum_le_sum fun j _ ↦ mul_le_mul (norm_le_pi_norm c j)
                (hδj_spec j (t • c) (htc.trans_le (hδ_le_j j))) (norm_nonneg _) (norm_nonneg c)
        _ = ‖c‖ * ((n : ℝ) / ((n : ℝ) + 1)) * ε := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              ring
        _ ≤ ‖c‖ * 1 * ε := by
              have hn_le : (n : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
                rw [div_le_one (by positivity)]
                linarith
              gcongr
        _ = ε * ‖c‖ := by ring
    have hint_bound := intervalIntegral.norm_integral_le_of_norm_le_const
      fun t ht ↦ hnorm_le t (Set.uIoc_subset_uIcc ht)
    rw [sub_zero, abs_one, mul_one, ← hsub_int] at hint_bound
    simpa only [id_eq] using hint_bound
  have hdiff_all : DifferentiableOn ℝ g (Metric.ball 0 r) := by
    intro x hx
    by_cases hx0 : x = 0
    · subst hx0; exact hhas_0.differentiableAt.differentiableWithinAt
    · exact (hpunc x ⟨hx, hx0⟩).1.differentiableWithinAt
  have hfd_eq : ∀ x ∈ Metric.ball (0 : Fin n → ℝ) r,
      fderiv ℝ g x = ∑ j : Fin n, (g₁ j x) • ContinuousLinearMap.proj j := by
    intro x hx
    by_cases hx0 : x = 0
    · subst hx0; exact hhas_0.fderiv
    · ext v
      calc
        fderiv ℝ g x v = fderiv ℝ g x (∑ j : Fin n, v j • Pi.single j 1) :=
          congrArg _ (pi_eq_sum_univ' v)
        _ = (∑ j : Fin n, (g₁ j x) • ContinuousLinearMap.proj j) v := by
          simp only [map_sum, map_smul, smul_eq_mul, (hpunc x ⟨hx, hx0⟩).2,
            sum_apply, smul_apply, ContinuousLinearMap.proj_apply, mul_comm]
  have hfd_cont : ContinuousOn (fderiv ℝ g) (Metric.ball 0 r) := by
    refine ContinuousOn.congr ?_ hfd_eq
    classical
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simpa using continuousOn_const
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact ((hg₁_cont a).smul continuousOn_const).add ih
  have hcd1 : ContDiffOn ℝ 1 g (Metric.ball 0 r) := by
    rw [show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 from rfl,
      contDiffOn_succ_iff_fderiv_of_isOpen Metric.isOpen_ball]
    refine ⟨hdiff_all, fun h ↦ by simp at h, contDiffOn_zero.mpr hfd_cont⟩
  refine ⟨hcd1, fun x hx j ↦ ?_⟩
  rw [hfd_eq x hx]
  simp [Pi.single_apply]

private lemma flatness_contDiffOn_nat {n : ℕ} {r : ℝ} (hr : 0 < r) (k : ℕ) :
    ∀ (g : (Fin n → ℝ) → ℝ) (gExt : MultiIndex n → (Fin n → ℝ) → ℝ),
      ContinuousOn g (Metric.ball 0 r) →
      ContDiffOn ℝ (⊤ : ℕ∞) g (Metric.ball 0 r \ {0}) →
      (∀ α : MultiIndex n, 0 < α.degree → ContinuousOn (gExt α) (Metric.ball 0 r)) →
      (∀ α : MultiIndex n, 0 < α.degree →
        Set.EqOn (partialDerivVec ℝ α g) (gExt α) (Metric.ball 0 r \ {0})) →
      ContDiffOn ℝ k g (Metric.ball 0 r) ∧
        ∀ α : MultiIndex n, 0 < α.degree → α.degree ≤ k →
          Set.EqOn (partialDerivVec ℝ α g) (gExt α) (Metric.ball 0 r) := by
  induction k with
  | zero =>
    intro g gExt hg_cont _ _ _
    exact ⟨contDiffOn_zero.mpr hg_cont, fun α hpos hle ↦ by omega⟩
  | succ k ih =>
    intro g gExt hg_cont hg_smooth hgExt_cont hgExt_eq
    have hU₀ : IsOpen (Metric.ball (0 : Fin n → ℝ) r \ {0}) :=
      Metric.isOpen_ball.sdiff isClosed_singleton
    have hstep1 := flatness_contDiffOn_one hr hg_cont
      (hg_smooth.of_le (mod_cast (le_top : (1 : ℕ∞) ≤ ⊤)))
      (fun j ↦ hgExt_cont (Pi.single j 1) (by simp))
      (fun j ↦ hgExt_eq (Pi.single j 1) (by simp))
    rcases hstep1 with ⟨hg_c1, hfd_j⟩
    have hind : ∀ j : Fin n,
        ContDiffOn ℝ k (gExt (Pi.single j 1)) (Metric.ball 0 r) ∧
          ∀ β : MultiIndex n, 0 < β.degree → β.degree ≤ k →
            Set.EqOn (partialDerivVec ℝ β (gExt (Pi.single j 1)))
              (gExt (β + Pi.single j 1)) (Metric.ball 0 r) := by
      intro j
      refine ih (gExt (Pi.single j 1)) (fun β ↦ gExt (β + Pi.single j 1))
        (hgExt_cont (Pi.single j 1) (by simp)) ?_
        (fun β _ ↦ hgExt_cont (β + Pi.single j 1) (by simp)) ?_
      · have hpd_sm : ContDiffOn ℝ (⊤ : ℕ∞) (partialDerivVec ℝ (Pi.single j 1) g)
            (Metric.ball 0 r \ {0}) := by
          refine contDiffOn_infty.mpr fun m ↦ ?_
          intro x hx
          have hx_cd : ContDiffAt ℝ (m + MultiIndex.degree (Pi.single j 1) : ℕ) g x :=
            (hg_smooth.contDiffAt (hU₀.mem_nhds hx)).of_le (mod_cast (le_top : _ ≤ (⊤ : ℕ∞)))
          exact (partialDerivVec_contDiffAt (Pi.single j 1) hx_cd).contDiffWithinAt
        exact hpd_sm.congr fun x hx ↦ (hgExt_eq (Pi.single j 1) (by simp) hx).symm
      · intro β _ x hx
        have hx_nhds : Metric.ball (0 : Fin n → ℝ) r \ {0} ∈ 𝓝 x := hU₀.mem_nhds hx
        have hev : gExt (Pi.single j 1) =ᶠ[𝓝 x] partialDerivVec ℝ (Pi.single j 1) g :=
          Filter.eventuallyEq_of_mem hx_nhds fun y hy ↦
            (hgExt_eq (Pi.single j 1) (by simp) hy).symm
        have hx_cd : ContDiffAt ℝ (β.degree + MultiIndex.degree (Pi.single j 1) : ℕ) g x :=
          (hg_smooth.contDiffAt hx_nhds).of_le (mod_cast (le_top : _ ≤ (⊤ : ℕ∞)))
        rw [partialDerivVec_congr_of_eventuallyEq hev β,
          partialDerivVec_add_index β (Pi.single j 1) hx_cd]
        exact hgExt_eq (β + Pi.single j 1) (by simp) hx
    have hfd_eq : ∀ x ∈ Metric.ball (0 : Fin n → ℝ) r,
        fderiv ℝ g x = ∑ j : Fin n, (gExt (Pi.single j 1) x) • ContinuousLinearMap.proj j := by
      intro x hx
      ext v
      calc
        fderiv ℝ g x v = fderiv ℝ g x (∑ j : Fin n, v j • Pi.single j 1) :=
          congrArg _ (pi_eq_sum_univ' v)
        _ = (∑ j : Fin n, (gExt (Pi.single j 1) x) • ContinuousLinearMap.proj j) v := by
          simp only [map_sum, map_smul, smul_eq_mul, hfd_j x hx, sum_apply,
            smul_apply, ContinuousLinearMap.proj_apply, mul_comm]
    have hfd_cd : ContDiffOn ℝ k (fderiv ℝ g) (Metric.ball 0 r) := by
      refine ContDiffOn.congr ?_ hfd_eq
      exact ContDiffOn.sum fun j _ ↦ (hind j).1.smul contDiffOn_const
    have hcd_succ : ContDiffOn ℝ (k + 1 : ℕ) g (Metric.ball 0 r) := by
      rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_fderiv_of_isOpen Metric.isOpen_ball]
      refine ⟨hg_c1.differentiableOn one_ne_zero, fun h ↦ by simp at h, hfd_cd⟩
    refine ⟨hcd_succ, fun α hpos hle x hx ↦ ?_⟩
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact (ih g gExt hg_cont hg_smooth hgExt_cont hgExt_eq).2 α hpos (Nat.lt_succ_iff.mp hlt) hx
    · have hne : α ≠ 0 := fun h0 ↦ by simp [h0] at hpos
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
      have hj1 : 1 ≤ α j := Nat.pos_of_ne_zero hj
      let β : MultiIndex n := α - Pi.single j 1
      have hα_eq : β + Pi.single j 1 = α := by
        ext i
        by_cases hij : i = j
        · subst hij; simp [β]; omega
        · simp [β, hij]
      have hdeg_β : β.degree = k := by
        have hd := congrArg MultiIndex.degree hα_eq
        rw [MultiIndex.degree_add, MultiIndex.degree_single] at hd
        omega
      have hx_nhds : Metric.ball (0 : Fin n → ℝ) r ∈ 𝓝 x := Metric.isOpen_ball.mem_nhds hx
      have hx_cd : ContDiffAt ℝ (k + 1 : ℕ) g x := hcd_succ.contDiffAt hx_nhds
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · have hβ0 : β = 0 := MultiIndex.eq_zero_of_degree_eq_zero hdeg_β
        rw [← hα_eq, hβ0, zero_add]
        have hpd0 : partialDerivVec ℝ (0 : MultiIndex n) g = g := by
          ext y; exact partialDerivVec_zero g y
        have hsing := partialDerivVec_single_add j (0 : MultiIndex n) (by simpa using hx_cd)
        rw [add_zero, hpd0] at hsing
        exact hsing.trans (hfd_j x hx j)
      · have hev : partialDerivVec ℝ (Pi.single j 1) g =ᶠ[𝓝 x] gExt (Pi.single j 1) := by
          refine Filter.eventuallyEq_of_mem hx_nhds fun y hy ↦ ?_
          have hy_cd : ContDiffAt ℝ 1 g y :=
            (hcd_succ.contDiffAt (Metric.isOpen_ball.mem_nhds hy)).of_le (by norm_cast; omega)
          have hpd0 : partialDerivVec ℝ (0 : MultiIndex n) g = g := by
            ext z; exact partialDerivVec_zero g z
          have hsing := partialDerivVec_single_add j (0 : MultiIndex n) (by simpa using hy_cd)
          rw [add_zero, hpd0] at hsing
          exact hsing.trans (hfd_j y hy j)
        have hx_cd' :
            ContDiffAt ℝ (β.degree + MultiIndex.degree (Pi.single j 1) : ℕ) g x := by
          rw [hdeg_β, MultiIndex.degree_single]
          exact hx_cd
        rw [← hα_eq, ← partialDerivVec_add_index β (Pi.single j 1) hx_cd',
          partialDerivVec_congr_of_eventuallyEq hev β]
        exact (hind j).2 β (hdeg_β ▸ hk_pos) (le_of_eq hdeg_β) hx

/-- **Flatness lemma on punctured balls.** If $B_r \subseteq \mathbb{R}^n$ is an open ball
centered at $0$ ($r > 0$), $g \in C(B_r) \cap C^\infty(B_r \setminus \{0\})$, and every partial
derivative $\partial^\alpha g$ ($\alpha \ne 0$) agrees on $B_r \setminus \{0\}$ with a function
$g_\alpha$ continuous on $B_r$, then $g \in C^\infty(B_r)$ and $\partial^\alpha g = g_\alpha$
throughout $B_r$. -/
theorem flatness_smooth_of_punctured {n : ℕ} {r : ℝ} (hr : 0 < r)
    {g : (Fin n → ℝ) → ℝ} (gExt : MultiIndex n → (Fin n → ℝ) → ℝ)
    (hg_cont : ContinuousOn g (Metric.ball 0 r))
    (hg_smooth : ContDiffOn ℝ (⊤ : ℕ∞) g (Metric.ball 0 r \ {0}))
    (hgExt_cont : ∀ α : MultiIndex n, 0 < α.degree → ContinuousOn (gExt α) (Metric.ball 0 r))
    (hgExt_eq : ∀ α : MultiIndex n, 0 < α.degree →
      Set.EqOn (partialDerivVec ℝ α g) (gExt α) (Metric.ball 0 r \ {0})) :
    ContDiffOn ℝ (⊤ : ℕ∞) g (Metric.ball 0 r) ∧
      ∀ α : MultiIndex n, 0 < α.degree →
        Set.EqOn (partialDerivVec ℝ α g) (gExt α) (Metric.ball 0 r) := by
  refine ⟨contDiffOn_infty.mpr fun k ↦
    (flatness_contDiffOn_nat hr k g gExt hg_cont hg_smooth hgExt_cont hgExt_eq).1,
    fun α hpos ↦ (flatness_contDiffOn_nat hr α.degree g gExt hg_cont hg_smooth hgExt_cont
      hgExt_eq).2 α hpos le_rfl⟩

/-- **Flatness lemma on punctured balls (existential extension form).** -/
theorem flatness_smooth_of_punctured_exists {n : ℕ} {r : ℝ} (hr : 0 < r)
    {g : (Fin n → ℝ) → ℝ}
    (hg_cont : ContinuousOn g (Metric.ball 0 r))
    (hg_smooth : ContDiffOn ℝ (⊤ : ℕ∞) g (Metric.ball 0 r \ {0}))
    (hext : ∀ α : MultiIndex n, 0 < α.degree →
      ∃ gα : (Fin n → ℝ) → ℝ, ContinuousOn gα (Metric.ball 0 r) ∧
        Set.EqOn (partialDerivVec ℝ α g) gα (Metric.ball 0 r \ {0})) :
    ContDiffOn ℝ (⊤ : ℕ∞) g (Metric.ball 0 r) ∧
      ∀ α : MultiIndex n, 0 < α.degree → ContinuousAt (partialDerivVec ℝ α g) 0 := by
  classical
  let gExt : MultiIndex n → (Fin n → ℝ) → ℝ := fun α ↦
    if h : 0 < α.degree then Classical.choose (hext α h) else g
  have hgExt_cont : ∀ α : MultiIndex n, 0 < α.degree → ContinuousOn (gExt α) (Metric.ball 0 r) :=
    fun α h ↦ by simpa [gExt, h] using (Classical.choose_spec (hext α h)).1
  have hgExt_eq : ∀ α : MultiIndex n, 0 < α.degree →
      Set.EqOn (partialDerivVec ℝ α g) (gExt α) (Metric.ball 0 r \ {0}) :=
    fun α h ↦ by simpa [gExt, h] using (Classical.choose_spec (hext α h)).2
  obtain ⟨hsmooth, heq⟩ :=
    flatness_smooth_of_punctured hr gExt hg_cont hg_smooth hgExt_cont hgExt_eq
  refine ⟨hsmooth, fun α hpos ↦ ?_⟩
  have hcont0 : ContinuousAt (gExt α) 0 :=
    (hgExt_cont α hpos).continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
  exact hcont0.congr (Filter.eventuallyEq_of_mem
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)) fun x hx ↦ (heq α hpos hx).symm)

/-- **Global flatness corollary on $\mathbb{R}^n \setminus \{0\}$.** If $g$ is $C^\infty$ on
$\mathbb{R}^n \setminus \{0\}$, continuous at $0$, and every higher partial derivative
$\partial^\alpha g$ ($\alpha \ne 0$) has a finite limit as $x \to 0$, then
$g \in C^\infty(\mathbb{R}^n)$. -/
theorem flatness_smooth_global {n : ℕ} {g : (Fin n → ℝ) → ℝ}
    (hg_smooth : ContDiffOn ℝ (⊤ : ℕ∞) g ({(0 : Fin n → ℝ)}ᶜ))
    (hg_cont : ContinuousAt g 0)
    (hlim : ∀ α : MultiIndex n, 0 < α.degree →
      ∃ Lα : ℝ, Filter.Tendsto (partialDerivVec ℝ α g) (𝓝[≠] 0) (𝓝 Lα)) :
    ContDiff ℝ (⊤ : ℕ∞) g := by
  classical
  have hcompl_open : IsOpen ({(0 : Fin n → ℝ)}ᶜ) := isClosed_singleton.isOpen_compl
  let gExt : MultiIndex n → (Fin n → ℝ) → ℝ := fun α x ↦
    if x = 0 then (if h : 0 < α.degree then Classical.choose (hlim α h) else g 0)
    else partialDerivVec ℝ α g x
  have hg_cont_ball : ContinuousOn g (Metric.ball 0 1) := by
    intro x _
    by_cases hx0 : x = 0
    · subst hx0; exact hg_cont.continuousWithinAt
    · exact (hg_smooth.continuousOn.continuousAt (hcompl_open.mem_nhds hx0)).continuousWithinAt
  have hg_smooth_ball : ContDiffOn ℝ (⊤ : ℕ∞) g (Metric.ball 0 1 \ {0}) :=
    hg_smooth.mono fun _ hx ↦ hx.2
  have hgExt_cont : ∀ α : MultiIndex n, 0 < α.degree → ContinuousOn (gExt α) (Metric.ball 0 1) := by
    intro α hpos x _
    by_cases hx0 : x = 0
    · subst hx0
      have hL : Filter.Tendsto (partialDerivVec ℝ α g) (𝓝[≠] 0)
          (𝓝 (Classical.choose (hlim α hpos))) :=
        Classical.choose_spec (hlim α hpos)
      have hcont0 : ContinuousAt (gExt α) 0 := by
        rw [Metric.continuousAt_iff]
        intro ε hε
        obtain ⟨W, hW, hW_sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
          (hL (Metric.ball_mem_nhds _ hε))
        obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hW
        refine ⟨δ, hδ, fun y hy ↦ ?_⟩
        by_cases hy0 : y = 0
        · subst hy0; simpa [gExt, hpos] using hε
        · have hy_mem : partialDerivVec ℝ α g y ∈
              Metric.ball (Classical.choose (hlim α hpos)) ε :=
            hW_sub ⟨hball hy, hy0⟩
          simpa [gExt, hpos, hy0, Metric.mem_ball] using hy_mem
      exact hcont0.continuousWithinAt
    · have hcont_x : ContinuousAt (partialDerivVec ℝ α g) x := by
        have hx_cd : ContDiffAt ℝ (1 + α.degree : ℕ) g x :=
          (hg_smooth.contDiffAt (hcompl_open.mem_nhds hx0)).of_le
            (mod_cast (le_top : 1 + α.degree ≤ (⊤ : ℕ∞)))
        exact (partialDerivVec_contDiffAt α hx_cd).continuousAt
      have hev : partialDerivVec ℝ α g =ᶠ[𝓝 x] gExt α :=
        Filter.eventuallyEq_of_mem (hcompl_open.mem_nhds hx0) fun y (hy : y ≠ 0) ↦ by
          simp [gExt, hy]
      exact (hcont_x.congr hev).continuousWithinAt
  have hgExt_eq : ∀ α : MultiIndex n, 0 < α.degree →
      Set.EqOn (partialDerivVec ℝ α g) (gExt α) (Metric.ball 0 1 \ {0}) := by
    intro α _ x hx
    have hx0 : x ≠ 0 := hx.2
    simp [gExt, hx0]
  have hball := (flatness_smooth_of_punctured zero_lt_one gExt hg_cont_ball hg_smooth_ball
    hgExt_cont hgExt_eq).1
  rw [← contDiffOn_univ]
  intro x _
  by_cases hx1 : x ∈ Metric.ball (0 : Fin n → ℝ) 1
  · exact (hball.contDiffAt (Metric.isOpen_ball.mem_nhds hx1)).contDiffWithinAt
  · have hx0 : x ≠ 0 := fun h0 ↦ hx1 (h0 ▸ Metric.mem_ball_self zero_lt_one)
    exact (hg_smooth.contDiffAt (hcompl_open.mem_nhds hx0)).contDiffWithinAt

/-- **Origin derivative value in the global flatness corollary.** Under the hypotheses of
`flatness_smooth_global`, for every $\alpha \ne 0$, $\partial^\alpha g(0)$ equals the limit
$L_\alpha = \lim_{x \to 0} \partial^\alpha g(x)$. -/
theorem flatness_partialDerivVec_zero_eq {n : ℕ} {g : (Fin n → ℝ) → ℝ}
    (hg_smooth : ContDiffOn ℝ (⊤ : ℕ∞) g ({(0 : Fin n → ℝ)}ᶜ))
    (hg_cont : ContinuousAt g 0)
    (hlim : ∀ α : MultiIndex n, 0 < α.degree →
      ∃ Lα : ℝ, Filter.Tendsto (partialDerivVec ℝ α g) (𝓝[≠] 0) (𝓝 Lα))
    {α : MultiIndex n} (hα : 0 < α.degree) {Lα : ℝ}
    (hLα : Filter.Tendsto (partialDerivVec ℝ α g) (𝓝[≠] 0) (𝓝 Lα)) :
    partialDerivVec ℝ α g 0 = Lα := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hdeg0 : α.degree = 0 := by rw [MultiIndex.degree_def]; simp
    omega
  · have hsmooth := flatness_smooth_global hg_smooth hg_cont hlim
    have hcont : ContinuousAt (partialDerivVec ℝ α g) 0 :=
      (partialDerivVec_contDiffAt α
        (hsmooth.contDiffAt.of_le (mod_cast (le_top : 1 + α.degree ≤ (⊤ : ℕ∞))))).continuousAt
    have htend0 : Filter.Tendsto (partialDerivVec ℝ α g) (𝓝[≠] 0)
        (𝓝 (partialDerivVec ℝ α g 0)) :=
      hcont.tendsto.mono_left nhdsWithin_le_nhds
    by_contra hne
    obtain ⟨U, V, hU, hV, hmemU, hmemV, hdisj⟩ := t2_separation hne
    have h1 : ∀ᶠ x in 𝓝[≠] (0 : Fin n → ℝ), partialDerivVec ℝ α g x ∈ U :=
      htend0 (hU.mem_nhds hmemU)
    have h2 : ∀ᶠ x in 𝓝[≠] (0 : Fin n → ℝ), partialDerivVec ℝ α g x ∈ V :=
      hLα (hV.mem_nhds hmemV)
    obtain ⟨W, hW, hW_sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (h1.and h2)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hW
    let t : ℝ := min (δ / 2) 1
    have ht_pos : 0 < t := lt_min (half_pos hδ) zero_lt_one
    let i₀ : Fin n := ⟨0, hn⟩
    let x : Fin n → ℝ := t • Pi.single i₀ 1
    have hx_ne : x ≠ 0 := by
      intro h0
      have hi := congr_fun h0 i₀
      simp [x, ht_pos.ne'] at hi
    have hx_ball : x ∈ Metric.ball (0 : Fin n → ℝ) δ := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht_pos.le,
        Pi.norm_single, norm_one, mul_one]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ)
    have hx_uv := hW_sub ⟨hball hx_ball, hx_ne⟩
    exact Set.disjoint_left.mp hdisj hx_uv.1 hx_uv.2

/-- **Global flatness corollary when $g$ is real-analytic off the origin.** -/
theorem flatness_smooth_global_of_analytic {n : ℕ} {g : (Fin n → ℝ) → ℝ}
    (hg_an : ContDiffOn ℝ ⊤ g ({(0 : Fin n → ℝ)}ᶜ))
    (hg_cont : ContinuousAt g 0)
    (hlim : ∀ α : MultiIndex n, 0 < α.degree →
      ∃ Lα : ℝ, Filter.Tendsto (partialDerivVec ℝ α g) (𝓝[≠] 0) (𝓝 Lα)) :
    ContDiff ℝ (⊤ : ℕ∞) g :=
  flatness_smooth_global (hg_an.of_le le_top) hg_cont hlim

/-- **Origin derivative value when $g$ is real-analytic off the origin.** -/
theorem flatness_partialDerivVec_zero_eq_of_analytic {n : ℕ} {g : (Fin n → ℝ) → ℝ}
    (hg_an : ContDiffOn ℝ ⊤ g ({(0 : Fin n → ℝ)}ᶜ))
    (hg_cont : ContinuousAt g 0)
    (hlim : ∀ α : MultiIndex n, 0 < α.degree →
      ∃ Lα : ℝ, Filter.Tendsto (partialDerivVec ℝ α g) (𝓝[≠] 0) (𝓝 Lα))
    {α : MultiIndex n} (hα : 0 < α.degree) {Lα : ℝ}
    (hLα : Filter.Tendsto (partialDerivVec ℝ α g) (𝓝[≠] 0) (𝓝 Lα)) :
    partialDerivVec ℝ α g 0 = Lα :=
  flatness_partialDerivVec_zero_eq (hg_an.of_le le_top) hg_cont hlim hα hLα

/-- **Combined global smoothness and origin-derivative formula on
$\mathbb{R}^n \setminus \{0\}$.** -/
theorem flatness_smooth_and_deriv_global {n : ℕ} {g : (Fin n → ℝ) → ℝ} (L : MultiIndex n → ℝ)
    (hg_smooth : ContDiffOn ℝ (⊤ : ℕ∞) g ({(0 : Fin n → ℝ)}ᶜ))
    (hg_cont : ContinuousAt g 0)
    (hlim : ∀ α : MultiIndex n, 0 < α.degree →
      Filter.Tendsto (partialDerivVec ℝ α g) (𝓝[≠] 0) (𝓝 (L α))) :
    ContDiff ℝ (⊤ : ℕ∞) g ∧
      ∀ α : MultiIndex n, 0 < α.degree → partialDerivVec ℝ α g 0 = L α :=
  ⟨flatness_smooth_global hg_smooth hg_cont (fun α hα ↦ ⟨L α, hlim α hα⟩),
    fun α hα ↦ flatness_partialDerivVec_zero_eq hg_smooth hg_cont
      (fun β hβ ↦ ⟨L β, hlim β hβ⟩) hα (hlim α hα)⟩

/-- **Combined global smoothness and origin-derivative formula when $g$ is real-analytic off the
origin.** -/
theorem flatness_smooth_and_deriv_global_of_analytic {n : ℕ} {g : (Fin n → ℝ) → ℝ}
    (L : MultiIndex n → ℝ)
    (hg_an : ContDiffOn ℝ ⊤ g ({(0 : Fin n → ℝ)}ᶜ))
    (hg_cont : ContinuousAt g 0)
    (hlim : ∀ α : MultiIndex n, 0 < α.degree →
      Filter.Tendsto (partialDerivVec ℝ α g) (𝓝[≠] 0) (𝓝 (L α))) :
    ContDiff ℝ (⊤ : ℕ∞) g ∧
      ∀ α : MultiIndex n, 0 < α.degree → partialDerivVec ℝ α g 0 = L α :=
  flatness_smooth_and_deriv_global L (hg_an.of_le le_top) hg_cont hlim

end FlatnessLemma

/-! ### Section 6: Uniqueness of Graded Asymptotic Expansions -/

section UniqueGradedAsymptotic

/-- A finite linear combination of multi-index monomials of degree $p$ is homogeneous of degree
$p$. -/
theorem sum_monomial_smul {n p : ℕ} (s : Finset (MultiIndex n))
    (hs : ∀ α ∈ s, α.degree = p) (coeff : MultiIndex n → ℝ) (c : Fin n → ℝ) (t : ℝ) :
    (∑ α ∈ s, coeff α * MultiIndex.monomial (t • c) α) =
    t ^ p * ∑ α ∈ s, coeff α * MultiIndex.monomial c α := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  rw [MultiIndex.monomial_smul, hs α hα]
  ring

/-- **Uniqueness of graded asymptotic expansions.** If $f : \mathbb{R}^n \to \mathbb{R}$ admits
two asymptotic expansions $\sum_{p=2}^N b_p(c)$ and $\sum_{p=2}^N b_p'(c)$ up to $o(\|c\|^N)$ as
$c \to 0$ ($c \ne 0$) for every $N \in \mathbb{N}$, where each $b_p, b_p'$ is homogeneous of
degree $p$, then $b_p = b_p'$ for all $p \ge 2$. -/
theorem unique_graded_asymptotic_expansion {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    {b b' : ℕ → (Fin n → ℝ) → ℝ}
    (hb_hom : ∀ p c (t : ℝ), b p (t • c) = t ^ p * b p c)
    (hb'_hom : ∀ p c (t : ℝ), b' p (t • c) = t ^ p * b' p c)
    (hb_asy : ∀ N : ℕ,
      (fun c ↦ f c - ∑ p ∈ Finset.Icc 2 N, b p c) =o[𝓝[≠] 0] (fun c ↦ ‖c‖ ^ N))
    (hb'_asy : ∀ N : ℕ,
      (fun c ↦ f c - ∑ p ∈ Finset.Icc 2 N, b' p c) =o[𝓝[≠] 0] (fun c ↦ ‖c‖ ^ N)) :
    ∀ p : ℕ, 2 ≤ p → b p = b' p := by
  intro p
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    intro hp
    have hp0 : p ≠ 0 := by omega
    have hsub : (fun c ↦ b p c - b' p c) =o[𝓝[≠] 0] (fun c ↦ ‖c‖ ^ p) := by
      have ho := (hb'_asy p).sub (hb_asy p)
      refine ho.congr_left fun c ↦ ?_
      have hsum : (f c - ∑ q ∈ Finset.Icc 2 p, b' q c) - (f c - ∑ q ∈ Finset.Icc 2 p, b q c) =
          ∑ q ∈ Finset.Icc 2 p, (b q c - b' q c) := by
        rw [Finset.sum_sub_distrib]
        ring
      rw [hsum]
      refine Finset.sum_eq_single p (fun q hq hqp ↦ ?_) (fun hp_not ↦ ?_)
      · rcases Finset.mem_Icc.mp hq with ⟨hq2, hqp_le⟩
        have hq_lt : q < p := lt_of_le_of_ne hqp_le hqp
        rw [ih q hq_lt hq2, sub_self]
      · exact False.elim (hp_not (Finset.mem_Icc.mpr ⟨hp, le_rfl⟩))
    ext c
    by_cases hc : c = 0
    · subst hc
      have h1 : b p 0 = 0 := by
        have h := hb_hom p 0 0
        simpa [hp0] using h
      have h2 : b' p 0 = 0 := by
        have h := hb'_hom p 0 0
        simpa [hp0] using h
      rw [h1, h2]
    · have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
      have htend : Filter.Tendsto (fun t : ℝ ↦ t • c) (𝓝[≠] 0) (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · have hcont_smul : Continuous (fun t : ℝ ↦ t • c) :=
            continuous_id.smul continuous_const
          simpa using (hcont_smul.tendsto 0).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
          exact smul_ne_zero ht hc
      have hcomp := hsub.comp_tendsto htend
      by_contra hne
      have hdiff_pos : 0 < |b p c - b' p c| := abs_pos.mpr (sub_ne_zero.mpr hne)
      have hε : 0 < |b p c - b' p c| / (2 * ‖c‖ ^ p) := by positivity
      have hev := (Asymptotics.isLittleO_iff.mp hcomp) hε
      obtain ⟨W, hW, hW_sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hev
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hW
      let t : ℝ := min (δ / 2) 1
      have ht_pos : 0 < t := lt_min (half_pos hδ) zero_lt_one
      have ht_mem : t ∈ W ∩ {(0 : ℝ)}ᶜ :=
        ⟨hball (mem_ball_zero_iff.mpr (by
          rw [Real.norm_of_nonneg ht_pos.le]
          exact (min_le_left _ _).trans_lt (half_lt_self hδ))), ht_pos.ne'⟩
      have hineq : ‖b p (t • c) - b' p (t • c)‖ ≤
          |b p c - b' p c| / (2 * ‖c‖ ^ p) * ‖‖t • c‖ ^ p‖ := hW_sub ht_mem
      rw [hb_hom p c t, hb'_hom p c t, ← mul_sub, Real.norm_eq_abs, abs_mul, abs_pow,
        abs_of_pos ht_pos, norm_smul, Real.norm_of_nonneg ht_pos.le,
        Real.norm_of_nonneg (pow_nonneg (mul_nonneg ht_pos.le (norm_nonneg c)) p), mul_pow]
        at hineq
      have hcancel : t ^ p * |b p c - b' p c| ≤ t ^ p * (|b p c - b' p c| / 2) := by
        calc
          t ^ p * |b p c - b' p c|
              ≤ |b p c - b' p c| / (2 * ‖c‖ ^ p) * (t ^ p * ‖c‖ ^ p) := hineq
          _ = t ^ p * (|b p c - b' p c| / 2) := by
              field_simp [hc_pos.ne']
      have hle_half := le_of_mul_le_mul_left hcancel (pow_pos ht_pos p)
      linarith

private lemma isLittleO_norm_pow_succ {n : ℕ} (N : ℕ) :
    (fun c : Fin n → ℝ ↦ ‖c‖ ^ (N + 1)) =o[𝓝 0] (fun c : Fin n → ℝ ↦ ‖c‖ ^ N) := by
  have h1 : (fun c : Fin n → ℝ ↦ ‖c‖) =o[𝓝 0] (fun _ : Fin n → ℝ ↦ (1 : ℝ)) := by
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    filter_upwards [(Metric.tendsto_nhds.mp continuous_norm.continuousAt.tendsto) ε hε] with c hc
    simpa [Real.dist_eq] using hc.le
  simpa [pow_succ] using (Asymptotics.isBigO_refl (fun c : Fin n → ℝ ↦ ‖c‖ ^ N) (𝓝 0)).mul_isLittleO
    h1

/-- **Taylor series identification for real-analytic functions with a graded asymptotic
expansion.** If $f : \mathbb{R}^n \to \mathbb{R}$ is real-analytic at $0$ and admits homogeneous
terms $(b_p)_{p \ge 2}$ as its asymptotic expansion $f(c) - \sum_{p=2}^N b_p(c) = o(\|c\|^N)$ as
$c \to 0$ for all $N$, then $\sum_{p \ge 2} b_p(c)$ converges absolutely to $f(c)$ on an open ball
around $0$. -/
theorem unique_graded_asymptotic_expansion_analyticAt {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : AnalyticAt ℝ f 0) {b : ℕ → (Fin n → ℝ) → ℝ}
    (hb_hom : ∀ p c (t : ℝ), b p (t • c) = t ^ p * b p c)
    (hb_asy : ∀ N : ℕ,
      (fun c ↦ f c - ∑ p ∈ Finset.Icc 2 N, b p c) =o[𝓝 0] (fun c ↦ ‖c‖ ^ N)) :
    ∃ r : ℝ, 0 < r ∧ ∀ c : Fin n → ℝ, ‖c‖ < r →
      Summable (fun p : {p : ℕ // 2 ≤ p} ↦ b p.1 c) ∧
      HasSum (fun p : {p : ℕ // 2 ≤ p} ↦ b p.1 c) (f c) ∧
      Summable (fun p : ℕ ↦ ‖b p c‖) := by
  rcases hf with ⟨pSeries, r₀, hp⟩
  obtain ⟨r_nn, hr_pos, hr_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos
  have hr : (0 : ℝ) < r_nn := mod_cast hr_pos
  let fPoly : ℕ → (Fin n → ℝ) → ℝ := fun p c ↦ pSeries p (fun _ ↦ c)
  have hfPoly_hom : ∀ p c (t : ℝ), fPoly p (t • c) = t ^ p * fPoly p c := by
    intro p c t
    dsimp [fPoly]
    have hmap := (pSeries p).map_smul_univ (fun _ ↦ t) (fun _ ↦ c)
    rw [hmap, Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hpAt : HasFPowerSeriesAt f pSeries 0 := ⟨r₀, hp⟩
  have hfPoly_o : ∀ N : ℕ,
      (fun c ↦ f c - ∑ p ∈ Finset.range (N + 1), fPoly p c) =o[𝓝 0] (fun c ↦ ‖c‖ ^ N) := by
    intro N
    have hbig : (fun c ↦ f c - ∑ p ∈ Finset.range (N + 1), fPoly p c) =O[𝓝 0]
        (fun c ↦ ‖c‖ ^ (N + 1)) := by
      simpa [fPoly, FormalMultilinearSeries.partialSum] using
        hpAt.isBigO_sub_partialSum_pow (N + 1)
    exact hbig.trans_isLittleO (isLittleO_norm_pow_succ N)
  have hfPoly0 : ∀ c, fPoly 0 c = 0 := by
    have h0_f := hfPoly_o 0
    have h0_b := hb_asy 0
    simp only [pow_zero, Finset.Icc_eq_empty_of_lt (by decide : 0 < 2), Finset.sum_empty,
      sub_zero] at h0_f h0_b
    have hf0 : f 0 = 0 := by
      by_contra hne
      have hpos : 0 < ‖f 0‖ / 2 := half_pos (norm_pos_iff.mpr hne)
      have h0 := (Asymptotics.isLittleO_iff.mp h0_b hpos).self_of_nhds
      simp only [Real.norm_eq_abs, norm_one, mul_one] at h0
      linarith [abs_pos.mpr hne]
    intro c
    have hsub0 : (fun _ : Fin 0 ↦ c) = (fun _ : Fin 0 ↦ (0 : Fin n → ℝ)) := Subsingleton.elim _ _
    have hp0 : pSeries 0 (fun _ ↦ 0) = 0 := by
      have hs := hp.hasSum (Metric.mem_eball_self hp.r_pos)
      rw [zero_add] at hs
      have hzero : ∀ p ≠ 0, pSeries p (fun _ ↦ (0 : Fin n → ℝ)) = 0 := by
        intro p hp_ne
        have h := hfPoly_hom p 0 0
        simpa [fPoly, hp_ne] using h
      have huniq : f 0 = pSeries 0 (fun _ ↦ 0) := hs.unique (hasSum_single 0 hzero)
      rw [← huniq, hf0]
    dsimp [fPoly]
    rw [hsub0, hp0]
  have hfPoly1 : ∀ c, fPoly 1 c = 0 := by
    have h1_f := hfPoly_o 1
    have h1_b := hb_asy 1
    simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, hfPoly0, zero_add,
      pow_one, Finset.Icc_eq_empty_of_lt (by decide : 1 < 2), Finset.sum_empty, sub_zero]
      at h1_f h1_b
    have h1_o : (fun c ↦ fPoly 1 c) =o[𝓝 0] (fun c ↦ ‖c‖) := by
      simpa using h1_b.sub h1_f
    intro c
    by_cases hc : c = 0
    · subst hc
      have h := hfPoly_hom 1 0 0
      simpa using h
    · have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
      have htend : Filter.Tendsto (fun t : ℝ ↦ t • c) (𝓝[≠] 0) (𝓝 0) := by
        have hcont_smul : Continuous (fun t : ℝ ↦ t • c) := continuous_id.smul continuous_const
        simpa using (hcont_smul.tendsto 0).mono_left nhdsWithin_le_nhds
      have hcomp := h1_o.comp_tendsto htend
      by_contra hne
      have hpos : 0 < |fPoly 1 c| := abs_pos.mpr hne
      have hev := (Asymptotics.isLittleO_iff.mp hcomp) (show 0 < |fPoly 1 c| / (2 * ‖c‖) by
        positivity)
      obtain ⟨W, hW, hW_sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hev
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hW
      let t : ℝ := min (δ / 2) 1
      have ht_pos : 0 < t := lt_min (half_pos hδ) zero_lt_one
      have ht_mem : t ∈ W ∩ {(0 : ℝ)}ᶜ :=
        ⟨hball (mem_ball_zero_iff.mpr (by
          rw [Real.norm_of_nonneg ht_pos.le]
          exact (min_le_left _ _).trans_lt (half_lt_self hδ))), ht_pos.ne'⟩
      have hineq : ‖fPoly 1 (t • c)‖ ≤ |fPoly 1 c| / (2 * ‖c‖) * ‖‖t • c‖‖ := hW_sub ht_mem
      rw [hfPoly_hom 1 c t, pow_one, Real.norm_eq_abs, abs_mul, abs_of_pos ht_pos, norm_smul,
        Real.norm_of_nonneg ht_pos.le,
        Real.norm_of_nonneg (mul_nonneg ht_pos.le (norm_nonneg c))] at hineq
      have hcancel : t * |fPoly 1 c| ≤ t * (|fPoly 1 c| / 2) := by
        calc
          t * |fPoly 1 c| ≤ |fPoly 1 c| / (2 * ‖c‖) * (t * ‖c‖) := hineq
          _ = t * (|fPoly 1 c| / 2) := by field_simp [hc_pos.ne']
      linarith [le_of_mul_le_mul_left hcancel ht_pos]
  have hsum_eq :
      ∀ N c, ∑ p ∈ Finset.range (N + 1), fPoly p c = ∑ p ∈ Finset.Icc 2 N, fPoly p c := by
    intro N c
    rcases N with _ | _ | N
    · simp [hfPoly0]
    · simp [Finset.sum_range_succ, hfPoly0, hfPoly1]
    · have h1 : Finset.range (N + 3) = insert 0 (insert 1 (Finset.Icc 2 (N + 2))) := by
        ext p
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
        omega
      rw [h1, Finset.sum_insert (by simp), Finset.sum_insert (by simp), hfPoly0, hfPoly1,
        zero_add, zero_add]
  have hfPoly_asy : ∀ N : ℕ,
      (fun c ↦ f c - ∑ p ∈ Finset.Icc 2 N, fPoly p c) =o[𝓝[≠] 0] (fun c ↦ ‖c‖ ^ N) := by
    intro N
    exact ((hfPoly_o N).congr_left fun c ↦ by rw [hsum_eq N c]).mono nhdsWithin_le_nhds
  have hp_eq : ∀ p ≥ 2, b p = fPoly p :=
    unique_graded_asymptotic_expansion hb_hom hfPoly_hom
      (fun N ↦ (hb_asy N).mono nhdsWithin_le_nhds) hfPoly_asy
  refine ⟨r_nn, hr, fun c hc ↦ ?_⟩
  have hc_eball : c ∈ Metric.eball (0 : Fin n → ℝ) r₀ := by
    rw [Metric.mem_eball, edist_zero_right]
    exact lt_of_lt_of_le (ENNReal.coe_lt_coe.mpr (Subtype.mk_lt_mk.mpr hc)) hr_lt.le
  have hhas : HasSum (fun p : ℕ ↦ fPoly p c) (f c) := by
    simpa [fPoly] using hp.hasSum hc_eball
  have hs_pow : Summable (fun p : ℕ ↦ ‖pSeries p‖ * (r_nn : ℝ) ^ p) :=
    pSeries.summable_norm_mul_pow (lt_of_lt_of_le hr_lt hp.r_le)
  have hs_norm : Summable (fun p : ℕ ↦ ‖fPoly p c‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_) hs_pow
    have hle_c : ‖fun _ : Fin p ↦ c‖ ≤ ‖c‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg c)).2 fun _ ↦ le_rfl
    calc
      ‖fPoly p c‖ ≤ ‖pSeries p‖ * ‖c‖ ^ p := (pSeries p).le_opNorm_mul_pow_of_le hle_c
      _ ≤ ‖pSeries p‖ * (r_nn : ℝ) ^ p :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg c) hc.le p) (norm_nonneg _)
  have hhas_tail : HasSum (fun k : ℕ ↦ b (k + 2) c) (f c) := by
    have hhas2 : HasSum (fun k : ℕ ↦ fPoly (k + 2) c) (f c) := by
      rw [hasSum_nat_add_iff 2 (f := fun m ↦ fPoly m c)]
      simpa [Finset.sum_range_succ, Finset.sum_range_one, hfPoly0, hfPoly1] using hhas
    exact hhas2.congr_fun fun k ↦ congr_fun (hp_eq (k + 2) (by omega)) c
  let e : ℕ ≃ {p : ℕ // 2 ≤ p} :=
    { toFun := fun k ↦ ⟨k + 2, by omega⟩
      invFun := fun p ↦ p.1 - 2
      left_inv := fun k ↦ by dsimp; omega
      right_inv := fun p ↦ Subtype.ext (by dsimp; omega) }
  have hhas_sub : HasSum (fun p : {p : ℕ // 2 ≤ p} ↦ b p.1 c) (f c) := by
    rw [← e.hasSum_iff]
    exact hhas_tail
  have hs_b_norm : Summable (fun p : ℕ ↦ ‖b p c‖) := by
    rw [← summable_nat_add_iff 2]
    have hs_tail := (summable_nat_add_iff 2).mpr hs_norm
    exact hs_tail.congr fun k ↦ by rw [congr_fun (hp_eq (k + 2) (by omega)) c]
  exact ⟨hhas_sub.summable, hhas_sub, hs_b_norm⟩

/-- **Taylor series identification on punctured neighborhoods ($n \ge 1$).** If $n \ge 1$,
$f : \mathbb{R}^n \to \mathbb{R}$ is real-analytic at $0$, and
$f(c) - \sum_{p=2}^N b_p(c) = o(\|c\|^N)$ along $\mathcal{N}_{\neq}(0)$ for all $N$, then
$\sum_{p \ge 2} b_p(c)$ converges absolutely to $f(c)$ on an open ball around $0$. -/
theorem unique_graded_asymptotic_expansion_analyticAt_punctured {n : ℕ} (hn : 0 < n)
    {f : (Fin n → ℝ) → ℝ} (hf : AnalyticAt ℝ f 0) {b : ℕ → (Fin n → ℝ) → ℝ}
    (hb_hom : ∀ p c (t : ℝ), b p (t • c) = t ^ p * b p c)
    (hb_asy : ∀ N : ℕ,
      (fun c ↦ f c - ∑ p ∈ Finset.Icc 2 N, b p c) =o[𝓝[≠] 0] (fun c ↦ ‖c‖ ^ N)) :
    ∃ r : ℝ, 0 < r ∧ ∀ c : Fin n → ℝ, ‖c‖ < r →
      Summable (fun p : {p : ℕ // 2 ≤ p} ↦ b p.1 c) ∧
      HasSum (fun p : {p : ℕ // 2 ≤ p} ↦ b p.1 c) (f c) ∧
      Summable (fun p : ℕ ↦ ‖b p c‖) := by
  refine unique_graded_asymptotic_expansion_analyticAt hf hb_hom fun N ↦ ?_
  have hf0 : f 0 = 0 := by
    have h0 := hb_asy 0
    simp only [Finset.Icc_eq_empty_of_lt (by decide : 0 < 2), Finset.sum_empty, sub_zero,
      pow_zero] at h0
    by_contra hne
    have hpos : 0 < ‖f 0‖ / 3 := by positivity
    have h1 : ∀ᶠ x in 𝓝[≠] (0 : Fin n → ℝ), ‖f x‖ ≤ ‖f 0‖ / 3 := by
      simpa using (Asymptotics.isLittleO_iff.mp h0) hpos
    have h2 : ∀ᶠ x in 𝓝[≠] (0 : Fin n → ℝ), dist (f x) (f 0) < ‖f 0‖ / 3 :=
      (Metric.tendsto_nhds.mp (hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds))
        (‖f 0‖ / 3) hpos
    obtain ⟨W, hW, hW_sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (h1.and h2)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hW
    let t : ℝ := min (δ / 2) 1
    have ht_pos : 0 < t := lt_min (half_pos hδ) zero_lt_one
    let x : Fin n → ℝ := t • Pi.single ⟨0, hn⟩ 1
    have hx_ne : x ≠ 0 := fun h0' ↦ by
      have hi := congr_fun h0' ⟨0, hn⟩
      simp [x, ht_pos.ne'] at hi
    have hx_ball : x ∈ Metric.ball (0 : Fin n → ℝ) δ := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht_pos.le,
        Pi.norm_single, norm_one, mul_one]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ)
    obtain ⟨hx1, hx2⟩ := hW_sub ⟨hball hx_ball, hx_ne⟩
    rw [Real.dist_eq, ← Real.norm_eq_abs] at hx2
    have htri : ‖f 0‖ ≤ ‖f x‖ + ‖f x - f 0‖ := by
      calc
        ‖f 0‖ = ‖f x - (f x - f 0)‖ := by ring_nf
        _ ≤ ‖f x‖ + ‖f x - f 0‖ := norm_sub_le _ _
    linarith
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨W, hW, hW_sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
    ((Asymptotics.isLittleO_iff.mp (hb_asy N)) hε)
  refine Filter.mem_of_superset hW fun c hc ↦ ?_
  by_cases hc0 : c = 0
  · subst hc0
    have hb_zero : ∀ p ≥ 2, b p 0 = 0 := fun p hp ↦ by
      have h := hb_hom p 0 0
      simpa [show p ≠ 0 by omega] using h
    have hsum0 : ∑ p ∈ Finset.Icc 2 N, b p 0 = 0 :=
      Finset.sum_eq_zero fun p hp ↦ hb_zero p (Finset.mem_Icc.mp hp).1
    change ‖f 0 - ∑ p ∈ Finset.Icc 2 N, b p 0‖ ≤ ε * ‖‖(0 : Fin n → ℝ)‖ ^ N‖
    rw [hf0, hsum0, sub_zero, norm_zero, norm_zero]
    exact mul_nonneg hε.le (norm_nonneg _)
  · exact hW_sub ⟨hc, hc0⟩

end UniqueGradedAsymptotic

end Papers.arxiv_2609_29605
