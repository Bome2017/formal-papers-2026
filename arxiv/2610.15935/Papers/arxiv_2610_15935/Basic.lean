module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Lodi, "A clarification of
   Fermi's formula for the maximum of partial sums", arXiv:2610.15935,
   https://arxiv.org/abs/2610.15935. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2610.15935/README.md.
-/

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Probability.Distributions.Gaussian.Cdf
import Mathlib.Probability.Independence.InfinitePi

/-!
# The Maximum-of-Partial-Sums Event and Fermi's Printed Formula

This file formalizes the discrete partial-sum framework, survival event, and complementary error
function identities from the opening section of Alessandro Lodi's note *A clarification of Fermi's
formula for the maximum of partial sums* (`arXiv:2610.15935`), proved under standard Lean axioms.

Given 1-indexed real random variables $Y_1, \dots, Y_n$ on a measurable space $(\Omega, P)$, we
define the partial sums $S_k = \sum_{i=1}^k Y_i$ (with $S_0 = 0$), the running maximum
$M_n = \max_{0 \le k \le n} S_k$, the accumulated variance $V_n = \sum_{i=1}^n \mathrm{Var}(Y_i)$,
the Lindeberg tail ratio
$L_n(\varepsilon) = V_n^{-1} \sum_{k=1}^n \int_{\{|Y_k| > \varepsilon \sqrt{V_n}\}} Y_k^2\,dP$,
the discrete survival probability $Q_n(a) = P(M_n \le a)$, and Fermi's printed expression
$\mathrm{erfc}(a / \sqrt{2 V_n})$. We establish the event equivalence
$\{S_1 \le a, \dots, S_n \le a\} = \{M_n \le a\}$ for $a \ge 0$ (together with its failure for
$a < 0$), the Gaussian tail integral and standard normal distribution representations of the printed
formula for $V > 0$, and the qualitative behavioral contrast between $Q_n(a)$ (monotone
nondecreasing and tending to $1$ as $a \to \infty$) and $\mathrm{erfc}(a / \sqrt{2 V})$ (strictly
decreasing and tending to $0$ as $a \to \infty$), together with a concrete multi-step Gaussian
product-measure benchmark.

## Main declarations

* `Papers.«arxiv-2610.15935».partialSum`: partial sum $S_k(\omega) = \sum_{i=1}^k Y_i(\omega)$ with
  $S_0(\omega) = 0$.
* `Papers.«arxiv-2610.15935».maxPartialSum`: running maximum
  $M_n(\omega) = \max_{0 \le k \le n} S_k(\omega)$.
* `Papers.«arxiv-2610.15935».totalVariance`: accumulated variance
  $V_n = \sum_{i=1}^n \mathrm{Var}(Y_i)$.
* `Papers.«arxiv-2610.15935».variance_partialSum_eq_totalVariance`: additivity of variance
  $\mathrm{Var}(S_n) = V_n$ for independent square-integrable increments.
* `Papers.«arxiv-2610.15935».lindebergRatio`: Lindeberg tail ratio
  $L_n(\varepsilon) = V_n^{-1} \sum_{k=1}^n \int_{\{|Y_k| > \varepsilon \sqrt{V_n}\}} Y_k^2\,dP$.
* `Papers.«arxiv-2610.15935».discreteSurvivalProb`: discrete survival probability
  $Q_n(a) = P(M_n \le a)$.
* `Papers.«arxiv-2610.15935».setOf_forall_Icc_partialSum_le_eq_maxPartialSum_le` and
  `Papers.«arxiv-2610.15935».probReal_forall_Icc_partialSum_le_eq_discreteSurvivalProb`:
  equivalence of $P(S_1 \le a, \dots, S_n \le a)$ and $P(M_n \le a)$ for nonnegative thresholds.
* `Papers.«arxiv-2610.15935».fermiPrintedFormula`,
  `Papers.«arxiv-2610.15935».fermiPrintedFormula_eq_mul_integral_Ioi`,
  `Papers.«arxiv-2610.15935».fermiPrintedFormula_eq_two_mul_one_sub_cdf`, and
  `Papers.«arxiv-2610.15935».fermi_printed_formula_identities`: Fermi's printed formula and its
  Gaussian integral and standard normal cumulative distribution function representations.
* `Papers.«arxiv-2610.15935».monotone_discreteSurvivalProb`,
  `Papers.«arxiv-2610.15935».strictAnti_fermiPrintedFormula`,
  `Papers.«arxiv-2610.15935».tendsto_discreteSurvivalProb_atTop`, and
  `Papers.«arxiv-2610.15935».tendsto_fermiPrintedFormula_atTop`: monotonicity and $a \to \infty$
  asymptotics contrasting $Q_n(a)$ with the printed expression.
* `Papers.«arxiv-2610.15935».exists_section1_gaussian_benchmark`: concrete multi-step standard
  Gaussian product-space witness.

## Source correspondence

* `\label{eq:defs}`: `partialSum`, `partialSum_zero`, `maxPartialSum`, `totalVariance`,
  `integral_partialSum_eq_zero`, `variance_partialSum_eq_totalVariance`.
* `\label{eq:lindeberg}` (tail ratio definition): `lindebergRatio`, `lindebergRatio_def`,
  `lindebergRatio_zero`, `lindebergRatio_nonneg`.
* `\label{eq:event}`: `discreteSurvivalProb`,
  `setOf_forall_Icc_partialSum_le_eq_maxPartialSum_le`,
  `setOf_forall_Icc_partialSum_le_ne_maxPartialSum_le_of_neg`,
  `probReal_forall_Icc_partialSum_le_eq_discreteSurvivalProb_of_nonneg`,
  `probReal_forall_Icc_partialSum_le_eq_discreteSurvivalProb`.
* `\label{eq:printed}`: `fermiPrintedFormula`,
  `fermiPrintedFormula_eq_mul_integral_Ioi`, `fermiPrintedFormula_eq_two_mul_one_sub_cdf`,
  `fermi_printed_formula_identities`.
* Monotonicity and $a \to \infty$ behavioral contrast: `monotone_discreteSurvivalProb`,
  `strictAnti_fermiPrintedFormula`, `tendsto_discreteSurvivalProb_atTop`,
  `tendsto_fermiPrintedFormula_atTop`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Real ProbabilityTheory
open scoped Topology NNReal ENNReal

namespace Papers.arxiv_2610_15935

/-! ### Partial sums, running maxima, and accumulated variance -/

/-- The partial sum $S_k(\omega) = \sum_{i=1}^k Y_i(\omega)$ of 1-indexed real random variables,
with $S_0(\omega) = 0$. -/
def partialSum {Ω : Type*} (Y : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.Icc 1 k, Y i ω

/-- Unfolding formula for `partialSum` at a sample point. -/
theorem partialSum_def {Ω : Type*} (Y : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    partialSum Y k ω = ∑ i ∈ Finset.Icc 1 k, Y i ω :=
  rfl

/-- At step zero, the partial sum vanishes identically: $S_0(\omega) = 0$. -/
@[simp, grind =]
theorem partialSum_zero {Ω : Type*} (Y : ℕ → Ω → ℝ) (ω : Ω) :
    partialSum Y 0 ω = 0 := by
  simp [partialSum]

/-- One-step recursion $S_{k+1}(\omega) = S_k(\omega) + Y_{k+1}(\omega)$ for `partialSum`. -/
theorem partialSum_succ {Ω : Type*} (Y : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    partialSum Y (k + 1) ω = partialSum Y k ω + Y (k + 1) ω := by
  simpa [partialSum] using Finset.sum_Icc_succ_top (Nat.le_add_left 1 k) (fun i ↦ Y i ω)

/-- At step one, the partial sum equals the first increment $Y_1(\omega)$. -/
theorem partialSum_one {Ω : Type*} (Y : ℕ → Ω → ℝ) (ω : Ω) :
    partialSum Y 1 ω = Y 1 ω := by
  rw [partialSum_succ, partialSum_zero, zero_add]

/-- Pointwise congruence for `partialSum` when two increment sequences agree on
$\{1, \dots, k\}$. -/
theorem partialSum_congr {Ω : Type*} {Y₁ Y₂ : ℕ → Ω → ℝ} {k : ℕ} {ω : Ω}
    (h : ∀ i ∈ Finset.Icc 1 k, Y₁ i ω = Y₂ i ω) :
    partialSum Y₁ k ω = partialSum Y₂ k ω :=
  Finset.sum_congr rfl h

/-- Additivity of `partialSum` with respect to pointwise addition of increment sequences. -/
theorem partialSum_add {Ω : Type*} (Y₁ Y₂ : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    partialSum (fun i ω' ↦ Y₁ i ω' + Y₂ i ω') k ω = partialSum Y₁ k ω + partialSum Y₂ k ω := by
  simp [partialSum, Finset.sum_add_distrib]

/-- Homogeneous scaling of `partialSum` under multiplication of every increment by a constant. -/
theorem partialSum_const_mul {Ω : Type*} (c : ℝ) (Y : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    partialSum (fun i ω' ↦ c * Y i ω') k ω = c * partialSum Y k ω := by
  simp [partialSum, Finset.mul_sum]

/-- Homogeneous scaling of `partialSum` under division of every increment by a constant. -/
theorem partialSum_div_const {Ω : Type*} (c : ℝ) (Y : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    partialSum (fun i ω' ↦ Y i ω' / c) k ω = partialSum Y k ω / c := by
  simp [partialSum, Finset.sum_div]

/-- Measurability of `partialSum Y k` from measurability of the increments $Y_1, \dots, Y_k$. -/
theorem measurable_partialSum {Ω : Type*} [MeasurableSpace Ω] {Y : ℕ → Ω → ℝ} {k : ℕ}
    (hY : ∀ i ∈ Finset.Icc 1 k, Measurable (Y i)) :
    Measurable (partialSum Y k) :=
  Finset.measurable_sum (Finset.Icc 1 k) hY

/-- Almost-everywhere measurability of `partialSum Y k` from that of $Y_1, \dots, Y_k$. -/
theorem aemeasurable_partialSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℕ → Ω → ℝ} {k : ℕ} (hY : ∀ i ∈ Finset.Icc 1 k, AEMeasurable (Y i) P) :
    AEMeasurable (partialSum Y k) P := by
  have hEq : partialSum Y k = ∑ i ∈ Finset.Icc 1 k, Y i := by
    ext ω
    simp [partialSum]
  rw [hEq]
  exact Finset.aemeasurable_sum (Finset.Icc 1 k) hY

/-- Membership of `partialSum Y k` in $L^p(P)$ when each increment $Y_1, \dots, Y_k$ lies in
$L^p(P)$. -/
theorem memLp_partialSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℕ → Ω → ℝ} {k : ℕ} {p : ℝ≥0∞} (hY : ∀ i ∈ Finset.Icc 1 k, MemLp (Y i) p P) :
    MemLp (partialSum Y k) p P :=
  memLp_finsetSum (Finset.Icc 1 k) hY

/-- If the increments $Y_1, \dots, Y_k$ are integrable and centered, then their partial sum $S_k$
has expectation zero. -/
theorem integral_partialSum_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℕ → Ω → ℝ} {k : ℕ} (hInt : ∀ i ∈ Finset.Icc 1 k, Integrable (Y i) P)
    (hMean : ∀ i ∈ Finset.Icc 1 k, ∫ ω, Y i ω ∂P = 0) :
    ∫ ω, partialSum Y k ω ∂P = 0 := by
  simp_rw [partialSum_def]
  rw [integral_finsetSum (Finset.Icc 1 k) hInt]
  exact Finset.sum_eq_zero hMean

/-- The accumulated variance $V_n = \sum_{i=1}^n \mathrm{Var}(Y_i)$ of the first $n$ increments
under $P$. -/
def totalVariance {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y : ℕ → Ω → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 n, variance (Y i) P

/-- Unfolding formula for `totalVariance`. -/
theorem totalVariance_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y : ℕ → Ω → ℝ)
    (n : ℕ) :
    totalVariance P Y n = ∑ i ∈ Finset.Icc 1 n, variance (Y i) P :=
  rfl

/-- With zero increments, the accumulated variance vanishes. -/
@[simp, grind =]
theorem totalVariance_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y : ℕ → Ω → ℝ) :
    totalVariance P Y 0 = 0 := by
  simp [totalVariance]

/-- One-step recursion $V_{n+1} = V_n + \mathrm{Var}(Y_{n+1})$ for `totalVariance`. -/
theorem totalVariance_succ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y : ℕ → Ω → ℝ)
    (n : ℕ) :
    totalVariance P Y (n + 1) = totalVariance P Y n + variance (Y (n + 1)) P := by
  simpa [totalVariance] using
    Finset.sum_Icc_succ_top (Nat.le_add_left 1 n) (fun i ↦ variance (Y i) P)

/-- The accumulated variance is always nonnegative. -/
theorem totalVariance_nonneg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y : ℕ → Ω → ℝ)
    (n : ℕ) :
    0 ≤ totalVariance P Y n :=
  Finset.sum_nonneg fun i _ ↦ variance_nonneg (Y i) P

/-- For almost-everywhere measurable mean-zero increments, the accumulated variance equals the sum
of second moments $\sum_{i=1}^n \int Y_i^2\,dP$. -/
theorem totalVariance_eq_sum_integral_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℕ → Ω → ℝ} {n : ℕ} (hMeas : ∀ i ∈ Finset.Icc 1 n, AEMeasurable (Y i) P)
    (hMean : ∀ i ∈ Finset.Icc 1 n, ∫ ω, Y i ω ∂P = 0) :
    totalVariance P Y n = ∑ i ∈ Finset.Icc 1 n, ∫ ω, (Y i ω) ^ 2 ∂P :=
  Finset.sum_congr rfl fun i hi ↦ variance_of_integral_eq_zero (hMeas i hi) (hMean i hi)

/-- For independent increments $Y_1, \dots, Y_n$ in $L^2(P)$, the variance of the partial sum $S_n$
equals the accumulated variance $V_n$. -/
theorem variance_partialSum_eq_totalVariance {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℕ → Ω → ℝ} {n : ℕ} (hIndep : iIndepFun (fun i : Finset.Icc 1 n ↦ Y i) P)
    (hLp : ∀ i ∈ Finset.Icc 1 n, MemLp (Y i) 2 P) :
    variance (partialSum Y n) P = totalVariance P Y n := by
  have hEq : partialSum Y n = ∑ i ∈ Finset.Icc 1 n, Y i := by
    ext ω
    simp [partialSum]
  rw [hEq, totalVariance_def]
  refine IndepFun.variance_sum hLp fun i hi j hj hij ↦ ?_
  have hij' : (⟨i, hi⟩ : Finset.Icc 1 n) ≠ ⟨j, hj⟩ := fun h ↦ hij (congrArg Subtype.val h)
  exact hIndep.indepFun hij'

/-- The Lindeberg tail ratio
$L_n(\varepsilon) = V_n^{-1} \sum_{k=1}^n \int_{\{|Y_k| > \varepsilon \sqrt{V_n}\}} Y_k^2\,dP$
measuring the relative second-moment contribution of increments exceeding
$\varepsilon \sqrt{V_n}$. -/
def lindebergRatio {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Y : ℕ → Ω → ℝ) (n : ℕ) (ε : ℝ) : ℝ :=
  (totalVariance P Y n)⁻¹ *
    ∑ k ∈ Finset.Icc 1 n, ∫ ω in {ω | ε * √(totalVariance P Y n) < |Y k ω|}, (Y k ω) ^ 2 ∂P

/-- Unfolding formula for `lindebergRatio`. -/
theorem lindebergRatio_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y : ℕ → Ω → ℝ)
    (n : ℕ) (ε : ℝ) :
    lindebergRatio P Y n ε = (totalVariance P Y n)⁻¹ *
      ∑ k ∈ Finset.Icc 1 n, ∫ ω in {ω | ε * √(totalVariance P Y n) < |Y k ω|}, (Y k ω) ^ 2 ∂P :=
  rfl

/-- At zero steps, the Lindeberg ratio vanishes identically. -/
@[simp, grind =]
theorem lindebergRatio_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y : ℕ → Ω → ℝ)
    (ε : ℝ) : lindebergRatio P Y 0 ε = 0 := by simp [lindebergRatio]

/-- The Lindeberg ratio is always nonnegative. -/
theorem lindebergRatio_nonneg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y : ℕ → Ω → ℝ)
    (n : ℕ) (ε : ℝ) : 0 ≤ lindebergRatio P Y n ε :=
  mul_nonneg (inv_nonneg.2 (totalVariance_nonneg P Y n))
    (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)

/-- The running maximum $M_n(\omega) = \max_{0 \le k \le n} S_k(\omega)$ of the partial sums up to
step $n$, including $S_0(\omega) = 0$. -/
def maxPartialSum {Ω : Type*} (Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (Finset.Iic n).sup' Finset.nonempty_Iic (fun k ↦ partialSum Y k ω)

/-- Unfolding formula for `maxPartialSum`. -/
theorem maxPartialSum_def {Ω : Type*} (Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    maxPartialSum Y n ω = (Finset.Iic n).sup' Finset.nonempty_Iic (fun k ↦ partialSum Y k ω) :=
  rfl

/-- At step zero, the running maximum of partial sums is zero: $M_0(\omega) = 0$. -/
@[simp, grind =]
theorem maxPartialSum_zero {Ω : Type*} (Y : ℕ → Ω → ℝ) (ω : Ω) :
    maxPartialSum Y 0 ω = 0 := by
  have hIic : Finset.Iic 0 = ({0} : Finset ℕ) := rfl
  simp [maxPartialSum, hIic]

/-- Every partial sum $S_k(\omega)$ with $k \le n$ is bounded above by $M_n(\omega)$. -/
theorem partialSum_le_maxPartialSum {Ω : Type*} {Y : ℕ → Ω → ℝ} {k n : ℕ} (hk : k ≤ n) (ω : Ω) :
    partialSum Y k ω ≤ maxPartialSum Y n ω :=
  Finset.le_sup' (fun j ↦ partialSum Y j ω) (Finset.mem_Iic.2 hk)

/-- Because $S_0(\omega) = 0$ is included in the maximum, $M_n(\omega) \ge 0$ holds pointwise. -/
theorem maxPartialSum_nonneg {Ω : Type*} (Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    0 ≤ maxPartialSum Y n ω := by
  simpa using partialSum_le_maxPartialSum (Y := Y) (Nat.zero_le n) ω

/-- The running maximum $M_n(\omega)$ is at most $a$ if and only if $S_k(\omega) \le a$ for all
$k \le n$. -/
theorem maxPartialSum_le_iff {Ω : Type*} {Y : ℕ → Ω → ℝ} {n : ℕ} {ω : Ω} {a : ℝ} :
    maxPartialSum Y n ω ≤ a ↔ ∀ k ≤ n, partialSum Y k ω ≤ a := by
  simp [maxPartialSum, Finset.sup'_le_iff]

/-- Lower-bound characterization $a \le M_n(\omega) \iff \exists k \le n,\; a \le S_k(\omega)$. -/
theorem le_maxPartialSum_iff {Ω : Type*} {Y : ℕ → Ω → ℝ} {n : ℕ} {ω : Ω} {a : ℝ} :
    a ≤ maxPartialSum Y n ω ↔ ∃ k ≤ n, a ≤ partialSum Y k ω := by
  simp [maxPartialSum, Finset.le_sup'_iff]

/-- Strict lower-bound characterization
$a < M_n(\omega) \iff \exists k \le n,\; a < S_k(\omega)$. -/
theorem lt_maxPartialSum_iff {Ω : Type*} {Y : ℕ → Ω → ℝ} {n : ℕ} {ω : Ω} {a : ℝ} :
    a < maxPartialSum Y n ω ↔ ∃ k ≤ n, a < partialSum Y k ω := by
  simp [maxPartialSum, Finset.lt_sup'_iff]

/-- One-step recursion $M_{n+1}(\omega) = \max(M_n(\omega), S_{n+1}(\omega))$ for the running
maximum. -/
theorem maxPartialSum_succ {Ω : Type*} (Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    maxPartialSum Y (n + 1) ω = max (maxPartialSum Y n ω) (partialSum Y (n + 1) ω) := by
  refine le_antisymm ?_ ?_
  · rw [maxPartialSum_le_iff]
    intro k hk
    rcases Nat.of_le_succ hk with hkn | rfl
    · exact (partialSum_le_maxPartialSum hkn ω).trans (le_max_left _ _)
    · exact le_max_right _ _
  · exact max_le (maxPartialSum_le_iff.2 fun k hk ↦
        partialSum_le_maxPartialSum (Nat.le_succ_of_le hk) ω)
      (partialSum_le_maxPartialSum le_rfl ω)

/-- Stepwise threshold decomposition
$M_{n+1}(\omega) \le a \iff M_n(\omega) \le a \land S_{n+1}(\omega) \le a$. -/
theorem maxPartialSum_succ_le_iff {Ω : Type*} {Y : ℕ → Ω → ℝ} {n : ℕ} {ω : Ω} {a : ℝ} :
    maxPartialSum Y (n + 1) ω ≤ a ↔ maxPartialSum Y n ω ≤ a ∧ partialSum Y (n + 1) ω ≤ a := by
  rw [maxPartialSum_succ, max_le_iff]

/-- Monotonicity of the running maximum $M_n(\omega)$ in the horizon $n$. -/
theorem maxPartialSum_mono_step {Ω : Type*} {Y : ℕ → Ω → ℝ} {m n : ℕ} (hmn : m ≤ n) (ω : Ω) :
    maxPartialSum Y m ω ≤ maxPartialSum Y n ω :=
  maxPartialSum_le_iff.2 fun _ hk ↦ partialSum_le_maxPartialSum (hk.trans hmn) ω

/-- Pointwise congruence for `maxPartialSum` when two increment sequences agree on
$\{1, \dots, n\}$. -/
theorem maxPartialSum_congr {Ω : Type*} {Y₁ Y₂ : ℕ → Ω → ℝ} {n : ℕ} {ω : Ω}
    (h : ∀ i ∈ Finset.Icc 1 n, Y₁ i ω = Y₂ i ω) :
    maxPartialSum Y₁ n ω = maxPartialSum Y₂ n ω := by
  refine Finset.sup'_congr Finset.nonempty_Iic rfl fun k hk ↦ partialSum_congr fun i hi ↦ h i ?_
  exact Finset.mem_Icc.2
    ⟨(Finset.mem_Icc.1 hi).1, (Finset.mem_Icc.1 hi).2.trans (Finset.mem_Iic.1 hk)⟩

/-- Positive-homogeneous scaling of `maxPartialSum` under multiplication of every increment by a
nonnegative constant $c \ge 0$. -/
theorem maxPartialSum_const_mul_of_nonneg {Ω : Type*} {c : ℝ} (hc : 0 ≤ c) (Y : ℕ → Ω → ℝ)
    (n : ℕ) (ω : Ω) :
    maxPartialSum (fun i ω' ↦ c * Y i ω') n ω = c * maxPartialSum Y n ω := by
  refine le_antisymm ?_ ?_
  · refine maxPartialSum_le_iff.2 fun k hk ↦ ?_
    rw [partialSum_const_mul]
    exact mul_le_mul_of_nonneg_left (partialSum_le_maxPartialSum hk ω) hc
  · obtain ⟨k, hk, hmax⟩ := le_maxPartialSum_iff.1 (le_rfl : maxPartialSum Y n ω ≤ _)
    calc
      c * maxPartialSum Y n ω ≤ c * partialSum Y k ω := mul_le_mul_of_nonneg_left hmax hc
      _ = partialSum (fun i ω' ↦ c * Y i ω') k ω := (partialSum_const_mul c Y k ω).symm
      _ ≤ maxPartialSum (fun i ω' ↦ c * Y i ω') n ω := partialSum_le_maxPartialSum hk ω

/-- Positive-homogeneous scaling of `maxPartialSum` under division of every increment by a
nonnegative constant $c \ge 0$. -/
theorem maxPartialSum_div_const_of_nonneg {Ω : Type*} {c : ℝ} (hc : 0 ≤ c) (Y : ℕ → Ω → ℝ)
    (n : ℕ) (ω : Ω) :
    maxPartialSum (fun i ω' ↦ Y i ω' / c) n ω = maxPartialSum Y n ω / c := by
  simpa [div_eq_inv_mul] using maxPartialSum_const_mul_of_nonneg (inv_nonneg.2 hc) Y n ω

/-- Measurability of `maxPartialSum Y n` from measurability of the increments $Y_1, \dots, Y_n$. -/
theorem measurable_maxPartialSum {Ω : Type*} [MeasurableSpace Ω] {Y : ℕ → Ω → ℝ} {n : ℕ}
    (hY : ∀ i ∈ Finset.Icc 1 n, Measurable (Y i)) :
    Measurable (maxPartialSum Y n) := by
  induction n with
  | zero =>
    have h0 : maxPartialSum Y 0 = fun _ ↦ (0 : ℝ) := funext (maxPartialSum_zero Y)
    rw [h0]
    exact measurable_const
  | succ m ih =>
    have hstep : maxPartialSum Y (m + 1) =
        fun ω ↦ max (maxPartialSum Y m ω) (partialSum Y (m + 1) ω) :=
      funext (maxPartialSum_succ Y m)
    rw [hstep]
    refine (ih fun i hi ↦ hY i ?_).max (measurable_partialSum hY)
    exact Finset.Icc_subset_Icc_right (Nat.le_succ m) hi

/-- Almost-everywhere measurability of `maxPartialSum Y n` from that of $Y_1, \dots, Y_n$. -/
theorem aemeasurable_maxPartialSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℕ → Ω → ℝ} {n : ℕ} (hY : ∀ i ∈ Finset.Icc 1 n, AEMeasurable (Y i) P) :
    AEMeasurable (maxPartialSum Y n) P := by
  induction n with
  | zero =>
    have h0 : maxPartialSum Y 0 = fun _ ↦ (0 : ℝ) := funext (maxPartialSum_zero Y)
    rw [h0]
    exact aemeasurable_const
  | succ m ih =>
    have hstep : maxPartialSum Y (m + 1) =
        fun ω ↦ max (maxPartialSum Y m ω) (partialSum Y (m + 1) ω) :=
      funext (maxPartialSum_succ Y m)
    rw [hstep]
    refine (ih fun i hi ↦ hY i ?_).max (aemeasurable_partialSum hY)
    exact Finset.Icc_subset_Icc_right (Nat.le_succ m) hi

/-! ### The discrete survival event and probability -/

/-- The discrete survival probability $Q_n(a) = P(M_n \le a)$ that the running maximum of partial
sums up to step $n$ does not exceed the threshold $a$. -/
def discreteSurvivalProb {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y : ℕ → Ω → ℝ)
    (n : ℕ) (a : ℝ) : ℝ :=
  P.real {ω | maxPartialSum Y n ω ≤ a}

/-- Unfolding formula for `discreteSurvivalProb`. -/
theorem discreteSurvivalProb_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y : ℕ → Ω → ℝ)
    (n : ℕ) (a : ℝ) :
    discreteSurvivalProb P Y n a = P.real {ω | maxPartialSum Y n ω ≤ a} :=
  rfl

/-- Because $M_n \ge 0$ pointwise, the survival probability $Q_n(a)$ vanishes whenever $a < 0$. -/
theorem discreteSurvivalProb_of_neg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Y : ℕ → Ω → ℝ) (n : ℕ) {a : ℝ} (ha : a < 0) :
    discreteSurvivalProb P Y n a = 0 := by
  have hEmpty : {ω | maxPartialSum Y n ω ≤ a} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
    exact ha.trans_le (maxPartialSum_nonneg Y n ω)
  simp [discreteSurvivalProb, hEmpty]

/-- At zero steps on a probability space, $Q_0(a) = 1$ for every nonnegative threshold $a \ge 0$. -/
theorem discreteSurvivalProb_zero_step {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Y : ℕ → Ω → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    discreteSurvivalProb P Y 0 a = 1 := by
  simp [discreteSurvivalProb, ha]

/-- The discrete survival probability is always nonnegative. -/
theorem discreteSurvivalProb_nonneg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Y : ℕ → Ω → ℝ) (n : ℕ) (a : ℝ) :
    0 ≤ discreteSurvivalProb P Y n a :=
  measureReal_nonneg

/-- On a probability space, the discrete survival probability is at most $1$. -/
theorem discreteSurvivalProb_le_one {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Y : ℕ → Ω → ℝ) (n : ℕ) (a : ℝ) :
    discreteSurvivalProb P Y n a ≤ 1 :=
  (measureReal_mono (subset_univ _)).trans_eq probReal_univ

/-- On a probability space with almost-everywhere measurable increments $Y_1, \dots, Y_n$, the
complementary crossing probability $1 - Q_n(a)$ equals $P(M_n > a)$. -/
theorem one_sub_discreteSurvivalProb_eq_probReal_lt {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} {n : ℕ}
    (hY : ∀ i ∈ Finset.Icc 1 n, AEMeasurable (Y i) P) (a : ℝ) :
    1 - discreteSurvivalProb P Y n a = P.real {ω | a < maxPartialSum Y n ω} := by
  have hNull : NullMeasurableSet {ω | maxPartialSum Y n ω ≤ a} P :=
    (aemeasurable_maxPartialSum hY).nullMeasurableSet_preimage measurableSet_Iic
  have hCompl : {ω | a < maxPartialSum Y n ω} = {ω | maxPartialSum Y n ω ≤ a}ᶜ := by
    ext ω
    simp
  rw [hCompl, probReal_compl_eq_one_sub₀ hNull, discreteSurvivalProb_def]

/-- For a nonnegative threshold $a \ge 0$, the event $\{S_1 \le a, \dots, S_n \le a\}$ coincides
with $\{M_n \le a\}$ because $S_0 = 0 \le a$ holds automatically. -/
theorem setOf_forall_Icc_partialSum_le_eq_maxPartialSum_le {Ω : Type*} (Y : ℕ → Ω → ℝ) (n : ℕ)
    {a : ℝ} (ha : 0 ≤ a) :
    {ω | ∀ k ∈ Finset.Icc 1 n, partialSum Y k ω ≤ a} = {ω | maxPartialSum Y n ω ≤ a} := by
  ext ω
  simp only [Set.mem_ofPred_eq, maxPartialSum_le_iff, Finset.mem_Icc]
  refine ⟨fun h k hk ↦ ?_, fun h k hk ↦ h k hk.2⟩
  rcases eq_or_ne k 0 with rfl | hk0
  · simpa using ha
  · exact h k ⟨Nat.one_le_iff_ne_zero.2 hk0, hk⟩

/-- Sharpness of the $a \ge 0$ guard in `setOf_forall_Icc_partialSum_le_eq_maxPartialSum_le`: for
every negative threshold $a < 0$, every horizon $n$, and every nonempty sample space, constant
increments $Y_i \equiv a$ satisfy $S_k \le a$ for all $1 \le k \le n$ while $M_n = 0 > a$. -/
theorem setOf_forall_Icc_partialSum_le_ne_maxPartialSum_le_of_neg {Ω : Type*} [Nonempty Ω]
    (n : ℕ) {a : ℝ} (ha : a < 0) :
    {ω : Ω | ∀ k ∈ Finset.Icc 1 n, partialSum (fun _ _ ↦ a) k ω ≤ a} ≠
      {ω : Ω | maxPartialSum (fun _ _ ↦ a) n ω ≤ a} := by
  intro hEq
  obtain ⟨ω₀⟩ := ‹Nonempty Ω›
  have hMem : ω₀ ∈ {ω : Ω | ∀ k ∈ Finset.Icc 1 n, partialSum (fun _ _ ↦ a) k ω ≤ a} := by
    intro k hk
    have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.2 (Finset.mem_Icc.1 hk).1
    have hsum : partialSum (fun _ _ ↦ a) k ω₀ = (k : ℝ) * a := by
      simp [partialSum]
    rw [hsum]
    nlinarith
  rw [hEq] at hMem
  exact not_lt_of_ge hMem (ha.trans_le (maxPartialSum_nonneg _ n ω₀))

/-- For $a \ge 0$, the probability $P(S_1 \le a, \dots, S_n \le a)$ equals the discrete survival
probability $Q_n(a) = P(M_n \le a)$. -/
theorem probReal_forall_Icc_partialSum_le_eq_discreteSurvivalProb_of_nonneg
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y : ℕ → Ω → ℝ) (n : ℕ)
    {a : ℝ} (ha : 0 ≤ a) :
    P.real {ω | ∀ k ∈ Finset.Icc 1 n, partialSum Y k ω ≤ a} = discreteSurvivalProb P Y n a := by
  rw [setOf_forall_Icc_partialSum_le_eq_maxPartialSum_le Y n ha, discreteSurvivalProb_def]

/-- For a positive threshold $a > 0$, the probability $P(S_1 \le a, \dots, S_n \le a)$ equals the
discrete survival probability $Q_n(a) = P(M_n \le a)$. -/
theorem probReal_forall_Icc_partialSum_le_eq_discreteSurvivalProb
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y : ℕ → Ω → ℝ) (n : ℕ)
    {a : ℝ} (ha : 0 < a) :
    P.real {ω | ∀ k ∈ Finset.Icc 1 n, partialSum Y k ω ≤ a} = discreteSurvivalProb P Y n a :=
  probReal_forall_Icc_partialSum_le_eq_discreteSurvivalProb_of_nonneg P Y n ha.le

/-! ### Fermi's printed formula and qualitative behavioral contrast -/

/-- The complementary error function expression $\mathrm{erfc}(a / \sqrt{2V})$ printed in Fermi's
1926 note for accumulated variance $V$ and threshold $a$. -/
def fermiPrintedFormula (V a : ℝ) : ℝ :=
  TauCeti.Real.erfc (a / √(2 * V))

/-- Unfolding formula for `fermiPrintedFormula`. -/
theorem fermiPrintedFormula_def (V a : ℝ) :
    fermiPrintedFormula V a = TauCeti.Real.erfc (a / √(2 * V)) :=
  rfl

/-- At zero threshold $a = 0$, the printed formula evaluates to $1$. -/
@[simp, grind =]
theorem fermiPrintedFormula_zero_threshold (V : ℝ) :
    fermiPrintedFormula V 0 = 1 := by
  simp [fermiPrintedFormula]

/-- For positive variance $V > 0$, the Gaussian tail integral
$(2 / \sqrt{\pi}) \int_{a / \sqrt{2V}}^\infty e^{-z^2}\,dz$ equals Fermi's printed formula
$\mathrm{erfc}(a / \sqrt{2V})$. -/
theorem fermiPrintedFormula_eq_mul_integral_Ioi {V : ℝ} (hV : 0 < V) (a : ℝ) :
    (2 / √Real.pi) * (∫ z in Ioi (a / √(2 * V)), Real.exp (-z ^ 2)) = fermiPrintedFormula V a := by
  let v : ℝ≥0 := V.toNNReal
  have hv : v ≠ 0 := (Real.toNNReal_pos.2 hV).ne'
  have hv_coe : (v : ℝ) = V := Real.coe_toNNReal V hV.le
  set b : ℝ := √(2 * V) with hb_def
  have hb : 0 < b := Real.sqrt_pos.2 (by positivity)
  have hb_sq : b ^ 2 = 2 * V := Real.sq_sqrt (by positivity)
  have hsub : (∫ z in Ioi (a / b), Real.exp (-z ^ 2)) =
      b⁻¹ * ∫ y in Ioi a, Real.exp (-(y ^ 2) / (2 * V)) := by
    have hcomp := integral_comp_mul_left_Ioi (fun y : ℝ ↦ Real.exp (-(y ^ 2) / (2 * V)))
      (a / b) hb
    rw [mul_div_cancel₀ a hb.ne', smul_eq_mul] at hcomp
    refine (integral_congr_ae (ae_of_all _ fun z ↦ ?_)).trans hcomp
    congr 1
    rw [mul_pow, hb_sq]
    field_simp [hV.ne']
  have hpdf : (∫ y in Ioi a, gaussianPDFReal 0 v y) =
      (√(2 * Real.pi * V))⁻¹ * ∫ y in Ioi a, Real.exp (-(y ^ 2) / (2 * V)) := by
    have hfun : (fun y : ℝ ↦ gaussianPDFReal 0 v y) =
        fun y : ℝ ↦ (√(2 * Real.pi * V))⁻¹ * Real.exp (-(y ^ 2) / (2 * V)) := by
      ext y
      simp [gaussianPDFReal, hv_coe]
    rw [hfun, integral_const_mul]
  have hmeas : (gaussianReal 0 v).real (Ioi a) = ∫ y in Ioi a, gaussianPDFReal 0 v y := by
    rw [measureReal_def, gaussianReal_apply_eq_integral 0 hv,
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioi fun y _ ↦
        gaussianPDFReal_nonneg 0 v y)]
  have htail := TauCeti.Probability.measureReal_Ioi_gaussianReal 0 hv a
  rw [sub_zero, hv_coe, ← hb_def] at htail
  have hrad : √Real.pi * b = √(2 * Real.pi * V) := by
    rw [hb_def, ← Real.sqrt_mul Real.pi_nonneg]
    congr 1
    ring
  rw [hsub, fermiPrintedFormula_def]
  have hkey : (2 / √Real.pi) * (b⁻¹ * ∫ y in Ioi a, Real.exp (-(y ^ 2) / (2 * V))) =
      2 * ∫ y in Ioi a, gaussianPDFReal 0 v y := by
    rw [hpdf, ← mul_assoc, ← mul_assoc]
    congr 1
    rw [← hrad]
    field_simp [hb.ne']
  rw [hkey, ← hmeas, htail]
  ring

/-- For positive variance $V > 0$, Fermi's printed formula equals
$2\bigl(1 - \Phi(a / \sqrt{V})\bigr)$, where $\Phi$ is the cumulative distribution function of the
standard normal law $\mathcal{N}(0, 1)$. -/
theorem fermiPrintedFormula_eq_two_mul_one_sub_cdf {V : ℝ} (hV : 0 < V) (a : ℝ) :
    fermiPrintedFormula V a = 2 * (1 - cdf (gaussianReal 0 1) (a / √V)) := by
  let v : ℝ≥0 := V.toNNReal
  have hv : v ≠ 0 := (Real.toNNReal_pos.2 hV).ne'
  have hv_coe : (v : ℝ) = V := Real.coe_toNNReal V hV.le
  have h1 := TauCeti.Probability.measureReal_Ioi_gaussianReal 0 hv a
  have h2 := TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf 0 hv a
  rw [sub_zero, hv_coe] at h1
  rw [zero_sub, hv_coe, neg_div, TauCeti.Probability.cdf_gaussianReal_zero_one_neg] at h2
  rw [fermiPrintedFormula_def]
  linarith

/-- Combined Gaussian tail-integral and standard normal distribution identities for Fermi's printed
formula when $V > 0$. -/
theorem fermi_printed_formula_identities {V : ℝ} (hV : 0 < V) (a : ℝ) :
    (2 / √Real.pi) * (∫ z in Ioi (a / √(2 * V)), Real.exp (-z ^ 2)) = fermiPrintedFormula V a ∧
      fermiPrintedFormula V a = 2 * (1 - cdf (gaussianReal 0 1) (a / √V)) :=
  ⟨fermiPrintedFormula_eq_mul_integral_Ioi hV a, fermiPrintedFormula_eq_two_mul_one_sub_cdf hV a⟩

/-- On any finite measure space, the discrete survival function $a \mapsto Q_n(a)$ is monotone
nondecreasing. -/
theorem monotone_discreteSurvivalProb {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] (Y : ℕ → Ω → ℝ) (n : ℕ) :
    Monotone (discreteSurvivalProb P Y n) :=
  fun _ _ hab ↦ measureReal_mono fun _ hω ↦ hω.trans hab

/-- For positive variance $V > 0$, Fermi's printed formula $a \mapsto \mathrm{erfc}(a / \sqrt{2V})$
is strictly decreasing. -/
theorem strictAnti_fermiPrintedFormula {V : ℝ} (hV : 0 < V) :
    StrictAnti (fermiPrintedFormula V) := by
  intro a₁ a₂ ha
  have hc : 0 < √(2 * V) := Real.sqrt_pos.2 (by positivity)
  exact TauCeti.Real.strictAnti_erfc (div_lt_div_of_pos_right ha hc)

/-- On any probability space, at fixed horizon $n$, the discrete survival probability $Q_n(a)$
tends to $1$ as $a \to +\infty$. -/
theorem tendsto_discreteSurvivalProb_atTop {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Y : ℕ → Ω → ℝ) (n : ℕ) :
    Tendsto (discreteSurvivalProb P Y n) atTop (𝓝 1) := by
  let s : ℕ → Set Ω := fun m ↦ {ω | maxPartialSum Y n ω ≤ (m : ℝ)}
  have hs_mono : Monotone s := fun m₁ m₂ hm ω (hω : maxPartialSum Y n ω ≤ (m₁ : ℝ)) ↦
    hω.trans (Nat.cast_le.2 hm)
  have hs_union : (⋃ m : ℕ, s m) = univ := by
    ext ω
    simp only [mem_iUnion, Set.mem_ofPred_eq, mem_univ, iff_true, s]
    exact exists_nat_ge (maxPartialSum Y n ω)
  have hnat_enn : Tendsto (P ∘ s) atTop (𝓝 1) := by
    simpa [hs_union] using tendsto_measure_iUnion_atTop (μ := P) hs_mono
  have hnat : Tendsto (fun m : ℕ ↦ discreteSurvivalProb P Y n (m : ℝ)) atTop (𝓝 1) := by
    simpa [measureReal_def, discreteSurvivalProb, Function.comp_def, s] using
      (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hnat_enn
  refine tendsto_order.2 ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨m, hm⟩ := (hnat.eventually (lt_mem_nhds hb)).exists
    filter_upwards [eventually_ge_atTop (m : ℝ)] with a ha
    exact hm.trans_le (monotone_discreteSurvivalProb P Y n ha)
  · exact Eventually.of_forall fun a ↦ (discreteSurvivalProb_le_one P Y n a).trans_lt hb

/-- For positive variance $V > 0$, Fermi's printed formula $\mathrm{erfc}(a / \sqrt{2V})$ tends to
$0$ as $a \to +\infty$. -/
theorem tendsto_fermiPrintedFormula_atTop {V : ℝ} (hV : 0 < V) :
    Tendsto (fermiPrintedFormula V) atTop (𝓝 0) := by
  have hc : 0 < √(2 * V) := Real.sqrt_pos.2 (by positivity)
  exact TauCeti.Real.tendsto_erfc_atTop.comp (Tendsto.atTop_div_const hc tendsto_id)

/-! ### Non-degenerate Gaussian product-space benchmark -/

/-- Lower bound $\mathrm{erf}(2) > 2/3$ used to separate `fermiPrintedFormula 2 4` from `1 / 2` in
the multi-step Gaussian benchmark. -/
private lemma two_div_three_lt_erf_two : (2 : ℝ) / 3 < TauCeti.Real.erf 2 := by
  have hcont_sq : Continuous fun t : ℝ ↦ t ^ 2 := by fun_prop
  have hcont_poly : Continuous fun t : ℝ ↦ 1 - t ^ 2 := by fun_prop
  have hcont_exp : Continuous fun t : ℝ ↦ Real.exp (-t ^ 2) := by fun_prop
  have hint_lo : (2 : ℝ) / 3 ≤ ∫ t in (0 : ℝ)..1, Real.exp (-t ^ 2) := by
    have hpoly : (∫ t in (0 : ℝ)..1, (1 - t ^ 2)) = (2 : ℝ) / 3 := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const
          (hcont_sq.intervalIntegrable 0 1),
        intervalIntegral.integral_const, integral_pow]
      norm_num
    rw [← hpoly]
    refine intervalIntegral.integral_mono_on zero_le_one
      (hcont_poly.intervalIntegrable 0 1) (hcont_exp.intervalIntegrable 0 1) fun t _ ↦ ?_
    linarith [Real.add_one_le_exp (-t ^ 2)]
  have hpi_le : √Real.pi ≤ 2 := by
    have h4 : √(4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    rw [← h4]
    exact Real.sqrt_le_sqrt Real.pi_le_four
  have hcoeff : 1 ≤ 2 / √Real.pi := (one_le_div (Real.sqrt_pos.2 Real.pi_pos)).2 hpi_le
  have herf1 : (2 : ℝ) / 3 ≤ TauCeti.Real.erf 1 := by
    rw [TauCeti.Real.erf_def]
    calc
      (2 : ℝ) / 3 = 1 * ((2 : ℝ) / 3) := by ring
      _ ≤ (2 / √Real.pi) * ∫ t in (0 : ℝ)..1, Real.exp (-t ^ 2) :=
        mul_le_mul hcoeff hint_lo (by norm_num) (by positivity)
  exact herf1.trans_lt (TauCeti.Real.strictMono_erf one_lt_two)

/-- Concrete multi-step standard Gaussian benchmark on the infinite product space
`Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)` witnessing joint satisfiability of independence,
square-integrability, zero expectation, positive accumulated variance, nontrivial survival
probability in $(0, 1)$, and discrepancy with Fermi's printed formula at a positive threshold. -/
theorem exists_section1_gaussian_benchmark :
    ∃ (Y : ℕ → (ℕ → ℝ) → ℝ) (n : ℕ) (a : ℝ),
      2 ≤ n ∧
      0 < a ∧
      iIndepFun (fun i : Finset.Icc 1 n ↦ Y i)
        (Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)) ∧
      (∀ i ∈ Finset.Icc 1 n,
        MemLp (Y i) 2 (Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1))) ∧
      (∀ i ∈ Finset.Icc 1 n,
        ∫ ω, Y i ω ∂Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1) = 0) ∧
      0 < totalVariance (Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)) Y n ∧
      0 < discreteSurvivalProb (Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)) Y n a ∧
      discreteSurvivalProb (Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)) Y n a < 1 ∧
      discreteSurvivalProb (Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)) Y n a ≠
        fermiPrintedFormula
          (totalVariance (Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)) Y n) a := by
  let μ : ℕ → Measure ℝ := fun _ ↦ gaussianReal 0 1
  let P : Measure (ℕ → ℝ) := Measure.infinitePi μ
  let Y : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i
  have hlaw : ∀ i : ℕ, HasLaw (Y i) (gaussianReal 0 1) P :=
    fun i ↦ (measurePreserving_eval_infinitePi μ i).hasLaw
  have hmean : ∀ i : ℕ, ∫ ω, Y i ω ∂P = 0 := fun i ↦ by
    simpa using (hlaw i).integral_eq
  have hvar : ∀ i : ℕ, variance (Y i) P = 1 := fun i ↦ by
    have hmp := measurePreserving_eval_infinitePi μ i
    simpa [Y, μ] using hmp.variance_fun_comp measurable_id.aemeasurable
  have hLp : ∀ i : ℕ, MemLp (Y i) 2 P := fun i ↦
    (memLp_id_gaussianReal 2).comp_measurePreserving (measurePreserving_eval_infinitePi μ i)
  have htot : totalVariance P Y 2 = 2 := by
    rw [totalVariance_succ, totalVariance_succ, totalVariance_zero, hvar 1, hvar 2]
    norm_num
  have hcheb : ∀ i : ℕ, P.real {ω | 2 ≤ |Y i ω|} ≤ 1 / 4 := fun i ↦ by
    have hm := meas_ge_le_variance_div_sq (hLp i) (c := 2) zero_lt_two
    simp_rw [hmean i, sub_zero, hvar i] at hm
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
    rw [ENNReal.toReal_ofReal (by positivity), ← measureReal_def] at hreal
    linarith
  have hsub : {ω | 4 < maxPartialSum Y 2 ω} ⊆ {ω | 2 ≤ |Y 1 ω|} ∪ {ω | 2 ≤ |Y 2 ω|} := by
    intro ω hω
    by_contra hnot
    simp only [mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
    have h1 : Y 1 ω ≤ 2 := (le_abs_self (Y 1 ω)).trans hnot.1.le
    have h2 : Y 2 ω ≤ 2 := (le_abs_self (Y 2 ω)).trans hnot.2.le
    have hle : maxPartialSum Y 2 ω ≤ 4 := by
      refine maxPartialSum_le_iff.2 fun k hk ↦ ?_
      rcases k with _ | _ | k
      · simp
      · rw [partialSum_one]
        linarith
      · obtain rfl : k = 0 := by omega
        rw [partialSum_succ, partialSum_one]
        linarith
    exact not_le_of_gt hω hle
  have hbad : P.real {ω | 4 < maxPartialSum Y 2 ω} ≤ 1 / 2 := by
    calc
      P.real {ω | 4 < maxPartialSum Y 2 ω}
        ≤ P.real ({ω | 2 ≤ |Y 1 ω|} ∪ {ω | 2 ≤ |Y 2 ω|}) := measureReal_mono hsub
      _ ≤ P.real {ω | 2 ≤ |Y 1 ω|} + P.real {ω | 2 ≤ |Y 2 ω|} := measureReal_union_le _ _
      _ ≤ 1 / 4 + 1 / 4 := add_le_add (hcheb 1) (hcheb 2)
      _ = 1 / 2 := by norm_num
  have hMeasY : ∀ i ∈ Finset.Icc 1 2, AEMeasurable (Y i) P :=
    fun i _ ↦ (measurable_pi_apply i).aemeasurable
  have hcompl := one_sub_discreteSurvivalProb_eq_probReal_lt hMeasY 4
  have hsurv_ge : 1 / 2 ≤ discreteSurvivalProb P Y 2 4 := by linarith
  refine ⟨Y, 2, 4, le_rfl, by norm_num, ?_, fun i _ ↦ hLp i, fun i _ ↦ hmean i, by linarith,
    by linarith, ?_, ?_⟩
  · exact (iIndepFun_infinitePi (P := μ) (X := fun _ x ↦ x) fun _ ↦ measurable_id).precomp
      Subtype.val_injective
  · have hsub1 : {ω | maxPartialSum Y 2 ω ≤ 4} ⊆ {ω | Y 1 ω ≤ 4} := by
      intro ω (hω : maxPartialSum Y 2 ω ≤ 4)
      change Y 1 ω ≤ 4
      rw [← partialSum_one Y ω]
      exact (partialSum_le_maxPartialSum (by decide : 1 ≤ 2) ω).trans hω
    have hlt1 : P.real {ω | Y 1 ω ≤ 4} < 1 := by
      rw [(hlaw 1).measureReal_eq (p := fun x : ℝ ↦ x ≤ 4) measurableSet_Iic, Iic_def,
        ← cdf_eq_real]
      exact TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero 4
    exact (measureReal_mono hsub1).trans_lt hlt1
  · have hprinted_lt : fermiPrintedFormula (totalVariance P Y 2) 4 < 1 / 3 := by
      have hdiv : (4 : ℝ) / √(2 * 2) = 2 := by
        rw [show (2 : ℝ) * 2 = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
        norm_num
      rw [htot, fermiPrintedFormula_def, hdiv, TauCeti.Real.erfc_def]
      linarith [two_div_three_lt_erf_two]
    linarith

end Papers.arxiv_2610_15935
