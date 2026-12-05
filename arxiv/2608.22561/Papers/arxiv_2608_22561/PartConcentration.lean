module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ricardo Gómez-Aíza, "Young-lattice
   diagonals and a doubly graded multiple-zeta decomposition of $e^γ$", arXiv:2608.22561 (v1),
   https://arxiv.org/abs/2608.22561v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2608_22561.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Papers.arxiv_2608_22561.AnalyticTools
import Papers.arxiv_2608_22561.DiagonalAsymptotics
import Papers.arxiv_2608_22561.PartitionDecomposition

/-!
# Concentration of Part Counts and Fixed-Excess Diagonal Asymptotics

Formalizes the probabilistic analysis of the normalized part-count distribution $I_{n,r}$ on a
fixed-excess diagonal of the Young lattice, its probability generating function $P_{n,r}(z)$, mean
and variance asymptotics $\mathbb{E}[I_{n,r}] = \log n + O(1)$ and
$\mathrm{Var}(I_{n,r}) = \log n + O(1)$, $L^2$ and in-probability concentration of
$I_{n,r} / \log n \to 1$, the logarithmic weight asymptotic
$\mathbb{E}[\log(I_{n,r} + r)] \sim \log \log n$, and the main fixed-excess diagonal asymptotic
$A_r(n) \sim C_r n \log \log n$ under standard Lean axioms.

## Main declarations

* `partMeasure`, `partMeasure_eq_toMeasure`, `partMeasure_of_one_le`: canonical probability measure
  on $\mathbb{N}$ associated with `partDist n r`.
* `integral_partDist_eq_sum`, `partGenFun_eq_sum`, `partGenFun_eq_expect`,
  `tendsto_partGenFun_div_cpow_sub_one`: finite-sum expectation formulas, probability generating
  function representation $P_{n,r}(z) = \mathbb{E}[z^{I_{n,r}}]$, and marked Poisson-type scaling
  $P_{n,r}(z) / n^{z-1} \to K_r(z) / K_r(1)$.
* `deriv_partGenFun_one`, `iteratedDeriv_two_partGenFun_one`, `variance_partDist_eq`,
  `variance_partDist_eq_log_diagPoly`: factorial-moment and logarithmic-derivative formulas at
  $z = 1$.
* `tendsto_expect_partMeasure_sub_log`, `expect_partMeasure_sub_log_isBigO`,
  `tendsto_variance_partMeasure_sub_log`, `variance_partMeasure_sub_log_isBigO`,
  `expect_sq_div_log_sub_one_isBigO`, `tendsto_expect_sq_div_log_sub_one`,
  `tendsto_partMeasure_real_abs_div_log_sub_one_ge`,
  `tendsto_partMeasure_abs_div_log_sub_one_ge`: concentration of $I_{n,r}$ around $\log n$ in mean,
  variance, $L^2$, and probability.
* `expect_log_partDist_le_log_expect_add`, `logweight_isEquivalent`, `tendsto_logweight_div`:
  Jensen upper bound and asymptotic equivalence $\mathbb{E}[\log(I_{n,r} + r)] \sim \log \log n$.
* `A_eq_diagMass_mul_expect_log`, `A_isEquivalent`, `tendsto_A_div`, `diagPoly_isEquivalent`,
  `diagPoly_re_isEquivalent`: exact probabilistic factorization of $A_r(n)$, main theorem
  $A_r(n) \sim C_r n \log \log n$, and marked $z$-tilted diagonal asymptotics.

## Source correspondence

Corresponds to Section 3.2 (lines 937–1139) of
`GomezYoungLattice.tex` (`arXiv:2608.22561v1`), including
`\label{eq:Pnr}`, Lemma 3.3, Lemma 3.4,
Theorem 3.5, and the concluding remark on $D_r(n; z) \sim n^z K_r(z)$.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped Asymptotics BigOperators ENNReal NNReal Nat Topology

namespace Papers.arxiv_2608_22561

section PartMeasureAndPGF

/-- The probability measure on `ℕ` of the normalized diagonal part-count random variable $I_{n,r}$,
agreeing with `(partDist n r hr hn).toMeasure` whenever $r \ge 1$ and $(r = 1 \lor n \ge 1)$ (in
particular for all $r \ge 1$ and $n \ge 1$) and defaulting to `Measure.dirac 0` outside that
domain. -/
noncomputable def partMeasure (r n : ℕ) : Measure ℕ :=
  if h : 1 ≤ r ∧ (r = 1 ∨ 1 ≤ n) then (partDist n r h.1 h.2).toMeasure else Measure.dirac 0

/-- Unfolded conditional definition of `partMeasure`. -/
theorem partMeasure_def (r n : ℕ) :
    partMeasure r n =
      if h : 1 ≤ r ∧ (r = 1 ∨ 1 ≤ n) then (partDist n r h.1 h.2).toMeasure
      else Measure.dirac 0 := by rfl

/-- When $r \ge 1$ and $(r = 1 \lor n \ge 1)$, `partMeasure r n` is the `PMF.toMeasure` of
`partDist n r`. -/
@[simp]
theorem partMeasure_eq_toMeasure {r n : ℕ} (hr : 1 ≤ r) (hn : r = 1 ∨ 1 ≤ n) :
    partMeasure r n = (partDist n r hr hn).toMeasure := by
  rw [partMeasure_def]; split_ifs with h
  · rfl
  · exact absurd ⟨hr, hn⟩ h

/-- For $r \ge 1$ and $n \ge 1$, `partMeasure r n` equals
`(partDist n r hr (Or.inr hn)).toMeasure`. -/
theorem partMeasure_of_one_le {r n : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n) :
    partMeasure r n = (partDist n r hr (Or.inr hn)).toMeasure :=
  partMeasure_eq_toMeasure hr (Or.inr hn)

/-- `partMeasure r n` is a probability measure on `ℕ` for all $r, n \in \mathbb{N}$. -/
instance instIsProbabilityMeasurePartMeasure (r n : ℕ) :
    IsProbabilityMeasure (partMeasure r n) := by
  rw [partMeasure_def]; split_ifs with h <;> infer_instance

/-- The support of `partDist n r hr hn` is contained in `{0, …, n}`. -/
theorem partDist_support_subset (n r : ℕ) (hr : 1 ≤ r) (hn : r = 1 ∨ 1 ≤ n) :
    (partDist n r hr hn).support ⊆ (Finset.range (n + 1) : Set ℕ) := by
  intro i hi
  rw [PMF.mem_support_iff, partDist_apply] at hi
  split_ifs at hi with hle
  · exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
  · exact absurd rfl hi

private lemma partDist_support_finite (n r : ℕ) (hr : 1 ≤ r) (hn : r = 1 ∨ 1 ≤ n) :
    (partDist n r hr hn).support.Finite :=
  (Finset.finite_toSet (Finset.range (n + 1))).subset (partDist_support_subset n r hr hn)

/-- Every function on `ℕ` into a normed group with second-countable topology belongs to
`MemLp f p` under `(partDist n r hr hn).toMeasure`. -/
theorem memLp_partDist {E : Type*} [NormedAddCommGroup E] [SecondCountableTopology E]
    (n r : ℕ) (hr : 1 ≤ r) (hn : r = 1 ∨ 1 ≤ n) (p : ℝ≥0∞) (f : ℕ → E) :
    MemLp f p (partDist n r hr hn).toMeasure := by
  refine MemLp.of_bound continuous_of_discreteTopology.aestronglyMeasurable
    (∑ j ∈ Finset.range (n + 1), ‖f j‖) ?_
  rw [ae_iff]
  have hdisj : Disjoint (partDist n r hr hn).support
      {i : ℕ | ¬ ‖f i‖ ≤ ∑ j ∈ Finset.range (n + 1), ‖f j‖} :=
    Set.disjoint_left.mpr fun i hi hnot ↦ hnot <|
      Finset.single_le_sum (fun j _ ↦ norm_nonneg (f j)) (partDist_support_subset n r hr hn hi)
  exact ((partDist n r hr hn).toMeasure_apply_eq_zero_iff .of_discrete).mpr hdisj

/-- Every function on `ℕ` into a normed group with second-countable topology belongs to
`MemLp f p` under `partMeasure r n`. -/
theorem memLp_partMeasure {E : Type*} [NormedAddCommGroup E] [SecondCountableTopology E]
    (r n : ℕ) (p : ℝ≥0∞) (f : ℕ → E) :
    MemLp f p (partMeasure r n) := by
  rw [partMeasure_def]; split_ifs with h
  · exact memLp_partDist n r h.1 h.2 p f
  · refine MemLp.of_bound continuous_of_discreteTopology.aestronglyMeasurable ‖f 0‖ ?_
    rw [ae_dirac_iff .of_discrete]

/-- Every normed-group-valued function on `ℕ` is integrable under
`(partDist n r hr hn).toMeasure`. -/
theorem integrable_partDist {E : Type*} [NormedAddCommGroup E]
    (n r : ℕ) (hr : 1 ≤ r) (hn : r = 1 ∨ 1 ≤ n) (f : ℕ → E) :
    Integrable f (partDist n r hr hn).toMeasure := by
  rw [← (partDist n r hr hn).restrict_toMeasure_support]
  exact IntegrableOn.of_finite (partDist_support_finite n r hr hn)

/-- Every normed-group-valued function on `ℕ` is integrable under `partMeasure r n`. -/
theorem integrable_partMeasure {E : Type*} [NormedAddCommGroup E]
    (r n : ℕ) (f : ℕ → E) :
    Integrable f (partMeasure r n) := by
  rw [partMeasure_def]; split_ifs with h
  · exact integrable_partDist n r h.1 h.2 f
  · exact integrable_dirac (by simp)

/-- Bochner expectation with respect to `(partDist n r hr hn).toMeasure` reduces to a finite sum
over `Finset.range (n + 1)` weighted by `(partDist n r hr hn i).toReal`. -/
theorem integral_partDist_eq_sum_toReal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (n r : ℕ) (hr : 1 ≤ r) (hn : r = 1 ∨ 1 ≤ n) (f : ℕ → E) :
    ∫ i : ℕ, f i ∂(partDist n r hr hn).toMeasure =
      ∑ i ∈ Finset.range (n + 1), (partDist n r hr hn i).toReal • f i := by
  rw [(partDist n r hr hn).integral_eq_tsum f (integrable_partDist n r hr hn f)]
  refine tsum_eq_sum fun i hi ↦ ?_
  rw [Finset.mem_range, not_lt] at hi
  have hnot : ¬ i ≤ n := by omega
  rw [partDist_apply, ite_eq_right_iff.mpr fun hle ↦ absurd hle hnot, ENNReal.toReal_zero,
    zero_smul]

/-- Explicit real expectation formula for `I_{n,r}` in terms of
`E i (i + r - 1) n / diagMass r n`. -/
theorem integral_partDist_eq_sum (n r : ℕ) (hr : 1 ≤ r) (hn : r = 1 ∨ 1 ≤ n) (g : ℕ → ℝ) :
    ∫ i : ℕ, g i ∂(partDist n r hr hn).toMeasure =
      ∑ i ∈ Finset.range (n + 1), (E i (i + r - 1) n / diagMass r n) * g i := by
  rw [integral_partDist_eq_sum_toReal]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [partDist_apply_toReal n r hr hn i, smul_eq_mul]

/-- The real weights `(partDist n r hr hn i).toReal` over `Finset.range (n + 1)` sum to `1`. -/
theorem sum_partDist_toReal (n r : ℕ) (hr : 1 ≤ r) (hn : r = 1 ∨ 1 ≤ n) :
    ∑ i ∈ Finset.range (n + 1), (partDist n r hr hn i).toReal = 1 := by
  have h1 := integral_partDist_eq_sum_toReal n r hr hn (fun _ : ℕ ↦ (1 : ℝ))
  simp only [integral_const, smul_eq_mul, mul_one, probReal_univ] at h1; exact h1.symm

/-- Finite-sum expansion of the probability generating function `P_{n,r}(z)` in terms of the
point-mass probabilities of `partDist n r`. -/
theorem partGenFun_eq_sum (n r : ℕ) (hr : 1 ≤ r) (hn : r = 1 ∨ 1 ≤ n) (z : ℂ) :
    partGenFun n r z =
      ∑ i ∈ Finset.range (n + 1), ((partDist n r hr hn i).toReal : ℂ) * z ^ i := by
  rw [partGenFun_def, diagPoly_def, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [partDist_apply_toReal n r hr hn i]; push_cast; ring

/-- Probabilistic representation $P_{n,r}(z) = \mathbb{E}[z^{I_{n,r}}]$ of the probability
generating function. -/
theorem partGenFun_eq_expect (n r : ℕ) (hr : 1 ≤ r) (hn : r = 1 ∨ 1 ≤ n) (z : ℂ) :
    partGenFun n r z = ∫ i : ℕ, z ^ i ∂(partDist n r hr hn).toMeasure := by
  rw [partGenFun_eq_sum n r hr hn z,
    integral_partDist_eq_sum_toReal n r hr hn (fun i : ℕ ↦ z ^ i)]
  exact Finset.sum_congr rfl fun _ _ ↦ Complex.real_smul.symm

/-- Near $z = 1$ (and throughout $\mathrm{Re}(z) > 0$), $P_{n,r}(z) / n^{z - 1}$ converges as
$n \to \infty$ to $K_r(z) / K_r(1)$. -/
theorem tendsto_partGenFun_div_cpow_sub_one {r : ℕ} (hr : 1 ≤ r) {z : ℂ} (hz : 0 < z.re) :
    Tendsto (fun n : ℕ ↦ partGenFun n r z / ((n : ℂ) ^ (z - 1)))
      atTop (𝓝 (K_fun r z / K_fun r 1)) := by
  have hnum := (tendstoLocallyUniformlyOn_diagPoly_div_cpow hr).tendsto_at hz
  refine (hnum.div (tendsto_diagPoly_one_div_nat hr) (K_fun_one_ne_zero hr)).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn; simp only [Pi.div_apply]
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcpow : (n : ℂ) ^ z = (n : ℂ) * (n : ℂ) ^ (z - 1) := by
    rw [Complex.cpow_def_of_ne_zero hn_ne, Complex.cpow_def_of_ne_zero hn_ne,
      mul_sub, mul_one, Complex.exp_sub, Complex.exp_log hn_ne]
    exact (mul_div_cancel₀ _ hn_ne).symm
  have hcpow1_ne : (n : ℂ) ^ (z - 1) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero hn_ne]; exact Complex.exp_ne_zero _
  have hm_ne : (diagMass r n : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (diagMass_pos hr (Or.inr hn)).ne'
  rw [partGenFun_def, diagPoly_one, hcpow]; field_simp [hn_ne, hcpow1_ne, hm_ne]

/-- Asymptotic equivalence $P_{n,r}(z) \sim n^{z - 1} \frac{K_r(z)}{K_r(1)}$ whenever
$\mathrm{Re}(z) > 0$ and $K_r(z) \neq 0$. -/
theorem partGenFun_isEquivalent {r : ℕ} (hr : 1 ≤ r) {z : ℂ} (hz : 0 < z.re)
    (hK : K_fun r z ≠ 0) :
    (fun n : ℕ ↦ partGenFun n r z) ~[atTop]
      (fun n : ℕ ↦ (n : ℂ) ^ (z - 1) * (K_fun r z / K_fun r 1)) := by
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  have hratio_ne : K_fun r z / K_fun r 1 ≠ 0 := div_ne_zero hK (K_fun_one_ne_zero hr)
  have ht := (tendsto_partGenFun_div_cpow_sub_one hr hz).div_const (K_fun r z / K_fun r 1)
  rw [div_self hratio_ne] at ht; refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n _; simp only [Pi.div_apply]
  exact div_div (partGenFun n r z) ((n : ℂ) ^ (z - 1)) (K_fun r z / K_fun r 1)

private lemma iteratedDeriv_two_eq_deriv_deriv (f : ℂ → ℂ) :
    iteratedDeriv 2 f = deriv (deriv f) := by
  ext z; rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]

private lemma hasDerivAt_diagPoly (r n : ℕ) (z : ℂ) :
    HasDerivAt (diagPoly r n)
      (∑ i ∈ Finset.range (n + 1), (E i (i + r - 1) n : ℂ) * ((i : ℂ) * z ^ (i - 1))) z := by
  have heq : diagPoly r n =
      ∑ i ∈ Finset.range (n + 1), fun w : ℂ ↦ (E i (i + r - 1) n : ℂ) * w ^ i := by
    ext w; rw [diagPoly_def, Finset.sum_apply]
  rw [heq]; exact HasDerivAt.sum fun i _ ↦ (hasDerivAt_pow i z).const_mul (E i (i + r - 1) n : ℂ)

/-- Explicit derivative formula for $D_r(n; z)$ at every $z \in \mathbb{C}$. -/
theorem deriv_diagPoly (r n : ℕ) (z : ℂ) :
    deriv (diagPoly r n) z =
      ∑ i ∈ Finset.range (n + 1), (E i (i + r - 1) n : ℂ) * ((i : ℂ) * z ^ (i - 1)) :=
  (hasDerivAt_diagPoly r n z).deriv

/-- Evaluation of $D_r'(n; 1)$ as the unnormalized first moment
$\sum_{i=0}^n E_{i,i+r-1}(n) \, i$. -/
theorem deriv_diagPoly_one (r n : ℕ) :
    deriv (diagPoly r n) 1 = ∑ i ∈ Finset.range (n + 1), (E i (i + r - 1) n : ℂ) * (i : ℂ) := by
  rw [deriv_diagPoly]; simp

/-- Evaluation of $D_r''(n; 1)$ as the unnormalized second factorial moment
$\sum_{i=0}^n E_{i,i+r-1}(n) \, i(i - 1)$. -/
theorem iteratedDeriv_two_diagPoly_one (r n : ℕ) :
    iteratedDeriv 2 (diagPoly r n) 1 =
      ∑ i ∈ Finset.range (n + 1), (E i (i + r - 1) n : ℂ) * ((i : ℂ) * ((i : ℂ) - 1)) := by
  rw [iteratedDeriv_two_eq_deriv_deriv]
  have hd1 : deriv (diagPoly r n) = ∑ i ∈ Finset.range (n + 1),
      fun z : ℂ ↦ (E i (i + r - 1) n : ℂ) * ((i : ℂ) * z ^ (i - 1)) := by
    ext z; rw [deriv_diagPoly, Finset.sum_apply]
  rw [hd1]
  have hd2 : HasDerivAt
      (∑ i ∈ Finset.range (n + 1), fun z : ℂ ↦ (E i (i + r - 1) n : ℂ) * ((i : ℂ) * z ^ (i - 1)))
      (∑ i ∈ Finset.range (n + 1),
        (E i (i + r - 1) n : ℂ) * ((i : ℂ) * (((i - 1 : ℕ) : ℂ) * (1 : ℂ) ^ (i - 1 - 1)))) 1 :=
    HasDerivAt.sum fun i _ ↦
      ((hasDerivAt_pow (i - 1) (1 : ℂ)).const_mul (i : ℂ)).const_mul (E i (i + r - 1) n : ℂ)
  rw [hd2.deriv]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases eq_or_ne i 0 with rfl | hi
  · simp
  · rw [one_pow, mul_one, Nat.cast_sub (Nat.pos_of_ne_zero hi), Nat.cast_one]

private lemma deriv_partGenFun_eq_div (n r : ℕ) (z : ℂ) :
    deriv (partGenFun n r) z = deriv (diagPoly r n) z / (diagMass r n : ℂ) := by
  rw [show partGenFun n r = fun w ↦ diagPoly r n w / (diagMass r n : ℂ) from
    funext (partGenFun_def n r), deriv_div_const]

private lemma iteratedDeriv_two_partGenFun_eq_div (n r : ℕ) (z : ℂ) :
    iteratedDeriv 2 (partGenFun n r) z =
      iteratedDeriv 2 (diagPoly r n) z / (diagMass r n : ℂ) := by
  rw [iteratedDeriv_two_eq_deriv_deriv, show deriv (partGenFun n r) =
      fun w ↦ deriv (diagPoly r n) w / (diagMass r n : ℂ) from
        funext (deriv_partGenFun_eq_div n r),
    deriv_div_const, ← iteratedDeriv_two_eq_deriv_deriv]

/-- First derivative of `partGenFun n r` at `z = 1` equals the complexified mean of `I_{n,r}`. -/
theorem deriv_partGenFun_one (n r : ℕ) (hr : 1 ≤ r) (hn : r = 1 ∨ 1 ≤ n) :
    deriv (partGenFun n r) 1 = ((∫ i : ℕ, (i : ℝ) ∂(partDist n r hr hn).toMeasure : ℝ) : ℂ) := by
  rw [deriv_partGenFun_eq_div, deriv_diagPoly_one,
    integral_partDist_eq_sum n r hr hn (fun i ↦ (i : ℝ)), Finset.sum_div]
  push_cast; exact Finset.sum_congr rfl fun i _ ↦ mul_div_right_comm _ _ _

/-- Mean $\mathbb{E}[I_{n,r}] = D_r'(n; 1) / D_r(n; 1)$. -/
theorem expect_partDist_eq (n r : ℕ) (hr : 1 ≤ r) (hn : r = 1 ∨ 1 ≤ n) :
    ∫ i : ℕ, (i : ℝ) ∂(partDist n r hr hn).toMeasure =
      (deriv (diagPoly r n) 1).re / diagMass r n := by
  have h := congrArg Complex.re (deriv_partGenFun_one n r hr hn)
  rw [Complex.ofReal_re, deriv_partGenFun_eq_div, Complex.div_ofReal_re] at h; exact h.symm

/-- Second derivative of `partGenFun n r` at `z = 1` equals the complexified second factorial
moment $\mathbb{E}[I_{n,r}(I_{n,r} - 1)]$. -/
theorem iteratedDeriv_two_partGenFun_one (n r : ℕ) (hr : 1 ≤ r) (hn : r = 1 ∨ 1 ≤ n) :
    iteratedDeriv 2 (partGenFun n r) 1 =
      ((∫ i : ℕ, (i : ℝ) * ((i : ℝ) - 1) ∂(partDist n r hr hn).toMeasure : ℝ) : ℂ) := by
  rw [iteratedDeriv_two_partGenFun_eq_div, iteratedDeriv_two_diagPoly_one,
    integral_partDist_eq_sum n r hr hn (fun i ↦ (i : ℝ) * ((i : ℝ) - 1)), Finset.sum_div]
  push_cast; exact Finset.sum_congr rfl fun i _ ↦ mul_div_right_comm _ _ _

/-- Second factorial moment $\mathbb{E}[I_{n,r}(I_{n,r} - 1)] = D_r''(n; 1) / D_r(n; 1)$. -/
theorem expect_factorial_two_partDist_eq (n r : ℕ) (hr : 1 ≤ r) (hn : r = 1 ∨ 1 ≤ n) :
    ∫ i : ℕ, (i : ℝ) * ((i : ℝ) - 1) ∂(partDist n r hr hn).toMeasure =
      (iteratedDeriv 2 (diagPoly r n) 1).re / diagMass r n := by
  have h := congrArg Complex.re (iteratedDeriv_two_partGenFun_one n r hr hn)
  rw [Complex.ofReal_re, iteratedDeriv_two_partGenFun_eq_div, Complex.div_ofReal_re] at h
  exact h.symm

/-- Variance of $I_{n,r}$ in terms of $D_r'(n; 1)$, $D_r''(n; 1)$, and $D_r(n; 1)$. -/
theorem variance_partDist_eq (n r : ℕ) (hr : 1 ≤ r) (hn : r = 1 ∨ 1 ≤ n) :
    variance (Nat.cast : ℕ → ℝ) (partDist n r hr hn).toMeasure =
      (iteratedDeriv 2 (diagPoly r n) 1).re / diagMass r n +
        (deriv (diagPoly r n) 1).re / diagMass r n -
        ((deriv (diagPoly r n) 1).re / diagMass r n) ^ 2 := by
  rw [variance_eq_sub (memLp_partDist n r hr hn 2 (Nat.cast : ℕ → ℝ))]
  have hsq : ((Nat.cast : ℕ → ℝ) ^ 2) = fun i : ℕ ↦ (i : ℝ) * ((i : ℝ) - 1) + (i : ℝ) := by
    ext i; simp only [Pi.pow_apply]; ring
  rw [hsq, integral_add (integrable_partDist n r hr hn _) (integrable_partDist n r hr hn _),
    expect_factorial_two_partDist_eq n r hr hn, expect_partDist_eq n r hr hn]

/-- Complexified variance of $I_{n,r}$ in terms of $D_r'(n; 1) / D_r(n; 1)$ and
$D_r''(n; 1) / D_r(n; 1)$. -/
theorem variance_partDist_ofReal_eq (n r : ℕ) (hr : 1 ≤ r) (hn : r = 1 ∨ 1 ≤ n) :
    ((variance (Nat.cast : ℕ → ℝ) (partDist n r hr hn).toMeasure : ℝ) : ℂ) =
      iteratedDeriv 2 (diagPoly r n) 1 / diagPoly r n 1 +
        deriv (diagPoly r n) 1 / diagPoly r n 1 -
        (deriv (diagPoly r n) 1 / diagPoly r n 1) ^ 2 := by
  rw [variance_eq_sub (memLp_partDist n r hr hn 2 (Nat.cast : ℕ → ℝ))]
  have hsq : ((Nat.cast : ℕ → ℝ) ^ 2) = fun i : ℕ ↦ (i : ℝ) * ((i : ℝ) - 1) + (i : ℝ) := by
    ext i; simp only [Pi.pow_apply]; ring
  rw [hsq, integral_add (integrable_partDist n r hr hn _) (integrable_partDist n r hr hn _)]
  push_cast
  rw [← iteratedDeriv_two_partGenFun_one n r hr hn, ← deriv_partGenFun_one n r hr hn,
    iteratedDeriv_two_partGenFun_eq_div, deriv_partGenFun_eq_div, diagPoly_one]

/-- Logarithmic-derivative representation $\mathrm{Var}(I_{n,r}) = (\log D_r)''(1) + (\log D_r)'(1)$
of the variance of $I_{n,r}$. -/
theorem variance_partDist_eq_log_diagPoly (n r : ℕ) (hr : 1 ≤ r) (hn : r = 1 ∨ 1 ≤ n) :
    ((variance (Nat.cast : ℕ → ℝ) (partDist n r hr hn).toMeasure : ℝ) : ℂ) =
      iteratedDeriv 2 (fun z ↦ Complex.log (diagPoly r n z)) 1 +
        deriv (fun z ↦ Complex.log (diagPoly r n z)) 1 := by
  have hdiff : Differentiable ℂ (diagPoly r n) := fun z ↦
    (hasDerivAt_diagPoly r n z).differentiableAt
  have hre_pos : 0 < (diagPoly r n 1).re := by
    rw [diagPoly_one, Complex.ofReal_re]; exact diagMass_pos hr hn
  have hev_re : ∀ᶠ z in 𝓝 (1 : ℂ), 0 < (diagPoly r n z).re :=
    ((Complex.continuous_re.comp hdiff.continuous).continuousAt).eventually
      (isOpen_lt continuous_const continuous_id |>.mem_nhds hre_pos)
  have hev_deriv :
      deriv (fun z ↦ Complex.log (diagPoly r n z)) =ᶠ[𝓝 (1 : ℂ)]
        fun z ↦ deriv (diagPoly r n) z / diagPoly r n z := by
    filter_upwards [hev_re] with z hz
    exact ((hdiff z).hasDerivAt.clog (Complex.mem_slitPlane_iff.mpr (Or.inl hz))).deriv
  have hd1 : deriv (fun z ↦ Complex.log (diagPoly r n z)) 1 =
      deriv (diagPoly r n) 1 / diagPoly r n 1 := hev_deriv.self_of_nhds
  have hdiff_d1 : DifferentiableAt ℂ (deriv (diagPoly r n)) 1 := by
    simpa only [iteratedDeriv_one] using
      (differentiableOn_iteratedDeriv isOpen_univ hdiff.differentiableOn 1).differentiableAt
        univ_mem
  have hne1 : diagPoly r n 1 ≠ 0 := fun h0 ↦ by
    rw [h0, Complex.zero_re] at hre_pos; exact lt_irrefl 0 hre_pos
  have hd2 : iteratedDeriv 2 (fun z ↦ Complex.log (diagPoly r n z)) 1 =
      iteratedDeriv 2 (diagPoly r n) 1 / diagPoly r n 1 -
        (deriv (diagPoly r n) 1 / diagPoly r n 1) ^ 2 := by
    rw [iteratedDeriv_two_eq_deriv_deriv, hev_deriv.deriv_eq,
      deriv_fun_div hdiff_d1 (hdiff 1) hne1, ← iteratedDeriv_two_eq_deriv_deriv]
    field_simp [hne1]
  rw [variance_partDist_ofReal_eq n r hr hn, hd1, hd2]; ring

end PartMeasureAndPGF

section ConcentrationOfParts

private lemma isBigO_one_of_tendsto {f : ℕ → ℝ} {c : ℝ} (hf : Tendsto f atTop (𝓝 c)) :
    f =O[atTop] (1 : ℕ → ℝ) := by
  rw [Asymptotics.isBigO_iff]; refine ⟨|c| + 1, ?_⟩
  filter_upwards [(Metric.tendsto_nhds.mp hf) 1 zero_lt_one] with n hn
  rw [Real.dist_eq] at hn; simp only [Pi.one_apply, Real.norm_eq_abs, abs_one, mul_one]
  have htri : |f n| ≤ |f n - c| + |c| := by
    simpa only [sub_add_cancel] using abs_add_le (f n - c) c
  linarith

private noncomputable def quotPoly (r n : ℕ) (z : ℂ) : ℂ := diagPoly r n z / ((n : ℂ) ^ z)

private lemma quotPoly_one (r n : ℕ) : quotPoly r n 1 = diagPoly r n 1 / (n : ℂ) := by
  simp [quotPoly]

private lemma deriv_diagPoly_eq_cpow_mul_quotPoly (r : ℕ) {n : ℕ} (hn : 1 ≤ n) (z : ℂ) :
    deriv (diagPoly r n) z =
      (n : ℂ) ^ z * ((Real.log (n : ℝ) : ℂ) * quotPoly r n z + deriv (quotPoly r n) z) := by
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlog : Complex.log (n : ℂ) = (Real.log (n : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_log (Nat.cast_nonneg n)]
  have hprod : diagPoly r n = (fun w : ℂ ↦ (n : ℂ) ^ w) * quotPoly r n := by
    ext w; simp only [Pi.mul_apply, quotPoly]
    have hcpow_ne : (n : ℂ) ^ w ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero hn_ne]; exact Complex.exp_ne_zero _
    exact (mul_div_cancel₀ (diagPoly r n w) hcpow_ne).symm
  have hcpow_deriv : HasDerivAt (fun w : ℂ ↦ (n : ℂ) ^ w)
      ((n : ℂ) ^ z * (Real.log (n : ℝ) : ℂ)) z := by
    have h := (hasDerivAt_id z).const_cpow (c := (n : ℂ)) (Or.inl hn_ne)
    dsimp only [id] at h; rwa [hlog, mul_one] at h
  have hQ_deriv : HasDerivAt (quotPoly r n) (deriv (quotPoly r n) z) z :=
    (differentiable_diagPoly_div_cpow r hn z).hasDerivAt
  have hmul := (hcpow_deriv.mul hQ_deriv).deriv
  rw [← hprod] at hmul; rw [hmul]; ring

private lemma iteratedDeriv_two_diagPoly_one_eq_nat_mul_quotPoly (r : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    iteratedDeriv 2 (diagPoly r n) 1 = (n : ℂ) *
      ((Real.log (n : ℝ) : ℂ) ^ 2 * quotPoly r n 1 +
        2 * (Real.log (n : ℝ) : ℂ) * deriv (quotPoly r n) 1 +
        iteratedDeriv 2 (quotPoly r n) 1) := by
  let L : ℂ := (Real.log (n : ℝ) : ℂ)
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlog : Complex.log (n : ℂ) = L := by
    dsimp only [L]; rw [← Complex.ofReal_natCast, Complex.ofReal_log (Nat.cast_nonneg n)]
  have hd1 : deriv (diagPoly r n) =
      (fun z : ℂ ↦ (n : ℂ) ^ z) * (fun z ↦ L * quotPoly r n z + deriv (quotPoly r n) z) := by
    ext z; simp only [Pi.mul_apply]; exact deriv_diagPoly_eq_cpow_mul_quotPoly r hn z
  have hQ_diff : Differentiable ℂ (quotPoly r n) := differentiable_diagPoly_div_cpow r hn
  have hdQ_diff : Differentiable ℂ (deriv (quotPoly r n)) := by
    rw [← differentiableOn_univ]
    simpa only [iteratedDeriv_one] using
      differentiableOn_iteratedDeriv isOpen_univ hQ_diff.differentiableOn 1
  have hcpow_one : HasDerivAt (fun z : ℂ ↦ (n : ℂ) ^ z) ((n : ℂ) * L) 1 := by
    have h := (hasDerivAt_id (1 : ℂ)).const_cpow (c := (n : ℂ)) (Or.inl hn_ne)
    dsimp only [id] at h; rwa [Complex.cpow_one, hlog, mul_one] at h
  have hR_one : HasDerivAt (fun z ↦ L * quotPoly r n z + deriv (quotPoly r n) z)
      (L * deriv (quotPoly r n) 1 + deriv (deriv (quotPoly r n)) 1) 1 :=
    ((hQ_diff 1).hasDerivAt.const_mul L).add (hdQ_diff 1).hasDerivAt
  rw [iteratedDeriv_two_eq_deriv_deriv, hd1, (hcpow_one.mul hR_one).deriv,
    Complex.cpow_one, ← iteratedDeriv_two_eq_deriv_deriv]
  dsimp only [L]; ring

/-- Exact decomposition of $\mathbb{E}[I_{n,r}] - \log n$ for $n \ge 1$ in terms of
$Q_n(z) = D_r(n; z) / n^z$ at $z = 1$. -/
theorem expect_partDist_sub_log_eq {r n : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n) :
    (∫ i : ℕ, (i : ℝ) ∂(partDist n r hr (Or.inr hn)).toMeasure) - Real.log (n : ℝ) =
      (deriv (fun w ↦ diagPoly r n w / ((n : ℂ) ^ w)) 1 / (diagPoly r n 1 / (n : ℂ))).re := by
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm_ne : (diagMass r n : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (diagMass_pos hr (Or.inr hn)).ne'
  have hQ1_ne : quotPoly r n 1 ≠ 0 := by
    rw [quotPoly_one, diagPoly_one]; exact div_ne_zero hm_ne hn_ne
  have hden : (diagMass r n : ℂ) = (n : ℂ) * quotPoly r n 1 := by
    rw [quotPoly_one, diagPoly_one, mul_div_cancel₀ _ hn_ne]
  have hcomplex : ((∫ i : ℕ, (i : ℝ) ∂(partDist n r hr (Or.inr hn)).toMeasure : ℝ) : ℂ) =
      (Real.log (n : ℝ) : ℂ) + deriv (quotPoly r n) 1 / quotPoly r n 1 := by
    rw [← deriv_partGenFun_one n r hr (Or.inr hn), deriv_partGenFun_eq_div,
      deriv_diagPoly_eq_cpow_mul_quotPoly r hn 1, Complex.cpow_one, hden]
    field_simp [hn_ne, hQ1_ne]
  have hre := congrArg Complex.re hcomplex
  simp only [Complex.ofReal_re, Complex.add_re] at hre; rw [quotPoly_one] at hre
  change _ = (deriv (quotPoly r n) 1 / (diagPoly r n 1 / (n : ℂ))).re; linarith

/-- Exact decomposition of $\mathrm{Var}(I_{n,r}) - \log n$ for $n \ge 1$ in terms of
$Q_n(z) = D_r(n; z) / n^z$ and its first two derivatives at $z = 1$, exhibiting exact cancellation
of $(\log n)^2$ and $2 \log n \cdot Q_n'(1) / Q_n(1)$. -/
theorem variance_partDist_sub_log_eq {r n : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n) :
    variance (Nat.cast : ℕ → ℝ) (partDist n r hr (Or.inr hn)).toMeasure - Real.log (n : ℝ) =
      (deriv (fun w ↦ diagPoly r n w / ((n : ℂ) ^ w)) 1 / (diagPoly r n 1 / (n : ℂ)) +
        iteratedDeriv 2 (fun w ↦ diagPoly r n w / ((n : ℂ) ^ w)) 1 /
          (diagPoly r n 1 / (n : ℂ)) -
        (deriv (fun w ↦ diagPoly r n w / ((n : ℂ) ^ w)) 1 /
          (diagPoly r n 1 / (n : ℂ))) ^ 2).re := by
  let L : ℂ := (Real.log (n : ℝ) : ℂ)
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm_ne : (diagMass r n : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (diagMass_pos hr (Or.inr hn)).ne'
  have hQ1_ne : quotPoly r n 1 ≠ 0 := by
    rw [quotPoly_one, diagPoly_one]; exact div_ne_zero hm_ne hn_ne
  have hden : diagPoly r n 1 = (n : ℂ) * quotPoly r n 1 := by
    rw [quotPoly_one, mul_div_cancel₀ _ hn_ne]
  have hd1_div : deriv (diagPoly r n) 1 / diagPoly r n 1 =
      L + deriv (quotPoly r n) 1 / quotPoly r n 1 := by
    rw [deriv_diagPoly_eq_cpow_mul_quotPoly r hn 1, Complex.cpow_one, hden]
    dsimp only [L]; field_simp [hn_ne, hQ1_ne]
  have hd2_div : iteratedDeriv 2 (diagPoly r n) 1 / diagPoly r n 1 =
      L ^ 2 + 2 * L * (deriv (quotPoly r n) 1 / quotPoly r n 1) +
        iteratedDeriv 2 (quotPoly r n) 1 / quotPoly r n 1 := by
    rw [iteratedDeriv_two_diagPoly_one_eq_nat_mul_quotPoly r hn, hden]
    dsimp only [L]; field_simp [hn_ne, hQ1_ne]
  have hvar_c :
      ((variance (Nat.cast : ℕ → ℝ) (partDist n r hr (Or.inr hn)).toMeasure : ℝ) : ℂ) =
        L + (deriv (quotPoly r n) 1 / quotPoly r n 1 +
          iteratedDeriv 2 (quotPoly r n) 1 / quotPoly r n 1 -
          (deriv (quotPoly r n) 1 / quotPoly r n 1) ^ 2) := by
    rw [variance_partDist_ofReal_eq n r hr (Or.inr hn), hd1_div, hd2_div]; ring
  have hre := congrArg Complex.re hvar_c
  simp only [L, Complex.ofReal_re, Complex.add_re] at hre; rw [quotPoly_one] at hre
  change _ = (deriv (quotPoly r n) 1 / (diagPoly r n 1 / (n : ℂ)) +
    iteratedDeriv 2 (quotPoly r n) 1 / (diagPoly r n 1 / (n : ℂ)) -
    (deriv (quotPoly r n) 1 / (diagPoly r n 1 / (n : ℂ))) ^ 2).re
  linarith

/-- Exact limit $\mathbb{E}[I_{n,r}] - \log n \to K_r'(1) / C_r$ as $n \to \infty$ for every fixed
$r \ge 1$. -/
theorem tendsto_expect_partMeasure_sub_log {r : ℕ} (hr : 1 ≤ r) :
    Tendsto (fun n : ℕ ↦ (∫ i : ℕ, (i : ℝ) ∂partMeasure r n) - Real.log (n : ℝ))
      atTop (𝓝 ((deriv (K_fun r) 1).re / C_const r)) := by
  have hquot := (tendsto_deriv_diagPoly_div_cpow_one hr).div
    (tendsto_diagPoly_one_div_nat hr) (K_fun_one_ne_zero hr)
  have hre := (Complex.continuous_re.tendsto _).comp hquot
  rw [K_fun_one_eq_C_const, Complex.div_ofReal_re] at hre; refine hre.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  simp only [Function.comp_apply, partMeasure_of_one_le hr hn]
  exact (expect_partDist_sub_log_eq hr hn).symm

/-- Mean asymptotic $\mathbb{E}[I_{n,r}] = \log n + O(1)$ as $n \to \infty$ for every fixed
$r \ge 1$. -/
theorem expect_partMeasure_sub_log_isBigO {r : ℕ} (hr : 1 ≤ r) :
    (fun n : ℕ ↦ (∫ i : ℕ, (i : ℝ) ∂partMeasure r n) - Real.log (n : ℝ)) =O[atTop]
      (1 : ℕ → ℝ) :=
  isBigO_one_of_tendsto (tendsto_expect_partMeasure_sub_log hr)

/-- Exact limit of $\mathrm{Var}(I_{n,r}) - \log n$ as $n \to \infty$ for every fixed
$r \ge 1$. -/
theorem tendsto_variance_partMeasure_sub_log {r : ℕ} (hr : 1 ≤ r) :
    Tendsto (fun n : ℕ ↦ variance (Nat.cast : ℕ → ℝ) (partMeasure r n) - Real.log (n : ℝ))
      atTop (𝓝 ((deriv (K_fun r) 1).re / C_const r +
        (iteratedDeriv 2 (K_fun r) 1).re / C_const r -
        ((deriv (K_fun r) 1).re / C_const r) ^ 2)) := by
  have hq1 := (tendsto_deriv_diagPoly_div_cpow_one hr).div
    (tendsto_diagPoly_one_div_nat hr) (K_fun_one_ne_zero hr)
  have hq2 := (tendsto_iteratedDeriv_two_diagPoly_div_cpow_one hr).div
    (tendsto_diagPoly_one_div_nat hr) (K_fun_one_ne_zero hr)
  have hre := (Complex.continuous_re.tendsto _).comp ((hq1.add hq2).sub (hq1.pow 2))
  have hd1_real : deriv (K_fun r) 1 = ((deriv (K_fun r) 1).re : ℂ) := by
    apply Complex.ext <;> simp [im_deriv_K_fun_one r]
  have hd2_real : iteratedDeriv 2 (K_fun r) 1 = ((iteratedDeriv 2 (K_fun r) 1).re : ℂ) := by
    apply Complex.ext <;> simp [im_iteratedDeriv_two_K_fun_one r]
  have hlim_re : (deriv (K_fun r) 1 / K_fun r 1 + iteratedDeriv 2 (K_fun r) 1 / K_fun r 1 -
      (deriv (K_fun r) 1 / K_fun r 1) ^ 2).re =
      (deriv (K_fun r) 1).re / C_const r + (iteratedDeriv 2 (K_fun r) 1).re / C_const r -
        ((deriv (K_fun r) 1).re / C_const r) ^ 2 := by
    rw [K_fun_one_eq_C_const, hd1_real, hd2_real]; norm_cast
  rw [hlim_re] at hre; refine hre.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  simp only [Function.comp_apply, partMeasure_of_one_le hr hn]
  exact (variance_partDist_sub_log_eq hr hn).symm

/-- Variance asymptotic $\mathrm{Var}(I_{n,r}) = \log n + O(1)$ as $n \to \infty$ for every fixed
$r \ge 1$. -/
theorem variance_partMeasure_sub_log_isBigO {r : ℕ} (hr : 1 ≤ r) :
    (fun n : ℕ ↦ variance (Nat.cast : ℕ → ℝ) (partMeasure r n) - Real.log (n : ℝ)) =O[atTop]
      (1 : ℕ → ℝ) :=
  isBigO_one_of_tendsto (tendsto_variance_partMeasure_sub_log hr)

/-- Bias–variance decomposition of $\mathbb{E}[(I_{n,r} / \log n - 1)^2]$ into
$\mathrm{Var}(I_{n,r}) / (\log n)^2 + (\mathbb{E}[I_{n,r}] / \log n - 1)^2$ for $n \ge 2$. -/
theorem expect_sq_div_log_sub_one_eq (r : ℕ) {n : ℕ} (hn : 2 ≤ n) :
    (∫ i : ℕ, ((i : ℝ) / Real.log (n : ℝ) - 1) ^ 2 ∂partMeasure r n) =
      variance (Nat.cast : ℕ → ℝ) (partMeasure r n) / (Real.log (n : ℝ)) ^ 2 +
        ((∫ i : ℕ, (i : ℝ) ∂partMeasure r n) / Real.log (n : ℝ) - 1) ^ 2 := by
  set μ : Measure ℕ := partMeasure r n; set m : ℝ := ∫ i : ℕ, (i : ℝ) ∂μ
  set L : ℝ := Real.log (n : ℝ)
  have hL_ne : L ≠ 0 := (Real.log_pos (by exact_mod_cast hn)).ne'
  have hvar : variance (Nat.cast : ℕ → ℝ) μ = ∫ i : ℕ, ((i : ℝ) - m) ^ 2 ∂μ :=
    variance_eq_integral continuous_of_discreteTopology.measurable.aemeasurable
  have hexpand : (fun i : ℕ ↦ ((i : ℝ) / L - 1) ^ 2) = fun i : ℕ ↦
      (((i : ℝ) - m) ^ 2 / L ^ 2 + (2 * (m / L - 1) / L) * ((i : ℝ) - m)) + (m / L - 1) ^ 2 := by
    ext i; field_simp [hL_ne]; ring
  have hint_zero : ∫ i : ℕ, ((i : ℝ) - m) ∂μ = 0 := by
    rw [integral_sub (integrable_partMeasure r n _) (integrable_const m), integral_const,
      probReal_univ, one_smul]; exact sub_self m
  rw [hexpand, integral_add (integrable_partMeasure r n _) (integrable_const _),
    integral_add (integrable_partMeasure r n _) (integrable_partMeasure r n _),
    integral_div, integral_const_mul, hint_zero, mul_zero,
    add_zero, integral_const, probReal_univ, one_smul, ← hvar]

/-- Quantitative $O(1 / \log n)$ rate for the $L^2$ error
$\mathbb{E}[(I_{n,r} / \log n - 1)^2] = O(1 / \log n)$. -/
theorem expect_sq_div_log_sub_one_isBigO {r : ℕ} (hr : 1 ≤ r) :
    (fun n : ℕ ↦ ∫ i : ℕ, ((i : ℝ) / Real.log (n : ℝ) - 1) ^ 2 ∂partMeasure r n) =O[atTop]
      (fun n : ℕ ↦ 1 / Real.log (n : ℝ)) := by
  obtain ⟨C₁, hC₁⟩ := Asymptotics.isBigO_iff.mp (expect_partMeasure_sub_log_isBigO hr)
  obtain ⟨C₂, hC₂⟩ := Asymptotics.isBigO_iff.mp (variance_partMeasure_sub_log_isBigO hr)
  rw [Asymptotics.isBigO_iff]; refine ⟨1 + max C₂ 0 + (max C₁ 0) ^ 2, ?_⟩
  have hlog_gt1 : ∀ᶠ n : ℕ in atTop, 1 < Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop 1
  filter_upwards [eventually_ge_atTop 3, hlog_gt1, hC₁, hC₂] with n hn3 hL1 hb₁ hb₂
  simp only [Pi.one_apply, Real.norm_eq_abs, abs_one, mul_one] at hb₁ hb₂ ⊢
  set m : ℝ := ∫ i : ℕ, (i : ℝ) ∂partMeasure r n
  set v : ℝ := variance (Nat.cast : ℕ → ℝ) (partMeasure r n); set L : ℝ := Real.log (n : ℝ)
  have hL_pos : 0 < L := zero_lt_one.trans hL1
  have hnn : 0 ≤ ∫ i : ℕ, ((i : ℝ) / L - 1) ^ 2 ∂partMeasure r n :=
    integral_nonneg fun _ ↦ sq_nonneg _
  rw [abs_of_nonneg hnn, abs_of_pos (div_pos zero_lt_one hL_pos),
    expect_sq_div_log_sub_one_eq r (by omega)]
  have hv_le : v ≤ L + max C₂ 0 := by linarith [le_abs_self (v - L), le_max_left C₂ 0]
  have hm_abs : |m / L - 1| ≤ max C₁ 0 / L := by
    rw [show m / L - 1 = (m - L) / L by rw [sub_div, div_self hL_pos.ne'], abs_div,
      abs_of_pos hL_pos]
    exact div_le_div_of_nonneg_right (hb₁.trans (le_max_left _ _)) hL_pos.le
  have hsq_le : (m / L - 1) ^ 2 ≤ (max C₁ 0) ^ 2 / L ^ 2 := by
    rw [← sq_abs (m / L - 1), ← div_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hm_abs 2
  have hL_le_sq : L ≤ L ^ 2 := by nlinarith
  calc v / L ^ 2 + (m / L - 1) ^ 2
      ≤ (L + max C₂ 0) / L ^ 2 + (max C₁ 0) ^ 2 / L ^ 2 := by gcongr
    _ = 1 / L + (max C₂ 0 + (max C₁ 0) ^ 2) / L ^ 2 := by field_simp [hL_pos.ne']; ring
    _ ≤ 1 / L + (max C₂ 0 + (max C₁ 0) ^ 2) / L := by gcongr
    _ = (1 + max C₂ 0 + (max C₁ 0) ^ 2) * (1 / L) := by ring

/-- $L^2$ convergence $I_{n,r} / \log n \to 1$:
$\mathbb{E}[(I_{n,r} / \log n - 1)^2] \to 0$ as $n \to \infty$ for every fixed $r \ge 1$. -/
theorem tendsto_expect_sq_div_log_sub_one {r : ℕ} (hr : 1 ≤ r) :
    Tendsto (fun n : ℕ ↦ ∫ i : ℕ, ((i : ℝ) / Real.log (n : ℝ) - 1) ^ 2 ∂partMeasure r n)
      atTop (𝓝 0) := by
  have hinv_tendsto : Tendsto (fun n : ℕ ↦ (1 : ℝ) / Real.log (n : ℝ)) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).congr
      fun n ↦ (one_div (Real.log (n : ℝ))).symm
  exact (expect_sq_div_log_sub_one_isBigO hr).trans_tendsto hinv_tendsto

/-- Real-valued convergence in probability: for every $r \ge 1$ and $\varepsilon > 0$,
$\mathbb{P}(|I_{n,r} / \log n - 1| \ge \varepsilon) \to 0$ as $n \to \infty$. -/
theorem tendsto_partMeasure_real_abs_div_log_sub_one_ge {r : ℕ} (hr : 1 ≤ r) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (partMeasure r n).real {i : ℕ | ε ≤ |(i : ℝ) / Real.log (n : ℝ) - 1|})
      atTop (𝓝 0) := by
  have hupper : Tendsto (fun n : ℕ ↦
      (∫ i : ℕ, ((i : ℝ) / Real.log (n : ℝ) - 1) ^ 2 ∂partMeasure r n) / ε ^ 2) atTop (𝓝 0) := by
    simpa only [zero_div] using (tendsto_expect_sq_div_log_sub_one hr).div_const (ε ^ 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (fun _ ↦ measureReal_nonneg) fun n ↦ ?_
  set S : Set ℕ := {i : ℕ | ε ≤ |(i : ℝ) / Real.log (n : ℝ) - 1|}
  have hpw : ∀ i : ℕ, S.indicator (fun _ : ℕ ↦ ε ^ 2) i ≤
      ((i : ℝ) / Real.log (n : ℝ) - 1) ^ 2 := fun i ↦ by
    by_cases hi : i ∈ S
    · rw [Set.indicator_of_mem hi, ← sq_abs ((i : ℝ) / Real.log (n : ℝ) - 1)]
      exact pow_le_pow_left₀ hε.le hi 2
    · rw [Set.indicator_of_notMem hi]; exact sq_nonneg _
  have hint := integral_mono (integrable_partMeasure r n _) (integrable_partMeasure r n _) hpw
  rw [integral_indicator_const _ .of_discrete, smul_eq_mul] at hint
  exact (le_div_iff₀ (pow_pos hε 2)).mpr hint

/-- `ℝ≥0∞`-valued convergence in probability: for every $r \ge 1$ and $\varepsilon > 0$,
`(partMeasure r n) {i | ε ≤ |i / log n - 1|} → 0` as $n \to \infty$. -/
theorem tendsto_partMeasure_abs_div_log_sub_one_ge {r : ℕ} (hr : 1 ≤ r) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (partMeasure r n) {i : ℕ | ε ≤ |(i : ℝ) / Real.log (n : ℝ) - 1|})
      atTop (𝓝 0) := by
  have h := (ENNReal.continuous_ofReal.tendsto 0).comp
    (tendsto_partMeasure_real_abs_div_log_sub_one_ge hr hε)
  rw [ENNReal.ofReal_zero] at h
  refine h.congr fun n ↦ ?_; dsimp only [Function.comp_apply]; exact ofReal_measureReal

end ConcentrationOfParts

section LogarithmicWeight

/-- Finite-support Jensen inequality
$\mathbb{E}[\log(I_{n,r} + r)] \le \log(\mathbb{E}[I_{n,r}] + r)$ for every $r \ge 1$ and
$(r = 1 \lor n \ge 1)$. -/
theorem expect_log_partDist_le_log_expect_add (n r : ℕ) (hr : 1 ≤ r) (hn : r = 1 ∨ 1 ≤ n) :
    (∫ i : ℕ, Real.log ((i : ℝ) + (r : ℝ)) ∂(partDist n r hr hn).toMeasure) ≤
      Real.log ((∫ i : ℕ, (i : ℝ) ∂(partDist n r hr hn).toMeasure) + (r : ℝ)) := by
  let w : ℕ → ℝ := fun i ↦ (partDist n r hr hn i).toReal
  let p : ℕ → ℝ := fun i ↦ (i : ℝ) + (r : ℝ)
  have hw0 : ∀ i ∈ Finset.range (n + 1), 0 ≤ w i := fun _ _ ↦ ENNReal.toReal_nonneg
  have hw1 : ∑ i ∈ Finset.range (n + 1), w i = 1 := sum_partDist_toReal n r hr hn
  have hp_mem : ∀ i ∈ Finset.range (n + 1), p i ∈ Set.Ioi (0 : ℝ) := fun i _ ↦ by
    rw [Set.mem_Ioi]; dsimp only [p]
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  have hjensen := strictConcaveOn_log_Ioi.concaveOn.le_map_sum hw0 hw1 hp_mem
  simp only [smul_eq_mul] at hjensen
  have hlhs : (∫ i : ℕ, Real.log ((i : ℝ) + (r : ℝ)) ∂(partDist n r hr hn).toMeasure) =
      ∑ i ∈ Finset.range (n + 1), w i * Real.log (p i) := by
    rw [integral_partDist_eq_sum_toReal]; rfl
  have hrhs : ∑ i ∈ Finset.range (n + 1), w i * p i =
      (∫ i : ℕ, (i : ℝ) ∂(partDist n r hr hn).toMeasure) + (r : ℝ) := by
    have hsplit : ∑ i ∈ Finset.range (n + 1), w i * ((i : ℝ) + (r : ℝ)) =
        (∑ i ∈ Finset.range (n + 1), w i * (i : ℝ)) +
          (∑ i ∈ Finset.range (n + 1), w i) * (r : ℝ) := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ mul_add (w i) (i : ℝ) (r : ℝ)
    dsimp only [p]; rw [hsplit, hw1, one_mul, integral_partDist_eq_sum_toReal]; rfl
  rw [hlhs, ← hrhs]; exact hjensen

/-- Asymptotic expansion $\log(\mathbb{E}[I_{n,r}] + r) - \log \log n \to 0$ as $n \to \infty$
for every fixed $r \ge 1$. -/
theorem tendsto_log_expect_partMeasure_add_sub_log_log {r : ℕ} (hr : 1 ≤ r) :
    Tendsto (fun n : ℕ ↦
      Real.log ((∫ i : ℕ, (i : ℝ) ∂partMeasure r n) + (r : ℝ)) - Real.log (Real.log (n : ℝ)))
      atTop (𝓝 0) := by
  set c := (deriv (K_fun r) 1).re / C_const r
  have hlog_atTop : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hdiff : Tendsto
      (fun n : ℕ ↦ (∫ i : ℕ, (i : ℝ) ∂partMeasure r n) + (r : ℝ) - Real.log (n : ℝ))
      atTop (𝓝 (c + (r : ℝ))) := by
    simpa [add_sub_right_comm] using (tendsto_expect_partMeasure_sub_log hr).add_const (r : ℝ)
  have hdiv : Tendsto
      (fun n : ℕ ↦ ((∫ i : ℕ, (i : ℝ) ∂partMeasure r n) + (r : ℝ)) / Real.log (n : ℝ))
      atTop (𝓝 1) := by
    have h1 := tendsto_const_nhds.add (a := (1 : ℝ)) (hdiff.div_atTop hlog_atTop)
    rw [add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [hlog_atTop.eventually_gt_atTop 0] with n hL; field_simp [hL.ne']; ring
  have hlog_div : Tendsto (fun n : ℕ ↦
      Real.log (((∫ i : ℕ, (i : ℝ) ∂partMeasure r n) + (r : ℝ)) / Real.log (n : ℝ)))
      atTop (𝓝 0) := by simpa only [Real.log_one] using hdiv.log one_ne_zero
  refine hlog_div.congr' ?_
  filter_upwards [hlog_atTop.eventually_gt_atTop 0] with n hL
  have hm_nn : 0 ≤ ∫ i : ℕ, (i : ℝ) ∂partMeasure r n := integral_nonneg fun i ↦ Nat.cast_nonneg i
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  exact Real.log_div (by linarith : 0 < (∫ i : ℕ, (i : ℝ) ∂partMeasure r n) + (r : ℝ)).ne' hL.ne'

/-- Lower tail concentration: for every $r \ge 1$ and $0 < \varepsilon < 1$,
$\mathbb{P}(I_{n,r} \ge (1 - \varepsilon) \log n) \to 1$ as $n \to \infty$. -/
theorem tendsto_partMeasure_real_ge_one_sub_mul_log {r : ℕ} (hr : 1 ≤ r) {ε : ℝ} (hε0 : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (partMeasure r n).real {i : ℕ | (1 - ε) * Real.log (n : ℝ) ≤ (i : ℝ)})
      atTop (𝓝 1) := by
  have hlow : Tendsto (fun n : ℕ ↦
      1 - (partMeasure r n).real {i : ℕ | ε ≤ |(i : ℝ) / Real.log (n : ℝ) - 1|}) atTop (𝓝 1) := by
    simpa only [sub_zero] using
      tendsto_const_nhds.sub (tendsto_partMeasure_real_abs_div_log_sub_one_ge hr hε0)
  have hlog_pos : ∀ᶠ n : ℕ in atTop, 0 < Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop 0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_
    (Eventually.of_forall fun n ↦ by
      simpa only [probReal_univ] using
        measureReal_mono (μ := partMeasure r n) (Set.subset_univ _))
  filter_upwards [hlog_pos] with n hL
  set E_ev : Set ℕ := {i : ℕ | (1 - ε) * Real.log (n : ℝ) ≤ (i : ℝ)}
  set B_ev : Set ℕ := {i : ℕ | ε ≤ |(i : ℝ) / Real.log (n : ℝ) - 1|}
  have hsub : E_evᶜ ⊆ B_ev := fun i hi ↦ by
    simp only [E_ev, Set.mem_compl_iff, Set.mem_ofPred, not_le] at hi
    simp only [B_ev, Set.mem_ofPred]
    have hdiv : (i : ℝ) / Real.log (n : ℝ) < 1 - ε := (div_lt_iff₀ hL).mpr hi
    exact (by linarith : ε ≤ -((i : ℝ) / Real.log (n : ℝ) - 1)).trans (neg_le_abs _)
  have hcompl : (partMeasure r n).real E_ev + (partMeasure r n).real E_evᶜ = 1 := by
    simpa only [probReal_univ] using
      measureReal_add_measureReal_compl (μ := partMeasure r n) (s := E_ev) .of_discrete
  linarith [measureReal_mono (μ := partMeasure r n) hsub]

/-- Pointwise Markov-type lower bound on $\mathbb{E}[\log(I_{n,r} + r)]$ over the event
$\{I_{n,r} \ge (1 - \varepsilon)\log n\}$ whenever $r \ge 1$ and $\varepsilon \le 1$. -/
theorem expect_log_partMeasure_ge_prob_mul_log {r : ℕ} (n : ℕ) (hr : 1 ≤ r)
    {ε : ℝ} (hε1 : ε ≤ 1) :
    (partMeasure r n).real {i : ℕ | (1 - ε) * Real.log (n : ℝ) ≤ (i : ℝ)} *
        Real.log ((1 - ε) * Real.log (n : ℝ) + (r : ℝ)) ≤
      ∫ i : ℕ, Real.log ((i : ℝ) + (r : ℝ)) ∂partMeasure r n := by
  set S : Set ℕ := {i : ℕ | (1 - ε) * Real.log (n : ℝ) ≤ (i : ℝ)}
  set c : ℝ := Real.log ((1 - ε) * Real.log (n : ℝ) + (r : ℝ))
  have h1e_nn : 0 ≤ (1 - ε) * Real.log (n : ℝ) :=
    mul_nonneg (sub_nonneg.mpr hε1) (Real.log_natCast_nonneg n)
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr
  have hpw : ∀ i : ℕ, S.indicator (fun _ : ℕ ↦ c) i ≤ Real.log ((i : ℝ) + (r : ℝ)) := fun i ↦ by
    by_cases hi : i ∈ S
    · rw [Set.indicator_of_mem hi]
      have hi_le : (1 - ε) * Real.log (n : ℝ) ≤ (i : ℝ) := hi
      exact Real.log_le_log (by linarith) (by linarith)
    · rw [Set.indicator_of_notMem hi]
      exact Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) i])
  have hint := integral_mono (integrable_partMeasure r n _) (integrable_partMeasure r n _) hpw
  rwa [integral_indicator_const _ .of_discrete, smul_eq_mul] at hint

/-- Ratio convergence $\mathbb{E}[\log(I_{n,r} + r)] / \log \log n \to 1$ as $n \to \infty$ for
every fixed $r \ge 1$. -/
theorem tendsto_logweight_div {r : ℕ} (hr : 1 ≤ r) :
    Tendsto (fun n : ℕ ↦
      (∫ i : ℕ, Real.log ((i : ℝ) + (r : ℝ)) ∂partMeasure r n) / Real.log (Real.log (n : ℝ)))
      atTop (𝓝 1) := by
  have hlog_atTop : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog_atTop : Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog_atTop
  let U : ℕ → ℝ := fun n ↦
    Real.log ((∫ i : ℕ, (i : ℝ) ∂partMeasure r n) + (r : ℝ)) / Real.log (Real.log (n : ℝ))
  have hU_tendsto : Tendsto U atTop (𝓝 1) := by
    have h1 := tendsto_const_nhds.add (a := (1 : ℝ))
      ((tendsto_log_expect_partMeasure_add_sub_log_log hr).div_atTop hloglog_atTop)
    rw [add_zero] at h1; refine h1.congr' ?_
    filter_upwards [hloglog_atTop.eventually_gt_atTop 0] with n hLL
    dsimp only [U]; field_simp [hLL.ne']; ring
  let L_fn : ℕ → ℝ := fun n ↦
    (partMeasure r n).real {i : ℕ | (1 - (1 / 2 : ℝ)) * Real.log (n : ℝ) ≤ (i : ℝ)} *
      (Real.log ((1 - (1 / 2 : ℝ)) * Real.log (n : ℝ) + (r : ℝ)) / Real.log (Real.log (n : ℝ)))
  have hprob :=
    tendsto_partMeasure_real_ge_one_sub_mul_log (r := r) hr (by norm_num : (0 : ℝ) < 1 / 2)
  have hlog_half_ratio : Tendsto (fun n : ℕ ↦
      Real.log ((1 - (1 / 2 : ℝ)) * Real.log (n : ℝ) + (r : ℝ)) / Real.log (Real.log (n : ℝ)))
      atTop (𝓝 1) := by
    have hq : Tendsto
        (fun n : ℕ ↦ ((1 - (1 / 2 : ℝ)) * Real.log (n : ℝ) + (r : ℝ)) / Real.log (n : ℝ))
        atTop (𝓝 (1 / 2 : ℝ)) := by
      have h1 := tendsto_const_nhds.add (a := (1 / 2 : ℝ))
        ((tendsto_const_nhds (x := (r : ℝ))).div_atTop hlog_atTop)
      rw [add_zero] at h1; refine h1.congr' ?_
      filter_upwards [hlog_atTop.eventually_gt_atTop 0] with n hL; field_simp [hL.ne']; ring
    have hlog_sub : Tendsto (fun n : ℕ ↦
        Real.log ((1 - (1 / 2 : ℝ)) * Real.log (n : ℝ) + (r : ℝ)) - Real.log (Real.log (n : ℝ)))
        atTop (𝓝 (Real.log (1 / 2 : ℝ))) := by
      refine (hq.log (by norm_num : (1 / 2 : ℝ) ≠ 0)).congr' ?_
      filter_upwards [hlog_atTop.eventually_gt_atTop 0] with n hL
      have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
      have hnum_pos : 0 < (1 - (1 / 2 : ℝ)) * Real.log (n : ℝ) + (r : ℝ) := by linarith
      exact Real.log_div hnum_pos.ne' hL.ne'
    have h1 := tendsto_const_nhds.add (a := (1 : ℝ)) (hlog_sub.div_atTop hloglog_atTop)
    rw [add_zero] at h1; refine h1.congr' ?_
    filter_upwards [hloglog_atTop.eventually_gt_atTop 0] with n hLL; field_simp [hLL.ne']; ring
  have hL_tendsto : Tendsto L_fn atTop (𝓝 1) := by
    simpa only [one_mul] using hprob.mul hlog_half_ratio
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hL_tendsto hU_tendsto ?_ ?_
  · filter_upwards [hloglog_atTop.eventually_gt_atTop 0] with n hLL
    dsimp only [L_fn]; rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (expect_log_partMeasure_ge_prob_mul_log n hr (by norm_num : (1 / 2 : ℝ) ≤ 1)) hLL.le
  · filter_upwards [eventually_ge_atTop 1, hloglog_atTop.eventually_gt_atTop 0] with n hn hLL
    dsimp only [U]; rw [partMeasure_of_one_le hr hn]
    exact div_le_div_of_nonneg_right
      (expect_log_partDist_le_log_expect_add n r hr (Or.inr hn)) hLL.le

/-- Logarithmic weight asymptotic $\mathbb{E}[\log(I_{n,r} + r)] \sim \log \log n$ as
$n \to \infty$ for every fixed $r \ge 1$. -/
theorem logweight_isEquivalent {r : ℕ} (hr : 1 ≤ r) :
    (fun n : ℕ ↦ ∫ i : ℕ, Real.log ((i : ℝ) + (r : ℝ)) ∂partMeasure r n) ~[atTop]
      (fun n : ℕ ↦ Real.log (Real.log (n : ℝ))) :=
  Asymptotics.isEquivalent_of_tendsto_one (tendsto_logweight_div hr)

end LogarithmicWeight

section FixedExcessMainTheorem

/-- Probabilistic factorization $A_r(n) = D_r(n; 1) \, \mathbb{E}[\log(I_{n,r} + r)]$ for every
$r \ge 1$ and $(r = 1 \lor n \ge 1)$. -/
theorem A_eq_diagMass_mul_expect_log_partDist {r n : ℕ} (hr : 1 ≤ r) (hn : r = 1 ∨ 1 ≤ n) :
    A r n = diagMass r n *
      ∫ i : ℕ, Real.log ((i : ℝ) + (r : ℝ)) ∂(partDist n r hr hn).toMeasure := by
  have hm_ne : diagMass r n ≠ 0 := (diagMass_pos hr hn).ne'
  rw [integral_partDist_eq_sum n r hr hn (fun i ↦ Real.log ((i : ℝ) + (r : ℝ))), Finset.mul_sum]
  have hcancel :
      ∑ i ∈ Finset.range (n + 1),
          diagMass r n * ((E i (i + r - 1) n / diagMass r n) * Real.log ((i : ℝ) + (r : ℝ))) =
        ∑ i ∈ Finset.range (n + 1), Real.log ((i : ℝ) + (r : ℝ)) * E i (i + r - 1) n :=
    Finset.sum_congr rfl fun i _ ↦ by field_simp [hm_ne]
  rw [hcancel, A_def]
  have hrange : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hrange, Finset.sum_insert (by simp), Nat.cast_zero]
  have hzero : Real.log ((0 : ℝ) + (r : ℝ)) * E 0 (0 + r - 1) n = 0 := by
    rcases eq_or_lt_of_le hr with rfl | hr2
    · simp
    · rw [E_zero_of_ne_zero (by omega) n, mul_zero]
  rw [hzero, zero_add]

/-- Probabilistic factorization $A_r(n) = D_r(n; 1) \, \mathbb{E}[\log(I_{n,r} + r)]$ for $r \ge 1$
and $n \ge 1$. -/
theorem A_eq_diagMass_mul_expect_log {r n : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n) :
    A r n = diagMass r n *
      ∫ i : ℕ, Real.log ((i : ℝ) + (r : ℝ)) ∂(partDist n r hr (Or.inr hn)).toMeasure :=
  A_eq_diagMass_mul_expect_log_partDist hr (Or.inr hn)

/-- Probabilistic factorization of $A_r(n)$ via `partMeasure r n` for $r \ge 1$ and $n \ge 1$. -/
theorem A_eq_diagMass_mul_expect_log_partMeasure {r n : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n) :
    A r n = diagMass r n * ∫ i : ℕ, Real.log ((i : ℝ) + (r : ℝ)) ∂partMeasure r n := by
  rw [partMeasure_of_one_le hr hn]; exact A_eq_diagMass_mul_expect_log hr hn

/-- Main fixed-excess diagonal asymptotic $A_r(n) \sim C_r \, n \log \log n$ as $n \to \infty$ for
every fixed $r \ge 1$. -/
theorem A_isEquivalent {r : ℕ} (hr : 1 ≤ r) :
    (fun n : ℕ ↦ A r n) ~[atTop]
      (fun n : ℕ ↦ C_const r * (n : ℝ) * Real.log (Real.log (n : ℝ))) := by
  refine ((diagMass_isEquivalent hr).mul (logweight_isEquivalent hr)).congr_left ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (A_eq_diagMass_mul_expect_log_partMeasure hr hn).symm

/-- Convergence of the rescaled fixed-excess diagonal sum $A_r(n) / (n \log \log n) \to C_r$ as
$n \to \infty$ for every fixed $r \ge 1$. -/
theorem tendsto_A_div {r : ℕ} (hr : 1 ≤ r) :
    Tendsto (fun n : ℕ ↦ A r n / ((n : ℝ) * Real.log (Real.log (n : ℝ))))
      atTop (𝓝 (C_const r)) := by
  have hm := (tendsto_diagMass_div_nat hr).mul (tendsto_logweight_div hr)
  rw [mul_one] at hm; refine hm.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [A_eq_diagMass_mul_expect_log_partMeasure hr hn, mul_div_mul_comm]

/-- Marked complex diagonal asymptotic $D_r(n; z) \sim K_r(z) \, n^z$ as $n \to \infty$ whenever
$r \ge 1$, $\mathrm{Re}(z) > 0$, and $K_r(z) \neq 0$. -/
theorem diagPoly_isEquivalent {r : ℕ} (hr : 1 ≤ r) {z : ℂ} (hz : 0 < z.re) (hK : K_fun r z ≠ 0) :
    (fun n : ℕ ↦ diagPoly r n z) ~[atTop] (fun n : ℕ ↦ K_fun r z * (n : ℂ) ^ z) := by
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  have ht := ((tendstoLocallyUniformlyOn_diagPoly_div_cpow hr).tendsto_at hz).div_const
    (K_fun r z)
  rw [div_self hK] at ht; refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n _; simp only [Pi.div_apply]
  exact (div_mul_eq_div_div_swap (diagPoly r n z) (K_fun r z) ((n : ℂ) ^ z)).symm

/-- In a complex neighborhood of $z = 1$, $D_r(n; z) \sim K_r(z) \, n^z$ holds as $n \to \infty$ for
every fixed $r \ge 1$. -/
theorem eventually_diagPoly_isEquivalent_nhds_one {r : ℕ} (hr : 1 ≤ r) :
    ∀ᶠ z : ℂ in 𝓝 1,
      (fun n : ℕ ↦ diagPoly r n z) ~[atTop] (fun n : ℕ ↦ K_fun r z * (n : ℂ) ^ z) := by
  have hre : ∀ᶠ z : ℂ in 𝓝 1, 0 < z.re :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp : (0 : ℝ) < (1 : ℂ).re)
  filter_upwards [hre, eventually_K_fun_ne_zero hr] with z hz hK
  exact diagPoly_isEquivalent hr hz hK

/-- Real marked diagonal asymptotic $\mathrm{Re}\, D_r(n; z) \sim \mathrm{Re}\, K_r(z) \cdot n^z$
for any fixed real $z > 0$ with $\mathrm{Re}\, K_r(z) \neq 0$. -/
theorem diagPoly_re_isEquivalent {r : ℕ} (hr : 1 ≤ r) {z : ℝ} (hz : 0 < z)
    (hK : (K_fun r (z : ℂ)).re ≠ 0) :
    (fun n : ℕ ↦ (diagPoly r n (z : ℂ)).re) ~[atTop]
      (fun n : ℕ ↦ (K_fun r (z : ℂ)).re * (n : ℝ) ^ z) := by
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  have hz_re : 0 < (z : ℂ).re := by simpa only [Complex.ofReal_re] using hz
  have ht_c := (tendstoLocallyUniformlyOn_diagPoly_div_cpow hr).tendsto_at hz_re
  have ht_re := ((Complex.continuous_re.tendsto _).comp ht_c).div_const (K_fun r (z : ℂ)).re
  rw [div_self hK] at ht_re; refine ht_re.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n _
  simp only [Function.comp_apply, Pi.div_apply]
  have hcpow : ((n : ℂ) ^ (z : ℂ)) = (((n : ℝ) ^ z : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_cpow (Nat.cast_nonneg n) z]
  rw [hcpow, Complex.div_ofReal_re]
  exact (div_mul_eq_div_div_swap ((diagPoly r n (z : ℂ)).re)
    ((K_fun r (z : ℂ)).re) ((n : ℝ) ^ z)).symm

end FixedExcessMainTheorem

end Papers.arxiv_2608_22561
