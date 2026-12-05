module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eitan Greenshtein, Ya'acov Ritov,
   "Empirical Bayes Estimation of the Mean of a Function of the Latent Variable with
   Applications to the Treatment of Nonresponse", arXiv:2607.07516v1,
   https://arxiv.org/abs/2607.07516v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_07516.CompleteCaseAndUniqueness

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Total-Variation Consistency of Discrete SPMLEs and Sub-Geometric Rates

Formalization of total-variation consistency and sub-geometric convergence rates for discrete
semiparametric maximum likelihood estimators (Section 4.3, Theorem 1; Example 4 is in
`Papers.«arxiv-2607.07516».PoissonExamples`).

## Main declarations

- **Discrete PMF quantities**: `pmfLevelCount`, `pmfTailMass`, `pmfTvDist`, `empiricalPmf` (in
  `Papers.«arxiv-2607.07516»`).
- **KL/Pinsker inequalities, KKT & Hellinger-to-TV bound**: `mul_log_div_ge_sub`,
  `mul_log_div_ge_sub_add_sq`, `empirical_logLik_le_of_isSPMLE`,
  `sum_empiricalPmf_mul_div_le_one_of_isSPMLE`, `pmfTvDist_le_seven_mul_sqrt_hellinger_of_isSPMLE`.
- **Theorem 1 (`thm:conv`)**: `HasSubgeometricTails`, `tendsto_pmfLevelCount_inv_div_atTop`,
  `integral_hellinger_sq_le`, `exists_const_eventually_probReal_pmfTvDist_ge_rate`,
  `tendsto_probReal_pmfTvDist_ge`, `exists_const_eventually_probReal_pmfTvDist_ge_rpow`,
  `log_div_rpow_one_third_le_rpow_one_third`.

## Source correspondence & errata

From `ConsistentVerII2.tex`, Section 4.3
(`\label{sec:spmleConsistent}`, `\label{thm:conv}`, `\label{ass:subgeom}`, `\label{sand}`,
lines 421–529): unconditional discrete PMF TV consistency and quantitative rate for convex-class
SPMLEs, plus the sub-geometric rate $O_P((\log n / n)^{1/3})$. Note the rate exponent sign typo on
line 461, which prints $\|f_{\hat G} - f_G\|_{TV} = O_P(n^{1/3})$ instead of
$O_P((\log n / n)^{1/3})$.
-/

public section
noncomputable section

namespace Papers.arxiv_2607_07516

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-! ### Discrete PMF level counts, tail mass, total variation, and empirical PMF -/

section DiscretePmf

/-- Level count $\nu(\varepsilon) = |\{j \in \mathbb{N} : p(j) \ge \varepsilon\}|$. -/
@[expose] def pmfLevelCount (p : ℕ → ℝ) (ε : ℝ) : ℕ := Set.ncard {j : ℕ | ε ≤ p j}

/-- Explicit equational unfolding of `pmfLevelCount`. -/
lemma pmfLevelCount_def (p : ℕ → ℝ) (ε : ℝ) : pmfLevelCount p ε = Set.ncard {j | ε ≤ p j} := rfl

@[simp, grind =]
lemma pmfLevelCount_apply (p : ℕ → ℝ) (ε : ℝ) : pmfLevelCount p ε = Set.ncard {j | ε ≤ p j} := rfl

private lemma summable_of_tsum_eq_one {f : ℕ → ℝ} (h : ∑' j, f j = 1) : Summable f := by
  by_contra hns; rw [tsum_eq_zero_of_not_summable hns] at h; exact zero_ne_one h

/-- Finiteness of `{j : ℕ | ε ≤ p j}` for a summable PMF and `0 < ε`. -/
lemma pmfLevelCount_finite {p : ℕ → ℝ} (hp_sum : Summable p) {ε : ℝ} (hε : 0 < ε) :
    {j : ℕ | ε ≤ p j}.Finite := by
  obtain ⟨N, hN⟩ :=
    Filter.eventually_atTop.mp (hp_sum.tendsto_atTop_zero.eventually (gt_mem_nhds hε))
  refine (Finset.finite_toSet (Finset.range N)).subset fun j hj ↦ ?_
  rw [Finset.coe_range, Set.mem_Iio]; by_contra hge
  exact not_lt_of_ge hj (hN j (Nat.le_of_not_lt hge))

/-- Markov bound `(pmfLevelCount p ε : ℝ) ≤ (∑' j, p j) / ε` for `0 < ε`. -/
lemma pmfLevelCount_le_tsum_div {p : ℕ → ℝ} (hp_nn : ∀ j, 0 ≤ p j) (hp_sum : Summable p)
    {ε : ℝ} (hε : 0 < ε) : (pmfLevelCount p ε : ℝ) ≤ (∑' j, p j) / ε := by
  have hfin := pmfLevelCount_finite hp_sum hε
  rw [pmfLevelCount_apply, Set.ncard_eq_toFinset_card _ hfin, le_div_iff₀ hε]
  exact ((by simp [nsmul_eq_mul] : (hfin.toFinset.card : ℝ) * ε = ∑ _ ∈ hfin.toFinset, ε).trans_le
    (Finset.sum_le_sum fun j hj ↦ hfin.mem_toFinset.mp hj)).trans
    (hp_sum.sum_le_tsum _ fun j _ ↦ hp_nn j)

/-- Markov bound `(pmfLevelCount p ε : ℝ) ≤ 1 / ε` when `∑' j, p j = 1` and `0 < ε`. -/
lemma pmfLevelCount_le_one_div {p : ℕ → ℝ} (hp_nn : ∀ j, 0 ≤ p j) (hp_one : ∑' j, p j = 1)
    {ε : ℝ} (hε : 0 < ε) : (pmfLevelCount p ε : ℝ) ≤ 1 / ε :=
  hp_one ▸ pmfLevelCount_le_tsum_div hp_nn (summable_of_tsum_eq_one hp_one) hε

/-- Tail mass $\xi(\varepsilon) = \sum_{j : p(j) \le \varepsilon} p(j)$ of `p : ℕ → ℝ`. -/
@[expose] def pmfTailMass (p : ℕ → ℝ) (ε : ℝ) : ℝ := ∑' j : ℕ, if p j ≤ ε then p j else 0

/-- Explicit equational unfolding of `pmfTailMass`. -/
lemma pmfTailMass_def (p : ℕ → ℝ) (ε : ℝ) :
    pmfTailMass p ε = ∑' j : ℕ, if p j ≤ ε then p j else 0 := rfl

@[simp, grind =]
lemma pmfTailMass_apply (p : ℕ → ℝ) (ε : ℝ) :
    pmfTailMass p ε = ∑' j : ℕ, if p j ≤ ε then p j else 0 := rfl

private lemma summable_ite_le {p : ℕ → ℝ} (hp_nn : ∀ j, 0 ≤ p j) (hp_sum : Summable p)
    (P : ℕ → Prop) [DecidablePred P] : Summable fun j : ℕ ↦ if P j then p j else 0 :=
  hp_sum.of_nonneg_of_le (fun j ↦ by split_ifs <;> [exact hp_nn j; exact le_rfl])
    (fun j ↦ by split_ifs <;> [exact le_rfl; exact hp_nn j])

/-- Nonnegativity of `pmfTailMass` for pointwise nonnegative `p`. -/
lemma pmfTailMass_nonneg {p : ℕ → ℝ} (hp_nn : ∀ j, 0 ≤ p j) (ε : ℝ) : 0 ≤ pmfTailMass p ε :=
  tsum_nonneg fun j ↦ by split_ifs <;> [exact hp_nn j; exact le_rfl]

/-- `pmfTailMass p ε` is bounded above by `∑' j, p j`. -/
lemma pmfTailMass_le_tsum {p : ℕ → ℝ} (hp_nn : ∀ j, 0 ≤ p j) (hp_sum : Summable p) (ε : ℝ) :
    pmfTailMass p ε ≤ ∑' j, p j :=
  Summable.tsum_le_tsum (fun j ↦ by split_ifs <;> [exact le_rfl; exact hp_nn j])
    (summable_ite_le hp_nn hp_sum fun j ↦ p j ≤ ε) hp_sum

/-- `pmfTailMass p ε ≤ 1` for a probability mass function on `ℕ`. -/
lemma pmfTailMass_le_one {p : ℕ → ℝ} (hp_nn : ∀ j, 0 ≤ p j) (hp_one : ∑' j, p j = 1) (ε : ℝ) :
    pmfTailMass p ε ≤ 1 :=
  hp_one ▸ pmfTailMass_le_tsum hp_nn (summable_of_tsum_eq_one hp_one) ε

/-- Monotonicity of `pmfTailMass p` in the threshold `ε`. -/
lemma pmfTailMass_mono {p : ℕ → ℝ} (hp_nn : ∀ j, 0 ≤ p j) (hp_sum : Summable p)
    {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) : pmfTailMass p ε₁ ≤ pmfTailMass p ε₂ :=
  Summable.tsum_le_tsum (fun j ↦ by
      split_ifs with h₁ h₂ <;> first | exact le_rfl | exact hp_nn j | exact absurd (h₁.trans hε) h₂)
    (summable_ite_le hp_nn hp_sum fun j ↦ p j ≤ ε₁) (summable_ite_le hp_nn hp_sum fun j ↦ p j ≤ ε₂)

private lemma tsum_subtype_compl_eq_ite (S : Finset ℕ) (f : ℕ → ℝ) :
    (∑' x : ↑(↑S : Set ℕ)ᶜ, f ↑x) = ∑' j : ℕ, if j ∉ S then f j else 0 := by
  rw [tsum_subtype ((↑S : Set ℕ)ᶜ) f]; exact tsum_congr fun j ↦ by by_cases hj : j ∈ S <;> simp [hj]

/-- Right-continuity at zero: `pmfTailMass p ε → 0` as `ε → 0⁺`. -/
theorem tendsto_pmfTailMass_nhdsWithin_zero {p : ℕ → ℝ} (hp_nn : ∀ j, 0 ≤ p j)
    (hp_sum : Summable p) : Tendsto (pmfTailMass p) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]; intro η hη
  have htail_lim : Tendsto (fun N : ℕ ↦ ∑' j : ℕ, if N ≤ j then p j else 0) atTop (𝓝 0) := by
    have hsplit : ∀ N : ℕ, (∑' j : ℕ, if N ≤ j then p j else 0) =
        (∑' j, p j) - ∑ j ∈ Finset.range N, p j := fun N ↦ by
      linarith [show (∑ j ∈ Finset.range N, p j) + (∑' j : ℕ, if N ≤ j then p j else 0) =
        ∑' j, p j by
        rw [← hp_sum.sum_add_tsum_compl (s := Finset.range N), tsum_subtype_compl_eq_ite]
        congr 1; exact tsum_congr fun j ↦ by by_cases hj : N ≤ j <;> simp [hj, Finset.mem_range]]
    simp_rw [hsplit]
    simpa [sub_self] using (tendsto_const_nhds (x := ∑' j, p j)).sub hp_sum.hasSum.tendsto_sum_nat
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (htail_lim.eventually (gt_mem_nhds (half_pos hη)))
  let S : Finset ℕ := (Finset.range N).filter fun j ↦ 0 < p j
  obtain ⟨δ, hδ_pos, hδ_lt⟩ : ∃ δ > 0, ∀ j ∈ S, δ < p j := by
    by_cases hS : S.Nonempty
    · have hinf : 0 < S.inf' hS p :=
        (Finset.lt_inf'_iff hS).mpr fun j hj ↦ (Finset.mem_filter.mp hj).2
      exact ⟨(S.inf' hS p) / 2, half_pos hinf,
        fun j hj ↦ (half_lt_self hinf).trans_le (Finset.inf'_le p hj)⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hS; exact ⟨1, zero_lt_one, by simp [hS]⟩
  refine ⟨δ, hδ_pos, fun {ε} hε_pos hε_dist ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos] at hε_dist
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (pmfTailMass_nonneg hp_nn ε), pmfTailMass_apply]
  refine (Summable.tsum_le_tsum (fun j ↦ ?_) (summable_ite_le hp_nn hp_sum fun j ↦ p j ≤ ε)
    (summable_ite_le hp_nn hp_sum fun j ↦ N ≤ j)).trans_lt ((hN N le_rfl).trans (half_lt_self hη))
  by_cases hjN : N ≤ j
  · simp only [hjN, ↓reduceIte]; split_ifs <;> [exact le_rfl; exact hp_nn j]
  · simp only [hjN, ↓reduceIte]; rcases eq_or_lt_of_le (hp_nn j) with hp0 | hppos
    · simp [← hp0]
    · simp [not_le.mpr (hε_dist.trans (hδ_lt j
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (not_le.mp hjN), hppos⟩)))]

/-- Total-variation distance $\|p - q\|_{TV} = \sum_{j=0}^\infty |p(j) - q(j)|$. -/
@[expose] def pmfTvDist (p q : ℕ → ℝ) : ℝ := ∑' j : ℕ, |p j - q j|

/-- Explicit equational unfolding of `pmfTvDist`. -/
lemma pmfTvDist_def (p q : ℕ → ℝ) : pmfTvDist p q = ∑' j : ℕ, |p j - q j| := rfl

@[simp, grind =] lemma pmfTvDist_apply (p q : ℕ → ℝ) : pmfTvDist p q = ∑' j, |p j - q j| := rfl

/-- Nonnegativity of `pmfTvDist`. -/
lemma pmfTvDist_nonneg (p q : ℕ → ℝ) : 0 ≤ pmfTvDist p q := tsum_nonneg fun _ ↦ abs_nonneg _

/-- Symmetry of `pmfTvDist`. -/
lemma pmfTvDist_symm (p q : ℕ → ℝ) : pmfTvDist p q = pmfTvDist q p := by simp [abs_sub_comm]

/-- Summability of `j ↦ |p j - q j|` for summable `p` and `q`. -/
lemma summable_abs_sub {p q : ℕ → ℝ} (hp_sum : Summable p) (hq_sum : Summable q) :
    Summable fun j : ℕ ↦ |p j - q j| :=
  (hp_sum.abs.add hq_sum.abs).of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun j ↦ abs_sub (p j) (q j)

/-- Triangle inequality for `pmfTvDist`. -/
lemma pmfTvDist_triangle {p q r : ℕ → ℝ} (hpq : Summable fun j ↦ |p j - q j|)
    (hqr : Summable fun j ↦ |q j - r j|) : pmfTvDist p r ≤ pmfTvDist p q + pmfTvDist q r := by
  rw [pmfTvDist_apply, pmfTvDist_apply, pmfTvDist_apply, ← hpq.tsum_add hqr]
  exact Summable.tsum_le_tsum (fun j ↦ abs_sub_le (p j) (q j) (r j))
    ((hpq.add hqr).of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun j ↦ abs_sub_le (p j) (q j) (r j))
    (hpq.add hqr)

/-- Total-variation distance between two nonnegative sub-probability sequences is at most `2`. -/
lemma pmfTvDist_le_two {p q : ℕ → ℝ} (hp_nn : ∀ j, 0 ≤ p j) (hq_nn : ∀ j, 0 ≤ q j)
    (hp_sum : Summable p) (hq_sum : Summable q) (hp1 : ∑' j, p j ≤ 1) (hq1 : ∑' j, q j ≤ 1) :
    pmfTvDist p q ≤ 2 := by
  have h1 := (Summable.tsum_le_tsum (fun j ↦ (abs_sub _ _).trans_eq
    (by rw [abs_of_nonneg (hp_nn j), abs_of_nonneg (hq_nn j)]))
    (summable_abs_sub hp_sum hq_sum) (hp_sum.add hq_sum)).trans_eq (hp_sum.tsum_add hq_sum)
  rw [pmfTvDist_apply]; linarith

/-- Tail-cutoff total-variation bound on a finite truncation `S : Finset ℕ`. -/
lemma pmfTvDist_le_two_sum_add_two_tail {p q : ℕ → ℝ} (hp_nn : ∀ j, 0 ≤ p j) (hq_nn : ∀ j, 0 ≤ q j)
    (hp_sum : Summable p) (hq_sum : Summable q) (hp1 : ∑' j, p j = 1) (hq1 : ∑' j, q j ≤ 1)
    (S : Finset ℕ) :
    pmfTvDist p q ≤ 2 * ∑ j ∈ S, |p j - q j| + 2 * ∑' j, if j ∉ S then p j else 0 := by
  have habs := summable_abs_sub hp_sum hq_sum
  have hsplit_abs : pmfTvDist p q =
      (∑ j ∈ S, |p j - q j|) + ∑' j, if j ∉ S then |p j - q j| else 0 := by
    rw [pmfTvDist_apply, ← habs.sum_add_tsum_compl (s := S),
      tsum_subtype_compl_eq_ite S (fun j ↦ |p j - q j|)]
  have hsplit_p : 1 = (∑ j ∈ S, p j) + ∑' j, if j ∉ S then p j else 0 := by
    rw [← hp1, ← hp_sum.sum_add_tsum_compl (s := S), tsum_subtype_compl_eq_ite S p]
  have hsplit_q : ∑' j, q j = (∑ j ∈ S, q j) + ∑' j, if j ∉ S then q j else 0 := by
    rw [← hq_sum.sum_add_tsum_compl (s := S), tsum_subtype_compl_eq_ite S q]
  have hs_p := summable_ite_le hp_nn hp_sum fun j ↦ j ∉ S
  have hs_q := summable_ite_le hq_nn hq_sum fun j ↦ j ∉ S
  have htail_le : (∑' j, if j ∉ S then |p j - q j| else 0) ≤
      (∑' j, if j ∉ S then p j else 0) + ∑' j, if j ∉ S then q j else 0 := by
    rw [← hs_p.tsum_add hs_q]
    refine Summable.tsum_le_tsum (fun j ↦ ?_)
      (summable_ite_le (fun _ ↦ abs_nonneg _) habs fun j ↦ j ∉ S) (hs_p.add hs_q)
    by_cases hj : j ∈ S <;> simp only [hj, not_true_eq_false, not_false_eq_true, ↓reduceIte,
      add_zero, le_rfl]
    exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (hp_nn j), abs_of_nonneg (hq_nn j)])
  have hsub : (∑ j ∈ S, p j) - ∑ j ∈ S, q j ≤ ∑ j ∈ S, |p j - q j| := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_le_sum fun j _ ↦ le_abs_self _
  linarith

/-- Empirical PMF $\hat f_n(j) = \frac{1}{n} \sum_{i=1}^n \mathbf{1}(Y_i = j)$. -/
@[expose] def empiricalPmf {n : ℕ} (Y : Fin n → ℕ) (j : ℕ) : ℝ :=
  ((Finset.univ.filter fun i ↦ Y i = j).card : ℝ) / (n : ℝ)

/-- Explicit equational unfolding of `empiricalPmf`. -/
lemma empiricalPmf_def {n : ℕ} (Y : Fin n → ℕ) (j : ℕ) :
    empiricalPmf Y j = ((Finset.univ.filter fun i ↦ Y i = j).card : ℝ) / (n : ℝ) := rfl

@[simp, grind =]
lemma empiricalPmf_apply {n : ℕ} (Y : Fin n → ℕ) (j : ℕ) :
    empiricalPmf Y j = ((Finset.univ.filter fun i ↦ Y i = j).card : ℝ) / (n : ℝ) := rfl

/-- Nonnegativity of `empiricalPmf`. -/
lemma empiricalPmf_nonneg {n : ℕ} (Y : Fin n → ℕ) (j : ℕ) : 0 ≤ empiricalPmf Y j := by
  rw [empiricalPmf_apply]; positivity

/-- `empiricalPmf Y j ≤ 1` for every `j`. -/
lemma empiricalPmf_le_one {n : ℕ} (Y : Fin n → ℕ) (j : ℕ) : empiricalPmf Y j ≤ 1 := by
  rw [empiricalPmf_apply]; rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact (div_le_one (Nat.cast_pos.mpr hn)).mpr
      (Nat.cast_le.mpr ((Finset.card_filter_le _ _).trans (by simp)))

/-- Indicator-average formula for `empiricalPmf`. -/
lemma empiricalPmf_eq_avg_indicator {n : ℕ} (Y : Fin n → ℕ) (j : ℕ) :
    empiricalPmf Y j = (n : ℝ)⁻¹ * ∑ i : Fin n, if Y i = j then (1 : ℝ) else 0 := by
  rw [empiricalPmf_apply, Finset.sum_boole, div_eq_inv_mul, mul_comm]

/-- On `Finset.image Y Finset.univ`, `empiricalPmf Y` sums to `1` when `0 < n`. -/
lemma sum_empiricalPmf_image_eq_one {n : ℕ} (hn : 0 < n) (Y : Fin n → ℕ) :
    ∑ j ∈ Finset.image Y Finset.univ, empiricalPmf Y j = 1 := by
  simp_rw [empiricalPmf_apply, ← Finset.sum_div, ← Nat.cast_sum]
  rw [show ∑ j ∈ Finset.image Y Finset.univ, (Finset.univ.filter fun i ↦ Y i = j).card = n by
      simpa [Finset.card_univ] using (Finset.card_eq_sum_card_image Y Finset.univ).symm,
    div_self (Nat.cast_ne_zero.mpr hn.ne')]

/-- `empiricalPmf Y` vanishes outside `Finset.image Y Finset.univ`. -/
lemma empiricalPmf_eq_zero_of_notMem {n : ℕ} {Y : Fin n → ℕ} {j : ℕ}
    (hj : j ∉ Finset.image Y Finset.univ) : empiricalPmf Y j = 0 := by
  simp [empiricalPmf_apply, Finset.filter_eq_empty_iff.mpr fun i _ h ↦
    hj (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, h⟩)]

/-- Summability of `empiricalPmf Y`. -/
lemma summable_empiricalPmf {n : ℕ} (Y : Fin n → ℕ) : Summable (empiricalPmf Y) :=
  summable_of_ne_finset_zero fun _ hj ↦ empiricalPmf_eq_zero_of_notMem hj

/-- Total infinite sum of `empiricalPmf Y` equals `1` when `0 < n`. -/
lemma tsum_empiricalPmf_eq_one {n : ℕ} (hn : 0 < n) (Y : Fin n → ℕ) :
    ∑' j : ℕ, empiricalPmf Y j = 1 := by
  rw [tsum_eq_sum fun _ hj ↦ empiricalPmf_eq_zero_of_notMem hj, sum_empiricalPmf_image_eq_one hn Y]

/-- Weighted sum identity for `empiricalPmf`. -/
lemma sum_empiricalPmf_mul {n : ℕ} (Y : Fin n → ℕ) (g : ℕ → ℝ) :
    ∑ j ∈ Finset.image Y Finset.univ, empiricalPmf Y j * g j =
      (n : ℝ)⁻¹ * ∑ i : Fin n, g (Y i) := by
  simp_rw [empiricalPmf_apply, div_eq_inv_mul, mul_assoc, ← Finset.mul_sum]; congr 1
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
    (fun i _ ↦ Finset.mem_image_of_mem Y (Finset.mem_univ i)) (fun i ↦ g (Y i))]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2],
      Finset.sum_const, nsmul_eq_mul]

end DiscretePmf

/-! ### Elementary KL/Pinsker inequalities and empirical likelihood sandwich -/

section KlInequalities

/-- Gibbs' scalar inequality `x - y ≤ x * Real.log (x / y)` for `0 < x` and `0 < y`. -/
lemma mul_log_div_ge_sub {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x - y ≤ x * Real.log (x / y) := by
  have hlog := Real.log_le_sub_one_of_pos (div_pos hy hx); rw [Real.log_div hy.ne' hx.ne'] at hlog
  have hlog' : 1 - y / x ≤ Real.log (x / y) := by rw [Real.log_div hx.ne' hy.ne']; linarith
  exact (by field_simp [hx.ne'] : x - y = x * (1 - y / x)).trans_le
    (mul_le_mul_of_nonneg_left hlog' hx.le)

private lemma log_add_quad_nonpos_Ioc {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    Real.log t + (1 - t) + (1 - t) ^ 2 / 2 ≤ 0 := by
  let φ : ℝ → ℝ := fun s ↦ Real.log s + (1 - s) + (1 - s) ^ 2 / 2
  have hd_at : ∀ s : ℝ, 0 < s → HasDerivAt φ (s⁻¹ - 1 + 2 * (1 - s) ^ 1 * -1 / 2) s := fun s hs0 ↦
    ((Real.hasDerivAt_log hs0.ne').add ((hasDerivAt_id s).const_sub 1)).add
      (by simpa using (((hasDerivAt_id s).const_sub 1).pow 2).div_const 2)
  have hmono : MonotoneOn φ (Set.Ioc 0 1) := monotoneOn_of_deriv_nonneg (convex_Ioc 0 1)
    (((Real.continuousOn_log.mono fun _ hs ↦ (Set.mem_Ioc.mp hs).1.ne').add
      (continuous_const.sub continuous_id).continuousOn).add
      (((continuous_const.sub continuous_id).pow 2).div_const 2).continuousOn)
    (fun s hs ↦ by
      rw [interior_Ioc] at hs; exact (hd_at s hs.1).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ by
      rw [interior_Ioc] at hs; rw [(hd_at s hs.1).deriv,
        show s⁻¹ - 1 + 2 * (1 - s) ^ 1 * -1 / 2 = (1 - s) ^ 2 / s by field_simp [hs.1.ne']; ring]
      have := hs.1; positivity)
  simpa [φ] using hmono ⟨ht0, ht1⟩ ⟨zero_lt_one, le_rfl⟩ ht1

private lemma neg_log_sub_quad_nonneg_Ici {t : ℝ} (ht1 : 1 ≤ t) :
    0 ≤ -Real.log t + (t - 1) - (t - 1) ^ 2 / (2 * t) := by
  let ψ : ℝ → ℝ := fun s ↦ -Real.log s + (s - 1) - (s - 1) ^ 2 / (2 * s)
  have hd_at : ∀ s : ℝ, 0 < s →
      HasDerivAt ψ (-s⁻¹ + 1 - (2 * (s - 1) ^ 1 * 1 * (2 * s) - (s - 1) ^ 2 * 2) / (2 * s) ^ 2) s :=
    fun s hs0 ↦ ((Real.hasDerivAt_log hs0.ne').neg.add ((hasDerivAt_id s).sub_const 1)).sub
      ((((hasDerivAt_id s).sub_const 1).pow 2).div (by simpa using (hasDerivAt_id s).const_mul 2)
        (mul_ne_zero two_ne_zero hs0.ne'))
  have hmono : MonotoneOn ψ (Set.Ici 1) := monotoneOn_of_deriv_nonneg (convex_Ici 1)
    ((((Real.continuousOn_log.mono fun _ hs ↦ (zero_lt_one.trans_le hs).ne').neg).add
      (continuous_id.sub continuous_const).continuousOn).sub
      (((continuous_id.sub continuous_const).pow 2).continuousOn.div
        (continuous_const.mul continuous_id).continuousOn
        fun _ hs ↦ mul_ne_zero two_ne_zero (zero_lt_one.trans_le hs).ne'))
    (fun s hs ↦ by
      rw [interior_Ici] at hs
      exact (hd_at s (zero_lt_one.trans hs)).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ by
      rw [interior_Ici] at hs; have hs0 : 0 < s := zero_lt_one.trans hs
      rw [(hd_at s hs0).deriv, show -s⁻¹ + 1 - (2 * (s - 1) ^ 1 * 1 * (2 * s) - (s - 1) ^ 2 * 2) /
        (2 * s) ^ 2 = (s - 1) ^ 2 / (2 * s ^ 2) by field_simp [hs0.ne']; ring]; positivity)
  simpa [ψ] using hmono (le_rfl : (1 : ℝ) ≤ 1) ht1 ht1

/-- Quadratic-remainder refinement of Gibbs' inequality:
`x - y + (x - y) ^ 2 / (2 * max x y) ≤ x * Real.log (x / y)` for `0 < x` and `0 < y`. -/
lemma mul_log_div_ge_sub_add_sq {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x - y + (x - y) ^ 2 / (2 * max x y) ≤ x * Real.log (x / y) := by
  rw [show x * Real.log (x / y) = x * (-Real.log (y / x)) by
    rw [Real.log_div hx.ne' hy.ne', Real.log_div hy.ne' hx.ne']; ring]
  rcases le_total y x with hyx | hxy
  · have h1 := log_add_quad_nonpos_Ioc (div_pos hy hx) ((div_le_one hx).mpr hyx)
    rw [max_eq_left hyx, show x - y + (x - y) ^ 2 / (2 * x) =
      x * (1 - y / x + (1 - y / x) ^ 2 / 2) by field_simp [hx.ne']]
    exact mul_le_mul_of_nonneg_left (by linarith) hx.le
  · have h1 := neg_log_sub_quad_nonneg_Ici ((one_le_div hx).mpr hxy)
    rw [max_eq_right hxy, show x - y + (x - y) ^ 2 / (2 * y) =
      x * (1 - y / x + (y / x - 1) ^ 2 / (2 * (y / x))) by field_simp [hx.ne', hy.ne']; ring]
    exact mul_le_mul_of_nonneg_left (by linarith) hx.le

/-- Empirical likelihood sandwich (`\eqref{sand}`): if `G ∈ 𝒢` and `IsSPMLE 𝒢 f Y Ghat` with
strictly positive true mixture densities at `Y i`, then `Ghat` has strictly positive mixture
densities at `Y i` and achieves at least as large empirical expected log-density. -/
theorem empirical_logLik_le_of_isSPMLE {Θ 𝒴 : Type*} [MeasurableSpace Θ]
    {n : ℕ} {𝒢 : Set (Measure Θ)} {f : Θ → 𝒴 → ℝ} {Y : Fin n → 𝒴}
    {G Ghat : Measure Θ} (hG : G ∈ 𝒢) (hGhat : IsSPMLE 𝒢 f Y Ghat)
    (hposG : ∀ i : Fin n, 0 < mixtureDensity f G (Y i)) :
    (∀ i : Fin n, 0 < mixtureDensity f Ghat (Y i)) ∧
      (n : ℝ)⁻¹ * ∑ i : Fin n, Real.log (mixtureDensity f G (Y i)) ≤
        (n : ℝ)⁻¹ * ∑ i : Fin n, Real.log (mixtureDensity f Ghat (Y i)) := by
  have hpos_hat := forall_pos_of_pos_sampleLik hGhat.2.1
    ((sampleLik_pos hposG).trans_le (hGhat.2.2 G hG fun i ↦ (hposG i).le))
  refine ⟨hpos_hat, ?_⟩
  have hle := ((isSPMLE_iff_sampleLogLik hpos_hat).mp hGhat).2 G hG hposG
  simpa only [sampleLogLik_apply] using
    mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (Nat.cast_nonneg n))

/-- Discrete `ℕ`-indexed empirical likelihood sandwich in terms of `empiricalPmf Y`. -/
theorem sum_empiricalPmf_log_le_of_isSPMLE {Θ : Type*} [MeasurableSpace Θ]
    {n : ℕ} {𝒢 : Set (Measure Θ)} {f : Θ → ℕ → ℝ} {Y : Fin n → ℕ}
    {G Ghat : Measure Θ} (hG : G ∈ 𝒢) (hGhat : IsSPMLE 𝒢 f Y Ghat)
    (hposG : ∀ i : Fin n, 0 < mixtureDensity f G (Y i)) :
    ∑ j ∈ Finset.image Y Finset.univ, empiricalPmf Y j * Real.log (mixtureDensity f G j) ≤
      ∑ j ∈ Finset.image Y Finset.univ, empiricalPmf Y j * Real.log (mixtureDensity f Ghat j) := by
  rw [sum_empiricalPmf_mul, sum_empiricalPmf_mul]
  exact (empirical_logLik_le_of_isSPMLE hG hGhat hposG).2

/-- Unconditional convex-SPMLE KKT inequality: if `𝒢` is measure-convex, `G ∈ 𝒢`, and `Ghat` is
an SPMLE with strictly positive true mixture densities at `Y i`, then the empirical average of
`mixtureDensity f G / mixtureDensity f Ghat` is at most `1`. -/
theorem sum_empiricalPmf_mul_div_le_one_of_isSPMLE {Θ : Type*} [MeasurableSpace Θ] {n : ℕ}
    (hn : 0 < n) {𝒢 : Set (Measure Θ)} (h𝒢 : IsMeasureConvex 𝒢) {f : Θ → ℕ → ℝ} {Y : Fin n → ℕ}
    {G Ghat : Measure Θ} (hG : G ∈ 𝒢) (hGhat : IsSPMLE 𝒢 f Y Ghat)
    (hposG : ∀ i : Fin n, 0 < mixtureDensity f G (Y i))
    (hG_int : ∀ i : Fin n, Integrable (fun θ ↦ f θ (Y i)) G)
    (hGhat_int : ∀ i : Fin n, Integrable (fun θ ↦ f θ (Y i)) Ghat) :
    ∑ j ∈ Finset.image Y Finset.univ,
      empiricalPmf Y j * (mixtureDensity f G j / mixtureDensity f Ghat j) ≤ 1 := by
  have hpos_q := (empirical_logLik_le_of_isSPMLE hG hGhat hposG).1
  set p : ℕ → ℝ := mixtureDensity f G; set q : ℕ → ℝ := mixtureDensity f Ghat
  let φ : ℝ → ℝ := fun t ↦ ∑ i : Fin n, Real.log ((1 - t) * q (Y i) + t * p (Y i))
  have hφ_le : ∀ t ∈ Set.Ioo (0 : ℝ) 1, t⁻¹ * (φ t - φ 0) ≤ 0 := fun t ht ↦ by
    let Gt : Measure Θ := ENNReal.ofReal (1 - t) • Ghat + ENNReal.ofReal t • G
    have hGt : ∀ i, mixtureDensity f Gt (Y i) = (1 - t) * q (Y i) + t * p (Y i) :=
      fun i ↦ mixtureDensity_convex_comb ht.1.le ht.2.le (hGhat_int i) (hG_int i)
    have hmax := ((isSPMLE_iff_sampleLogLik hpos_q).mp hGhat).2 Gt
      (h𝒢.ofReal_convexComb_mem hGhat.1 hG ht.1.le ht.2.le) (fun i ↦ by
        rw [hGt i]; linarith [mul_pos (sub_pos.mpr ht.2) (hpos_q i), mul_pos ht.1 (hposG i)])
    have hφt : φ t = sampleLogLik f Y Gt := by simp only [φ, sampleLogLik_apply, hGt]
    have hφ0 : φ 0 = sampleLogLik f Y Ghat := by simp [φ, sampleLogLik_apply, q]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht.1.le) (by linarith)
  have hderiv : HasDerivAt φ (∑ i : Fin n, (p (Y i) - q (Y i)) / q (Y i)) 0 := by
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    have h1 : HasDerivAt (fun s : ℝ ↦ (1 - s) * q (Y i)) (-q (Y i)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_sub 1).mul_const (q (Y i))
    have h2 : HasDerivAt (fun s : ℝ ↦ s * p (Y i)) (p (Y i)) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const (p (Y i))
    have hlin : HasDerivAt (fun s : ℝ ↦ (1 - s) * q (Y i) + s * p (Y i)) (p (Y i) - q (Y i)) 0 := by
      simpa [sub_eq_add_neg, add_comm] using h1.fun_add h2
    simpa using hlin.log (by simpa using (hpos_q i).ne')
  have hderiv_le : ∑ i : Fin n, (p (Y i) - q (Y i)) / q (Y i) ≤ 0 :=
    le_of_tendsto (by simpa [smul_eq_mul, zero_add] using hderiv.tendsto_slope_zero_right)
      (Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) hφ_le)
  have hrewrite : ∑ i : Fin n, (p (Y i) - q (Y i)) / q (Y i) =
      (∑ i : Fin n, p (Y i) / q (Y i)) - (n : ℝ) := by
    simp [sub_div, fun i ↦ div_self (hpos_q i).ne', Finset.sum_sub_distrib]
  rw [sum_empiricalPmf_mul]; have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  exact (mul_le_mul_of_nonneg_left (by linarith : ∑ i : Fin n, p (Y i) / q (Y i) ≤ n)
    (inv_nonneg.mpr hn_pos.le)).trans_eq (inv_mul_cancel₀ hn_pos.ne')

private lemma hellinger_term_le_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (Real.sqrt a - Real.sqrt b) ^ 2 ≤ a + b := by
  rw [sub_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]; nlinarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b]

/-- Deterministic Hellinger-to-TV bound for a convex-class SPMLE: if `G ∈ 𝒢` and `Ghat` is an
SPMLE over a measure-convex class `𝒢` with `0 < mixtureDensity f G (Y i)` for all `i`, then
`pmfTvDist (mixtureDensity f G) (mixtureDensity f Ghat)` is bounded by `7` times the Hellinger
distance between `empiricalPmf Y` and `mixtureDensity f G`. -/
theorem pmfTvDist_le_seven_mul_sqrt_hellinger_of_isSPMLE {Θ : Type*} [MeasurableSpace Θ] {n : ℕ}
    (hn : 0 < n) {𝒢 : Set (Measure Θ)} (h𝒢 : IsMeasureConvex 𝒢) {f : Θ → ℕ → ℝ} {Y : Fin n → ℕ}
    {G Ghat : Measure Θ} (hG : G ∈ 𝒢) (hGhat : IsSPMLE 𝒢 f Y Ghat)
    (hposG : ∀ i : Fin n, 0 < mixtureDensity f G (Y i))
    (hG_int : ∀ i : Fin n, Integrable (fun θ ↦ f θ (Y i)) G)
    (hGhat_int : ∀ i : Fin n, Integrable (fun θ ↦ f θ (Y i)) Ghat)
    (hp_nn : ∀ j, 0 ≤ mixtureDensity f G j) (hp_sum : Summable (mixtureDensity f G))
    (hp1 : ∑' j, mixtureDensity f G j = 1) (hq_nn : ∀ j, 0 ≤ mixtureDensity f Ghat j)
    (hq_sum : Summable (mixtureDensity f Ghat)) (hq1 : ∑' j, mixtureDensity f Ghat j ≤ 1) :
    pmfTvDist (mixtureDensity f G) (mixtureDensity f Ghat) ≤ 7 * Real.sqrt
      (∑' j : ℕ, (Real.sqrt (empiricalPmf Y j) - Real.sqrt (mixtureDensity f G j)) ^ 2) := by
  set p : ℕ → ℝ := mixtureDensity f G; set q : ℕ → ℝ := mixtureDensity f Ghat
  let J : Finset ℕ := Finset.image Y Finset.univ
  let hterm : ℕ → ℝ := fun j ↦ (Real.sqrt (empiricalPmf Y j) - Real.sqrt (p j)) ^ 2
  set D : ℝ := ∑' j : ℕ, hterm j
  have hpos_qJ : ∀ j ∈ J, 0 < q j := fun j hj ↦ by
    rcases Finset.mem_image.mp hj with ⟨i, _, rfl⟩
    exact (empirical_logLik_le_of_isSPMLE hG hGhat hposG).1 i
  have hterm_le : ∀ j, hterm j ≤ empiricalPmf Y j + p j :=
    fun j ↦ hellinger_term_le_add (empiricalPmf_nonneg Y j) (hp_nn j)
  have hs_hterm : Summable hterm :=
    ((summable_empiricalPmf Y).add hp_sum).of_nonneg_of_le (fun _ ↦ sq_nonneg _) hterm_le
  have hD_nn : 0 ≤ D := tsum_nonneg fun _ ↦ sq_nonneg _
  have hD_le2 : D ≤ 2 :=
    (Summable.tsum_le_tsum hterm_le hs_hterm ((summable_empiricalPmf Y).add hp_sum)).trans_eq (by
      rw [(summable_empiricalPmf Y).tsum_add hp_sum, tsum_empiricalPmf_eq_one hn Y, hp1]; norm_num)
  have hD_eq : D = 2 - 2 * ∑ j ∈ J, Real.sqrt (empiricalPmf Y j * p j) := by
    let gc : ℕ → ℝ := fun j ↦ 2 * Real.sqrt (empiricalPmf Y j * p j)
    have hgc0 : ∀ j ∉ J, gc j = 0 := fun j hj ↦ by
      dsimp only [gc]; rw [empiricalPmf_eq_zero_of_notMem hj, zero_mul, Real.sqrt_zero, mul_zero]
    calc D = ∑' j, ((empiricalPmf Y j + p j) - gc j) := tsum_congr fun j ↦ by
          dsimp only [hterm, gc]; rw [sub_sq, Real.sq_sqrt (empiricalPmf_nonneg Y j),
            Real.sq_sqrt (hp_nn j), Real.sqrt_mul (empiricalPmf_nonneg Y j)]; ring
      _ = (∑' j, (empiricalPmf Y j + p j)) - ∑' j, gc j :=
          ((summable_empiricalPmf Y).add hp_sum).tsum_sub (summable_of_ne_finset_zero hgc0)
      _ = 2 - 2 * ∑ j ∈ J, Real.sqrt (empiricalPmf Y j * p j) := by
          rw [(summable_empiricalPmf Y).tsum_add hp_sum, tsum_empiricalPmf_eq_one hn Y, hp1,
            tsum_eq_sum hgc0, ← Finset.mul_sum]; norm_num
  have hkkt := sum_empiricalPmf_mul_div_le_one_of_isSPMLE hn h𝒢 hG hGhat hposG hG_int hGhat_int
  have hqJ_le : ∑ j ∈ J, q j ≤ 1 := (hq_sum.sum_le_tsum J fun k _ ↦ hq_nn k).trans hq1
  have hchi2 : ∑ j ∈ J, (Real.sqrt (empiricalPmf Y j * p j) - q j) ^ 2 / q j ≤ D := by
    have hident : ∑ j ∈ J, (Real.sqrt (empiricalPmf Y j * p j) - q j) ^ 2 / q j =
        (∑ j ∈ J, empiricalPmf Y j * (p j / q j)) -
          2 * (∑ j ∈ J, Real.sqrt (empiricalPmf Y j * p j)) + ∑ j ∈ J, q j := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [sub_sq, Real.sq_sqrt (mul_nonneg (empiricalPmf_nonneg Y j) (hp_nn j))]
      field_simp [(hpos_qJ j hj).ne']
    linarith
  have hcs1 : ∑ j ∈ J, |Real.sqrt (empiricalPmf Y j * p j) - q j| ≤ Real.sqrt D := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq J
      (fun j ↦ |Real.sqrt (empiricalPmf Y j * p j) - q j| / Real.sqrt (q j))
      (fun j ↦ Real.sqrt (q j))
    have hl : ∑ j ∈ J, (|Real.sqrt (empiricalPmf Y j * p j) - q j| / Real.sqrt (q j)) *
        Real.sqrt (q j) = ∑ j ∈ J, |Real.sqrt (empiricalPmf Y j * p j) - q j| :=
      Finset.sum_congr rfl fun j hj ↦ div_mul_cancel₀ _ (Real.sqrt_pos.mpr (hpos_qJ j hj)).ne'
    have hr1 : ∑ j ∈ J, (|Real.sqrt (empiricalPmf Y j * p j) - q j| / Real.sqrt (q j)) ^ 2 =
        ∑ j ∈ J, (Real.sqrt (empiricalPmf Y j * p j) - q j) ^ 2 / q j :=
      Finset.sum_congr rfl fun j hj ↦ by rw [div_pow, sq_abs, Real.sq_sqrt (hpos_qJ j hj).le]
    have hr2 : ∑ j ∈ J, Real.sqrt (q j) ^ 2 = ∑ j ∈ J, q j :=
      Finset.sum_congr rfl fun j hj ↦ Real.sq_sqrt (hpos_qJ j hj).le
    rw [hl, hr1, hr2] at hcs; rw [← Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
    refine Real.sqrt_le_sqrt (hcs.trans ((mul_le_of_le_one_right ?_ hqJ_le).trans hchi2))
    exact Finset.sum_nonneg fun j hj ↦ div_nonneg (sq_nonneg _) (hpos_qJ j hj).le
  have hcs2 : ∑ j ∈ J, |p j - Real.sqrt (empiricalPmf Y j * p j)| ≤ Real.sqrt D := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq J (fun j ↦ Real.sqrt (p j))
      (fun j ↦ |Real.sqrt (empiricalPmf Y j) - Real.sqrt (p j)|)
    have hl : ∑ j ∈ J, Real.sqrt (p j) * |Real.sqrt (empiricalPmf Y j) - Real.sqrt (p j)| =
        ∑ j ∈ J, |p j - Real.sqrt (empiricalPmf Y j * p j)| := Finset.sum_congr rfl fun j _ ↦ by
      rw [show Real.sqrt (p j) * |Real.sqrt (empiricalPmf Y j) - Real.sqrt (p j)| =
          |Real.sqrt (p j) * (Real.sqrt (empiricalPmf Y j) - Real.sqrt (p j))| by
          rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg (p j))],
        mul_sub, Real.mul_self_sqrt (hp_nn j), ← Real.sqrt_mul (hp_nn j), mul_comm (p j),
        abs_sub_comm]
    have hr1 : ∑ j ∈ J, Real.sqrt (p j) ^ 2 ≤ 1 := by
      rw [Finset.sum_congr rfl fun j _ ↦ Real.sq_sqrt (hp_nn j)]
      exact (hp_sum.sum_le_tsum J fun k _ ↦ hp_nn k).trans_eq hp1
    have hr2 : ∑ j ∈ J, |Real.sqrt (empiricalPmf Y j) - Real.sqrt (p j)| ^ 2 ≤ D := by
      simp_rw [sq_abs]; exact hs_hterm.sum_le_tsum J fun _ _ ↦ sq_nonneg _
    rw [hl] at hcs; rw [← Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
    exact Real.sqrt_le_sqrt (hcs.trans ((mul_le_mul hr1 hr2
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) zero_le_one).trans_eq (one_mul D)))
  have hsumJ : ∑ j ∈ J, |p j - q j| ≤ 2 * Real.sqrt D := by
    linarith [show ∑ j ∈ J, |p j - q j| ≤ (∑ j ∈ J, |p j - Real.sqrt (empiricalPmf Y j * p j)|) +
      ∑ j ∈ J, |Real.sqrt (empiricalPmf Y j * p j) - q j| by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun j _ ↦ abs_sub_le _ _ _]
  have htailJ : (∑' j : ℕ, if j ∉ J then p j else 0) ≤ D :=
    Summable.tsum_le_tsum (fun j ↦ by
      by_cases hj : j ∈ J
      · simp only [hj, not_true_eq_false, ↓reduceIte]; exact sq_nonneg _
      · simp only [hj, not_false_eq_true, ↓reduceIte, hterm]
        rw [empiricalPmf_eq_zero_of_notMem hj, Real.sqrt_zero, zero_sub, neg_sq,
          Real.sq_sqrt (hp_nn j)]) (summable_ite_le hp_nn hp_sum fun j ↦ j ∉ J) hs_hterm
  have htv := pmfTvDist_le_two_sum_add_two_tail hp_nn hq_nn hp_sum hq_sum hp1 hq1 J
  have hD_sqrt : 2 * D ≤ 3 * Real.sqrt D := by
    have hle : Real.sqrt D ≤ 3 / 2 := (Real.sqrt_le_left (by norm_num)).mpr (by linarith)
    nlinarith [Real.mul_self_sqrt hD_nn, Real.sqrt_nonneg D]
  linarith

end KlInequalities

/-! ### Section 4.3, Theorem 1: Total-variation consistency and sub-geometric rate -/

section TheoremOne

/-- Sub-geometric tail condition (`\eqref{ass:subgeom}`): discrete PMF `p` has hazard rate
bounded below by `ρ > 0`, i.e., `ρ * ∑' j, p (j + m) ≤ p m` for all `m : ℕ`. -/
@[expose] def HasSubgeometricTails (p : ℕ → ℝ) (ρ : ℝ) : Prop :=
  0 < ρ ∧ (∀ j, 0 ≤ p j) ∧ Summable p ∧ ∀ m : ℕ, ρ * (∑' j, p (j + m)) ≤ p m

/-- Explicit equational unfolding of `HasSubgeometricTails`. -/
lemma hasSubgeometricTails_def (p : ℕ → ℝ) (ρ : ℝ) : HasSubgeometricTails p ρ =
    (0 < ρ ∧ (∀ j, 0 ≤ p j) ∧ Summable p ∧ ∀ m : ℕ, ρ * (∑' j, p (j + m)) ≤ p m) := rfl

@[simp, grind =]
lemma hasSubgeometricTails_iff (p : ℕ → ℝ) (ρ : ℝ) : HasSubgeometricTails p ρ ↔
    0 < ρ ∧ (∀ j, 0 ≤ p j) ∧ Summable p ∧ ∀ m : ℕ, ρ * (∑' j, p (j + m)) ≤ p m := Iff.rfl

/-- Geometric tail decay under `HasSubgeometricTails`:
`∑' j, p (j + m) ≤ (1 - ρ) ^ m * (∑' j, p j)` for all `m : ℕ`. -/
lemma HasSubgeometricTails.tsum_add_le {p : ℕ → ℝ} {ρ : ℝ} (hsub : HasSubgeometricTails p ρ)
    (m : ℕ) : ∑' j, p (j + m) ≤ (1 - ρ) ^ m * (∑' j, p j) := by
  rcases hsub with ⟨hρ, hp_nn, hp_sum, hhaz⟩
  rcases eq_or_lt_of_le (tsum_nonneg hp_nn) with htot0 | htot_pos
  · have hp0 : ∀ j, p j = 0 := fun j ↦
      le_antisymm ((hp_sum.le_tsum j fun k _ ↦ hp_nn k).trans_eq htot0.symm) (hp_nn j)
    simp [hp0]
  · have hρ1 : ρ ≤ 1 := by
      have h0 := hhaz 0; simp only [add_zero] at h0; nlinarith [hp_sum.le_tsum 0 fun k _ ↦ hp_nn k]
    induction m with
    | zero => simp
    | succ m ih =>
      have hsplit : ∑' j, p (j + m) = p m + ∑' j, p (j + (m + 1)) := by
        simpa [Nat.add_assoc, Nat.add_comm 1 m] using
          ((summable_nat_add_iff m).mpr hp_sum).tsum_eq_zero_add
      exact (show ∑' j, p (j + (m + 1)) ≤ (1 - ρ) * ∑' j, p (j + m) by linarith [hhaz m]).trans
        ((mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hρ1)).trans_eq (by ring))

/-- Pointwise geometric decay `p m ≤ (1 - ρ) ^ m * (∑' j, p j)` under `HasSubgeometricTails`. -/
lemma HasSubgeometricTails.le_one_sub_pow {p : ℕ → ℝ} {ρ : ℝ} (hsub : HasSubgeometricTails p ρ)
    (m : ℕ) : p m ≤ (1 - ρ) ^ m * (∑' j, p j) := by
  simpa only [zero_add] using (((summable_nat_add_iff m).mpr hsub.2.2.1).le_tsum 0 fun _ _ ↦
    hsub.2.1 _).trans (hsub.tsum_add_le m)

/-- Logarithmic level-count bound under `HasSubgeometricTails` when `∑' j, p j = 1` and
`0 < ε ≤ 1`. -/
lemma HasSubgeometricTails.pmfLevelCount_le {p : ℕ → ℝ} {ρ : ℝ} (hsub : HasSubgeometricTails p ρ)
    (hp1 : ∑' j, p j = 1) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) : (pmfLevelCount p ε : ℝ) ≤
      (if ρ < 1 then 1 / (-Real.log (1 - ρ)) + 1 else 1) * (|Real.log ε| + 1) := by
  have hp_le : ∀ m : ℕ, p m ≤ (1 - ρ) ^ m := fun m ↦ by simpa [hp1] using hsub.le_one_sub_pow m
  have hρ1 : ρ ≤ 1 := by
    have h0 := hsub.2.2.2 0; simp only [add_zero, hp1, mul_one] at h0
    exact h0.trans ((hp_le 0).trans_eq (by simp))
  split_ifs with hρlt
  · have hden_pos := neg_pos.mpr (Real.log_neg (sub_pos.mpr hρlt) (by linarith [hsub.1]))
    let B : ℕ := Nat.floor (|Real.log ε| / (-Real.log (1 - ρ))) + 1
    have hsub_fin : {m : ℕ | ε ≤ p m} ⊆ Set.Iio B := fun m hm ↦ by
      rw [Set.mem_Iio]
      have hlog := Real.log_le_log hε0 (hm.trans (hp_le m)); rw [Real.log_pow] at hlog
      have hm_le : (m : ℝ) ≤ |Real.log ε| / (-Real.log (1 - ρ)) := by
        rw [abs_of_nonpos (Real.log_nonpos hε0.le hε1), le_div_iff₀ hden_pos]; nlinarith
      exact Nat.lt_of_le_of_lt (Nat.le_floor hm_le) (Nat.lt_succ_self _)
    have hcard : (pmfLevelCount p ε : ℝ) ≤ B := Nat.cast_le.mpr ((Set.ncard_le_ncard
      hsub_fin).trans_eq (by rw [← Finset.coe_range, Set.ncard_coe_finset, Finset.card_range]))
    have hB_le : (B : ℝ) ≤ |Real.log ε| / (-Real.log (1 - ρ)) + 1 := by
      dsimp only [B]; push_cast
      linarith [Nat.floor_le (div_nonneg (abs_nonneg (Real.log ε)) hden_pos.le)]
    exact (hcard.trans hB_le).trans (by
      rw [div_eq_mul_inv, one_div]; nlinarith [abs_nonneg (Real.log ε), inv_pos.mpr hden_pos])
  · have hρeq : ρ = 1 := le_antisymm hρ1 (not_lt.mp hρlt)
    have hsub_fin : {m : ℕ | ε ≤ p m} ⊆ ({0} : Set ℕ) := fun m hm ↦ by
      rw [Set.mem_singleton_iff]; by_contra hm0
      have hpm := hp_le m; rw [hρeq, sub_self, zero_pow hm0] at hpm; linarith [show ε ≤ p m from hm]
    rw [pmfLevelCount_apply]
    have hcard : (({m : ℕ | ε ≤ p m}).ncard : ℝ) ≤ 1 := (Nat.cast_le.mpr
      ((Set.ncard_le_ncard hsub_fin).trans_eq (Set.ncard_singleton 0))).trans_eq Nat.cast_one
    linarith [abs_nonneg (Real.log ε)]

/-- Linear tail-mass bound `pmfTailMass p ε ≤ (1 / ρ) * ε` under `HasSubgeometricTails` for
`0 < ε`. -/
lemma HasSubgeometricTails.pmfTailMass_le {p : ℕ → ℝ} {ρ : ℝ} (hsub : HasSubgeometricTails p ρ)
    {ε : ℝ} (hε : 0 < ε) : pmfTailMass p ε ≤ (1 / ρ) * ε := by
  classical
  rcases hsub with ⟨hρ, hp_nn, hp_sum, hhaz⟩; rw [pmfTailMass_apply]
  by_cases hex : ∃ j : ℕ, p j ≤ ε
  · let j₀ : ℕ := Nat.find hex
    have htail_eq : (∑' j : ℕ, if j₀ ≤ j then p j else 0) = ∑' k : ℕ, p (k + j₀) := by
      have h1 : (∑ j ∈ Finset.range j₀, p j) + (∑' j : ℕ, if j₀ ≤ j then p j else 0) =
          ∑' j, p j := by
        rw [← hp_sum.sum_add_tsum_compl (s := Finset.range j₀),
          tsum_subtype_compl_eq_ite (Finset.range j₀) p]
        congr 1; exact tsum_congr fun j ↦ by by_cases hj : j₀ ≤ j <;> simp [hj, Finset.mem_range]
      linarith [hp_sum.sum_add_tsum_nat_add j₀]
    calc (∑' j : ℕ, if p j ≤ ε then p j else 0)
        ≤ ∑' j : ℕ, if j₀ ≤ j then p j else 0 := Summable.tsum_le_tsum (fun j ↦ by
            by_cases hpj : p j ≤ ε
            · simp only [hpj, show j₀ ≤ j from Nat.find_min' hex hpj, ↓reduceIte, le_rfl]
            · simp only [hpj, ↓reduceIte]; split_ifs <;> [exact hp_nn j; exact le_rfl])
          (summable_ite_le hp_nn hp_sum fun j ↦ p j ≤ ε)
          (summable_ite_le hp_nn hp_sum fun j ↦ j₀ ≤ j)
      _ ≤ (1 / ρ) * p j₀ := by
        rw [htail_eq, one_div, inv_mul_eq_div, le_div_iff₀' hρ]; exact hhaz j₀
      _ ≤ (1 / ρ) * ε := mul_le_mul_of_nonneg_left (Nat.find_spec hex) (by positivity)
  · simp only [show ∀ j : ℕ, ¬ p j ≤ ε from fun j hj ↦ hex ⟨j, hj⟩, ↓reduceIte, tsum_zero]
    positivity

private lemma exp_one_lt_four : Real.exp 1 < 4 := by
  have hthird : (2 / 3 : ℝ) ≤ Real.exp (-(1 / 3 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 3 : ℝ))]
  have hm : Real.exp (1 / 3 : ℝ) * Real.exp (-(1 / 3 : ℝ)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hpow := pow_le_pow_left₀ (Real.exp_pos _).le
    (by nlinarith [Real.exp_pos (-(1 / 3 : ℝ))] : Real.exp (1 / 3 : ℝ) ≤ 3 / 2) 3
  rw [show Real.exp 1 = Real.exp (1 / 3 : ℝ) ^ 3 by rw [← Real.exp_nat_mul]; norm_num]; linarith

private lemma integrable_indicator_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℕ} (hX : Measurable X) (j : ℕ) :
    Integrable (fun ω ↦ if X ω = j then (1 : ℝ) else 0) P :=
  Integrable.of_bound (Measurable.ite (hX (measurableSet_singleton j))
    measurable_const measurable_const).aestronglyMeasurable 1
    (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; split_ifs <;> simp)

private lemma integral_indicator_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℕ} (hX : Measurable X) (j : ℕ) :
    ∫ ω, (if X ω = j then (1 : ℝ) else 0) ∂P = P.real {ω | X ω = j} := by
  have heq : (fun ω ↦ if X ω = j then (1 : ℝ) else 0) = (X ⁻¹' {j}).indicator (fun _ ↦ 1) := by
    ext ω; by_cases h : X ω = j <;> simp [h]
  rw [heq, integral_indicator (hX (measurableSet_singleton j)), setIntegral_const, smul_eq_mul,
    mul_one]; rfl

/-- Second moment bound for `empiricalPmf (fun i : Fin n ↦ Y i ω) j` under i.i.d. `Y`. -/
lemma integral_empiricalPmf_sub_sq_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℕ → Ω → ℕ} (hY_meas : ∀ k, Measurable (Y k))
    (hY_ind : iIndepFun Y P) {p : ℕ → ℝ} (hY_law : ∀ k j, P.real {ω | Y k ω = j} = p j)
    {n : ℕ} (hn : 0 < n) (j : ℕ) :
    ∫ ω, (empiricalPmf (fun i : Fin n ↦ Y i ω) j - p j) ^ 2 ∂P ≤ p j * (1 - p j) / (n : ℝ) := by
  let Z : Fin n → Ω → ℝ := fun i ω ↦ (if Y i ω = j then (1 : ℝ) else 0) - p j
  have hZ_meas : ∀ i, Measurable (Z i) := fun i ↦
    (Measurable.ite ((hY_meas i) (measurableSet_singleton j)) measurable_const measurable_const).sub
      measurable_const
  have hZ_bd : ∀ i ω, |Z i ω| ≤ 1 + |p j| := fun i ω ↦ by
    dsimp only [Z]; split_ifs
    · exact (abs_sub _ _).trans (by simp)
    · simp only [zero_sub, abs_neg]; linarith
  have h_ind_meas := fun i : Fin n ↦ integrable_indicator_eq (P := P) (hY_meas i) j
  have h_ind_int := fun i : Fin n ↦ (integral_indicator_eq (hY_meas i) j).trans (hY_law i j)
  have hZ_mean : ∀ i, ∫ ω, Z i ω ∂P = 0 := fun i ↦ by
    dsimp only [Z]; rw [integral_sub (h_ind_meas i) (integrable_const _), h_ind_int i,
      integral_const, probReal_univ, one_smul, sub_self]
  have hZ_ind : iIndepFun Z P :=
    (hY_ind.comp (fun (_ : ℕ) (y : ℕ) ↦ (if y = j then (1 : ℝ) else 0) - p j)
      (fun _ ↦ (Measurable.ite (measurableSet_singleton j) measurable_const measurable_const).sub
        measurable_const)).precomp Fin.val_injective
  have hZ_sq_int : ∀ i, ∫ ω, (Z i ω) ^ 2 ∂P = p j * (1 - p j) := fun i ↦ by
    rw [show (fun ω ↦ (Z i ω) ^ 2) = fun ω ↦ (1 - 2 * p j) * (if Y i ω = j then (1 : ℝ) else 0) +
        (p j) ^ 2 from by ext ω; dsimp only [Z]; split_ifs <;> ring,
      integral_add ((h_ind_meas i).const_mul _) (integrable_const _),
      integral_const_mul, h_ind_int i, integral_const, probReal_univ, one_smul]; ring
  have hdiff_eq : (fun ω ↦ (empiricalPmf (fun i : Fin n ↦ Y i ω) j - p j) ^ 2) =
      fun ω ↦ ((n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, ∑ k : Fin n, Z i ω * Z k ω := by
    ext ω; have havg : empiricalPmf (fun i : Fin n ↦ Y i ω) j - p j = (n : ℝ)⁻¹ * ∑ i, Z i ω := by
      rw [empiricalPmf_eq_avg_indicator]
      have h1 : (n : ℝ)⁻¹ * ∑ _ : Fin n, p j = p j := by
        simp [mul_comm, mul_inv_cancel_right₀ (Nat.cast_ne_zero.mpr hn.ne') (p j)]
      dsimp only [Z]; rw [Finset.sum_sub_distrib, mul_sub, h1]
    rw [havg, mul_pow, inv_pow, sq (∑ i : Fin n, Z i ω), Finset.sum_mul_sum]
  have hint_prod : ∀ i k : Fin n, Integrable (fun ω ↦ Z i ω * Z k ω) P := fun i k ↦
    Integrable.of_bound ((hZ_meas i).mul (hZ_meas k)).aestronglyMeasurable ((1 + |p j|) ^ 2)
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, sq]
        exact mul_le_mul (hZ_bd i ω) (hZ_bd k ω) (abs_nonneg _) (by positivity))
  rw [hdiff_eq, integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun k _ ↦ hint_prod i k]
  have hcross : ∀ i : Fin n, ∫ ω, ∑ k : Fin n, Z i ω * Z k ω ∂P = p j * (1 - p j) := fun i ↦ by
    rw [integral_finsetSum Finset.univ fun k _ ↦ hint_prod i k, Finset.sum_eq_single i
      (fun k _ hki ↦ by rw [(hZ_ind.indepFun hki.symm).integral_fun_mul_eq_mul_integral
        (hZ_meas i).aestronglyMeasurable (hZ_meas k).aestronglyMeasurable, hZ_mean i, zero_mul])
      (fun hi ↦ False.elim (hi (Finset.mem_univ i)))]; simpa [sq] using hZ_sq_int i
  simp_rw [hcross, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact (by field_simp [Nat.cast_ne_zero.mpr hn.ne'] :
    ((n : ℝ) ^ 2)⁻¹ * ((n : ℝ) * (p j * (1 - p j))) = p j * (1 - p j) / (n : ℝ)).le

private lemma measurable_empiricalPmf {Ω : Type*} [MeasurableSpace Ω] {Y : ℕ → Ω → ℕ}
    (hY_meas : ∀ k, Measurable (Y k)) (n j : ℕ) :
    Measurable fun ω ↦ empiricalPmf (fun i : Fin n ↦ Y i ω) j := by
  simp_rw [empiricalPmf_eq_avg_indicator]
  exact measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
    Measurable.ite ((hY_meas i.val) (measurableSet_singleton j)) measurable_const measurable_const)

private lemma integrable_empiricalPmf_sub_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℕ → Ω → ℕ} (hY_meas : ∀ k, Measurable (Y k))
    {p : ℕ → ℝ} (hp_nn : ∀ j, 0 ≤ p j) (n j : ℕ) :
    Integrable (fun ω ↦ (empiricalPmf (fun i : Fin n ↦ Y i ω) j - p j) ^ 2) P :=
  Integrable.of_bound
    (((measurable_empiricalPmf hY_meas n j).sub measurable_const).pow_const 2).aestronglyMeasurable
    ((1 + p j) ^ 2) (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_sq]
      have hpm : |empiricalPmf (fun i : Fin n ↦ Y i ω) j - p j| ≤ 1 + p j :=
        (abs_sub _ _).trans (by
          rw [abs_of_nonneg (empiricalPmf_nonneg _ _), abs_of_nonneg (hp_nn j)]
          linarith [empiricalPmf_le_one (fun i : Fin n ↦ Y i ω) j])
      exact sq_le_sq' (by linarith [(abs_le.mp hpm).1]) (abs_le.mp hpm).2)

/-- Deterministic finite-sample TV bound on the good concentration event for an SPMLE `Ghat`. -/
lemma deterministic_tv_bound_of_isSPMLE {Θ : Type*} [MeasurableSpace Θ] {n : ℕ} (hn : 0 < n)
    {𝒢 : Set (Measure Θ)} {f : Θ → ℕ → ℝ} {Y : Fin n → ℕ} {G Ghat : Measure Θ} (hG : G ∈ 𝒢)
    (hGhat : IsSPMLE 𝒢 f Y Ghat) (hp_nn : ∀ j, 0 ≤ mixtureDensity f G j)
    (hp_sum : Summable (mixtureDensity f G)) (hp1 : ∑' j, mixtureDensity f G j = 1)
    (hq_nn : ∀ j, 0 ≤ mixtureDensity f Ghat j) (hq_sum : Summable (mixtureDensity f Ghat))
    (hq1 : ∑' j, mixtureDensity f Ghat j ≤ 1) {τ α ε κ η₁ η₂ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (hα0 : 0 < α) (hε0 : 0 < ε) (hη₂_lt : η₂ < ε ^ 2)
    (h1 : ∀ i : Fin n, τ < mixtureDensity f G (Y i))
    (h2 : (n : ℝ)⁻¹ * ∑ i : Fin n, (if mixtureDensity f G (Y i) ≤ α then (1 : ℝ) else 0) ≤ κ)
    (h3 : ∑ j ∈ (pmfLevelCount_finite hp_sum hα0).toFinset,
      (empiricalPmf Y j - mixtureDensity f G j) ^ 2 / mixtureDensity f G j ≤ η₁)
    (h4 : ∑ j ∈ (pmfLevelCount_finite hp_sum hε0).toFinset,
      (empiricalPmf Y j - mixtureDensity f G j) ^ 2 ≤ η₂) :
    pmfTvDist (mixtureDensity f G) (mixtureDensity f Ghat) ≤
      2 * Real.sqrt ((pmfLevelCount (mixtureDensity f G) ε : ℝ) * η₂) +
        2 * Real.sqrt (2 * (pmfLevelCount (mixtureDensity f G) ε : ℝ) *
          (pmfTailMass (mixtureDensity f G) α + η₁ + κ * Real.log (1 / τ))) +
        2 * pmfTailMass (mixtureDensity f G) ε := by
  have hposG : ∀ i : Fin n, 0 < mixtureDensity f G (Y i) := fun i ↦ hτ0.trans (h1 i)
  have hsand := empirical_logLik_le_of_isSPMLE hG hGhat hposG
  have hlog_sub := sum_empiricalPmf_log_le_of_isSPMLE hG hGhat hposG
  set p : ℕ → ℝ := mixtureDensity f G; set q : ℕ → ℝ := mixtureDensity f Ghat
  let J : Finset ℕ := Finset.image Y Finset.univ
  let Sα := (pmfLevelCount_finite hp_sum hα0).toFinset
  let Sε := (pmfLevelCount_finite hp_sum hε0).toFinset
  have hemp_posJ : ∀ j ∈ J, 0 < empiricalPmf Y j := fun j hj ↦ by
    rcases Finset.mem_image.mp hj with ⟨i, _, rfl⟩
    rw [empiricalPmf_apply]; exact div_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩)) (Nat.cast_pos.mpr hn)
  have hq_posJ : ∀ j ∈ J, 0 < q j := fun j hj ↦ by
    rcases Finset.mem_image.mp hj with ⟨i, _, rfl⟩; exact hsand.1 i
  have hp_gtτ : ∀ j ∈ J, τ < p j := fun j hj ↦ by
    rcases Finset.mem_image.mp hj with ⟨i, _, rfl⟩; exact h1 i
  have hkl_le : ∑ j ∈ J, empiricalPmf Y j * Real.log (empiricalPmf Y j / q j) ≤
      ∑ j ∈ J, empiricalPmf Y j * Real.log (empiricalPmf Y j / p j) := by
    have heq1 : ∀ r : ℕ → ℝ, (∀ j ∈ J, 0 < r j) → ∑ j ∈ J, empiricalPmf Y j *
        Real.log (empiricalPmf Y j / r j) = (∑ j ∈ J, empiricalPmf Y j *
        Real.log (empiricalPmf Y j)) - ∑ j ∈ J, empiricalPmf Y j * Real.log (r j) := fun r hr ↦ by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j hj ↦ by
        rw [Real.log_div (hemp_posJ j hj).ne' (hr j hj).ne', mul_sub]
    rw [heq1 q hq_posJ, heq1 p fun j hj ↦ hτ0.trans (hp_gtτ j hj)]; linarith
  have hSε_sub_J : Sε ⊆ J := fun j hj ↦ by
    by_contra hjJ; have hpj_ge : ε ≤ p j := (Set.Finite.mem_toFinset _).mp hj
    have ht := (Finset.single_le_sum (fun k _ ↦ sq_nonneg _) hj).trans h4
    rw [empiricalPmf_eq_zero_of_notMem hjJ, zero_sub, neg_sq] at ht; nlinarith
  have hkl_lower : (1 / 2 : ℝ) * ∑ j ∈ Sε, (empiricalPmf Y j - q j) ^ 2 ≤
      ∑ j ∈ J, empiricalPmf Y j * Real.log (empiricalPmf Y j / q j) := by
    have hsum_J := Finset.sum_le_sum fun j hj ↦ by
      have hmax1 : max (empiricalPmf Y j) (q j) ≤ 1 :=
        max_le (empiricalPmf_le_one Y j) ((hq_sum.le_tsum j fun k _ ↦ hq_nn k).trans hq1)
      have hmax_pos : 0 < max (empiricalPmf Y j) (q j) :=
        (hemp_posJ j hj).trans_le (le_max_left _ _)
      exact (add_le_add le_rfl (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
        (by linarith : 2 * max (empiricalPmf Y j) (q j) ≤ 2))).trans
        (mul_log_div_ge_sub_add_sq (hemp_posJ j hj) (hq_posJ j hj))
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
      sum_empiricalPmf_image_eq_one hn Y] at hsum_J
    have hqJ_le : ∑ j ∈ J, q j ≤ 1 := (hq_sum.sum_le_tsum J fun k _ ↦ hq_nn k).trans hq1
    have hsub_Sε := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun j ↦ (empiricalPmf Y j - q j) ^ 2 / 2) hSε_sub_J fun _ _ _ ↦ by positivity
    rw [← Finset.sum_div, div_eq_inv_mul, ← one_div] at hsub_Sε; linarith
  have hkl_upper : ∑ j ∈ J, empiricalPmf Y j * Real.log (empiricalPmf Y j / p j) ≤
      pmfTailMass p α + η₁ + κ * Real.log (1 / τ) := by
    rw [← Finset.sum_filter_add_sum_filter_not J (fun j ↦ α < p j)]
    have hlo : ∑ j ∈ J.filter (fun j ↦ ¬ α < p j),
        empiricalPmf Y j * Real.log (empiricalPmf Y j / p j) ≤ κ * Real.log (1 / τ) := by
      have hsum_lo : ∑ j ∈ J.filter (fun j ↦ ¬ α < p j), empiricalPmf Y j ≤ κ := by
        rw [Finset.sum_filter,
          ← sum_empiricalPmf_mul Y (fun j ↦ if p j ≤ α then (1 : ℝ) else 0)] at *
        exact (Finset.sum_congr rfl fun j _ ↦ by by_cases hpj : α < p j <;> simp [hpj]).trans_le h2
      refine ((Finset.sum_le_sum fun j hj ↦
          mul_le_mul_of_nonneg_left ?_ (empiricalPmf_nonneg _ _)).trans_eq
        (Finset.sum_mul _ _ _).symm).trans (mul_le_mul_of_nonneg_right hsum_lo
          (Real.log_nonneg ((one_le_div hτ0).mpr hτ1)))
      have hjJ := (Finset.mem_filter.mp hj).1
      refine Real.log_le_log (div_pos (hemp_posJ j hjJ) (hτ0.trans (hp_gtτ j hjJ))) ?_
      rw [div_le_div_iff₀ (hτ0.trans (hp_gtτ j hjJ)) hτ0, one_mul]
      exact (mul_le_mul_of_nonneg_right (empiricalPmf_le_one Y j) hτ0.le).trans
        (by simpa using (hp_gtτ j hjJ).le)
    let Jhi : Finset ℕ := J.filter (fun j ↦ α < p j)
    have hhi : ∑ j ∈ Jhi, empiricalPmf Y j * Real.log (empiricalPmf Y j / p j) ≤
        pmfTailMass p α + η₁ := by
      have hemp_le1 : ∑ j ∈ Jhi, empiricalPmf Y j ≤ 1 :=
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ ↦ empiricalPmf_nonneg Y _).trans_eq (sum_empiricalPmf_image_eq_one hn Y)
      have hcomp_p : 1 - ∑ j ∈ Jhi, p j = ∑' j : ℕ, if j ∉ Jhi then p j else 0 := by
        linarith [show (∑ j ∈ Jhi, p j) + (∑' j : ℕ, if j ∉ Jhi then p j else 0) = 1 by
          rw [← hp1, ← hp_sum.sum_add_tsum_compl (s := Jhi), tsum_subtype_compl_eq_ite Jhi p]]
      let gd : ℕ → ℝ := fun j ↦ if j ∈ Sα \ Jhi then (empiricalPmf Y j - p j) ^ 2 / p j else 0
      have hs_gd : Summable gd :=
        summable_of_ne_finset_zero (s := Sα \ Jhi) fun j hj ↦ by simp only [gd, hj, ↓reduceIte]
      have hg0 : ∀ j, 0 ≤ gd j := fun j ↦ by
        dsimp only [gd]; split_ifs with h
        · exact div_nonneg (sq_nonneg _)
            (hα0.trans_le ((Set.Finite.mem_toFinset _).mp (Finset.mem_sdiff.mp h).1)).le
        · exact le_rfl
      have hsplit_notJhi : (∑' j : ℕ, if j ∉ Jhi then p j else 0) ≤
          pmfTailMass p α + ∑ j ∈ Sα \ Jhi, (empiricalPmf Y j - p j) ^ 2 / p j := by
        have hfs : (∑ j ∈ Sα \ Jhi, (empiricalPmf Y j - p j) ^ 2 / p j) = ∑' j, gd j := by
          rw [tsum_eq_sum (s := Sα \ Jhi) fun j hj ↦ by simp only [gd, hj, ↓reduceIte]]
          exact Finset.sum_congr rfl fun j hj ↦ by simp only [gd, hj, ↓reduceIte]
        rw [pmfTailMass_apply, hfs, ← (summable_ite_le hp_nn hp_sum fun j ↦ p j ≤ α).tsum_add hs_gd]
        refine Summable.tsum_le_tsum (fun j ↦ ?_) (summable_ite_le hp_nn hp_sum fun j ↦ j ∉ Jhi)
          ((summable_ite_le hp_nn hp_sum fun j ↦ p j ≤ α).add hs_gd)
        by_cases hjJ : j ∈ Jhi
        · simp only [hjJ, not_true_eq_false, ↓reduceIte]
          have hite0 : 0 ≤ (if p j ≤ α then p j else 0) := by split_ifs <;> [exact hp_nn j; rfl]
          linarith [hg0 j]
        · simp only [hjJ, not_false_eq_true, ↓reduceIte]; by_cases hpj : p j ≤ α
          · simp only [hpj, ↓reduceIte]; linarith [hg0 j]
          · have hj_diff : j ∈ Sα \ Jhi := Finset.mem_sdiff.mpr
              ⟨(Set.Finite.mem_toFinset _).mpr (not_le.mp hpj).le, hjJ⟩
            have hemp0 : empiricalPmf Y j = 0 := empiricalPmf_eq_zero_of_notMem fun hm ↦
              hjJ (Finset.mem_filter.mpr ⟨hm, not_le.mp hpj⟩)
            have hgv : gd j = p j := by
              simp only [gd, hj_diff, ↓reduceIte, hemp0, zero_sub, neg_sq]
              field_simp [(hα0.trans (not_le.mp hpj)).ne']
            simp only [hpj, ↓reduceIte, zero_add, hgv, le_rfl]
      have hquad : (∑ j ∈ Jhi, (empiricalPmf Y j - p j) ^ 2 / p j) +
          (∑ j ∈ Sα \ Jhi, (empiricalPmf Y j - p j) ^ 2 / p j) ≤ η₁ := by
        linarith [Finset.sum_sdiff (f := fun j ↦ (empiricalPmf Y j - p j) ^ 2 / p j)
          (fun j hj ↦ (Set.Finite.mem_toFinset _).mpr (Finset.mem_filter.mp hj).2.le : Jhi ⊆ Sα)]
      have hstep : ∑ j ∈ Jhi, empiricalPmf Y j * Real.log (empiricalPmf Y j / p j) ≤
          (∑ j ∈ Jhi, empiricalPmf Y j) - (∑ j ∈ Jhi, p j) +
            ∑ j ∈ Jhi, (empiricalPmf Y j - p j) ^ 2 / p j := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hpj_pos := hα0.trans (Finset.mem_filter.mp hj).2
        have hemp_pos := hemp_posJ j (Finset.mem_filter.mp hj).1
        exact (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hemp_pos hpj_pos))
          hemp_pos.le).trans_eq (by field_simp [hpj_pos.ne']; ring)
      linarith
    linarith
  have hSε_card : (Sε.card : ℝ) = (pmfLevelCount p ε : ℝ) := by
    simp only [Sε, pmfLevelCount_apply,
      Set.ncard_eq_toFinset_card _ (pmfLevelCount_finite hp_sum hε0)]
  have hcs_gen : ∀ (r : ℕ → ℝ) (B2 : ℝ), ∑ j ∈ Sε, (empiricalPmf Y j - r j) ^ 2 ≤ B2 →
      ∑ j ∈ Sε, |r j - empiricalPmf Y j| ≤ Real.sqrt ((pmfLevelCount p ε : ℝ) * B2) := by
    intro r B2 hB2
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Sε (fun _ ↦ (1 : ℝ))
      (fun j ↦ |empiricalPmf Y j - r j|)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, sq_abs] at hcs
    rw [← Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
    refine Real.sqrt_le_sqrt ?_; simp_rw [abs_sub_comm (r _)]
    exact hcs.trans (by rw [hSε_card]; exact mul_le_mul_of_nonneg_left hB2 (Nat.cast_nonneg _))
  have hcs1 := hcs_gen p η₂ h4
  have hcs2 : ∑ j ∈ Sε, |empiricalPmf Y j - q j| ≤
      Real.sqrt (2 * (pmfLevelCount p ε : ℝ) * (pmfTailMass p α + η₁ + κ * Real.log (1 / τ))) := by
    have h := hcs_gen q (2 * (pmfTailMass p α + η₁ + κ * Real.log (1 / τ))) (by linarith)
    simp_rw [abs_sub_comm (q _)] at h; convert h using 2; ring
  have htri_Sε : ∑ j ∈ Sε, |p j - q j| ≤ (∑ j ∈ Sε, |p j - empiricalPmf Y j|) +
      ∑ j ∈ Sε, |empiricalPmf Y j - q j| := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun j _ ↦ abs_sub_le _ _ _
  have htail_Sε : (∑' j : ℕ, if j ∉ Sε then p j else 0) ≤ pmfTailMass p ε := by
    rw [pmfTailMass_apply]
    refine Summable.tsum_le_tsum (fun j ↦ ?_) (summable_ite_le hp_nn hp_sum fun j ↦ j ∉ Sε)
      (summable_ite_le hp_nn hp_sum fun j ↦ p j ≤ ε)
    by_cases hj : j ∈ Sε
    · simp only [hj, not_true_eq_false, ↓reduceIte]; split_ifs <;> [exact hp_nn j; exact le_rfl]
    · simp [hj, (not_le.mp fun (hge : ε ≤ p j) ↦ hj ((Set.Finite.mem_toFinset _).mpr hge)).le]
  linarith [pmfTvDist_le_two_sum_add_two_tail hp_nn hq_nn hp_sum hq_sum hp1 hq1 Sε]

private lemma probReal_comp_le_pmfTailMass {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℕ} {p : ℕ → ℝ} (hp_nn : ∀ j, 0 ≤ p j) (hp_sum : Summable p)
    (hX_law : ∀ j, P.real {ω | X ω = j} = p j) (t : ℝ) :
    P.real {ω | p (X ω) ≤ t} ≤ pmfTailMass p t := by
  let S : Set ℕ := {j : ℕ | p j ≤ t}
  have h_enn : P {ω | p (X ω) ≤ t} ≤ ENNReal.ofReal (pmfTailMass p t) := by
    rw [show {ω | p (X ω) ≤ t} = ⋃ j : S, {ω | X ω = j.1} from by ext ω; simp [S],
      pmfTailMass_apply,
      ENNReal.ofReal_tsum_of_nonneg (fun j ↦ by split_ifs <;> [exact hp_nn j; rfl])
        (summable_ite_le hp_nn hp_sum fun j ↦ p j ≤ t)]
    exact (measure_iUnion_le _).trans ((tsum_congr fun j ↦ by
      have hj : (if p j.1 ≤ t then p j.1 else 0) = p j.1 := ite_eq_left_iff.mpr fun h ↦ absurd j.2 h
      rw [hj, ← hX_law j.1, Measure.real, ENNReal.ofReal_toReal (measure_ne_top P _)]).trans_le
      (tsum_comp_le_tsum_of_injective Subtype.val_injective _))
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h_enn).trans_eq
    (ENNReal.toReal_ofReal (pmfTailMass_nonneg hp_nn t))

private lemma probReal_lt_le_integral_div {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {g : Ω → ℝ} (hg0 : ∀ ω, 0 ≤ g ω) (hg : Integrable g P)
    {c : ℝ} (hc : 0 < c) : P.real {ω | c < g ω} ≤ (∫ ω, g ω ∂P) / c :=
  (le_div_iff₀ hc).mpr (mul_comm c _ ▸ (mul_le_mul_of_nonneg_left
    (measureReal_mono (Set.ofPred_subset_ofPred.mpr fun _ ↦ le_of_lt)) hc.le).trans
    (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hg0) hg c))

/-- Finite-sample deviation probability bound for `pmfTvDist` of a discrete SPMLE under i.i.d.
observations `Y : ℕ → Ω → ℕ`. -/
theorem probReal_pmfTvDist_gt_le {Θ Ω : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) {𝒢 : Set (Measure Θ)}
    {f : Θ → ℕ → ℝ} {Y : ℕ → Ω → ℕ} (hY_meas : ∀ k, Measurable (Y k)) (hY_ind : iIndepFun Y P)
    {G : Measure Θ} (hG : G ∈ 𝒢) (hp_nn : ∀ j, 0 ≤ mixtureDensity f G j)
    (hp_sum : Summable (mixtureDensity f G)) (hp1 : ∑' j, mixtureDensity f G j = 1)
    (hY_law : ∀ k j, P.real {ω | Y k ω = j} = mixtureDensity f G j) {Ghat : ℕ → Ω → Measure Θ}
    (hGhat : ∀ ω, IsSPMLE 𝒢 f (fun i : Fin n ↦ Y i ω) (Ghat n ω))
    (hq_nn : ∀ ω j, 0 ≤ mixtureDensity f (Ghat n ω) j)
    (hq_sum : ∀ ω, Summable (mixtureDensity f (Ghat n ω)))
    (hq1 : ∀ ω, ∑' j, mixtureDensity f (Ghat n ω) j ≤ 1) {τ α ε κ η₁ η₂ : ℝ} (hτ0 : 0 < τ)
    (hτ1 : τ ≤ 1) (hα0 : 0 < α) (hε0 : 0 < ε) (hκ0 : 0 < κ) (hη₁0 : 0 < η₁) (hη₂0 : 0 < η₂)
    (hη₂_lt : η₂ < ε ^ 2) :
    P.real {ω | 2 * Real.sqrt ((pmfLevelCount (mixtureDensity f G) ε : ℝ) * η₂) +
        2 * Real.sqrt (2 * (pmfLevelCount (mixtureDensity f G) ε : ℝ) *
          (pmfTailMass (mixtureDensity f G) α + η₁ + κ * Real.log (1 / τ))) +
        2 * pmfTailMass (mixtureDensity f G) ε <
        pmfTvDist (mixtureDensity f G) (mixtureDensity f (Ghat n ω))} ≤
      (n : ℝ) * pmfTailMass (mixtureDensity f G) τ + pmfTailMass (mixtureDensity f G) α / κ +
        (pmfLevelCount (mixtureDensity f G) α : ℝ) / ((n : ℝ) * η₁) + 1 / ((n : ℝ) * η₂) := by
  set p : ℕ → ℝ := mixtureDensity f G
  let Sα := (pmfLevelCount_finite hp_sum hα0).toFinset
  let Sε := (pmfLevelCount_finite hp_sum hε0).toFinset
  let E₁ : Set Ω := ⋃ i : Fin n, {ω | p (Y i ω) ≤ τ}
  let E₂ : Set Ω := {ω | κ < (n : ℝ)⁻¹ * ∑ i : Fin n, if p (Y i ω) ≤ α then (1 : ℝ) else 0}
  let E₃ : Set Ω := {ω | η₁ < ∑ j ∈ Sα, (empiricalPmf (fun i : Fin n ↦ Y i ω) j - p j) ^ 2 / p j}
  let E₄ : Set Ω := {ω | η₂ < ∑ j ∈ Sε, (empiricalPmf (fun i : Fin n ↦ Y i ω) j - p j) ^ 2}
  have hsub : {ω | 2 * Real.sqrt ((pmfLevelCount p ε : ℝ) * η₂) + 2 * Real.sqrt
        (2 * (pmfLevelCount p ε : ℝ) * (pmfTailMass p α + η₁ + κ * Real.log (1 / τ))) +
        2 * pmfTailMass p ε < pmfTvDist p (mixtureDensity f (Ghat n ω))} ⊆ E₁ ∪ E₂ ∪ E₃ ∪ E₄ := by
    intro ω hω; by_contra hnot; simp only [Set.mem_union, not_or] at hnot
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hnot
    exact not_lt_of_ge (deterministic_tv_bound_of_isSPMLE hn hG (hGhat ω) hp_nn hp_sum hp1
      (hq_nn ω) (hq_sum ω) (hq1 ω) hτ0 hτ1 hα0 hε0 hη₂_lt
      (fun i ↦ lt_of_not_ge fun hle ↦ h1 (Set.mem_iUnion.mpr ⟨i, hle⟩))
      (not_lt.mp h2) (not_lt.mp h3) (not_lt.mp h4)) hω
  have hE₁ : P.real E₁ ≤ (n : ℝ) * pmfTailMass p τ :=
    ((measureReal_iUnion_fintype_le (f := fun i : Fin n ↦ {ω | p (Y i ω) ≤ τ})).trans
      (Finset.sum_le_sum fun i _ ↦ probReal_comp_le_pmfTailMass hp_nn hp_sum (hY_law i.val) τ))
      |>.trans_eq (by simp [nsmul_eq_mul])
  have hE₂ : P.real E₂ ≤ pmfTailMass p α / κ := by
    have hmeas_α : ∀ i : Fin n, MeasurableSet {ω | p (Y i ω) ≤ α} := fun i ↦
      ((measurable_from_top : Measurable p).comp (hY_meas i)) measurableSet_Iic
    have hi : ∀ i : Fin n, Integrable (fun ω ↦ if p (Y i ω) ≤ α then (1 : ℝ) else 0) P := fun i ↦
      Integrable.of_bound
        (Measurable.ite (hmeas_α i) measurable_const measurable_const).aestronglyMeasurable 1
        (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; split_ifs <;> simp)
    refine (probReal_lt_le_integral_div (fun _ ↦ by positivity)
      ((integrable_finsetSum Finset.univ fun i _ ↦ hi i).const_mul (n : ℝ)⁻¹) hκ0).trans
      (div_le_div_of_nonneg_right ?_ hκ0.le)
    rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hi i]
    have hsum_le : ∑ i : Fin n, ∫ ω, (if p (Y i ω) ≤ α then (1 : ℝ) else 0) ∂P ≤
        ∑ _ : Fin n, pmfTailMass p α := Finset.sum_le_sum fun i _ ↦ by
      rw [show (fun ω ↦ if p (Y i ω) ≤ α then (1 : ℝ) else 0) =
          {ω | p (Y i ω) ≤ α}.indicator (fun _ ↦ (1 : ℝ)) from by ext ω; simp [Set.indicator_apply],
        integral_indicator (hmeas_α i), setIntegral_const, smul_eq_mul, mul_one]
      exact probReal_comp_le_pmfTailMass hp_nn hp_sum (hY_law i) α
    exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hn.ne')])
  have hemp_int := integrable_empiricalPmf_sub_sq (P := P) hY_meas hp_nn n
  have hE₃ : P.real E₃ ≤ (pmfLevelCount p α : ℝ) / ((n : ℝ) * η₁) := by
    refine (probReal_lt_le_integral_div (fun _ ↦ Finset.sum_nonneg fun j hj ↦
        div_nonneg (sq_nonneg _)
          (hα0.trans_le (show α ≤ p j from (Set.Finite.mem_toFinset _).mp hj)).le)
      (integrable_finsetSum Sα fun j _ ↦ (hemp_int j).div_const _) hη₁0).trans
      ((div_le_div_of_nonneg_right ?_ hη₁0.le).trans_eq (div_div _ _ _))
    rw [integral_finsetSum Sα fun j _ ↦ (hemp_int j).div_const _]
    have hsum_le : ∑ j ∈ Sα, ∫ ω, (empiricalPmf (fun i : Fin n ↦ Y i ω) j - p j) ^ 2 / p j ∂P ≤
        ∑ _ ∈ Sα, (1 : ℝ) / (n : ℝ) := Finset.sum_le_sum fun j hj ↦ by
      have hpj : 0 < p j := hα0.trans_le ((Set.Finite.mem_toFinset _).mp hj)
      rw [integral_div]
      have h1 : (∫ ω, (empiricalPmf (fun i : Fin n ↦ Y i ω) j - p j) ^ 2 ∂P) / p j ≤
          (1 - p j) / (n : ℝ) := (div_le_div_of_nonneg_right
        (integral_empiricalPmf_sub_sq_le hY_meas hY_ind hY_law hn j) hpj.le).trans_eq
        (by field_simp [hpj.ne'])
      exact h1.trans (div_le_div_of_nonneg_right (by linarith [hp_nn j]) (Nat.cast_nonneg n))
    exact hsum_le.trans_eq (by simp only [Sα, pmfLevelCount_apply, Finset.sum_const, nsmul_eq_mul,
      Set.ncard_eq_toFinset_card _ (pmfLevelCount_finite hp_sum hα0), div_eq_mul_inv, one_mul])
  have hE₄ : P.real E₄ ≤ 1 / ((n : ℝ) * η₂) := by
    refine (probReal_lt_le_integral_div (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (integrable_finsetSum Sε fun j _ ↦ hemp_int j) hη₂0).trans
      ((div_le_div_of_nonneg_right ?_ hη₂0.le).trans_eq (div_div _ _ _))
    rw [integral_finsetSum Sε fun j _ ↦ hemp_int j]
    exact (((Finset.sum_le_sum fun j _ ↦
      (integral_empiricalPmf_sub_sq_le hY_meas hY_ind hY_law hn j).trans
      (div_le_div_of_nonneg_right (mul_le_of_le_one_right (hp_nn j) (by linarith [hp_nn j]))
        (Nat.cast_nonneg n)))).trans_eq (Finset.sum_div _ _ _).symm).trans
      (div_le_div_of_nonneg_right ((hp_sum.sum_le_tsum Sε fun k _ ↦ hp_nn k).trans_eq hp1)
        (Nat.cast_nonneg n))
  exact (measureReal_mono hsub).trans (by
    linarith [measureReal_union_le (μ := P) (E₁ ∪ E₂ ∪ E₃) E₄,
      measureReal_union_le (μ := P) (E₁ ∪ E₂) E₃, measureReal_union_le (μ := P) E₁ E₂])

/-- For any summable nonnegative discrete PMF `p`, `pmfLevelCount p (1 / n) / n → 0` as `n → ∞`. -/
theorem tendsto_pmfLevelCount_inv_div_atTop {p : ℕ → ℝ} (hp_nn : ∀ j, 0 ≤ p j)
    (hp_sum : Summable p) :
    Tendsto (fun n : ℕ ↦ (pmfLevelCount p (1 / (n : ℝ)) : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro η hη
  obtain ⟨δ, hδ0, hδ_tail⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    (tendsto_pmfTailMass_nhdsWithin_zero hp_nn hp_sum) (η / 2) (half_pos hη)
  let ε : ℝ := δ / 2; have hε0 : 0 < ε := half_pos hδ0
  have htail_ε : pmfTailMass p ε < η / 2 := by
    have hd := hδ_tail (Set.mem_Ioi.mpr hε0)
      (by rw [Real.dist_eq, sub_zero, abs_of_pos hε0]; exact half_lt_self hδ0)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (pmfTailMass_nonneg hp_nn ε)] at hd
  have hdiv_lim : Tendsto (fun n : ℕ ↦ (pmfLevelCount p ε : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := (pmfLevelCount p ε : ℝ))).mul
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp hdiv_lim).2 (η / 2) (half_pos hη))
  refine ⟨max N 1, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr ((le_max_right _ _).trans hn)
  have hSn := pmfLevelCount_finite hp_sum (one_div_pos.mpr hn_pos)
  have hSε := pmfLevelCount_finite hp_sum hε0
  let A := hSn.toFinset.filter fun j ↦ ε ≤ p j; let B := hSn.toFinset.filter fun j ↦ ¬ ε ≤ p j
  have hcard_split : (hSn.toFinset.card : ℝ) = (A.card : ℝ) + (B.card : ℝ) := by
    simpa [A, B] using (Finset.sum_filter_add_sum_filter_not hSn.toFinset (fun j ↦ ε ≤ p j)
      (fun _ ↦ (1 : ℝ))).symm
  have hA_le : (A.card : ℝ) ≤ (pmfLevelCount p ε : ℝ) := by
    rw [pmfLevelCount_apply, Set.ncard_eq_toFinset_card _ hSε]
    exact Nat.cast_le.mpr
      (Finset.card_le_card fun j hj ↦ hSε.mem_toFinset.mpr (Finset.mem_filter.mp hj).2)
  have hB_le : (B.card : ℝ) / (n : ℝ) ≤ pmfTailMass p ε := by
    rw [div_le_iff₀ hn_pos, pmfTailMass_apply]
    have hB1 : (B.card : ℝ) ≤ (n : ℝ) * ∑ j ∈ B, p j := by
      rw [Finset.mul_sum, ← mul_one (B.card : ℝ), ← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun j hj ↦
        (div_le_iff₀' hn_pos).mp (hSn.mem_toFinset.mp (Finset.mem_filter.mp hj).1)
    exact hB1.trans ((mul_le_mul_of_nonneg_left ((Finset.sum_congr rfl fun j hj ↦ by
        simp [(not_le.mp (Finset.mem_filter.mp hj).2).le]).trans_le
      ((summable_ite_le hp_nn hp_sum fun j ↦ p j ≤ ε).sum_le_tsum B fun k _ ↦ by
        split_ifs <;> [exact hp_nn k; exact le_rfl])) hn_pos.le).trans_eq (mul_comm _ _))
  have hbound : (pmfLevelCount p (1 / (n : ℝ)) : ℝ) / (n : ℝ) ≤
      (pmfLevelCount p ε : ℝ) / (n : ℝ) + pmfTailMass p ε := by
    rw [pmfLevelCount_apply, Set.ncard_eq_toFinset_card _ hSn, hcard_split, add_div]
    exact add_le_add (div_le_div_of_nonneg_right hA_le hn_pos.le) hB_le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  linarith [hN n ((le_max_left _ _).trans hn)]

private lemma sq_sub_sqrt_le_div {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    (Real.sqrt a - Real.sqrt b) ^ 2 ≤ (a - b) ^ 2 / b := by
  rw [le_div_iff₀ hb]
  have h1 : b ≤ (Real.sqrt a + Real.sqrt b) ^ 2 := by
    nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb.le, Real.sqrt_nonneg a, Real.sqrt_nonneg b]
  exact (mul_le_mul_of_nonneg_left h1 (sq_nonneg _)).trans_eq (by
    rw [← mul_pow, mul_comm (Real.sqrt a - _), ← sq_sub_sq, Real.sq_sqrt ha, Real.sq_sqrt hb.le])

private lemma integrable_hellinger_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℕ → Ω → ℕ} (hY_meas : ∀ k, Measurable (Y k)) {p : ℕ → ℝ}
    (hp_nn : ∀ j, 0 ≤ p j) (hp_sum : Summable p) {n : ℕ} (hn : 0 < n) : Integrable (fun ω ↦
      ∑' j, (Real.sqrt (empiricalPmf (fun i : Fin n ↦ Y i ω) j) - Real.sqrt (p j)) ^ 2) P := by
  refine Integrable.of_bound (Measurable.tsum fun j ↦ ((Real.continuous_sqrt.measurable.comp
    (measurable_empiricalPmf hY_meas n j)).sub measurable_const).pow_const 2).aestronglyMeasurable
    (1 + ∑' j, p j) (ae_of_all _ fun ω ↦ ?_)
  have hle : ∀ j, (Real.sqrt (empiricalPmf (fun i : Fin n ↦ Y i ω) j) - Real.sqrt (p j)) ^ 2 ≤
      empiricalPmf (fun i : Fin n ↦ Y i ω) j + p j :=
    fun j ↦ hellinger_term_le_add (empiricalPmf_nonneg _ j) (hp_nn j)
  rw [Real.norm_eq_abs, abs_of_nonneg (tsum_nonneg fun _ ↦ sq_nonneg _)]
  exact (Summable.tsum_le_tsum hle (((summable_empiricalPmf _).add hp_sum).of_nonneg_of_le
    (fun _ ↦ sq_nonneg _) hle) ((summable_empiricalPmf _).add hp_sum)).trans_eq
    (by rw [(summable_empiricalPmf _).tsum_add hp_sum, tsum_empiricalPmf_eq_one hn])

/-- Expected squared Hellinger distance between the empirical PMF and true discrete PMF `p` is
bounded by `2 * pmfTailMass p α + pmfLevelCount p α / n` for every `α > 0` and `0 < n`. -/
lemma integral_hellinger_sq_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℕ → Ω → ℕ} (hY_meas : ∀ k, Measurable (Y k))
    (hY_ind : iIndepFun Y P) {p : ℕ → ℝ} (hp_nn : ∀ j, 0 ≤ p j) (hp_sum : Summable p)
    (hY_law : ∀ k j, P.real {ω | Y k ω = j} = p j) {n : ℕ} (hn : 0 < n) {α : ℝ} (hα : 0 < α) :
    ∫ ω, (∑' j : ℕ, (Real.sqrt (empiricalPmf (fun i : Fin n ↦ Y i ω) j) -
      Real.sqrt (p j)) ^ 2) ∂P ≤ 2 * pmfTailMass p α + (pmfLevelCount p α : ℝ) / (n : ℝ) := by
  let g : ℕ → Ω → ℝ := fun j ω ↦
    (Real.sqrt (empiricalPmf (fun i : Fin n ↦ Y i ω) j) - Real.sqrt (p j)) ^ 2
  have hg_meas : ∀ j, Measurable (g j) := fun j ↦ ((Real.continuous_sqrt.measurable.comp
    (measurable_empiricalPmf hY_meas n j)).sub measurable_const).pow_const 2
  have hg_le : ∀ j ω, g j ω ≤ empiricalPmf (fun i : Fin n ↦ Y i ω) j + p j :=
    fun j ω ↦ hellinger_term_le_add (empiricalPmf_nonneg _ j) (hp_nn j)
  have hg_int : ∀ j, Integrable (g j) P := fun j ↦ Integrable.of_bound
    (hg_meas j).aestronglyMeasurable (1 + p j) (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact (hg_le j ω).trans (by linarith [empiricalPmf_le_one (fun i : Fin n ↦ Y i ω) j]))
  have hg_mean_le : ∀ j, ∫ ω, g j ω ∂P ≤ 2 * p j := fun j ↦ by
    have hemp_i : Integrable (fun ω ↦ empiricalPmf (fun i : Fin n ↦ Y i ω) j) P :=
      Integrable.of_bound (measurable_empiricalPmf hY_meas n j).aestronglyMeasurable 1
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (empiricalPmf_nonneg _ _)]
          exact empiricalPmf_le_one _ _)
    have hemp_mean : ∫ ω, empiricalPmf (fun i : Fin n ↦ Y i ω) j ∂P = p j := by
      simp_rw [empiricalPmf_eq_avg_indicator]
      rw [integral_const_mul,
        integral_finsetSum Finset.univ fun i _ ↦ integrable_indicator_eq (hY_meas i.val) j]
      simp_rw [fun i : Fin n ↦ (integral_indicator_eq (hY_meas i.val) j).trans (hY_law i.val j)]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hn.ne')]
    have hadd : ∫ ω, (empiricalPmf (fun i : Fin n ↦ Y i ω) j + p j) ∂P = 2 * p j := by
      rw [integral_add hemp_i (integrable_const _), hemp_mean, integral_const, probReal_univ,
        one_smul]; ring
    exact (integral_mono (hg_int j) (hemp_i.add (integrable_const (p j))) (hg_le j)).trans_eq hadd
  have hlint_ne_top : ∑' j : ℕ, ∫⁻ ω, ‖g j ω‖ₑ ∂P ≠ ⊤ := by
    have hle : (fun j : ℕ ↦ ∫⁻ ω, ‖g j ω‖ₑ ∂P) ≤ fun j ↦ ENNReal.ofReal (2 * p j) := fun j ↦ by
      dsimp only
      rw [show (fun ω ↦ ‖g j ω‖ₑ) = fun ω ↦ ENNReal.ofReal (g j ω) from by
          ext ω; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)],
        ← ofReal_integral_eq_lintegral_ofReal (hg_int j) (ae_of_all _ fun _ ↦ sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (hg_mean_le j)
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((tsum_le_tsum hle).trans_eq
      (ENNReal.ofReal_tsum_of_nonneg (fun j ↦ by linarith [hp_nn j]) (hp_sum.mul_left 2)).symm)
  rw [integral_tsum (fun j ↦ (hg_meas j).aestronglyMeasurable) hlint_ne_top]
  have hs_int : Summable fun j : ℕ ↦ ∫ ω, g j ω ∂P :=
    (hp_sum.mul_left 2).of_nonneg_of_le (fun j ↦ integral_nonneg fun _ ↦ sq_nonneg _) hg_mean_le
  let Sα : Finset ℕ := (pmfLevelCount_finite hp_sum hα).toFinset
  rw [← hs_int.sum_add_tsum_compl (s := Sα), tsum_subtype_compl_eq_ite Sα (fun j ↦ ∫ ω, g j ω ∂P)]
  have htail : (∑' j : ℕ, if j ∉ Sα then ∫ ω, g j ω ∂P else 0) ≤ 2 * pmfTailMass p α := by
    rw [pmfTailMass_apply, ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun j ↦ ?_)
      (summable_ite_le (fun j ↦ integral_nonneg fun _ ↦ sq_nonneg _) hs_int fun j ↦ j ∉ Sα)
      ((summable_ite_le hp_nn hp_sum fun j ↦ p j ≤ α).mul_left 2)
    by_cases hj : j ∈ Sα
    · simp only [hj, not_true_eq_false, ↓reduceIte]; split_ifs <;> [linarith [hp_nn j]; norm_num]
    · have hle : p j ≤ α :=
        (not_le.mp fun (hge : α ≤ p j) ↦ hj ((Set.Finite.mem_toFinset _).mpr hge)).le
      simp only [hj, not_false_eq_true, ↓reduceIte, hle]; exact hg_mean_le j
  have hhead : ∑ j ∈ Sα, ∫ ω, g j ω ∂P ≤ (pmfLevelCount p α : ℝ) / (n : ℝ) := by
    have hsum_le : ∑ j ∈ Sα, ∫ ω, g j ω ∂P ≤ ∑ _ ∈ Sα, (1 : ℝ) / (n : ℝ) :=
      Finset.sum_le_sum fun j hj ↦ by
        have hpj_pos : 0 < p j := hα.trans_le ((Set.Finite.mem_toFinset _).mp hj)
        have h1 := (integral_mono (hg_int j)
          ((integrable_empiricalPmf_sub_sq hY_meas hp_nn n j).div_const _)
          fun ω ↦ sq_sub_sqrt_le_div (empiricalPmf_nonneg _ j) hpj_pos).trans_eq (integral_div _ _)
        have h2 : (∫ ω, (empiricalPmf (fun i : Fin n ↦ Y i ω) j - p j) ^ 2 ∂P) / p j ≤
            (1 - p j) / (n : ℝ) := (div_le_div_of_nonneg_right
          (integral_empiricalPmf_sub_sq_le hY_meas hY_ind hY_law hn j) hpj_pos.le).trans_eq
          (by field_simp [hpj_pos.ne'])
        exact (h1.trans h2).trans
          (div_le_div_of_nonneg_right (by linarith [hp_nn j]) (Nat.cast_nonneg n))
    exact hsum_le.trans_eq (by simp only [Sα, pmfLevelCount_apply, Finset.sum_const, nsmul_eq_mul,
      Set.ncard_eq_toFinset_card _ (pmfLevelCount_finite hp_sum hα), div_eq_mul_inv, one_mul])
  linarith

section ConvexPart1

variable {Θ Ω : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {𝒢 : Set (Measure Θ)} (h𝒢 : IsMeasureConvex 𝒢) {f : Θ → ℕ → ℝ}
  {Y : ℕ → Ω → ℕ} (hY_meas : ∀ k, Measurable (Y k)) (hY_ind : iIndepFun Y P) {G : Measure Θ}
  (hG : G ∈ 𝒢) (hG_int : ∀ j, Integrable (fun θ ↦ f θ j) G)
  (hp_nn : ∀ j, 0 ≤ mixtureDensity f G j) (hp_sum : Summable (mixtureDensity f G))
  (hp1 : ∑' j, mixtureDensity f G j = 1)
  (hY_law : ∀ k j, P.real {ω | Y k ω = j} = mixtureDensity f G j) {Ghat : ℕ → Ω → Measure Θ}
  (hGhat : ∀ n ω, IsSPMLE 𝒢 f (fun i : Fin n ↦ Y i ω) (Ghat n ω))
  (hGhat_int : ∀ n ω j, Integrable (fun θ ↦ f θ j) (Ghat n ω))
  (hq_nn : ∀ n ω j, 0 ≤ mixtureDensity f (Ghat n ω) j)
  (hq_sum : ∀ n ω, Summable (mixtureDensity f (Ghat n ω)))
  (hq1 : ∀ n ω, ∑' j, mixtureDensity f (Ghat n ω) j ≤ 1)

include h𝒢 hY_meas hY_ind hG hG_int hp_nn hp_sum hp1 hY_law hGhat hGhat_int hq_nn hq_sum hq1

private lemma probReal_pmfTvDist_ge_le_of_isMeasureConvex {n : ℕ} (hn : 0 < n) {c α : ℝ}
    (hc : 0 < c) (hα : 0 < α) :
    P.real {ω | c ≤ pmfTvDist (mixtureDensity f G) (mixtureDensity f (Ghat n ω))} ≤
      (49 / c ^ 2) * (2 * pmfTailMass (mixtureDensity f G) α +
        (pmfLevelCount (mixtureDensity f G) α : ℝ) / (n : ℝ)) := by
  set p : ℕ → ℝ := mixtureDensity f G; let E₀ : Set Ω := ⋃ i : Fin n, {ω | p (Y i ω) = 0}
  let H : Ω → ℝ := fun ω ↦ ∑' j : ℕ,
    (Real.sqrt (empiricalPmf (fun i : Fin n ↦ Y i ω) j) - Real.sqrt (p j)) ^ 2
  have hE₀ : P.real E₀ = 0 := by
    have hp0 : pmfTailMass p 0 = 0 := by
      rw [pmfTailMass_apply]; convert tsum_zero with j
      split_ifs with hle <;> [exact le_antisymm hle (hp_nn j); rfl]
    have hE₀_le : P.real E₀ ≤ ∑ _ : Fin n, pmfTailMass p 0 :=
      (measureReal_iUnion_fintype_le (f := fun i : Fin n ↦ {ω | p (Y i ω) = 0})).trans
        (Finset.sum_le_sum fun i _ ↦ (measureReal_mono (μ := P)
            (show {ω | p (Y i ω) = 0} ⊆ {ω | p (Y i ω) ≤ 0} from fun _ h ↦ le_of_eq h)).trans
          (probReal_comp_le_pmfTailMass hp_nn hp_sum (hY_law i.val) 0))
    exact le_antisymm (hE₀_le.trans_eq (by rw [hp0]; simp)) measureReal_nonneg
  have hsub : {ω | c ≤ pmfTvDist p (mixtureDensity f (Ghat n ω))} ⊆
      E₀ ∪ {ω | (c / 7) ^ 2 ≤ H ω} := fun ω hω ↦ by
    by_cases h0 : ω ∈ E₀
    · exact Or.inl h0
    · refine Or.inr ?_; have hω' : c ≤ pmfTvDist p (mixtureDensity f (Ghat n ω)) := hω
      have htv : pmfTvDist p (mixtureDensity f (Ghat n ω)) ≤ 7 * Real.sqrt (H ω) :=
        pmfTvDist_le_seven_mul_sqrt_hellinger_of_isSPMLE hn h𝒢 hG (hGhat n ω)
          (fun i ↦ lt_of_le_of_ne (hp_nn _) fun heq ↦ h0 (Set.mem_iUnion.mpr ⟨i, heq.symm⟩))
          (fun i ↦ hG_int (Y i ω)) (fun i ↦ hGhat_int n ω (Y i ω)) hp_nn hp_sum hp1
          (hq_nn n ω) (hq_sum n ω) (hq1 n ω)
      exact (pow_le_pow_left₀ (by positivity) (by linarith : c / 7 ≤ Real.sqrt (H ω)) 2).trans_eq
        (Real.sq_sqrt (tsum_nonneg fun _ ↦ sq_nonneg _))
  have hmarkov : P.real {ω | (c / 7) ^ 2 ≤ H ω} ≤ (∫ ω, H ω ∂P) / (c / 7) ^ 2 :=
    (le_div_iff₀' (by positivity)).mpr (mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ fun _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _)
      (integrable_hellinger_sq hY_meas hp_nn hp_sum hn) ((c / 7) ^ 2))
  have hu := (measureReal_mono (μ := P) hsub).trans (measureReal_union_le (μ := P) E₀ _)
  rw [hE₀, zero_add] at hu
  exact (hu.trans (hmarkov.trans_eq (by field_simp [hc.ne']; ring))).trans
    (mul_le_mul_of_nonneg_left
      (integral_hellinger_sq_le hY_meas hY_ind hp_nn hp_sum hY_law hn hα) (by positivity))

/-- Theorem 1 (`\label{thm:conv}`), Part 1a: quantitative total-variation rate for discrete SPMLEs
over a measure-convex class `𝒢` without any tail-regularity assumption. -/
theorem exists_const_eventually_probReal_pmfTvDist_ge_rate
    {L : ℕ → ℝ} (hL : ∀ᶠ n : ℕ in atTop, 1 ≤ L n) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ ε : ℝ, 0 < ε →
      P.real {ω | C * (Real.sqrt (pmfTailMass (mixtureDensity f G) (L n / (n : ℝ)) / ε +
          (pmfLevelCount (mixtureDensity f G) (1 / (n : ℝ)) : ℝ) / ((n : ℝ) * ε)) +
        pmfTailMass (mixtureDensity f G) ε) ≤
        pmfTvDist (mixtureDensity f G) (mixtureDensity f (Ghat n ω))} ≤ δ := by
  set p : ℕ → ℝ := mixtureDensity f G; let C : ℝ := max 3 (7 * Real.sqrt (2 / δ))
  refine ⟨C, lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 1, hL] with n hn1 hLn
  intro ε hε; have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  let s : ℝ := pmfTailMass p (L n / (n : ℝ)) / ε +
    (pmfLevelCount p (1 / (n : ℝ)) : ℝ) / ((n : ℝ) * ε)
  let R : ℝ := Real.sqrt s + pmfTailMass p ε
  by_cases hε1 : 1 < ε
  · have htail1 : pmfTailMass p ε = 1 := by
      rw [pmfTailMass_apply, ← hp1]; exact tsum_congr fun j ↦ by
        simp [((hp_sum.le_tsum j fun k _ ↦ hp_nn k).trans_eq hp1).trans hε1.le]
    have hempty : {ω | C * R ≤ pmfTvDist p (mixtureDensity f (Ghat n ω))} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      have htv2 := pmfTvDist_le_two hp_nn (hq_nn n ω) hp_sum (hq_sum n ω) hp1.le (hq1 n ω)
      have hR1 : 1 ≤ R := by dsimp only [R]; linarith [Real.sqrt_nonneg s, htail1]
      nlinarith [le_max_left (3 : ℝ) (7 * Real.sqrt (2 / δ))]
    rw [hempty, measureReal_empty]; exact hδ.le
  · push Not at hε1
    have ht_nn : 0 ≤ pmfTailMass p (L n / (n : ℝ)) / ε :=
      div_nonneg (pmfTailMass_nonneg hp_nn _) hε.le
    have hc_nn : 0 ≤ (pmfLevelCount p (1 / (n : ℝ)) : ℝ) / ((n : ℝ) * ε) := by positivity
    have hs_pos : 0 < s := lt_of_le_of_ne (add_nonneg ht_nn hc_nn) fun heq ↦ by
      dsimp only [s] at heq
      have h1 : pmfTailMass p (L n / (n : ℝ)) / ε = 0 := by linarith
      have h2 : (pmfLevelCount p (1 / (n : ℝ)) : ℝ) / ((n : ℝ) * ε) = 0 := by linarith
      have hcnt0 : pmfLevelCount p (1 / (n : ℝ)) = 0 :=
        Nat.cast_eq_zero.mp ((div_eq_zero_iff.mp h2).resolve_right (mul_pos hn_pos hε).ne')
      have hempty_lvl : {j : ℕ | 1 / (n : ℝ) ≤ p j} = ∅ := by
        rwa [pmfLevelCount_apply,
          Set.ncard_eq_zero (pmfLevelCount_finite hp_sum (one_div_pos.mpr hn_pos))] at hcnt0
      have htail_one : pmfTailMass p (L n / (n : ℝ)) = 1 := by
        rw [pmfTailMass_apply, ← hp1]; refine tsum_congr fun j ↦ ?_
        have hlt : p j < 1 / (n : ℝ) := not_le.mp fun hge ↦
          Set.notMem_empty j (hempty_lvl ▸ (hge : j ∈ {j : ℕ | 1 / (n : ℝ) ≤ p j}))
        simp [hlt.le.trans (div_le_div_of_nonneg_right hLn hn_pos.le)]
      rw [htail_one] at h1; exact (div_pos zero_lt_one hε).ne' h1
    have hR_ge : Real.sqrt s ≤ R := by dsimp only [R]; linarith [pmfTailMass_nonneg hp_nn ε]
    have hCR_pos : 0 < C * R := mul_pos (lt_of_lt_of_le (by norm_num) (le_max_left _ _))
      ((Real.sqrt_pos.mpr hs_pos).trans_le hR_ge)
    have htail_le : pmfTailMass p (1 / (n : ℝ)) ≤ pmfTailMass p (L n / (n : ℝ)) / ε :=
      (pmfTailMass_mono hp_nn hp_sum (div_le_div_of_nonneg_right hLn hn_pos.le)).trans
        ((le_div_iff₀ hε).mpr (mul_le_of_le_one_right (pmfTailMass_nonneg hp_nn _) hε1))
    have hcnt_le : (pmfLevelCount p (1 / (n : ℝ)) : ℝ) / (n : ℝ) ≤
        (pmfLevelCount p (1 / (n : ℝ)) : ℝ) / ((n : ℝ) * ε) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) (mul_pos hn_pos hε)
        (mul_le_of_le_one_right hn_pos.le hε1)
    have hnum_le : 2 * pmfTailMass p (1 / (n : ℝ)) +
        (pmfLevelCount p (1 / (n : ℝ)) : ℝ) / (n : ℝ) ≤ 2 * s := by dsimp only [s]; linarith
    have hden_ge : 49 * (2 / δ) * s ≤ (C * R) ^ 2 := by
      have h2 := pow_le_pow_left₀ (by positivity)
        (mul_le_mul (le_max_right (3 : ℝ) (7 * Real.sqrt (2 / δ))) hR_ge (Real.sqrt_nonneg s)
          ((by norm_num : (0 : ℝ) ≤ 3).trans (le_max_left _ _))) 2
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hs_pos.le] at h2; linarith
    exact (probReal_pmfTvDist_ge_le_of_isMeasureConvex h𝒢 hY_meas hY_ind hG hG_int hp_nn hp_sum hp1
      hY_law hGhat hGhat_int hq_nn hq_sum hq1 hn1 hCR_pos (one_div_pos.mpr hn_pos)).trans
      ((mul_le_mul (div_le_div_of_nonneg_left (by norm_num) (by positivity) hden_ge) hnum_le
        (add_nonneg (mul_nonneg (by norm_num) (pmfTailMass_nonneg hp_nn _)) (by positivity))
        (by positivity)).trans_eq (by field_simp [hδ.ne', hs_pos.ne']))

/-- Theorem 1 (`\label{thm:conv}`), Part 1b: unconditional total-variation consistency in
probability for discrete SPMLEs over a measure-convex class `𝒢`. -/
theorem tendsto_probReal_pmfTvDist_ge {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n : ℕ ↦ P.real {ω | η ≤
      pmfTvDist (mixtureDensity f G) (mixtureDensity f (Ghat n ω))}) atTop (𝓝 0) := by
  set p : ℕ → ℝ := mixtureDensity f G
  have hinv_gt : Tendsto (fun n : ℕ ↦ 1 / (n : ℝ)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).congr fun n ↦ (one_div _).symm)
      (by filter_upwards [Filter.eventually_ge_atTop 1] with n hn
          exact Set.mem_Ioi.mpr (one_div_pos.mpr (Nat.cast_pos.mpr hn)))
  have hrhs_lim : Tendsto (fun n : ℕ ↦ (49 / η ^ 2) * (2 * pmfTailMass p (1 / (n : ℝ)) +
      (pmfLevelCount p (1 / (n : ℝ)) : ℝ) / (n : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := 49 / η ^ 2)).mul (((tendsto_const_nhds (x := (2 : ℝ))).mul
      ((tendsto_pmfTailMass_nhdsWithin_zero hp_nn hp_sum).comp hinv_gt)).add
      (tendsto_pmfLevelCount_inv_div_atTop hp_nn hp_sum))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ ↦ 0)
    tendsto_const_nhds hrhs_lim (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn1
  exact probReal_pmfTvDist_ge_le_of_isMeasureConvex h𝒢 hY_meas hY_ind hG hG_int hp_nn hp_sum hp1
    hY_law hGhat hGhat_int hq_nn hq_sum hq1 hn1 hη (one_div_pos.mpr (Nat.cast_pos.mpr hn1))

end ConvexPart1

private lemma tendsto_log_sq_div_rpow_one_third :
    Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ ((1 : ℝ) / 3)) atTop (𝓝 0) := by
  have h1 := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 6 one_ne_zero).comp
    tendsto_natCast_atTop_atTop
  have hrp := (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 3)).tendsto 0
  rw [Real.zero_rpow (by norm_num)] at hrp
  refine (hrp.comp h1).congr' (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  have hlog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hn)
  dsimp only [Function.comp_apply]
  rw [one_mul, add_zero, Real.div_rpow (pow_nonneg hlog0 6) (Nat.cast_nonneg n)]
  congr 1; rw [← Real.rpow_natCast, ← Real.rpow_mul hlog0]; norm_num

/-- Theorem 1 (`\label{thm:conv}`), Part 2: under sub-geometric tails (`\eqref{ass:subgeom}`),
`pmfTvDist (mixtureDensity f G) (mixtureDensity f (Ghat n ω))` converges at rate
`O_P((Real.log n / n) ^ ((1 : ℝ) / 3))`. -/
theorem exists_const_eventually_probReal_pmfTvDist_ge_rpow {Θ Ω : Type*} [MeasurableSpace Θ]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {𝒢 : Set (Measure Θ)}
    {f : Θ → ℕ → ℝ} {Y : ℕ → Ω → ℕ} (hY_meas : ∀ k, Measurable (Y k)) (hY_ind : iIndepFun Y P)
    {G : Measure Θ} (hG : G ∈ 𝒢) {ρ : ℝ} (hsub : HasSubgeometricTails (mixtureDensity f G) ρ)
    (hp1 : ∑' j, mixtureDensity f G j = 1)
    (hY_law : ∀ k j, P.real {ω | Y k ω = j} = mixtureDensity f G j) {Ghat : ℕ → Ω → Measure Θ}
    (hGhat : ∀ n ω, IsSPMLE 𝒢 f (fun i : Fin n ↦ Y i ω) (Ghat n ω))
    (hq_nn : ∀ n ω j, 0 ≤ mixtureDensity f (Ghat n ω) j)
    (hq_sum : ∀ n ω, Summable (mixtureDensity f (Ghat n ω)))
    (hq1 : ∀ n ω, ∑' j, mixtureDensity f (Ghat n ω) j ≤ 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      P.real {ω | C * (Real.log (n : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / 3) ≤
        pmfTvDist (mixtureDensity f G) (mixtureDensity f (Ghat n ω))} ≤ δ := by
  set p : ℕ → ℝ := mixtureDensity f G; have hρ0 : 0 < ρ := hsub.1
  let C₁ : ℝ := if ρ < 1 then 1 / (-Real.log (1 - ρ)) + 1 else 1
  have hC₁0 : 0 < C₁ := by
    dsimp only [C₁]; split_ifs with hρlt
    · have := neg_pos.mpr (Real.log_neg (sub_pos.mpr hρlt) (by linarith)); positivity
    · exact zero_lt_one
  let M : ℝ := 1 / ρ + 8 * C₁ / δ + 8 / (ρ * δ)
  let C : ℝ := 2 * Real.sqrt (8 * C₁ / δ) + 2 * Real.sqrt (4 * C₁ * M) + 2 / ρ + 1
  refine ⟨C, by positivity, ?_⟩
  have hlog4 : (1 : ℝ) < Real.log 4 := (Real.lt_log_iff_exp_lt (by norm_num)).mpr exp_one_lt_four
  let N₀ : ℕ := max 4 (max (Nat.ceil (4 / (ρ * δ)) + 1) (Nat.ceil (Real.exp (4 / δ)) + 1))
  filter_upwards [Filter.eventually_ge_atTop N₀,
    (tendsto_order.mp tendsto_log_sq_div_rpow_one_third).2 1 zero_lt_one] with n hn_ge hsmall
  have hn4 : (4 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr ((le_max_left _ _).trans hn_ge)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog_gt1 : 1 < Real.log (n : ℝ) := hlog4.trans_le (Real.log_le_log (by norm_num) hn4)
  let rn : ℝ := (Real.log (n : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / 3)
  have hrn_pos : 0 < rn := Real.rpow_pos_of_pos (div_pos (by linarith) hn_pos) _
  have hrn_le1 : rn ≤ 1 := Real.rpow_le_one (by positivity)
    ((div_le_one hn_pos).mpr (Real.log_le_self hn_pos.le)) (by norm_num)
  have hrn_cube : rn ^ 3 = Real.log (n : ℝ) / (n : ℝ) := by
    dsimp only [rn]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hinv_le_rn : 1 / (n : ℝ) ≤ rn := by
    have : 1 / (n : ℝ) ≤ rn ^ 3 := hrn_cube ▸ div_le_div_of_nonneg_right hlog_gt1.le hn_pos.le
    nlinarith [sq_nonneg rn]
  let τn : ℝ := 1 / ((n : ℝ) ^ 2); let αn : ℝ := 1 / (n : ℝ); let κn : ℝ := (4 / (ρ * δ)) * αn
  let η₁n : ℝ := (8 * C₁ * Real.log (n : ℝ)) / (δ * (n : ℝ)); let η₂n : ℝ := 4 / (δ * (n : ℝ))
  have hη₂_lt_rn2 : η₂n < rn ^ 2 := by
    have h1 : (Nat.ceil (Real.exp (4 / δ)) : ℝ) + 1 ≤ (n : ℝ) := by
      exact_mod_cast (le_max_right _ _).trans ((le_max_right _ _).trans hn_ge)
    have hexp_lt : Real.exp (4 / δ) < (n : ℝ) := by linarith [Nat.le_ceil (Real.exp (4 / δ))]
    have h2 : η₂n < rn ^ 3 := by
      rw [hrn_cube]; dsimp only [η₂n]; rw [div_mul_eq_div_div]
      exact div_lt_div_of_pos_right ((Real.lt_log_iff_exp_lt hn_pos).mpr hexp_lt) hn_pos
    nlinarith [sq_nonneg rn]
  have hprob := probReal_pmfTvDist_gt_le (Nat.cast_pos.mp hn_pos) hY_meas hY_ind hG hsub.2.1
    hsub.2.2.1 hp1 hY_law (hGhat n) (hq_nn n) (hq_sum n) (hq1 n) (by positivity : 0 < τn)
    ((div_le_one (by positivity)).mpr (by nlinarith)) (by positivity : 0 < αn) hrn_pos
    (by positivity : 0 < κn) (by positivity : 0 < η₁n) (by positivity : 0 < η₂n) hη₂_lt_rn2
  have ht1 : (n : ℝ) * pmfTailMass p τn ≤ δ / 4 := by
    have hn_ceil : 4 / (ρ * δ) ≤ (n : ℝ) := Nat.ceil_le.mp ((Nat.le_add_right _ 1).trans
      ((le_max_left _ _).trans ((le_max_right _ _).trans hn_ge)))
    have h1 : (n : ℝ) * pmfTailMass p τn ≤ 1 / (ρ * (n : ℝ)) :=
      (mul_le_mul_of_nonneg_left (hsub.pmfTailMass_le (by positivity)) hn_pos.le).trans_eq
        (by dsimp only [τn]; field_simp [hn_pos.ne', hρ0.ne'])
    refine h1.trans ((div_le_div_iff₀ (by positivity) (by norm_num)).mpr ?_)
    have := (div_le_iff₀' (by positivity)).mp hn_ceil; linarith
  have ht2 : pmfTailMass p αn / κn ≤ δ / 4 :=
    (div_le_div_of_nonneg_right (hsub.pmfTailMass_le (by positivity)) (by positivity)).trans_eq
      (by dsimp only [κn, αn]; field_simp [hn_pos.ne', hρ0.ne', hδ.ne'])
  have ht3 : (pmfLevelCount p αn : ℝ) / ((n : ℝ) * η₁n) ≤ δ / 4 := by
    have hc : (pmfLevelCount p αn : ℝ) ≤ C₁ * (|Real.log αn| + 1) :=
      hsub.pmfLevelCount_le hp1 (ε := αn) (by positivity) ((div_le_one hn_pos).mpr (by linarith))
    rw [show |Real.log αn| = Real.log (n : ℝ) by
      dsimp only [αn]; rw [one_div, Real.log_inv, abs_neg, abs_of_nonneg (by linarith)]] at hc
    exact (div_le_div_of_nonneg_right (by nlinarith [hC₁0.le] :
      (pmfLevelCount p αn : ℝ) ≤ 2 * C₁ * Real.log (n : ℝ)) (by positivity)).trans_eq
      (by dsimp only [η₁n]; field_simp [hn_pos.ne', hC₁0.ne', hδ.ne',
        (by linarith : Real.log (n : ℝ) ≠ 0)]; norm_num)
  have ht4 : 1 / ((n : ℝ) * η₂n) ≤ δ / 4 :=
    (by dsimp only [η₂n]; field_simp [hn_pos.ne', hδ.ne'] : 1 / ((n : ℝ) * η₂n) = δ / 4).le
  have hcnt_rn : (pmfLevelCount p rn : ℝ) ≤ 2 * C₁ * Real.log (n : ℝ) := by
    have hc : (pmfLevelCount p rn : ℝ) ≤ C₁ * (|Real.log rn| + 1) :=
      hsub.pmfLevelCount_le hp1 hrn_pos hrn_le1
    have habs : |Real.log rn| ≤ Real.log (n : ℝ) := by
      rw [abs_of_nonpos (Real.log_nonpos hrn_pos.le hrn_le1), neg_le]
      have := Real.log_le_log (by positivity : (0 : ℝ) < 1 / (n : ℝ)) hinv_le_rn
      rwa [one_div, Real.log_inv] at this
    nlinarith [hC₁0.le]
  have hs1 : Real.sqrt ((pmfLevelCount p rn : ℝ) * η₂n) ≤ Real.sqrt (8 * C₁ / δ) * rn := by
    conv_rhs => rw [← Real.sqrt_sq hrn_pos.le, ← Real.sqrt_mul (by positivity)]
    have h1 : (pmfLevelCount p rn : ℝ) * η₂n ≤ (8 * C₁ / δ) * rn ^ 3 :=
      (mul_le_mul_of_nonneg_right hcnt_rn (by positivity)).trans_eq
        (by dsimp only [η₂n]; rw [hrn_cube]; ring)
    exact Real.sqrt_le_sqrt
      (h1.trans (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg rn]) (by positivity)))
  have hlog_τn : Real.log (1 / τn) = 2 * Real.log (n : ℝ) := by
    dsimp only [τn]; rw [one_div_one_div, Real.log_pow]; ring
  have hinner : pmfTailMass p αn + η₁n + κn * Real.log (1 / τn) ≤ M * rn ^ 3 := by
    have ha_le : pmfTailMass p αn ≤ (1 / ρ) * rn ^ 3 := (hsub.pmfTailMass_le (by positivity)).trans
      (mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_right hlog_gt1.le hn_pos.le).trans_eq
        hrn_cube.symm) (by positivity))
    have hη₁_eq : η₁n = (8 * C₁ / δ) * rn ^ 3 := by dsimp only [η₁n]; rw [hrn_cube]; ring
    have hκ_eq : κn * Real.log (1 / τn) = (8 / (ρ * δ)) * rn ^ 3 := by
      dsimp only [κn]; rw [hlog_τn, hrn_cube]; ring
    dsimp only [M]; linarith
  have hs2 : Real.sqrt (2 * (pmfLevelCount p rn : ℝ) *
      (pmfTailMass p αn + η₁n + κn * Real.log (1 / τn))) ≤ Real.sqrt (4 * C₁ * M) * rn := by
    conv_rhs => rw [← Real.sqrt_sq hrn_pos.le, ← Real.sqrt_mul (by positivity)]
    have hlog_rn3 : Real.log (n : ℝ) * rn ^ 3 ≤ rn ^ 2 := by
      have h6 : (Real.log (n : ℝ)) ^ 6 ≤ (n : ℝ) := by
        have h1 := (div_le_one (Real.rpow_pos_of_pos hn_pos _)).mp hsmall.le
        exact ((by ring : (Real.log (n : ℝ)) ^ 6 = ((Real.log (n : ℝ)) ^ 2) ^ 3).trans_le
          (pow_le_pow_left₀ (sq_nonneg _) h1 3)).trans_eq
          (by rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num)
      refine (pow_le_pow_iff_left₀ (by positivity) (sq_nonneg rn) (by norm_num : 3 ≠ 0)).mp ?_
      calc (Real.log (n : ℝ) * rn ^ 3) ^ 3 = (Real.log (n : ℝ)) ^ 6 / (n : ℝ) ^ 3 := by
            rw [mul_pow, ← pow_mul, pow_mul rn 3 3, hrn_cube]; ring
        _ ≤ ((n : ℝ) * (Real.log (n : ℝ)) ^ 2) / (n : ℝ) ^ 3 := div_le_div_of_nonneg_right
            (h6.trans (le_mul_of_one_le_right hn_pos.le (by nlinarith))) (by positivity)
        _ = (rn ^ 2) ^ 3 := by rw [← pow_mul, pow_mul rn 3 2, hrn_cube]; field_simp [hn_pos.ne']
    have hinner_nn : 0 ≤ pmfTailMass p αn + η₁n + κn * Real.log (1 / τn) :=
      add_nonneg (add_nonneg (pmfTailMass_nonneg hsub.2.1 _) (by positivity))
        (mul_nonneg (by positivity) (by rw [hlog_τn]; linarith))
    have hmul : 2 * (pmfLevelCount p rn : ℝ) * (pmfTailMass p αn + η₁n + κn * Real.log (1 / τn)) ≤
        (4 * C₁ * M) * (Real.log (n : ℝ) * rn ^ 3) := (mul_le_mul
      (mul_le_mul_of_nonneg_left hcnt_rn (by norm_num)) hinner hinner_nn (by positivity)).trans_eq
      (by ring)
    exact Real.sqrt_le_sqrt
      (hmul.trans (mul_le_mul_of_nonneg_left hlog_rn3 (by dsimp only [M]; positivity)))
  have ht_rn := hsub.pmfTailMass_le (ε := rn) hrn_pos
  have hB_le : 2 * Real.sqrt ((pmfLevelCount p rn : ℝ) * η₂n) + 2 * Real.sqrt (2 *
      (pmfLevelCount p rn : ℝ) * (pmfTailMass p αn + η₁n + κn * Real.log (1 / τn))) +
      2 * pmfTailMass p rn < C * rn := by
    dsimp only [C]; linarith [show 2 * ((1 / ρ) * rn) = (2 / ρ) * rn by ring]
  exact (measureReal_mono fun _ hω ↦ lt_of_lt_of_le hB_le hω).trans (hprob.trans (by linarith))

/-- Comparison `(Real.log n / n) ^ ((1 : ℝ) / 3) ≤ (n : ℝ) ^ ((1 : ℝ) / 3)` for `1 ≤ n`
(noting the sign typo `n^{1/3}` in line 461 of the source). -/
lemma log_div_rpow_one_third_le_rpow_one_third {n : ℕ} (hn : 1 ≤ n) :
    (Real.log (n : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / 3) ≤ (n : ℝ) ^ ((1 : ℝ) / 3) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  exact Real.rpow_le_rpow (div_nonneg (Real.log_nonneg h1) hn_pos.le) ((div_le_iff₀ hn_pos).mpr
    ((Real.log_le_self hn_pos.le).trans (le_mul_of_one_le_left hn_pos.le h1))) (by norm_num)

end TheoremOne
end Papers.arxiv_2607_07516
