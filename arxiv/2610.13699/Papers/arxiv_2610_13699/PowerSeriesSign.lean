module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhen-Hang Yang, Jing-Feng Tian, "The second
   type of power mean bounds for the hypergeometric mean", arXiv:2610.13699,
   https://arxiv.org/abs/2610.13699. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.Instances.EReal.Lemmas

import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Monotone
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sign Rules for NP-Type and PN-Type Power Series

This module formalizes the sign theory of negative-positive (NP-type) and positive-negative
(PN-type) real power series on open intervals $(0, r)$ with $r > 0$, proved under standard Lean
axioms.

Given a real sequence $(a_n)_{n \ge 0}$ that is nonpositive with at least one strictly negative
term for $n \le m$ and nonnegative with at least one strictly positive term for $n > m$, any
power series $S(x) = \sum_{n=0}^\infty a_n x^n$ converging on $(0, r)$ defines a real-analytic
(hence smooth and continuous) function on $(0, r)$ such that $x \mapsto S(x) / x^m$ is strictly
increasing on $(0, r)$, $S(x) < 0$ near $0^+$, and the extended-real left boundary limit
$S(r^-) \in (-\infty, +\infty]$ exists uniquely. Depending on whether $S(r^-) \le 0$ or
$S(r^-) > 0$, either $S(x) < 0$ on all of $(0, r)$ or $S$ admits a unique zero $x_0 \in (0, r)$
separating $(0, x_0)$ where $S < 0$ from $(x_0, r)$ where $S > 0$. Dual results hold for PN-type
power series.

## Main declarations

* `Papers.arxiv_2610_13699.IsPosSeq`, `Papers.arxiv_2610_13699.IsNegSeq`:
  positive and negative real sequences.
* `Papers.arxiv_2610_13699.IsNPTypeSeq`, `Papers.arxiv_2610_13699.IsPNTypeSeq`:
  negative-positive-type and positive-negative-type real sequences, with cutoff constructors
  `IsNPTypeSeq.of_cutoff` and `IsPNTypeSeq.of_cutoff`.
* `Papers.arxiv_2610_13699.analyticOnNhd_powerSeries_of_isNPTypeSeq`,
  `Papers.arxiv_2610_13699.contDiffOn_powerSeries_of_isNPTypeSeq`,
  `Papers.arxiv_2610_13699.continuousOn_powerSeries_of_isNPTypeSeq`:
  real-analyticity, smoothness, and continuity of NP-type power series on $(0, r)$.
* `Papers.arxiv_2610_13699.strictMonoOn_div_pow_of_isNPTypeSeq`,
  `Papers.arxiv_2610_13699.exists_Ioo_neg_of_isNPTypeSeq`,
  `Papers.arxiv_2610_13699.exists_tendsto_ereal_leftLim_of_isNPTypeSeq`:
  strict monotonicity of $x \mapsto S(x) / x^m$, negativity near $0^+$, and existence/uniqueness
  of the extended-real left limit $S(r^-) > -\infty$.
* `Papers.arxiv_2610_13699.npType_powerSeries_neg_of_leftLim_nonpos`,
  `Papers.arxiv_2610_13699.npType_powerSeries_unique_zero_of_leftLim_pos`,
  `Papers.arxiv_2610_13699.npType_powerSeries_dichotomy`:
  sign rule and unique-zero dichotomy for NP-type power series, together with PN-type duals.
* `Papers.arxiv_2610_13699.npType_powerSeries_neg_on_Ioo_of_neg`,
  `Papers.arxiv_2610_13699.npType_powerSeries_pos_on_Ioo_of_pos`:
  interval sign propagation rules for NP-type and PN-type power series.
* `Papers.arxiv_2610_13699.npWitnessSeq`, `Papers.arxiv_2610_13699.npDivergentWitnessSeq`:
  concrete non-vacuity witnesses for both finite and $+\infty$ left boundary limits.

## Source correspondence

* Section 3.1 ("Two tools", first tool), `arXiv:2610.13699`, lines 751–798:
  * Sequence definitions (lines 754–766): `IsPosSeq`, `IsNegSeq`, `IsNPTypeSeq`, `IsPNTypeSeq`.
  * Proposition 1 (`\label{P-sgnS}`, lines 772–779):
    `npType_powerSeries_neg_of_leftLim_nonpos`, `npType_powerSeries_unique_zero_of_leftLim_pos`,
    `npType_powerSeries_dichotomy`, and PN-type duals.
  * Remark (`\label{R-S><0}`, lines 781–790):
    `npType_powerSeries_neg_on_Ioo_of_neg`, `npType_powerSeries_pos_on_Ioo_of_pos`,
    `pnType_powerSeries_pos_on_Ioo_of_pos`, `pnType_powerSeries_neg_on_Ioo_of_neg`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2610_13699

open Filter Topology
open scoped ContDiff

public section

/-! ### Positive, negative, NP-type, and PN-type sequences -/

/-- A real sequence $(a_n)_{n \ge 0}$ is a positive sequence if every term is nonnegative and at
least one term is strictly positive. -/
def IsPosSeq (a : ℕ → ℝ) : Prop :=
  (∀ n, 0 ≤ a n) ∧ ∃ n, 0 < a n

theorem isPosSeq_def : IsPosSeq = fun a ↦ (∀ n, 0 ≤ a n) ∧ ∃ n, 0 < a n := by rfl

@[simp, grind =]
theorem isPosSeq_iff {a : ℕ → ℝ} : IsPosSeq a ↔ (∀ n, 0 ≤ a n) ∧ ∃ n, 0 < a n := by rfl

/-- A real sequence $(a_n)_{n \ge 0}$ is a negative sequence if every term is nonpositive and at
least one term is strictly negative. -/
def IsNegSeq (a : ℕ → ℝ) : Prop :=
  (∀ n, a n ≤ 0) ∧ ∃ n, a n < 0

theorem isNegSeq_def : IsNegSeq = fun a ↦ (∀ n, a n ≤ 0) ∧ ∃ n, a n < 0 := by rfl

@[simp, grind =]
theorem isNegSeq_iff {a : ℕ → ℝ} : IsNegSeq a ↔ (∀ n, a n ≤ 0) ∧ ∃ n, a n < 0 := by rfl

/-- Negating a positive sequence yields a negative sequence. -/
theorem IsPosSeq.neg {a : ℕ → ℝ} (ha : IsPosSeq a) : IsNegSeq (fun n ↦ -a n) := by
  rcases ha with ⟨hge, n, hgt⟩
  exact ⟨fun k ↦ neg_nonpos.mpr (hge k), n, neg_lt_zero.mpr hgt⟩

/-- Negating a negative sequence yields a positive sequence. -/
theorem IsNegSeq.neg {a : ℕ → ℝ} (ha : IsNegSeq a) : IsPosSeq (fun n ↦ -a n) := by
  rcases ha with ⟨hle, n, hlt⟩
  exact ⟨fun k ↦ neg_nonneg.mpr (hle k), n, neg_pos.mpr hlt⟩

/-- A power series with a positive coefficient sequence is strictly positive at every point of
$(0, r)$ where it converges. -/
theorem posSeq_powerSeries_pos {a : ℕ → ℝ} {r : ℝ} (ha : IsPosSeq a)
    (hconv : ∀ x ∈ Set.Ioo 0 r, Summable (fun n ↦ a n * x ^ n)) :
    ∀ x ∈ Set.Ioo 0 r, 0 < ∑' n : ℕ, a n * x ^ n := by
  intro x hx
  rcases ha with ⟨hge, n₀, hgt⟩
  have hterm_nonneg : ∀ n : ℕ, 0 ≤ a n * x ^ n :=
    fun n ↦ mul_nonneg (hge n) (pow_nonneg hx.1.le n)
  have hterm_pos : 0 < a n₀ * x ^ n₀ := mul_pos hgt (pow_pos hx.1 n₀)
  exact lt_of_lt_of_le hterm_pos ((hconv x hx).le_tsum n₀ fun k _ ↦ hterm_nonneg k)

/-- A power series with a negative coefficient sequence is strictly negative at every point of
$(0, r)$ where it converges. -/
theorem negSeq_powerSeries_neg {a : ℕ → ℝ} {r : ℝ} (ha : IsNegSeq a)
    (hconv : ∀ x ∈ Set.Ioo 0 r, Summable (fun n ↦ a n * x ^ n)) :
    ∀ x ∈ Set.Ioo 0 r, ∑' n : ℕ, a n * x ^ n < 0 := by
  intro x hx
  have hconv_neg : ∀ y ∈ Set.Ioo 0 r, Summable (fun n ↦ (-a n) * y ^ n) := by
    intro y hy
    simpa only [neg_mul] using (hconv y hy).neg
  have hpos := posSeq_powerSeries_pos ha.neg hconv_neg x hx
  simpa only [neg_mul, tsum_neg, Left.neg_pos_iff] using hpos

/-- A real sequence $(a_n)_{n \ge 0}$ is of negative-positive type (NP-type) if there exists a
cutoff index $m \in \mathbb{N}$ such that $(a_n)_{0 \le n \le m}$ is nonpositive with at least
one strictly negative term and $(a_n)_{n > m}$ is nonnegative with at least one strictly positive
term. -/
def IsNPTypeSeq (a : ℕ → ℝ) : Prop :=
  ∃ m : ℕ, ((∀ n ≤ m, a n ≤ 0) ∧ ∃ n ≤ m, a n < 0) ∧
    ((∀ n > m, 0 ≤ a n) ∧ ∃ n > m, 0 < a n)

theorem isNPTypeSeq_def :
    IsNPTypeSeq = fun a ↦ ∃ m : ℕ, ((∀ n ≤ m, a n ≤ 0) ∧ ∃ n ≤ m, a n < 0) ∧
      ((∀ n > m, 0 ≤ a n) ∧ ∃ n > m, 0 < a n) := by rfl

@[simp, grind =]
theorem isNPTypeSeq_iff {a : ℕ → ℝ} :
    IsNPTypeSeq a ↔ ∃ m : ℕ, ((∀ n ≤ m, a n ≤ 0) ∧ ∃ n ≤ m, a n < 0) ∧
      ((∀ n > m, 0 ≤ a n) ∧ ∃ n > m, 0 < a n) := by rfl

/-- Convenience constructor for `IsNPTypeSeq`: if $a_n \le 0$ for all $n < n_0$ with some
strictly negative term below $n_0$, and $a_n > 0$ for all $n \ge n_0$, then $a$ is NP-type with
cutoff $m = n_0 - 1$. -/
theorem IsNPTypeSeq.of_cutoff {a : ℕ → ℝ} {n₀ : ℕ}
    (hle : ∀ n < n₀, a n ≤ 0) (hlt : ∃ n < n₀, a n < 0) (hpos : ∀ n ≥ n₀, 0 < a n) :
    IsNPTypeSeq a := by
  rcases hlt with ⟨k, hk_lt, hk_neg⟩
  refine ⟨n₀ - 1, ⟨⟨fun n hn ↦ hle n (by omega), ⟨k, by omega, hk_neg⟩⟩,
    ⟨fun n hn ↦ (hpos n (by omega)).le, ⟨n₀, by omega, hpos n₀ le_rfl⟩⟩⟩⟩

/-- A real sequence $(a_n)_{n \ge 0}$ is of positive-negative type (PN-type) if $(-a_n)_{n \ge 0}$
is an NP-type sequence. -/
def IsPNTypeSeq (a : ℕ → ℝ) : Prop :=
  IsNPTypeSeq (fun n ↦ -a n)

theorem isPNTypeSeq_def : IsPNTypeSeq = fun a ↦ IsNPTypeSeq (fun n ↦ -a n) := by rfl

@[simp, grind =]
theorem isPNTypeSeq_iff {a : ℕ → ℝ} : IsPNTypeSeq a ↔ IsNPTypeSeq (fun n ↦ -a n) := by rfl

/-- Explicit sign characterization of PN-type sequences in terms of a cutoff index
$m \in \mathbb{N}$ separating a positive initial segment from a negative tail. -/
theorem isPNTypeSeq_iff_explicit {a : ℕ → ℝ} :
    IsPNTypeSeq a ↔ ∃ m : ℕ, ((∀ n ≤ m, 0 ≤ a n) ∧ ∃ n ≤ m, 0 < a n) ∧
      ((∀ n > m, a n ≤ 0) ∧ ∃ n > m, a n < 0) := by
  simp only [isPNTypeSeq_iff, isNPTypeSeq_iff, neg_nonpos, neg_lt_zero, neg_nonneg, neg_pos]

/-- Convenience constructor for `IsPNTypeSeq`: if $a_n \ge 0$ for all $n < n_0$ with some
strictly positive term below $n_0$, and $a_n < 0$ for all $n \ge n_0$, then $a$ is PN-type with
cutoff $m = n_0 - 1$. -/
theorem IsPNTypeSeq.of_cutoff {a : ℕ → ℝ} {n₀ : ℕ}
    (hge : ∀ n < n₀, 0 ≤ a n) (hgt : ∃ n < n₀, 0 < a n) (hneg : ∀ n ≥ n₀, a n < 0) :
    IsPNTypeSeq a := by
  rw [isPNTypeSeq_iff]
  rcases hgt with ⟨k, hk_lt, hk_pos⟩
  exact IsNPTypeSeq.of_cutoff (fun n hn ↦ neg_nonpos.mpr (hge n hn))
    ⟨k, hk_lt, neg_lt_zero.mpr hk_pos⟩ (fun n hn ↦ neg_pos.mpr (hneg n hn))

/-- Negating an NP-type sequence yields a PN-type sequence. -/
theorem IsNPTypeSeq.neg {a : ℕ → ℝ} (ha : IsNPTypeSeq a) : IsPNTypeSeq (fun n ↦ -a n) := by
  simpa only [isPNTypeSeq_iff, neg_neg] using ha

/-- Negating a PN-type sequence yields an NP-type sequence. -/
theorem IsPNTypeSeq.neg {a : ℕ → ℝ} (ha : IsPNTypeSeq a) : IsNPTypeSeq (fun n ↦ -a n) :=
  ha

/-! ### Analyticity, monotonicity of $x^{-m} S(x)$, negativity near $0^+$, and left limit -/

private lemma summable_norm_mul_pow_of_eventually_nonneg {a : ℕ → ℝ} {m : ℕ} {x : ℝ}
    (hge : ∀ n > m, 0 ≤ a n) (hconv : Summable (fun n ↦ a n * x ^ n)) :
    Summable (fun n ↦ ‖a n‖ * x ^ n) := by
  rw [← summable_nat_add_iff (m + 1)] at hconv ⊢
  refine hconv.congr fun k ↦ ?_
  have ha_nonneg : 0 ≤ a (k + (m + 1)) := hge (k + (m + 1)) (by omega)
  simp [Real.norm_eq_abs, abs_of_nonneg ha_nonneg]

private lemma hasFPowerSeriesOnBall_of_eventually_nonneg {a : ℕ → ℝ} {m : ℕ} {r : ℝ}
    (hr : 0 < r) (hge : ∀ n > m, 0 ≤ a n)
    (hconv : ∀ x ∈ Set.Ioo 0 r, Summable (fun n ↦ a n * x ^ n)) :
    HasFPowerSeriesOnBall (fun x : ℝ ↦ ∑' n : ℕ, a n * x ^ n)
      (FormalMultilinearSeries.ofScalars ℝ a) 0 (ENNReal.ofReal r) := by
  let p : FormalMultilinearSeries ℝ ℝ ℝ := FormalMultilinearSeries.ofScalars ℝ a
  have hrad : ENNReal.ofReal r ≤ p.radius := by
    refine le_of_forall_lt_imp_le_of_dense fun w hw ↦ ?_
    rcases le_or_gt w 0 with hw0 | hw0
    · exact hw0.trans zero_le
    · have hw_top : w ≠ ⊤ := ne_top_of_lt hw
      have hx₁_pos : 0 < w.toReal := ENNReal.toReal_pos hw0.ne' hw_top
      have hx₁_lt : w.toReal < r := by
        have := (ENNReal.toReal_lt_toReal hw_top ENNReal.ofReal_ne_top).mpr hw
        simpa [ENNReal.toReal_ofReal hr.le] using this
      let x₁_nn : NNReal := w.toNNReal
      have hsum_norm : Summable (fun n ↦ ‖p n‖ * (x₁_nn : ℝ) ^ n) := by
        have hsum_a := summable_norm_mul_pow_of_eventually_nonneg hge
          (hconv w.toReal ⟨hx₁_pos, hx₁_lt⟩)
        simpa only [p, x₁_nn, ENNReal.coe_toNNReal_eq_toReal,
          FormalMultilinearSeries.ofScalars_norm] using hsum_a
      have hle : (x₁_nn : ENNReal) ≤ p.radius := p.le_radius_of_summable_norm hsum_norm
      rwa [show (x₁_nn : ENNReal) = w from ENNReal.coe_toNNReal hw_top] at hle
  have hr_pos : 0 < ENNReal.ofReal r := ENNReal.ofReal_pos.mpr hr
  have hp_ball : HasFPowerSeriesOnBall p.sum p 0 (ENNReal.ofReal r) :=
    (p.hasFPowerSeriesOnBall (hr_pos.trans_le hrad)).mono hr_pos hrad
  have hsum_eq : p.sum = fun x : ℝ ↦ ∑' n : ℕ, a n * x ^ n := by
    ext x
    simp [FormalMultilinearSeries.sum, p, smul_eq_mul, mul_comm]
  rwa [hsum_eq] at hp_ball

/-- An NP-type power series converging at every point of $(0, r)$ ($r > 0$) has radius of
convergence at least $r$ and defines a real-analytic function on $(0, r)$. -/
theorem analyticOnNhd_powerSeries_of_isNPTypeSeq {a : ℕ → ℝ} {r : ℝ} (hr : 0 < r)
    (ha : IsNPTypeSeq a) (hconv : ∀ x ∈ Set.Ioo 0 r, Summable (fun n ↦ a n * x ^ n)) :
    AnalyticOnNhd ℝ (fun x : ℝ ↦ ∑' n : ℕ, a n * x ^ n) (Set.Ioo 0 r) := by
  rcases ha with ⟨m, _, hge, _⟩
  have hball := hasFPowerSeriesOnBall_of_eventually_nonneg hr hge hconv
  refine hball.analyticOnNhd.mono fun x hx ↦ ?_
  rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs, abs_of_pos hx.1]
  exact ENNReal.ofReal_lt_ofReal_iff hr |>.mpr hx.2

/-- An NP-type power series converging on $(0, r)$ ($r > 0$) is smooth ($C^\infty$) on $(0, r)$. -/
theorem contDiffOn_powerSeries_of_isNPTypeSeq {a : ℕ → ℝ} {r : ℝ} (hr : 0 < r)
    (ha : IsNPTypeSeq a) (hconv : ∀ x ∈ Set.Ioo 0 r, Summable (fun n ↦ a n * x ^ n)) :
    ContDiffOn ℝ ∞ (fun x : ℝ ↦ ∑' n : ℕ, a n * x ^ n) (Set.Ioo 0 r) :=
  (analyticOnNhd_powerSeries_of_isNPTypeSeq hr ha hconv).contDiffOn_of_completeSpace

/-- An NP-type power series converging on $(0, r)$ ($r > 0$) is differentiable on $(0, r)$. -/
theorem differentiableOn_powerSeries_of_isNPTypeSeq {a : ℕ → ℝ} {r : ℝ} (hr : 0 < r)
    (ha : IsNPTypeSeq a) (hconv : ∀ x ∈ Set.Ioo 0 r, Summable (fun n ↦ a n * x ^ n)) :
    DifferentiableOn ℝ (fun x : ℝ ↦ ∑' n : ℕ, a n * x ^ n) (Set.Ioo 0 r) :=
  (contDiffOn_powerSeries_of_isNPTypeSeq hr ha hconv).differentiableOn (by simp)

/-- An NP-type power series converging on $(0, r)$ ($r > 0$) is continuous on $(0, r)$. -/
theorem continuousOn_powerSeries_of_isNPTypeSeq {a : ℕ → ℝ} {r : ℝ} (hr : 0 < r)
    (ha : IsNPTypeSeq a) (hconv : ∀ x ∈ Set.Ioo 0 r, Summable (fun n ↦ a n * x ^ n)) :
    ContinuousOn (fun x : ℝ ↦ ∑' n : ℕ, a n * x ^ n) (Set.Ioo 0 r) :=
  (analyticOnNhd_powerSeries_of_isNPTypeSeq hr ha hconv).continuousOn

private lemma powerSeries_div_pow_split {a : ℕ → ℝ} {x : ℝ} (hx : 0 < x) (m : ℕ)
    (hconv : Summable (fun n ↦ a n * x ^ n)) :
    (∑' n : ℕ, a n * x ^ n) / x ^ m =
      (∑ n ∈ Finset.range (m + 1), (a n * x ^ n) / x ^ m) +
        ∑' k : ℕ, a (k + (m + 1)) * x ^ (k + 1) := by
  have hdiv : Summable (fun n ↦ (a n * x ^ n) / x ^ m) := hconv.div_const (x ^ m)
  rw [← tsum_div_const, ← hdiv.sum_add_tsum_nat_add (m + 1)]
  congr 1
  refine tsum_congr fun k ↦ ?_
  have hpow : x ^ (k + (m + 1)) = x ^ (k + 1) * x ^ m := by
    rw [show k + (m + 1) = (k + 1) + m by omega, pow_add]
  have hxm : x ^ m ≠ 0 := (pow_pos hx m).ne'
  rw [hpow, ← mul_assoc, mul_div_cancel_right₀ _ hxm]

private lemma summable_tail_shift {a : ℕ → ℝ} {x : ℝ} (hx : 0 < x) (m : ℕ)
    (hconv : Summable (fun n ↦ a n * x ^ n)) :
    Summable (fun k ↦ a (k + (m + 1)) * x ^ (k + 1)) := by
  have hdiv : Summable (fun n ↦ (a n * x ^ n) / x ^ m) := hconv.div_const (x ^ m)
  have hshift := (summable_nat_add_iff (m + 1)).mpr hdiv
  refine hshift.congr fun k ↦ ?_
  have hpow : x ^ (k + (m + 1)) = x ^ (k + 1) * x ^ m := by
    rw [show k + (m + 1) = (k + 1) + m by omega, pow_add]
  have hxm : x ^ m ≠ 0 := (pow_pos hx m).ne'
  rw [hpow, ← mul_assoc, mul_div_cancel_right₀ _ hxm]

/-- If $a_n \le 0$ for $n \le m$, $a_n \ge 0$ for $n > m$, and $a_{n_2} > 0$ for some $n_2 > m$,
then $x \mapsto (\sum_{n=0}^\infty a_n x^n) / x^m$ is strictly increasing on $(0, r)$. -/
theorem strictMonoOn_div_pow_of_isNPTypeSeq {a : ℕ → ℝ} {r : ℝ} {m : ℕ}
    (hle : ∀ n ≤ m, a n ≤ 0) (hge : ∀ n > m, 0 ≤ a n) (hgt : ∃ n > m, 0 < a n)
    (hconv : ∀ x ∈ Set.Ioo 0 r, Summable (fun n ↦ a n * x ^ n)) :
    StrictMonoOn (fun x : ℝ ↦ (∑' n : ℕ, a n * x ^ n) / x ^ m) (Set.Ioo 0 r) := by
  intro x hx y hy hxy
  dsimp only
  rw [powerSeries_div_pow_split hx.1 m (hconv x hx),
    powerSeries_div_pow_split hy.1 m (hconv y hy)]
  have hhead : ∑ n ∈ Finset.range (m + 1), (a n * x ^ n) / x ^ m ≤
      ∑ n ∈ Finset.range (m + 1), (a n * y ^ n) / y ^ m := by
    refine Finset.sum_le_sum fun n hn ↦ ?_
    have hnm : n ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    have hxm : 0 < x ^ m := pow_pos hx.1 m
    have hym : 0 < y ^ m := pow_pos hy.1 m
    rw [div_le_div_iff₀ hxm hym]
    have hpow_sub : x ^ (m - n) ≤ y ^ (m - n) := pow_le_pow_left₀ hx.1.le hxy.le (m - n)
    have hxy_pow : x ^ m * y ^ n ≤ x ^ n * y ^ m := by
      have hm_eq : n + (m - n) = m := Nat.add_sub_of_le hnm
      calc
        x ^ m * y ^ n = (x ^ n * y ^ n) * x ^ (m - n) := by
          conv_lhs => rw [← hm_eq, pow_add]
          ring
        _ ≤ (x ^ n * y ^ n) * y ^ (m - n) :=
          mul_le_mul_of_nonneg_left hpow_sub (mul_nonneg (pow_nonneg hx.1.le n)
            (pow_nonneg hy.1.le n))
        _ = x ^ n * y ^ m := by
          rw [mul_assoc, ← pow_add, hm_eq]
    have han := mul_le_mul_of_nonpos_left hxy_pow (hle n hnm)
    linarith
  rcases hgt with ⟨n₂, hn₂_gt, hn₂_pos⟩
  let k₀ : ℕ := n₂ - (m + 1)
  have hk₀_eq : k₀ + (m + 1) = n₂ := by omega
  have htail : ∑' k : ℕ, a (k + (m + 1)) * x ^ (k + 1) <
      ∑' k : ℕ, a (k + (m + 1)) * y ^ (k + 1) := by
    refine Summable.tsum_lt_tsum_of_nonneg (i := k₀)
      (fun k ↦ mul_nonneg (hge (k + (m + 1)) (by omega)) (pow_nonneg hx.1.le (k + 1)))
      (fun k ↦ mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hx.1.le hxy.le (k + 1)) (hge (k + (m + 1)) (by omega)))
      ?_ (summable_tail_shift hy.1 m (hconv y hy))
    rw [hk₀_eq]
    exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hxy hx.1.le (Nat.succ_ne_zero k₀)) hn₂_pos
  exact add_lt_add_of_le_of_lt hhead htail

/-- Every NP-type power series converging on $(0, r)$ admits a cutoff $m \in \mathbb{N}$ such that
$x \mapsto (\sum_{n=0}^\infty a_n x^n) / x^m$ is strictly increasing on $(0, r)$. -/
theorem exists_strictMonoOn_div_pow_of_isNPTypeSeq {a : ℕ → ℝ} {r : ℝ}
    (ha : IsNPTypeSeq a) (hconv : ∀ x ∈ Set.Ioo 0 r, Summable (fun n ↦ a n * x ^ n)) :
    ∃ m : ℕ, StrictMonoOn (fun x : ℝ ↦ (∑' n : ℕ, a n * x ^ n) / x ^ m) (Set.Ioo 0 r) := by
  rcases ha with ⟨m, ⟨hle, _⟩, ⟨hge, hgt⟩⟩
  exact ⟨m, strictMonoOn_div_pow_of_isNPTypeSeq hle hge hgt hconv⟩

/-- An NP-type power series converging on $(0, r)$ ($r > 0$) is strictly negative on some right
neighborhood $(0, \delta) \subseteq (0, r)$ of $0$. -/
theorem exists_Ioo_neg_of_isNPTypeSeq {a : ℕ → ℝ} {r : ℝ} (hr : 0 < r)
    (ha : IsNPTypeSeq a) (hconv : ∀ x ∈ Set.Ioo 0 r, Summable (fun n ↦ a n * x ^ n)) :
    ∃ δ ∈ Set.Ioo 0 r, ∀ x ∈ Set.Ioo 0 δ, ∑' n : ℕ, a n * x ^ n < 0 := by
  rcases ha with ⟨m, ⟨hle, ⟨n₁, hn₁_le, hn₁_neg⟩⟩, ⟨hge, _⟩⟩
  let x₁ : ℝ := min (r / 2) (1 / 2)
  have hx₁_pos : 0 < x₁ := by positivity
  have hx₁_lt_r : x₁ < r := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hx₁_le_one : x₁ ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hx₁_mem : x₁ ∈ Set.Ioo 0 r := ⟨hx₁_pos, hx₁_lt_r⟩
  have hsum_x₁ : Summable (fun k ↦ a (k + (m + 1)) * x₁ ^ k) := by
    have h1 := summable_tail_shift hx₁_pos m (hconv x₁ hx₁_mem)
    have h2 : Summable (fun k ↦ (a (k + (m + 1)) * x₁ ^ (k + 1)) / x₁) := h1.div_const x₁
    refine h2.congr fun k ↦ ?_
    rw [pow_succ, ← mul_assoc, mul_div_cancel_right₀ _ hx₁_pos.ne']
  let M : ℝ := ∑' k : ℕ, a (k + (m + 1)) * x₁ ^ k
  have hM_nonneg : 0 ≤ M := tsum_nonneg fun k ↦
    mul_nonneg (hge (k + (m + 1)) (by omega)) (pow_nonneg hx₁_pos.le k)
  let δ : ℝ := min x₁ ((-a n₁) / (2 * (M + 1)))
  have hδ_pos : 0 < δ := lt_min hx₁_pos (div_pos (neg_pos.mpr hn₁_neg) (by linarith))
  have hδ_lt_r : δ < r := lt_of_le_of_lt (min_le_left _ _) hx₁_lt_r
  refine ⟨δ, ⟨hδ_pos, hδ_lt_r⟩, fun x hx ↦ ?_⟩
  have hx_lt_r : x < r := hx.2.trans hδ_lt_r
  have hx_le_x₁ : x ≤ x₁ := hx.2.le.trans (min_le_left _ _)
  have hx_le_one : x ≤ 1 := hx_le_x₁.trans hx₁_le_one
  have hxm_pos : 0 < x ^ m := pow_pos hx.1 m
  suffices hdiv : (∑' n : ℕ, a n * x ^ n) / x ^ m < 0 by
    simpa using (div_lt_iff₀ hxm_pos).mp hdiv
  rw [powerSeries_div_pow_split hx.1 m (hconv x ⟨hx.1, hx_lt_r⟩)]
  have hn₁_mem : n₁ ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hn₁_le)
  have hhead_le : ∑ n ∈ Finset.range (m + 1), (a n * x ^ n) / x ^ m ≤ a n₁ := by
    have hsingle : ∑ n ∈ Finset.range (m + 1), (a n * x ^ n) / x ^ m ≤
        (a n₁ * x ^ n₁) / x ^ m := by
      rw [← Finset.add_sum_erase _ _ hn₁_mem]
      have hrest : ∑ n ∈ (Finset.range (m + 1)).erase n₁, (a n * x ^ n) / x ^ m ≤ 0 := by
        refine Finset.sum_nonpos fun n hn ↦ ?_
        have hnm : n ≤ m :=
          Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_erase.mp hn).2)
        exact div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (hle n hnm) (pow_nonneg hx.1.le n)) hxm_pos.le
      linarith
    have hpow_le : x ^ m ≤ x ^ n₁ := by
      have hm_eq : n₁ + (m - n₁) = m := Nat.add_sub_of_le hn₁_le
      rw [← hm_eq, pow_add]
      exact mul_le_of_le_one_right (pow_nonneg hx.1.le n₁) (pow_le_one₀ hx.1.le hx_le_one)
    have hn₁_div : (a n₁ * x ^ n₁) / x ^ m ≤ a n₁ := by
      rw [div_le_iff₀ hxm_pos]
      exact mul_le_mul_of_nonpos_left hpow_le hn₁_neg.le
    exact hsingle.trans hn₁_div
  have htail_le : ∑' k : ℕ, a (k + (m + 1)) * x ^ (k + 1) ≤ x * M := by
    rw [← tsum_mul_left]
    refine (summable_tail_shift hx.1 m (hconv x ⟨hx.1, hx_lt_r⟩)).tsum_le_tsum (fun k ↦ ?_)
      (hsum_x₁.mul_left x)
    calc
      a (k + (m + 1)) * x ^ (k + 1) = x * (a (k + (m + 1)) * x ^ k) := by
        rw [pow_succ]; ring
      _ ≤ x * (a (k + (m + 1)) * x₁ ^ k) := by
        refine mul_le_mul_of_nonneg_left ?_ hx.1.le
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1.le hx_le_x₁ k)
          (hge (k + (m + 1)) (by omega))
  have hx_lt_bound : x < (-a n₁) / (2 * (M + 1)) :=
    lt_of_lt_of_le hx.2 (min_le_right _ _)
  have hxM : x * M < (-a n₁) / 2 := by
    have hM1 : 0 < 2 * (M + 1) := by linarith
    have h1 : x * (2 * (M + 1)) < -a n₁ := (lt_div_iff₀ hM1).mp hx_lt_bound
    nlinarith
  linarith

/-- For an NP-type power series $S(x) = \sum_{n=0}^\infty a_n x^n$ converging on $(0, r)$ ($r > 0$),
there exists a unique extended-real left boundary limit $L \in (-\infty, +\infty]$ as
$x \to r^-$. -/
theorem exists_tendsto_ereal_leftLim_of_isNPTypeSeq {a : ℕ → ℝ} {r : ℝ} (hr : 0 < r)
    (ha : IsNPTypeSeq a) (hconv : ∀ x ∈ Set.Ioo 0 r, Summable (fun n ↦ a n * x ^ n)) :
    ∃! L : EReal, ⊥ < L ∧
      Tendsto (fun x : ℝ ↦ ((∑' n : ℕ, a n * x ^ n : ℝ) : EReal)) (𝓝[<] r) (𝓝 L) := by
  rcases ha with ⟨m, _, hge, _⟩
  let P : ℝ → ℝ := fun x ↦ ∑ n ∈ Finset.range (m + 1), a n * x ^ n
  let R : ℝ → ℝ := fun x ↦ ∑' k : ℕ, a (k + (m + 1)) * x ^ (k + (m + 1))
  have hP_cont : Continuous P := by
    dsimp only [P]
    fun_prop
  have hP_lim : Tendsto (fun x : ℝ ↦ (P x : EReal)) (𝓝[<] r) (𝓝 (P r : EReal)) :=
    EReal.tendsto_coe.mpr (hP_cont.tendsto r |>.mono_left nhdsWithin_le_nhds)
  have hR_mono : MonotoneOn (fun x : ℝ ↦ (R x : EReal)) (Set.Ioo 0 r) := by
    intro x hx y hy hxy
    rw [EReal.coe_le_coe_iff]
    refine ((summable_nat_add_iff (m + 1)).mpr (hconv x hx)).tsum_le_tsum (fun k ↦ ?_)
      ((summable_nat_add_iff (m + 1)).mpr (hconv y hy))
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1.le hxy _)
      (hge (k + (m + 1)) (by omega))
  let M_ereal : EReal := sSup ((fun x : ℝ ↦ (R x : EReal)) '' Set.Ioo 0 r)
  have hR_lim : Tendsto (fun x : ℝ ↦ (R x : EReal)) (𝓝[<] r) (𝓝 M_ereal) :=
    hR_mono.tendsto_nhdsWithin_Ioo_left (Set.nonempty_Ioo.mpr hr) (OrderTop.bddAbove _)
  have hM_nonneg : (0 : EReal) ≤ M_ereal := by
    have hmid : r / 2 ∈ Set.Ioo 0 r := ⟨by linarith, by linarith⟩
    have hR_nonneg : 0 ≤ R (r / 2) :=
      tsum_nonneg fun k ↦ mul_nonneg (hge (k + (m + 1)) (by omega))
        (pow_nonneg hmid.1.le _)
    have hmem : (R (r / 2) : EReal) ∈ (fun x : ℝ ↦ (R x : EReal)) '' Set.Ioo 0 r :=
      ⟨r / 2, hmid, rfl⟩
    exact (EReal.coe_nonneg.mpr hR_nonneg).trans (le_csSup (OrderTop.bddAbove _) hmem)
  let L : EReal := (P r : EReal) + M_ereal
  have hadd_cont : ContinuousAt (fun p : EReal × EReal ↦ p.1 + p.2) ((P r : EReal), M_ereal) :=
    EReal.continuousAt_add (Or.inl (EReal.coe_ne_top _)) (Or.inl (EReal.coe_ne_bot _))
  have hPR_lim : Tendsto (fun x : ℝ ↦ (P x : EReal) + (R x : EReal)) (𝓝[<] r) (𝓝 L) :=
    hadd_cont.tendsto.comp (hP_lim.prodMk_nhds hR_lim)
  have hS_lim : Tendsto (fun x : ℝ ↦ ((∑' n : ℕ, a n * x ^ n : ℝ) : EReal)) (𝓝[<] r) (𝓝 L) := by
    refine hPR_lim.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hr] with x hx
    rw [← EReal.coe_add, ← (hconv x hx).sum_add_tsum_nat_add (m + 1)]
  have hL_gt_bot : ⊥ < L := by
    have h1 : (P r : EReal) ≤ L := by
      simpa only [L, add_zero] using add_le_add_right hM_nonneg (P r : EReal)
    exact (EReal.bot_lt_coe (P r)).trans_le h1
  refine ⟨L, ⟨hL_gt_bot, hS_lim⟩, fun L' ⟨_, hL'_lim⟩ ↦ ?_⟩
  exact tendsto_nhds_unique hL'_lim hS_lim

/-! ### Sign rule and unique-zero dichotomy for NP-type power series -/

/-- If an NP-type power series $S(x) = \sum_{n=0}^\infty a_n x^n$ converges on $(0, r)$ ($r > 0$)
and its extended-real left boundary limit $L = S(r^-)$ satisfies $L \le 0$, then $S(x) < 0$ for
all $x \in (0, r)$. -/
theorem npType_powerSeries_neg_of_leftLim_nonpos {a : ℕ → ℝ} {r : ℝ} {L : EReal}
    (hr : 0 < r) (ha : IsNPTypeSeq a)
    (hconv : ∀ x ∈ Set.Ioo 0 r, Summable (fun n ↦ a n * x ^ n))
    (hlim : Tendsto (fun x : ℝ ↦ ((∑' n : ℕ, a n * x ^ n : ℝ) : EReal)) (𝓝[<] r) (𝓝 L))
    (hL : L ≤ 0) :
    ∀ x ∈ Set.Ioo 0 r, ∑' n : ℕ, a n * x ^ n < 0 := by
  rcases ha with ⟨m, ⟨hle, _⟩, ⟨hge, hgt⟩⟩
  have hmono := strictMonoOn_div_pow_of_isNPTypeSeq hle hge hgt hconv
  intro x hx
  by_contra hnot
  have hSx : 0 ≤ ∑' n : ℕ, a n * x ^ n := not_lt.mp hnot
  set y : ℝ := (x + r) / 2 with hy_def
  have hy_mem : y ∈ Set.Ioo 0 r := ⟨by linarith [hx.1, hx.2, hy_def], by linarith [hx.2, hy_def]⟩
  have hxy : x < y := by linarith [hx.2, hy_def]
  have hyr : y < r := hy_mem.2
  have hSy_div : 0 < (∑' n : ℕ, a n * y ^ n) / y ^ m := by
    have hx_div : 0 ≤ (∑' n : ℕ, a n * x ^ n) / x ^ m :=
      div_nonneg hSx (pow_nonneg hx.1.le m)
    exact hx_div.trans_lt (hmono hx hy_mem hxy)
  have hSy_pos : 0 < ∑' n : ℕ, a n * y ^ n := by
    simpa using (lt_div_iff₀ (pow_pos hy_mem.1 m)).mp hSy_div
  have hev : ∀ᶠ z in 𝓝[<] r, ((∑' n : ℕ, a n * y ^ n : ℝ) : EReal) ≤
      ((∑' n : ℕ, a n * z ^ n : ℝ) : EReal) := by
    filter_upwards [Ioo_mem_nhdsLT hyr] with z hz
    rw [EReal.coe_le_coe_iff]
    have hz_mem : z ∈ Set.Ioo 0 r := ⟨hy_mem.1.trans hz.1, hz.2⟩
    have hdiv_lt : (∑' n : ℕ, a n * y ^ n) / y ^ m < (∑' n : ℕ, a n * z ^ n) / z ^ m :=
      hmono hy_mem hz_mem hz.1
    have hzm_pos : 0 < z ^ m := pow_pos hz_mem.1 m
    have hym_le_zm : y ^ m ≤ z ^ m := pow_le_pow_left₀ hy_mem.1.le hz.1.le m
    have hmul : ((∑' n : ℕ, a n * y ^ n) / y ^ m) * z ^ m < ∑' n : ℕ, a n * z ^ n :=
      (lt_div_iff₀ hzm_pos).mp hdiv_lt
    have hbase : ∑' n : ℕ, a n * y ^ n ≤ ((∑' n : ℕ, a n * y ^ n) / y ^ m) * z ^ m := by
      calc
        ∑' n : ℕ, a n * y ^ n = ((∑' n : ℕ, a n * y ^ n) / y ^ m) * y ^ m := by
          rw [div_mul_cancel₀ _ (pow_pos hy_mem.1 m).ne']
        _ ≤ ((∑' n : ℕ, a n * y ^ n) / y ^ m) * z ^ m :=
          mul_le_mul_of_nonneg_left hym_le_zm hSy_div.le
    exact hbase.trans hmul.le
  have hle_L : ((∑' n : ℕ, a n * y ^ n : ℝ) : EReal) ≤ L :=
    ge_of_tendsto hlim hev
  have hpos_ereal : (0 : EReal) < ((∑' n : ℕ, a n * y ^ n : ℝ) : EReal) :=
    EReal.coe_pos.mpr hSy_pos
  exact not_lt_of_ge hL (hpos_ereal.trans_le hle_L)

/-- Finite-limit specialization: if an NP-type power series converges on $(0, r)$ ($r > 0$) and
tends to a finite real limit $L \le 0$ as $x \to r^-$, then $S(x) < 0$ on $(0, r)$. -/
theorem npType_powerSeries_neg_of_tendsto_nonpos {a : ℕ → ℝ} {r L : ℝ}
    (hr : 0 < r) (ha : IsNPTypeSeq a)
    (hconv : ∀ x ∈ Set.Ioo 0 r, Summable (fun n ↦ a n * x ^ n))
    (hlim : Tendsto (fun x : ℝ ↦ ∑' n : ℕ, a n * x ^ n) (𝓝[<] r) (𝓝 L))
    (hL : L ≤ 0) :
    ∀ x ∈ Set.Ioo 0 r, ∑' n : ℕ, a n * x ^ n < 0 :=
  npType_powerSeries_neg_of_leftLim_nonpos hr ha hconv
    (EReal.tendsto_coe.mpr hlim) (EReal.coe_nonpos.mpr hL)

/-- If an NP-type power series converging on $(0, r)$ ($r > 0$) satisfies $S(x) \le 0$ for all
$x \in (0, r)$, then in fact $S(x) < 0$ for all $x \in (0, r)$. -/
theorem npType_powerSeries_neg_of_nonpos {a : ℕ → ℝ} {r : ℝ}
    (hr : 0 < r) (ha : IsNPTypeSeq a)
    (hconv : ∀ x ∈ Set.Ioo 0 r, Summable (fun n ↦ a n * x ^ n))
    (hnonpos : ∀ x ∈ Set.Ioo 0 r, ∑' n : ℕ, a n * x ^ n ≤ 0) :
    ∀ x ∈ Set.Ioo 0 r, ∑' n : ℕ, a n * x ^ n < 0 := by
  obtain ⟨L, ⟨_, hlim⟩, _⟩ := exists_tendsto_ereal_leftLim_of_isNPTypeSeq hr ha hconv
  have hL : L ≤ 0 := by
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsLT hr] with x hx
    exact EReal.coe_nonpos.mpr (hnonpos x hx)
  exact npType_powerSeries_neg_of_leftLim_nonpos hr ha hconv hlim hL

/-- If an NP-type power series converging on $(0, r)$ ($r > 0$) takes a strictly positive value at
some point $x_2 \in (0, r)$, then it has a unique zero $x_0 \in (0, r)$, with $S < 0$ on
$(0, x_0)$ and $S > 0$ on $(x_0, r)$. -/
theorem npType_powerSeries_unique_zero_of_exists_pos {a : ℕ → ℝ} {r : ℝ}
    (hr : 0 < r) (ha : IsNPTypeSeq a)
    (hconv : ∀ x ∈ Set.Ioo 0 r, Summable (fun n ↦ a n * x ^ n))
    (hpos : ∃ x₂ ∈ Set.Ioo 0 r, 0 < ∑' n : ℕ, a n * x₂ ^ n) :
    ∃! x₀ : ℝ, x₀ ∈ Set.Ioo 0 r ∧
      (∀ x ∈ Set.Ioo 0 x₀, ∑' n : ℕ, a n * x ^ n < 0) ∧
      ∑' n : ℕ, a n * x₀ ^ n = 0 ∧
      (∀ x ∈ Set.Ioo x₀ r, 0 < ∑' n : ℕ, a n * x ^ n) := by
  let S : ℝ → ℝ := fun x ↦ ∑' n : ℕ, a n * x ^ n
  have hcont : ContinuousOn S (Set.Ioo 0 r) :=
    continuousOn_powerSeries_of_isNPTypeSeq hr ha hconv
  obtain ⟨δ, hδ_mem, hδ_neg⟩ := exists_Ioo_neg_of_isNPTypeSeq hr ha hconv
  rcases hpos with ⟨x₂, hx₂_mem, hx₂_pos⟩
  rcases ha with ⟨m, ⟨hle, _⟩, ⟨hge, hgt⟩⟩
  have hmono := strictMonoOn_div_pow_of_isNPTypeSeq hle hge hgt hconv
  have hmin_pos : 0 < min δ x₂ := lt_min hδ_mem.1 hx₂_mem.1
  set x₁ : ℝ := min δ x₂ / 2 with hx₁_def
  have hx₁_pos : 0 < x₁ := by linarith [hmin_pos, hx₁_def]
  have hx₁_lt_min : x₁ < min δ x₂ := by linarith [hmin_pos, hx₁_def]
  have hx₁_lt_δ : x₁ < δ := hx₁_lt_min.trans_le (min_le_left _ _)
  have hx₁_lt_x₂ : x₁ < x₂ := hx₁_lt_min.trans_le (min_le_right _ _)
  have hSx₁ : S x₁ < 0 := hδ_neg x₁ ⟨hx₁_pos, hx₁_lt_δ⟩
  have hsub : Set.Icc x₁ x₂ ⊆ Set.Ioo 0 r :=
    fun x hx ↦ ⟨hx₁_pos.trans_le hx.1, hx.2.trans_lt hx₂_mem.2⟩
  have hzero_mem : (0 : ℝ) ∈ S '' Set.Icc x₁ x₂ :=
    intermediate_value_Icc hx₁_lt_x₂.le (hcont.mono hsub) ⟨hSx₁.le, hx₂_pos.le⟩
  rcases hzero_mem with ⟨x₀, hx₀_icc, hx₀_zero⟩
  have hx₀_mem : x₀ ∈ Set.Ioo 0 r := hsub hx₀_icc
  have hx₀_neg : ∀ x ∈ Set.Ioo 0 x₀, S x < 0 := by
    intro x hx
    have hx_mem : x ∈ Set.Ioo 0 r := ⟨hx.1, hx.2.trans hx₀_mem.2⟩
    have hdiv : S x / x ^ m < 0 := by
      have h1 := hmono hx_mem hx₀_mem hx.2
      simpa [S, hx₀_zero] using h1
    simpa using (div_lt_iff₀ (pow_pos hx.1 m)).mp hdiv
  have hx₀_pos : ∀ x ∈ Set.Ioo x₀ r, 0 < S x := by
    intro x hx
    have hx_mem : x ∈ Set.Ioo 0 r := ⟨hx₀_mem.1.trans hx.1, hx.2⟩
    have hdiv : 0 < S x / x ^ m := by
      have h1 := hmono hx₀_mem hx_mem hx.1
      simpa [S, hx₀_zero] using h1
    simpa using (lt_div_iff₀ (pow_pos hx_mem.1 m)).mp hdiv
  refine ⟨x₀, ⟨hx₀_mem, hx₀_neg, hx₀_zero, hx₀_pos⟩, fun y ⟨hy_mem, _, hy_zero, _⟩ ↦ ?_⟩
  refine hmono.injOn hy_mem hx₀_mem ?_
  simp [S, hy_zero, hx₀_zero]

/-- If an NP-type power series $S(x) = \sum_{n=0}^\infty a_n x^n$ converges on $(0, r)$ ($r > 0$)
and its extended-real left boundary limit $L = S(r^-) \in (-\infty, +\infty]$ satisfies $L > 0$
(including both finite $L > 0$ and $L = +\infty$), then there exists a unique $x_0 \in (0, r)$
such that $S(x) < 0$ on $(0, x_0)$, $S(x_0) = 0$, and $S(x) > 0$ on $(x_0, r)$. -/
theorem npType_powerSeries_unique_zero_of_leftLim_pos {a : ℕ → ℝ} {r : ℝ} {L : EReal}
    (hr : 0 < r) (ha : IsNPTypeSeq a)
    (hconv : ∀ x ∈ Set.Ioo 0 r, Summable (fun n ↦ a n * x ^ n))
    (hlim : Tendsto (fun x : ℝ ↦ ((∑' n : ℕ, a n * x ^ n : ℝ) : EReal)) (𝓝[<] r) (𝓝 L))
    (hL : 0 < L) :
    ∃! x₀ : ℝ, x₀ ∈ Set.Ioo 0 r ∧
      (∀ x ∈ Set.Ioo 0 x₀, ∑' n : ℕ, a n * x ^ n < 0) ∧
      ∑' n : ℕ, a n * x₀ ^ n = 0 ∧
      (∀ x ∈ Set.Ioo x₀ r, 0 < ∑' n : ℕ, a n * x ^ n) := by
  have hev_pos : ∀ᶠ x in 𝓝[<] r,
      (0 : EReal) < ((∑' n : ℕ, a n * x ^ n : ℝ) : EReal) :=
    hlim.eventually (Ioi_mem_nhds hL)
  have hev : ∀ᶠ x in 𝓝[<] r, x ∈ Set.Ioo 0 r ∧ 0 < ∑' n : ℕ, a n * x ^ n := by
    filter_upwards [Ioo_mem_nhdsLT hr, hev_pos] with x hx hpos
    exact ⟨hx, EReal.coe_pos.mp hpos⟩
  exact npType_powerSeries_unique_zero_of_exists_pos hr ha hconv hev.exists

/-- Finite-limit specialization: if an NP-type power series converges on $(0, r)$ ($r > 0$) and
tends to a finite real limit $L > 0$ as $x \to r^-$, then it has a unique zero $x_0 \in (0, r)$
with $S < 0$ on $(0, x_0)$ and $S > 0$ on $(x_0, r)$. -/
theorem npType_powerSeries_unique_zero_of_tendsto_pos {a : ℕ → ℝ} {r L : ℝ}
    (hr : 0 < r) (ha : IsNPTypeSeq a)
    (hconv : ∀ x ∈ Set.Ioo 0 r, Summable (fun n ↦ a n * x ^ n))
    (hlim : Tendsto (fun x : ℝ ↦ ∑' n : ℕ, a n * x ^ n) (𝓝[<] r) (𝓝 L))
    (hL : 0 < L) :
    ∃! x₀ : ℝ, x₀ ∈ Set.Ioo 0 r ∧
      (∀ x ∈ Set.Ioo 0 x₀, ∑' n : ℕ, a n * x ^ n < 0) ∧
      ∑' n : ℕ, a n * x₀ ^ n = 0 ∧
      (∀ x ∈ Set.Ioo x₀ r, 0 < ∑' n : ℕ, a n * x ^ n) :=
  npType_powerSeries_unique_zero_of_leftLim_pos hr ha hconv
    (EReal.tendsto_coe.mpr hlim) (EReal.coe_pos.mpr hL)

/-- Unconditional sign dichotomy for an NP-type power series converging on $(0, r)$ ($r > 0$):
either $S(x) < 0$ for all $x \in (0, r)$, or there exists a unique $x_0 \in (0, r)$ with $S < 0$
on $(0, x_0)$, $S(x_0) = 0$, and $S > 0$ on $(x_0, r)$. -/
theorem npType_powerSeries_dichotomy {a : ℕ → ℝ} {r : ℝ}
    (hr : 0 < r) (ha : IsNPTypeSeq a)
    (hconv : ∀ x ∈ Set.Ioo 0 r, Summable (fun n ↦ a n * x ^ n)) :
    (∀ x ∈ Set.Ioo 0 r, ∑' n : ℕ, a n * x ^ n < 0) ∨
      (∃! x₀ : ℝ, x₀ ∈ Set.Ioo 0 r ∧
        (∀ x ∈ Set.Ioo 0 x₀, ∑' n : ℕ, a n * x ^ n < 0) ∧
        ∑' n : ℕ, a n * x₀ ^ n = 0 ∧
        (∀ x ∈ Set.Ioo x₀ r, 0 < ∑' n : ℕ, a n * x ^ n)) := by
  obtain ⟨L, ⟨_, hlim⟩, _⟩ := exists_tendsto_ereal_leftLim_of_isNPTypeSeq hr ha hconv
  rcases le_or_gt L 0 with hL | hL
  · exact Or.inl (npType_powerSeries_neg_of_leftLim_nonpos hr ha hconv hlim hL)
  · exact Or.inr (npType_powerSeries_unique_zero_of_leftLim_pos hr ha hconv hlim hL)

/-! ### Interval sign propagation rules for NP-type power series -/

/-- If an NP-type power series converging on $(0, r)$ ($r > 0$) satisfies $S(x_1) \le 0$ at
$x_1 \in (0, r)$, then $S(x) < 0$ for all $x \in (0, x_1)$. -/
theorem npType_powerSeries_neg_on_Ioo_of_nonpos {a : ℕ → ℝ} {r x₁ : ℝ}
    (ha : IsNPTypeSeq a) (hconv : ∀ x ∈ Set.Ioo 0 r, Summable (fun n ↦ a n * x ^ n))
    (hx₁ : x₁ ∈ Set.Ioo 0 r) (hSx₁ : ∑' n : ℕ, a n * x₁ ^ n ≤ 0) :
    ∀ x ∈ Set.Ioo 0 x₁, ∑' n : ℕ, a n * x ^ n < 0 := by
  rcases ha with ⟨m, ⟨hle, _⟩, ⟨hge, hgt⟩⟩
  have hmono := strictMonoOn_div_pow_of_isNPTypeSeq hle hge hgt hconv
  intro x hx
  have hx_mem : x ∈ Set.Ioo 0 r := ⟨hx.1, hx.2.trans hx₁.2⟩
  have hdiv_lt : (∑' n : ℕ, a n * x ^ n) / x ^ m < (∑' n : ℕ, a n * x₁ ^ n) / x₁ ^ m :=
    hmono hx_mem hx₁ hx.2
  have hdiv_neg : (∑' n : ℕ, a n * x ^ n) / x ^ m < 0 :=
    hdiv_lt.trans_le (div_nonpos_of_nonpos_of_nonneg hSx₁ (pow_nonneg hx₁.1.le m))
  simpa using (div_lt_iff₀ (pow_pos hx.1 m)).mp hdiv_neg

/-- If an NP-type power series converging on $(0, r)$ ($r > 0$) satisfies $S(x_1) < 0$ at
$x_1 \in (0, r)$, then $S(x) < 0$ for all $x \in (0, x_1)$. -/
theorem npType_powerSeries_neg_on_Ioo_of_neg {a : ℕ → ℝ} {r x₁ : ℝ}
    (ha : IsNPTypeSeq a) (hconv : ∀ x ∈ Set.Ioo 0 r, Summable (fun n ↦ a n * x ^ n))
    (hx₁ : x₁ ∈ Set.Ioo 0 r) (hSx₁ : ∑' n : ℕ, a n * x₁ ^ n < 0) :
    ∀ x ∈ Set.Ioo 0 x₁, ∑' n : ℕ, a n * x ^ n < 0 :=
  npType_powerSeries_neg_on_Ioo_of_nonpos ha hconv hx₁ hSx₁.le

/-- If an NP-type power series converging on $(0, r)$ ($r > 0$) satisfies $S(x_2) \ge 0$ at
$x_2 \in (0, r)$, then $S(x) > 0$ for all $x \in (x_2, r)$. -/
theorem npType_powerSeries_pos_on_Ioo_of_nonneg {a : ℕ → ℝ} {r x₂ : ℝ}
    (ha : IsNPTypeSeq a) (hconv : ∀ x ∈ Set.Ioo 0 r, Summable (fun n ↦ a n * x ^ n))
    (hx₂ : x₂ ∈ Set.Ioo 0 r) (hSx₂ : 0 ≤ ∑' n : ℕ, a n * x₂ ^ n) :
    ∀ x ∈ Set.Ioo x₂ r, 0 < ∑' n : ℕ, a n * x ^ n := by
  rcases ha with ⟨m, ⟨hle, _⟩, ⟨hge, hgt⟩⟩
  have hmono := strictMonoOn_div_pow_of_isNPTypeSeq hle hge hgt hconv
  intro x hx
  have hx_mem : x ∈ Set.Ioo 0 r := ⟨hx₂.1.trans hx.1, hx.2⟩
  have hdiv_lt : (∑' n : ℕ, a n * x₂ ^ n) / x₂ ^ m < (∑' n : ℕ, a n * x ^ n) / x ^ m :=
    hmono hx₂ hx_mem hx.1
  have hdiv_pos : 0 < (∑' n : ℕ, a n * x ^ n) / x ^ m :=
    (div_nonneg hSx₂ (pow_nonneg hx₂.1.le m)).trans_lt hdiv_lt
  simpa using (lt_div_iff₀ (pow_pos hx_mem.1 m)).mp hdiv_pos

/-- If an NP-type power series converging on $(0, r)$ ($r > 0$) satisfies $S(x_2) > 0$ at
$x_2 \in (0, r)$, then $S(x) > 0$ for all $x \in (x_2, r)$. -/
theorem npType_powerSeries_pos_on_Ioo_of_pos {a : ℕ → ℝ} {r x₂ : ℝ}
    (ha : IsNPTypeSeq a) (hconv : ∀ x ∈ Set.Ioo 0 r, Summable (fun n ↦ a n * x ^ n))
    (hx₂ : x₂ ∈ Set.Ioo 0 r) (hSx₂ : 0 < ∑' n : ℕ, a n * x₂ ^ n) :
    ∀ x ∈ Set.Ioo x₂ r, 0 < ∑' n : ℕ, a n * x ^ n :=
  npType_powerSeries_pos_on_Ioo_of_nonneg ha hconv hx₂ hSx₂.le

/-- For an NP-type power series converging on $(0, r)$ ($r > 0$) and any $x_0 \in (0, r)$,
separating $(0, x_0)$ where $S < 0$ from $(x_0, r)$ where $S > 0$ is equivalent to $S(x_0) = 0$. -/
theorem npType_powerSeries_sign_change_iff_eq_zero {a : ℕ → ℝ} {r x₀ : ℝ}
    (hr : 0 < r) (ha : IsNPTypeSeq a)
    (hconv : ∀ x ∈ Set.Ioo 0 r, Summable (fun n ↦ a n * x ^ n)) (hx₀ : x₀ ∈ Set.Ioo 0 r) :
    ((∀ x ∈ Set.Ioo 0 x₀, ∑' n : ℕ, a n * x ^ n < 0) ∧
      (∀ x ∈ Set.Ioo x₀ r, 0 < ∑' n : ℕ, a n * x ^ n)) ↔
      ∑' n : ℕ, a n * x₀ ^ n = 0 := by
  refine ⟨fun ⟨hneg, hpos⟩ ↦ ?_, fun h0 ↦
    ⟨npType_powerSeries_neg_on_Ioo_of_nonpos ha hconv hx₀ h0.le,
      npType_powerSeries_pos_on_Ioo_of_nonneg ha hconv hx₀ h0.ge⟩⟩
  have hcontAt : ContinuousAt (fun x : ℝ ↦ ∑' n : ℕ, a n * x ^ n) x₀ :=
    (continuousOn_powerSeries_of_isNPTypeSeq hr ha hconv).continuousAt (isOpen_Ioo.mem_nhds hx₀)
  have hlimL : Tendsto (fun x : ℝ ↦ ∑' n : ℕ, a n * x ^ n) (𝓝[<] x₀)
      (𝓝 (∑' n : ℕ, a n * x₀ ^ n)) := hcontAt.tendsto.mono_left nhdsWithin_le_nhds
  have hlimR : Tendsto (fun x : ℝ ↦ ∑' n : ℕ, a n * x ^ n) (𝓝[>] x₀)
      (𝓝 (∑' n : ℕ, a n * x₀ ^ n)) := hcontAt.tendsto.mono_left nhdsWithin_le_nhds
  have hle : ∑' n : ℕ, a n * x₀ ^ n ≤ 0 := by
    refine le_of_tendsto hlimL ?_
    filter_upwards [Ioo_mem_nhdsLT hx₀.1] with x hx using (hneg x hx).le
  have hge : 0 ≤ ∑' n : ℕ, a n * x₀ ^ n := by
    refine ge_of_tendsto hlimR ?_
    filter_upwards [Ioo_mem_nhdsGT hx₀.2] with x hx using (hpos x hx).le
  exact le_antisymm hle hge

/-! ### Dual theory for PN-type power series -/

private lemma summable_neg_coeff {a : ℕ → ℝ} {r : ℝ}
    (hconv : ∀ x ∈ Set.Ioo 0 r, Summable (fun n ↦ a n * x ^ n)) :
    ∀ x ∈ Set.Ioo 0 r, Summable (fun n ↦ (-a n) * x ^ n) := by
  intro x hx
  simpa only [neg_mul] using (hconv x hx).neg

/-- A PN-type power series converging on $(0, r)$ ($r > 0$) defines a real-analytic function on
$(0, r)$. -/
theorem analyticOnNhd_powerSeries_of_isPNTypeSeq {a : ℕ → ℝ} {r : ℝ} (hr : 0 < r)
    (ha : IsPNTypeSeq a) (hconv : ∀ x ∈ Set.Ioo 0 r, Summable (fun n ↦ a n * x ^ n)) :
    AnalyticOnNhd ℝ (fun x : ℝ ↦ ∑' n : ℕ, a n * x ^ n) (Set.Ioo 0 r) := by
  have hneg := (analyticOnNhd_powerSeries_of_isNPTypeSeq hr ha (summable_neg_coeff hconv)).neg
  have heq : -(fun x : ℝ ↦ ∑' n : ℕ, (-a n) * x ^ n) =
      fun x : ℝ ↦ ∑' n : ℕ, a n * x ^ n := by
    ext x
    simp [neg_mul, tsum_neg]
  rwa [heq] at hneg

/-- A PN-type power series converging on $(0, r)$ ($r > 0$) is smooth ($C^\infty$) on $(0, r)$. -/
theorem contDiffOn_powerSeries_of_isPNTypeSeq {a : ℕ → ℝ} {r : ℝ} (hr : 0 < r)
    (ha : IsPNTypeSeq a) (hconv : ∀ x ∈ Set.Ioo 0 r, Summable (fun n ↦ a n * x ^ n)) :
    ContDiffOn ℝ ∞ (fun x : ℝ ↦ ∑' n : ℕ, a n * x ^ n) (Set.Ioo 0 r) :=
  (analyticOnNhd_powerSeries_of_isPNTypeSeq hr ha hconv).contDiffOn_of_completeSpace

/-- A PN-type power series converging on $(0, r)$ ($r > 0$) is differentiable on $(0, r)$. -/
theorem differentiableOn_powerSeries_of_isPNTypeSeq {a : ℕ → ℝ} {r : ℝ} (hr : 0 < r)
    (ha : IsPNTypeSeq a) (hconv : ∀ x ∈ Set.Ioo 0 r, Summable (fun n ↦ a n * x ^ n)) :
    DifferentiableOn ℝ (fun x : ℝ ↦ ∑' n : ℕ, a n * x ^ n) (Set.Ioo 0 r) :=
  (contDiffOn_powerSeries_of_isPNTypeSeq hr ha hconv).differentiableOn (by simp)

/-- A PN-type power series converging on $(0, r)$ ($r > 0$) is continuous on $(0, r)$. -/
theorem continuousOn_powerSeries_of_isPNTypeSeq {a : ℕ → ℝ} {r : ℝ} (hr : 0 < r)
    (ha : IsPNTypeSeq a) (hconv : ∀ x ∈ Set.Ioo 0 r, Summable (fun n ↦ a n * x ^ n)) :
    ContinuousOn (fun x : ℝ ↦ ∑' n : ℕ, a n * x ^ n) (Set.Ioo 0 r) :=
  (analyticOnNhd_powerSeries_of_isPNTypeSeq hr ha hconv).continuousOn

/-- A PN-type power series converging on $(0, r)$ ($r > 0$) is strictly positive on some right
neighborhood $(0, \delta) \subseteq (0, r)$ of $0$. -/
theorem exists_Ioo_pos_of_isPNTypeSeq {a : ℕ → ℝ} {r : ℝ} (hr : 0 < r)
    (ha : IsPNTypeSeq a) (hconv : ∀ x ∈ Set.Ioo 0 r, Summable (fun n ↦ a n * x ^ n)) :
    ∃ δ ∈ Set.Ioo 0 r, ∀ x ∈ Set.Ioo 0 δ, 0 < ∑' n : ℕ, a n * x ^ n := by
  obtain ⟨δ, hδ_mem, hδ_neg⟩ :=
    exists_Ioo_neg_of_isNPTypeSeq hr ha (summable_neg_coeff hconv)
  refine ⟨δ, hδ_mem, fun x hx ↦ ?_⟩
  simpa only [neg_mul, tsum_neg, Left.neg_neg_iff] using hδ_neg x hx

/-- For a PN-type power series $S(x) = \sum_{n=0}^\infty a_n x^n$ converging on $(0, r)$ ($r > 0$),
there exists a unique extended-real left boundary limit $L \in [-\infty, +\infty)$ as
$x \to r^-$. -/
theorem exists_tendsto_ereal_leftLim_of_isPNTypeSeq {a : ℕ → ℝ} {r : ℝ} (hr : 0 < r)
    (ha : IsPNTypeSeq a) (hconv : ∀ x ∈ Set.Ioo 0 r, Summable (fun n ↦ a n * x ^ n)) :
    ∃! L : EReal, L < ⊤ ∧
      Tendsto (fun x : ℝ ↦ ((∑' n : ℕ, a n * x ^ n : ℝ) : EReal)) (𝓝[<] r) (𝓝 L) := by
  obtain ⟨M, ⟨hM_bot, hM_lim⟩, _⟩ :=
    exists_tendsto_ereal_leftLim_of_isNPTypeSeq hr ha (summable_neg_coeff hconv)
  have hneg_lim : Tendsto (fun x : ℝ ↦ -((∑' n : ℕ, (-a n) * x ^ n : ℝ) : EReal))
      (𝓝[<] r) (𝓝 (-M)) :=
    continuous_neg.continuousAt.tendsto.comp hM_lim
  have hS_lim : Tendsto (fun x : ℝ ↦ ((∑' n : ℕ, a n * x ^ n : ℝ) : EReal))
      (𝓝[<] r) (𝓝 (-M)) := by
    simpa only [neg_mul, tsum_neg, EReal.coe_neg, neg_neg] using hneg_lim
  have hlt_top : -M < ⊤ := by
    simpa only [EReal.neg_bot] using EReal.neg_lt_neg_iff.mpr hM_bot
  exact ⟨-M, ⟨hlt_top, hS_lim⟩, fun L' ⟨_, hL'_lim⟩ ↦ tendsto_nhds_unique hL'_lim hS_lim⟩

/-- If a PN-type power series $S(x) = \sum_{n=0}^\infty a_n x^n$ converges on $(0, r)$ ($r > 0$)
and its extended-real left boundary limit $L = S(r^-)$ satisfies $L \ge 0$, then $S(x) > 0$ for
all $x \in (0, r)$. -/
theorem pnType_powerSeries_pos_of_leftLim_nonneg {a : ℕ → ℝ} {r : ℝ} {L : EReal}
    (hr : 0 < r) (ha : IsPNTypeSeq a)
    (hconv : ∀ x ∈ Set.Ioo 0 r, Summable (fun n ↦ a n * x ^ n))
    (hlim : Tendsto (fun x : ℝ ↦ ((∑' n : ℕ, a n * x ^ n : ℝ) : EReal)) (𝓝[<] r) (𝓝 L))
    (hL : 0 ≤ L) :
    ∀ x ∈ Set.Ioo 0 r, 0 < ∑' n : ℕ, a n * x ^ n := by
  have hlim_neg : Tendsto (fun x : ℝ ↦ ((∑' n : ℕ, (-a n) * x ^ n : ℝ) : EReal))
      (𝓝[<] r) (𝓝 (-L)) := by
    have h1 := continuous_neg.continuousAt.tendsto.comp hlim
    simpa only [Function.comp_def, neg_mul, tsum_neg, EReal.coe_neg] using h1
  have hL_neg : -L ≤ 0 := by simpa using EReal.neg_le_neg_iff.mpr hL
  have hneg := npType_powerSeries_neg_of_leftLim_nonpos hr ha (summable_neg_coeff hconv)
    hlim_neg hL_neg
  intro x hx
  simpa only [neg_mul, tsum_neg, Left.neg_neg_iff] using hneg x hx

/-- Finite-limit specialization: if a PN-type power series converges on $(0, r)$ ($r > 0$) and
tends to a finite real limit $L \ge 0$ as $x \to r^-$, then $S(x) > 0$ on $(0, r)$. -/
theorem pnType_powerSeries_pos_of_tendsto_nonneg {a : ℕ → ℝ} {r L : ℝ}
    (hr : 0 < r) (ha : IsPNTypeSeq a)
    (hconv : ∀ x ∈ Set.Ioo 0 r, Summable (fun n ↦ a n * x ^ n))
    (hlim : Tendsto (fun x : ℝ ↦ ∑' n : ℕ, a n * x ^ n) (𝓝[<] r) (𝓝 L))
    (hL : 0 ≤ L) :
    ∀ x ∈ Set.Ioo 0 r, 0 < ∑' n : ℕ, a n * x ^ n :=
  pnType_powerSeries_pos_of_leftLim_nonneg hr ha hconv
    (EReal.tendsto_coe.mpr hlim) (EReal.coe_nonneg.mpr hL)

/-- If a PN-type power series converging on $(0, r)$ ($r > 0$) satisfies $S(x) \ge 0$ for all
$x \in (0, r)$, then in fact $S(x) > 0$ for all $x \in (0, r)$. -/
theorem pnType_powerSeries_pos_of_nonneg {a : ℕ → ℝ} {r : ℝ}
    (hr : 0 < r) (ha : IsPNTypeSeq a)
    (hconv : ∀ x ∈ Set.Ioo 0 r, Summable (fun n ↦ a n * x ^ n))
    (hnonneg : ∀ x ∈ Set.Ioo 0 r, 0 ≤ ∑' n : ℕ, a n * x ^ n) :
    ∀ x ∈ Set.Ioo 0 r, 0 < ∑' n : ℕ, a n * x ^ n := by
  have hneg : ∀ x ∈ Set.Ioo 0 r, ∑' n : ℕ, (-a n) * x ^ n ≤ 0 := by
    intro x hx
    simpa only [neg_mul, tsum_neg, Left.neg_nonpos_iff] using hnonneg x hx
  have hres := npType_powerSeries_neg_of_nonpos hr ha (summable_neg_coeff hconv) hneg
  intro x hx
  simpa only [neg_mul, tsum_neg, Left.neg_neg_iff] using hres x hx

/-- If a PN-type power series converging on $(0, r)$ ($r > 0$) takes a strictly negative value at
some point $x_2 \in (0, r)$, then it has a unique zero $x_0 \in (0, r)$, with $S > 0$ on
$(0, x_0)$ and $S < 0$ on $(x_0, r)$. -/
theorem pnType_powerSeries_unique_zero_of_exists_neg {a : ℕ → ℝ} {r : ℝ}
    (hr : 0 < r) (ha : IsPNTypeSeq a)
    (hconv : ∀ x ∈ Set.Ioo 0 r, Summable (fun n ↦ a n * x ^ n))
    (hneg : ∃ x₂ ∈ Set.Ioo 0 r, ∑' n : ℕ, a n * x₂ ^ n < 0) :
    ∃! x₀ : ℝ, x₀ ∈ Set.Ioo 0 r ∧
      (∀ x ∈ Set.Ioo 0 x₀, 0 < ∑' n : ℕ, a n * x ^ n) ∧
      ∑' n : ℕ, a n * x₀ ^ n = 0 ∧
      (∀ x ∈ Set.Ioo x₀ r, ∑' n : ℕ, a n * x ^ n < 0) := by
  rcases hneg with ⟨x₂, hx₂, hx₂_neg⟩
  have hpos_neg : ∃ x₂ ∈ Set.Ioo 0 r, 0 < ∑' n : ℕ, (-a n) * x₂ ^ n :=
    ⟨x₂, hx₂, by simpa only [neg_mul, tsum_neg, Left.neg_pos_iff] using hx₂_neg⟩
  obtain ⟨x₀, ⟨hx₀_mem, hx₀_l, hx₀_z, hx₀_r⟩, huniq⟩ :=
    npType_powerSeries_unique_zero_of_exists_pos hr ha (summable_neg_coeff hconv) hpos_neg
  refine ⟨x₀, ⟨hx₀_mem, ?_, ?_, ?_⟩,
    fun y ⟨hy_mem, hy_l, hy_z, hy_r⟩ ↦ huniq y ⟨hy_mem, ?_, ?_, ?_⟩⟩
  · intro x hx
    simpa only [neg_mul, tsum_neg, Left.neg_neg_iff] using hx₀_l x hx
  · simpa only [neg_mul, tsum_neg, neg_eq_zero] using hx₀_z
  · intro x hx
    simpa only [neg_mul, tsum_neg, Left.neg_pos_iff] using hx₀_r x hx
  · intro x hx
    simpa only [neg_mul, tsum_neg, Left.neg_neg_iff] using hy_l x hx
  · simpa only [neg_mul, tsum_neg, neg_eq_zero] using hy_z
  · intro x hx
    simpa only [neg_mul, tsum_neg, Left.neg_pos_iff] using hy_r x hx

/-- If a PN-type power series $S(x) = \sum_{n=0}^\infty a_n x^n$ converges on $(0, r)$ ($r > 0$)
and its extended-real left boundary limit $L = S(r^-) \in [-\infty, +\infty)$ satisfies $L < 0$
(including both finite $L < 0$ and $L = -\infty$), then there exists a unique $x_0 \in (0, r)$
such that $S(x) > 0$ on $(0, x_0)$, $S(x_0) = 0$, and $S(x) < 0$ on $(x_0, r)$. -/
theorem pnType_powerSeries_unique_zero_of_leftLim_neg {a : ℕ → ℝ} {r : ℝ} {L : EReal}
    (hr : 0 < r) (ha : IsPNTypeSeq a)
    (hconv : ∀ x ∈ Set.Ioo 0 r, Summable (fun n ↦ a n * x ^ n))
    (hlim : Tendsto (fun x : ℝ ↦ ((∑' n : ℕ, a n * x ^ n : ℝ) : EReal)) (𝓝[<] r) (𝓝 L))
    (hL : L < 0) :
    ∃! x₀ : ℝ, x₀ ∈ Set.Ioo 0 r ∧
      (∀ x ∈ Set.Ioo 0 x₀, 0 < ∑' n : ℕ, a n * x ^ n) ∧
      ∑' n : ℕ, a n * x₀ ^ n = 0 ∧
      (∀ x ∈ Set.Ioo x₀ r, ∑' n : ℕ, a n * x ^ n < 0) := by
  have hev_neg : ∀ᶠ x in 𝓝[<] r,
      ((∑' n : ℕ, a n * x ^ n : ℝ) : EReal) < (0 : EReal) :=
    hlim.eventually (Iio_mem_nhds hL)
  have hev : ∀ᶠ x in 𝓝[<] r, x ∈ Set.Ioo 0 r ∧ ∑' n : ℕ, a n * x ^ n < 0 := by
    filter_upwards [Ioo_mem_nhdsLT hr, hev_neg] with x hx hneg
    exact ⟨hx, EReal.coe_neg'.mp hneg⟩
  exact pnType_powerSeries_unique_zero_of_exists_neg hr ha hconv hev.exists

/-- Finite-limit specialization: if a PN-type power series converges on $(0, r)$ ($r > 0$) and
tends to a finite real limit $L < 0$ as $x \to r^-$, then it has a unique zero $x_0 \in (0, r)$
with $S > 0$ on $(0, x_0)$ and $S < 0$ on $(x_0, r)$. -/
theorem pnType_powerSeries_unique_zero_of_tendsto_neg {a : ℕ → ℝ} {r L : ℝ}
    (hr : 0 < r) (ha : IsPNTypeSeq a)
    (hconv : ∀ x ∈ Set.Ioo 0 r, Summable (fun n ↦ a n * x ^ n))
    (hlim : Tendsto (fun x : ℝ ↦ ∑' n : ℕ, a n * x ^ n) (𝓝[<] r) (𝓝 L))
    (hL : L < 0) :
    ∃! x₀ : ℝ, x₀ ∈ Set.Ioo 0 r ∧
      (∀ x ∈ Set.Ioo 0 x₀, 0 < ∑' n : ℕ, a n * x ^ n) ∧
      ∑' n : ℕ, a n * x₀ ^ n = 0 ∧
      (∀ x ∈ Set.Ioo x₀ r, ∑' n : ℕ, a n * x ^ n < 0) :=
  pnType_powerSeries_unique_zero_of_leftLim_neg hr ha hconv
    (EReal.tendsto_coe.mpr hlim) (EReal.coe_neg'.mpr hL)

/-- Unconditional sign dichotomy for a PN-type power series converging on $(0, r)$ ($r > 0$):
either $S(x) > 0$ for all $x \in (0, r)$, or there exists a unique $x_0 \in (0, r)$ with $S > 0$
on $(0, x_0)$, $S(x_0) = 0$, and $S < 0$ on $(x_0, r)$. -/
theorem pnType_powerSeries_dichotomy {a : ℕ → ℝ} {r : ℝ}
    (hr : 0 < r) (ha : IsPNTypeSeq a)
    (hconv : ∀ x ∈ Set.Ioo 0 r, Summable (fun n ↦ a n * x ^ n)) :
    (∀ x ∈ Set.Ioo 0 r, 0 < ∑' n : ℕ, a n * x ^ n) ∨
      (∃! x₀ : ℝ, x₀ ∈ Set.Ioo 0 r ∧
        (∀ x ∈ Set.Ioo 0 x₀, 0 < ∑' n : ℕ, a n * x ^ n) ∧
        ∑' n : ℕ, a n * x₀ ^ n = 0 ∧
        (∀ x ∈ Set.Ioo x₀ r, ∑' n : ℕ, a n * x ^ n < 0)) := by
  obtain ⟨L, ⟨_, hlim⟩, _⟩ := exists_tendsto_ereal_leftLim_of_isPNTypeSeq hr ha hconv
  rcases le_or_gt 0 L with hL | hL
  · exact Or.inl (pnType_powerSeries_pos_of_leftLim_nonneg hr ha hconv hlim hL)
  · exact Or.inr (pnType_powerSeries_unique_zero_of_leftLim_neg hr ha hconv hlim hL)

/-- If a PN-type power series converging on $(0, r)$ ($r > 0$) satisfies $S(x_1) \ge 0$ at
$x_1 \in (0, r)$, then $S(x) > 0$ for all $x \in (0, x_1)$. -/
theorem pnType_powerSeries_pos_on_Ioo_of_nonneg {a : ℕ → ℝ} {r x₁ : ℝ}
    (ha : IsPNTypeSeq a) (hconv : ∀ x ∈ Set.Ioo 0 r, Summable (fun n ↦ a n * x ^ n))
    (hx₁ : x₁ ∈ Set.Ioo 0 r) (hSx₁ : 0 ≤ ∑' n : ℕ, a n * x₁ ^ n) :
    ∀ x ∈ Set.Ioo 0 x₁, 0 < ∑' n : ℕ, a n * x ^ n := by
  have hneg := npType_powerSeries_neg_on_Ioo_of_nonpos ha (summable_neg_coeff hconv) hx₁
    (by simpa only [neg_mul, tsum_neg, Left.neg_nonpos_iff] using hSx₁)
  intro x hx
  simpa only [neg_mul, tsum_neg, Left.neg_neg_iff] using hneg x hx

/-- If a PN-type power series converging on $(0, r)$ ($r > 0$) satisfies $S(x_1) > 0$ at
$x_1 \in (0, r)$, then $S(x) > 0$ for all $x \in (0, x_1)$. -/
theorem pnType_powerSeries_pos_on_Ioo_of_pos {a : ℕ → ℝ} {r x₁ : ℝ}
    (ha : IsPNTypeSeq a) (hconv : ∀ x ∈ Set.Ioo 0 r, Summable (fun n ↦ a n * x ^ n))
    (hx₁ : x₁ ∈ Set.Ioo 0 r) (hSx₁ : 0 < ∑' n : ℕ, a n * x₁ ^ n) :
    ∀ x ∈ Set.Ioo 0 x₁, 0 < ∑' n : ℕ, a n * x ^ n :=
  pnType_powerSeries_pos_on_Ioo_of_nonneg ha hconv hx₁ hSx₁.le

/-- If a PN-type power series converging on $(0, r)$ ($r > 0$) satisfies $S(x_2) \le 0$ at
$x_2 \in (0, r)$, then $S(x) < 0$ for all $x \in (x_2, r)$. -/
theorem pnType_powerSeries_neg_on_Ioo_of_nonpos {a : ℕ → ℝ} {r x₂ : ℝ}
    (ha : IsPNTypeSeq a) (hconv : ∀ x ∈ Set.Ioo 0 r, Summable (fun n ↦ a n * x ^ n))
    (hx₂ : x₂ ∈ Set.Ioo 0 r) (hSx₂ : ∑' n : ℕ, a n * x₂ ^ n ≤ 0) :
    ∀ x ∈ Set.Ioo x₂ r, ∑' n : ℕ, a n * x ^ n < 0 := by
  have hSx₂_neg : 0 ≤ ∑' n : ℕ, (-a n) * x₂ ^ n := by
    simpa only [neg_mul, tsum_neg] using neg_nonneg.mpr hSx₂
  have hpos := npType_powerSeries_pos_on_Ioo_of_nonneg ha (summable_neg_coeff hconv) hx₂ hSx₂_neg
  intro x hx
  simpa only [neg_mul, tsum_neg, Left.neg_pos_iff] using hpos x hx

/-- If a PN-type power series converging on $(0, r)$ ($r > 0$) satisfies $S(x_2) < 0$ at
$x_2 \in (0, r)$, then $S(x) < 0$ for all $x \in (x_2, r)$. -/
theorem pnType_powerSeries_neg_on_Ioo_of_neg {a : ℕ → ℝ} {r x₂ : ℝ}
    (ha : IsPNTypeSeq a) (hconv : ∀ x ∈ Set.Ioo 0 r, Summable (fun n ↦ a n * x ^ n))
    (hx₂ : x₂ ∈ Set.Ioo 0 r) (hSx₂ : ∑' n : ℕ, a n * x₂ ^ n < 0) :
    ∀ x ∈ Set.Ioo x₂ r, ∑' n : ℕ, a n * x ^ n < 0 :=
  pnType_powerSeries_neg_on_Ioo_of_nonpos ha hconv hx₂ hSx₂.le

/-- For a PN-type power series converging on $(0, r)$ ($r > 0$) and any $x_0 \in (0, r)$,
separating $(0, x_0)$ where $S > 0$ from $(x_0, r)$ where $S < 0$ is equivalent to $S(x_0) = 0$. -/
theorem pnType_powerSeries_sign_change_iff_eq_zero {a : ℕ → ℝ} {r x₀ : ℝ}
    (hr : 0 < r) (ha : IsPNTypeSeq a)
    (hconv : ∀ x ∈ Set.Ioo 0 r, Summable (fun n ↦ a n * x ^ n)) (hx₀ : x₀ ∈ Set.Ioo 0 r) :
    ((∀ x ∈ Set.Ioo 0 x₀, 0 < ∑' n : ℕ, a n * x ^ n) ∧
      (∀ x ∈ Set.Ioo x₀ r, ∑' n : ℕ, a n * x ^ n < 0)) ↔
      ∑' n : ℕ, a n * x₀ ^ n = 0 := by
  have hiff := npType_powerSeries_sign_change_iff_eq_zero hr ha (summable_neg_coeff hconv) hx₀
  simpa only [neg_mul, tsum_neg, Left.neg_neg_iff, Left.neg_pos_iff, neg_eq_zero] using hiff

/-! ### Concrete non-vacuity witnesses -/

/-- Concrete NP-type coefficient sequence $(-1, 2, 0, 0, \dots)$ whose power series
$S(x) = 2x - 1$ on $(0, 1)$ has finite positive left limit $S(1^-) = 1$ and unique zero
$x_0 = 1/2$. -/
def npWitnessSeq : ℕ → ℝ
  | 0 => -1
  | 1 => 2
  | _ + 2 => 0

theorem npWitnessSeq_def :
    npWitnessSeq = fun n ↦ match n with | 0 => -1 | 1 => 2 | _ + 2 => 0 := by rfl

@[simp, grind =]
theorem npWitnessSeq_zero : npWitnessSeq 0 = -1 := by rfl

@[simp, grind =]
theorem npWitnessSeq_one : npWitnessSeq 1 = 2 := by rfl

@[simp, grind =]
theorem npWitnessSeq_add_two (n : ℕ) : npWitnessSeq (n + 2) = 0 := by rfl

/-- The sequence `npWitnessSeq` is an NP-type sequence (with cutoff $m = 0$). -/
theorem isNPTypeSeq_npWitnessSeq : IsNPTypeSeq npWitnessSeq := by
  refine ⟨0, ⟨⟨fun n hn ↦ ?_, ⟨0, le_rfl, by norm_num⟩⟩,
    ⟨fun n hn ↦ ?_, ⟨1, Nat.zero_lt_one, by norm_num⟩⟩⟩⟩
  · obtain rfl : n = 0 := Nat.eq_zero_of_le_zero hn
    norm_num
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    rcases k with _ | k <;> norm_num

/-- The power series of `npWitnessSeq` is summable at every $x \in \mathbb{R}$. -/
theorem summable_npWitnessSeq (x : ℝ) : Summable (fun n ↦ npWitnessSeq n * x ^ n) := by
  refine summable_of_ne_finset_zero (s := {0, 1}) fun n hn ↦ ?_
  rcases n with _ | _ | k
  · exact absurd (by simp) hn
  · exact absurd (by simp) hn
  · simp

/-- The power series of `npWitnessSeq` evaluates to $2x - 1$ for all $x \in \mathbb{R}$. -/
theorem tsum_npWitnessSeq (x : ℝ) : (∑' n : ℕ, npWitnessSeq n * x ^ n) = 2 * x - 1 := by
  rw [tsum_eq_sum (s := {0, 1})]
  · simp
    ring
  · intro n hn
    rcases n with _ | _ | k
    · exact absurd (by simp) hn
    · exact absurd (by simp) hn
    · simp

/-- Non-vacuity witness instantiating the NP-type unique-zero theorem on `npWitnessSeq` over
$(0, 1)$, confirming the unique zero $x_0 = 1/2$. -/
theorem npWitnessSeq_unique_zero :
    (∃! x₀ : ℝ, x₀ ∈ Set.Ioo 0 (1 : ℝ) ∧
      (∀ x ∈ Set.Ioo 0 x₀, ∑' n : ℕ, npWitnessSeq n * x ^ n < 0) ∧
      ∑' n : ℕ, npWitnessSeq n * x₀ ^ n = 0 ∧
      (∀ x ∈ Set.Ioo x₀ 1, 0 < ∑' n : ℕ, npWitnessSeq n * x ^ n)) ∧
    ∑' n : ℕ, npWitnessSeq n * (1 / 2 : ℝ) ^ n = 0 := by
  have hlim : Tendsto (fun x : ℝ ↦ ∑' n : ℕ, npWitnessSeq n * x ^ n) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
    simp_rw [tsum_npWitnessSeq]
    have hcont : Continuous (fun x : ℝ ↦ 2 * x - 1) := by fun_prop
    have h1 : Tendsto (fun x : ℝ ↦ 2 * x - 1) (𝓝[<] (1 : ℝ)) (𝓝 (2 * 1 - 1)) :=
      (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
    norm_num at h1
    exact h1
  refine ⟨npType_powerSeries_unique_zero_of_tendsto_pos zero_lt_one isNPTypeSeq_npWitnessSeq
    (fun x _ ↦ summable_npWitnessSeq x) hlim zero_lt_one, ?_⟩
  rw [tsum_npWitnessSeq]
  norm_num

/-- Non-polynomial NP-type coefficient sequence $(-1, 1, 1, 1, \dots)$ whose power series
$S(x) = -1 + \sum_{n=1}^\infty x^n = (2x - 1)/(1 - x)$ on $(0, 1)$ diverges to $+\infty$
($L = \top \in \overline{\mathbb{R}}$) as $x \to 1^-$ and has unique zero $x_0 = 1/2$. -/
def npDivergentWitnessSeq : ℕ → ℝ
  | 0 => -1
  | _ + 1 => 1

theorem npDivergentWitnessSeq_def :
    npDivergentWitnessSeq = fun n ↦ match n with | 0 => -1 | _ + 1 => 1 := by rfl

@[simp, grind =]
theorem npDivergentWitnessSeq_zero : npDivergentWitnessSeq 0 = -1 := by rfl

@[simp, grind =]
theorem npDivergentWitnessSeq_succ (n : ℕ) : npDivergentWitnessSeq (n + 1) = 1 := by rfl

/-- The sequence `npDivergentWitnessSeq` is an NP-type sequence (with cutoff $m = 0$). -/
theorem isNPTypeSeq_npDivergentWitnessSeq : IsNPTypeSeq npDivergentWitnessSeq := by
  refine IsNPTypeSeq.of_cutoff (n₀ := 1) (fun n hn ↦ ?_) ⟨0, Nat.zero_lt_one, by norm_num⟩
    (fun n hn ↦ ?_)
  · obtain rfl : n = 0 := by omega
    norm_num
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    norm_num

/-- Non-vacuity witness for the $L = \top$ branch: `npDivergentWitnessSeq` converges on $(0, 1)$,
diverges to $+\infty$ as $x \to 1^-$, and has a unique zero in $(0, 1)$ at $x_0 = 1/2$. -/
theorem npDivergentWitnessSeq_unique_zero :
    Tendsto (fun x : ℝ ↦ ((∑' n : ℕ, npDivergentWitnessSeq n * x ^ n : ℝ) : EReal))
      (𝓝[<] (1 : ℝ)) (𝓝 ⊤) ∧
    (∃! x₀ : ℝ, x₀ ∈ Set.Ioo 0 (1 : ℝ) ∧
      (∀ x ∈ Set.Ioo 0 x₀, ∑' n : ℕ, npDivergentWitnessSeq n * x ^ n < 0) ∧
      ∑' n : ℕ, npDivergentWitnessSeq n * x₀ ^ n = 0 ∧
      (∀ x ∈ Set.Ioo x₀ 1, 0 < ∑' n : ℕ, npDivergentWitnessSeq n * x ^ n)) ∧
    ∑' n : ℕ, npDivergentWitnessSeq n * (1 / 2 : ℝ) ^ n = 0 := by
  have hconv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, Summable (fun n ↦ npDivergentWitnessSeq n * x ^ n) := by
    intro x hx
    rw [← summable_nat_add_iff 1]
    have hgeom : Summable (fun k : ℕ ↦ x ^ k) :=
      summable_geometric_of_lt_one hx.1.le hx.2
    simpa [pow_succ, mul_comm] using hgeom.mul_left x
  have htsum : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      (∑' n : ℕ, npDivergentWitnessSeq n * x ^ n) = -1 + x * (1 - x)⁻¹ := by
    intro x hx
    rw [← (hconv x hx).sum_add_tsum_nat_add 1]
    simp only [Finset.range_one, Finset.sum_singleton, npDivergentWitnessSeq_zero, pow_zero,
      mul_one, npDivergentWitnessSeq_succ, one_mul]
    have hpow : (fun k : ℕ ↦ x ^ (k + 1)) = fun k : ℕ ↦ x * x ^ k := by
      ext k; rw [pow_succ, mul_comm]
    rw [hpow, tsum_mul_left, tsum_geometric_of_lt_one hx.1.le hx.2]
  have hlim_top : Tendsto
      (fun x : ℝ ↦ ((∑' n : ℕ, npDivergentWitnessSeq n * x ^ n : ℝ) : EReal))
      (𝓝[<] (1 : ℝ)) (𝓝 ⊤) := by
    rw [EReal.tendsto_nhds_top_iff_real]
    intro B
    let δ : ℝ := min (1 / 2) ((2 * max B 0 + 4)⁻¹)
    have hδ_pos : 0 < δ := by positivity
    have h1_sub : 1 - δ < 1 := by linarith
    filter_upwards [Ioo_mem_nhdsLT h1_sub] with x hx
    have hx_mem : x ∈ Set.Ioo (0 : ℝ) 1 := by
      refine ⟨?_, hx.2⟩
      have : δ ≤ 1 / 2 := min_le_left _ _
      linarith [hx.1]
    rw [EReal.coe_lt_coe_iff, htsum x hx_mem]
    have hx_ge_half : (1 / 2 : ℝ) ≤ x := by
      have : δ ≤ 1 / 2 := min_le_left _ _
      linarith [hx.1]
    have hsub_pos : 0 < 1 - x := sub_pos.mpr hx.2
    have hsub_lt : 1 - x < (2 * max B 0 + 4)⁻¹ := by
      have : δ ≤ (2 * max B 0 + 4)⁻¹ := min_le_right _ _
      linarith [hx.1]
    have hinv_gt : 2 * max B 0 + 4 < (1 - x)⁻¹ :=
      (lt_inv_comm₀ (by positivity) hsub_pos).mpr hsub_lt
    have hB : B ≤ max B 0 := le_max_left _ _
    have hinv_nonneg : 0 ≤ (1 - x)⁻¹ := inv_nonneg.mpr hsub_pos.le
    nlinarith
  refine ⟨hlim_top, npType_powerSeries_unique_zero_of_leftLim_pos zero_lt_one
    isNPTypeSeq_npDivergentWitnessSeq hconv hlim_top EReal.zero_lt_top, ?_⟩
  rw [htsum (1 / 2) (by norm_num)]
  norm_num

end

end Papers.arxiv_2610_13699
