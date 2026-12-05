module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mario Santilli,
"When all parallel sets of a C^1-hypersurface are nowhere C^1-regular",
arXiv:2604.26764 (v1), https://arxiv.org/abs/2604.26764.
Original paper copyright (c) 2026 Mario Santilli, licensed under Creative Commons
Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv-2604.26764/README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2604_26764.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Explicit $C^1$-Graph Example with Failure of the Inner Uniform Ball Condition

This module constructs in Lean with standard axioms an explicit $C^1$ function
$f \colon \mathbb{R}^{n-1} \to \mathbb{R}$ (`nowhereRegularGraphFun`) for
$2 \le n$ whose graph $\Sigma = \mathrm{hypersurfaceGraph}(f)$ has both connected components of
$\mathbb{R}^n \setminus \Sigma$ (`strictEpigraph` and `strictHypograph`) failing
`HasInnerUniformBallCondition` on every nonempty open subset of $\Sigma$,
providing the explicit Kohn-type $C^1$-graph input for Corollary 2.7 of Mario Santilli,
*When all parallel sets of a $C^1$-hypersurface are nowhere $C^1$-regular* (`arXiv:2604.26764v1`).
It also establishes the one-dimensional counterexample (`n = 1`) showing that every positive
parallel set of a graph in $\mathbb{R}^1$ is a $C^1$-hypersurface.

## Main declarations

- `oscillatingDerivReal`: continuous Takagi-style dyadic tent series
  $h \colon \mathbb{R} \to \mathbb{R}$ with unbounded positive and negative difference quotients on
  every nonempty open interval.
- `exists_slope_gt_oscillatingDerivReal`,
  `exists_slope_lt_oscillatingDerivReal`: arbitrary positive and negative
  difference-quotient bounds on every nonempty open interval $(a, b)$.
- `oscillatingC1Real`, `contDiff_oscillatingC1Real`,
  `hasDerivAt_oscillatingC1Real`: primitive
  $g(t) = \int_0^t h(u)\,du \in C^1(\mathbb{R})$ with $g' = h$.
- `nowhereRegularGraphFun`,
  `contDiff_nowhereRegularGraphFun`: $C^1$ extension
  $f_n \colon \mathbb{R}^{n-1} \to \mathbb{R}$ along the first horizontal coordinate.
- `not_hasInnerUniformBallCondition_strictEpigraph_nowhereRegularGraphFun`,
  `not_hasInnerUniformBallCondition_strictHypograph_nowhereRegularGraphFun`:
  for $2 \le n$, both `strictEpigraph` and `strictHypograph` of `nowhereRegularGraphFun n` fail
  `HasInnerUniformBallCondition` on every nonempty open subset of its graph.
- `isC1Hypersurface_parallelSet_hypersurfaceGraph_fin_one`,
  `not_exists_graph_parallelSet_isNowhereC1Regular_fin_one`: for $n = 1$, every
  positive parallel set $\delta_\Sigma^{-1}(r)$ ($r > 0$) of any graph
  $\Sigma \subseteq \mathbb{R}^1$ is a $C^1$-hypersurface, hence never nowhere $C^1$-regular.

## Source correspondence

- `Level_sets_that_are_nowhere_regular.tex` (`arXiv:2604.26764v1`):
  - Section 1, first unnumbered theorem, and Section 2, Corollary 2.7 (`\label{cor 1}`):
    `nowhereRegularGraphFun`,
    `contDiff_nowhereRegularGraphFun`,
    `not_hasInnerUniformBallCondition_strictEpigraph_nowhereRegularGraphFun`,
    `not_hasInnerUniformBallCondition_strictHypograph_nowhereRegularGraphFun`.

## Formalization notes

- Section 1 (first unnumbered theorem) and Section 2, Corollary 2.7 (`\label{cor 1}`) do not state
  the ambient dimension bound $2 \le n$. For $n = 1$, $\mathbb{R}^{1-1} = \mathbb{R}^0$ is a
  singleton, so any graph $\Sigma = \{(y, f(y))\} = \{p_0\} \subseteq \mathbb{R}^1$ is a single
  point and every parallel level set $\delta_\Sigma^{-1}(r) = \{p_0 - r e_0, p_0 + r e_0\}$
  ($r > 0$) is a two-point $0$-dimensional $C^1$-hypersurface in $\mathbb{R}^1$
  (`isC1Hypersurface_parallelSet_hypersurfaceGraph_fin_one`,
  `not_exists_graph_parallelSet_isNowhereC1Regular_fin_one`). For $2 \le n$, the
  two-sided failure of the inner uniform ball condition holds unconditionally via
  `nowhereRegularGraphFun`.
-/

public section

namespace Papers.arxiv_2604_26764

open Filter MeasureTheory Set
open scoped Topology

/-! ### One-dimensional oscillating $C^1$ primitive -/

section OscillatingReal

/-- Distance to the integer lattice $\mathbb{Z} \subseteq \mathbb{R}$, forming a $1$-periodic
$1$-Lipschitz tent wave bounded by $1 / 2$. -/
private noncomputable def dyadicTent (u : ℝ) : ℝ :=
  Metric.infDist u (Set.range Int.cast)

private lemma dyadicTent_nonneg (u : ℝ) : 0 ≤ dyadicTent u :=
  Metric.infDist_nonneg

private lemma dyadicTent_le_half (u : ℝ) : dyadicTent u ≤ 1 / 2 := by
  let m : ℤ := ⌊u + 1 / 2⌋
  have hm_mem : (m : ℝ) ∈ Set.range Int.cast := ⟨m, rfl⟩
  have h1 : (m : ℝ) ≤ u + 1 / 2 := Int.floor_le (u + 1 / 2)
  have h2 : u + 1 / 2 < (m : ℝ) + 1 := Int.lt_floor_add_one (u + 1 / 2)
  have hdist : dist u (m : ℝ) ≤ 1 / 2 := by
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith
  exact (Metric.infDist_le_dist_of_mem hm_mem).trans hdist

private lemma abs_dyadicTent_sub_le (u v : ℝ) :
    |dyadicTent u - dyadicTent v| ≤ |u - v| := by
  rw [abs_sub_le_iff]
  constructor
  · have h := Metric.infDist_le_infDist_add_dist (x := u) (y := v) (s := Set.range Int.cast)
    rw [Real.dist_eq] at h
    exact sub_le_iff_le_add'.mpr h
  · have h := Metric.infDist_le_infDist_add_dist (x := v) (y := u) (s := Set.range Int.cast)
    rw [Real.dist_eq, abs_sub_comm] at h
    exact sub_le_iff_le_add'.mpr h

private lemma dyadicTent_intCast (m : ℤ) : dyadicTent (m : ℝ) = 0 :=
  Metric.infDist_zero_of_mem ⟨m, rfl⟩

private lemma dyadicTent_intCast_add_half (m : ℤ) :
    dyadicTent ((m : ℝ) + 1 / 2) = 1 / 2 := by
  refine le_antisymm (dyadicTent_le_half _) ?_
  rw [dyadicTent, Metric.le_infDist (Set.range_nonempty Int.cast)]
  rintro _ ⟨k, rfl⟩
  rw [Real.dist_eq]
  rcases le_or_gt k m with hkm | hmk
  · have hk : (k : ℝ) ≤ (m : ℝ) := Int.cast_le.mpr hkm
    have hsub : 0 ≤ (m : ℝ) + 1 / 2 - (k : ℝ) := by linarith
    rw [abs_of_nonneg hsub]
    linarith
  · have hk : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hmk
    have hsub : (m : ℝ) + 1 / 2 - (k : ℝ) ≤ 0 := by linarith
    rw [abs_of_nonpos hsub]
    linarith

private lemma continuous_dyadicTent : Continuous dyadicTent :=
  Metric.continuous_infDist_pt (Set.range Int.cast)

private noncomputable def dyadicTerm (k : ℕ) (t : ℝ) : ℝ :=
  (2 : ℝ)⁻¹ ^ k * dyadicTent ((8 : ℝ) ^ k * t)

private lemma norm_dyadicTerm_le (k : ℕ) (t : ℝ) :
    ‖dyadicTerm k t‖ ≤ (1 / 2 : ℝ) ^ k := by
  have hnonneg : 0 ≤ dyadicTerm k t :=
    mul_nonneg (pow_nonneg (by positivity) k) (dyadicTent_nonneg _)
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
  have htent : dyadicTent ((8 : ℝ) ^ k * t) ≤ 1 :=
    (dyadicTent_le_half _).trans (by norm_num)
  calc
    (2 : ℝ)⁻¹ ^ k * dyadicTent ((8 : ℝ) ^ k * t)
        ≤ (2 : ℝ)⁻¹ ^ k * 1 := by gcongr
    _ = (1 / 2 : ℝ) ^ k := by norm_num

private lemma summable_dyadicTerm (t : ℝ) : Summable (fun k ↦ dyadicTerm k t) :=
  Summable.of_norm_bounded summable_geometric_two fun k ↦ norm_dyadicTerm_le k t

private lemma abs_dyadicTerm_sub_le (k : ℕ) (s t : ℝ) :
    |dyadicTerm k s - dyadicTerm k t| ≤ (4 : ℝ) ^ k * |s - t| := by
  calc
    |dyadicTerm k s - dyadicTerm k t|
        = (2 : ℝ)⁻¹ ^ k * |dyadicTent ((8 : ℝ) ^ k * s) - dyadicTent ((8 : ℝ) ^ k * t)| := by
          rw [dyadicTerm, dyadicTerm, ← mul_sub, abs_mul,
            abs_of_nonneg (pow_nonneg (by positivity) k)]
    _ ≤ (2 : ℝ)⁻¹ ^ k * |(8 : ℝ) ^ k * s - (8 : ℝ) ^ k * t| :=
          mul_le_mul_of_nonneg_left (abs_dyadicTent_sub_le _ _) (pow_nonneg (by positivity) k)
    _ = ((2 : ℝ)⁻¹ * 8) ^ k * |s - t| := by
          rw [← mul_sub, abs_mul, abs_of_nonneg (pow_nonneg (by positivity) k),
            ← mul_assoc, ← mul_pow]
    _ = (4 : ℝ) ^ k * |s - t| := by norm_num

private lemma sum_pow_four_le (N : ℕ) :
    (∑ k ∈ Finset.range N, (4 : ℝ) ^ k) ≤ (1 / 3 : ℝ) * (4 : ℝ) ^ N := by
  have hgeom : 3 * (∑ k ∈ Finset.range N, (4 : ℝ) ^ k) = (4 : ℝ) ^ N - 1 := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring
  linarith

private lemma abs_sum_dyadicTerm_sub_le (N : ℕ) (s t : ℝ) :
    |(∑ k ∈ Finset.range N, dyadicTerm k s) - (∑ k ∈ Finset.range N, dyadicTerm k t)| ≤
      (1 / 3 : ℝ) * (4 : ℝ) ^ N * |s - t| := by
  calc
    |(∑ k ∈ Finset.range N, dyadicTerm k s) - (∑ k ∈ Finset.range N, dyadicTerm k t)|
        = |∑ k ∈ Finset.range N, (dyadicTerm k s - dyadicTerm k t)| := by
          rw [← Finset.sum_sub_distrib]
    _ ≤ ∑ k ∈ Finset.range N, |dyadicTerm k s - dyadicTerm k t| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range N, (4 : ℝ) ^ k * |s - t| :=
          Finset.sum_le_sum fun k _ ↦ abs_dyadicTerm_sub_le k s t
    _ = (∑ k ∈ Finset.range N, (4 : ℝ) ^ k) * |s - t| := by
          rw [← Finset.sum_mul]
    _ ≤ (1 / 3 : ℝ) * (4 : ℝ) ^ N * |s - t| :=
          mul_le_mul_of_nonneg_right (sum_pow_four_le N) (abs_nonneg _)

/-- Continuous Takagi-style dyadic tent series
$h(t) = \sum_{k=0}^{\infty} 2^{-k}\,\mathrm{dist}(8^k t, \mathbb{Z})$ whose difference quotients
are unbounded both above and below on every nonempty open interval. -/
noncomputable def oscillatingDerivReal (t : ℝ) : ℝ :=
  ∑' k : ℕ, (2 : ℝ)⁻¹ ^ k * Metric.infDist ((8 : ℝ) ^ k * t) (Set.range Int.cast)

/-- Explicit series definition of `oscillatingDerivReal`. -/
lemma oscillatingDerivReal_def (t : ℝ) :
    oscillatingDerivReal t =
      ∑' k : ℕ, (2 : ℝ)⁻¹ ^ k * Metric.infDist ((8 : ℝ) ^ k * t) (Set.range Int.cast) := by
  rfl

private lemma oscillatingDerivReal_eq_tsum_dyadicTerm (t : ℝ) :
    oscillatingDerivReal t = ∑' k : ℕ, dyadicTerm k t := by
  rfl

/-- Continuity of `oscillatingDerivReal`. -/
@[fun_prop]
theorem continuous_oscillatingDerivReal : Continuous oscillatingDerivReal := by
  refine continuous_tsum (fun k ↦ ?_) summable_geometric_two (fun k t ↦ norm_dyadicTerm_le k t)
  exact continuous_const.mul (continuous_dyadicTent.comp (by fun_prop))

/-- At any half-integer multiple $u = (q / 2) / 8^N$ ($q \in \mathbb{Z}$), all dyadic tent terms
with index $k \ge N + 1$ vanish, reducing `oscillatingDerivReal u` to its partial sum through
level $N$. -/
private lemma oscillatingDerivReal_half_div_pow_eight (N : ℕ) (q : ℤ) :
    oscillatingDerivReal (((q : ℝ) / 2) / (8 : ℝ) ^ N) =
      (∑ k ∈ Finset.range N, dyadicTerm k (((q : ℝ) / 2) / (8 : ℝ) ^ N)) +
        dyadicTerm N (((q : ℝ) / 2) / (8 : ℝ) ^ N) := by
  set u : ℝ := ((q : ℝ) / 2) / (8 : ℝ) ^ N
  rw [oscillatingDerivReal_eq_tsum_dyadicTerm,
    ← (summable_dyadicTerm u).sum_add_tsum_nat_add (N + 1)]
  have hfun : (fun j : ℕ ↦ dyadicTerm (j + (N + 1)) u) = 0 := by
    ext j
    have hpow : (8 : ℝ) ^ N ≠ 0 := pow_ne_zero N (by norm_num)
    have hint : (8 : ℝ) ^ (j + (N + 1)) * u = (((8 : ℤ) ^ j * (4 * q) : ℤ) : ℝ) := by
      push_cast
      have hsplit : (8 : ℝ) ^ (j + (N + 1)) = (8 : ℝ) ^ j * 8 * (8 : ℝ) ^ N := by
        rw [pow_add, pow_succ]
        ring
      rw [hsplit]
      dsimp [u]
      field_simp [hpow]
      ring
    change (2 : ℝ)⁻¹ ^ (j + (N + 1)) * dyadicTent ((8 : ℝ) ^ (j + (N + 1)) * u) = 0
    rw [hint, dyadicTent_intCast, mul_zero]
  have htsum : (∑' j : ℕ, dyadicTerm (j + (N + 1)) u) = 0 := by
    rw [show (fun j : ℕ ↦ dyadicTerm (j + (N + 1)) u) = fun _ ↦ (0 : ℝ) from hfun, tsum_zero]
  rw [htsum, add_zero, Finset.sum_range_succ]

private lemma exists_dyadic_level_and_index {a b : ℝ} (hab : a < b) (M : ℝ) :
    ∃ (N : ℕ) (m : ℤ), M < (2 / 3 : ℝ) * (4 : ℝ) ^ N ∧
      a < (m : ℝ) / (8 : ℝ) ^ N ∧ ((m : ℝ) + 1) / (8 : ℝ) ^ N < b := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have htend : Tendsto (fun N : ℕ ↦ (4 : ℝ) ^ N) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  obtain ⟨N, hN⟩ :=
    (htend.eventually_gt_atTop (max ((3 / 2 : ℝ) * M) (2 / (b - a)))).exists
  have hM : M < (2 / 3 : ℝ) * (4 : ℝ) ^ N := by
    have h1 : (3 / 2 : ℝ) * M < (4 : ℝ) ^ N := (max_lt_iff.mp hN).1
    linarith
  have hlen : 2 / (b - a) < (8 : ℝ) ^ N := by
    have h2 : 2 / (b - a) < (4 : ℝ) ^ N := (max_lt_iff.mp hN).2
    have h48 : (4 : ℝ) ^ N ≤ (8 : ℝ) ^ N := by gcongr; norm_num
    exact h2.trans_le h48
  have h8pos : (0 : ℝ) < (8 : ℝ) ^ N := pow_pos (by norm_num) N
  let m : ℤ := ⌊a * (8 : ℝ) ^ N⌋ + 1
  refine ⟨N, m, hM, ?_, ?_⟩
  · rw [lt_div_iff₀ h8pos]
    have hfl : a * (8 : ℝ) ^ N < (⌊a * (8 : ℝ) ^ N⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    push_cast [m]
    exact hfl
  · rw [div_lt_iff₀ h8pos]
    have hfl : (⌊a * (8 : ℝ) ^ N⌋ : ℝ) ≤ a * (8 : ℝ) ^ N := Int.floor_le _
    have hgap : 2 < (8 : ℝ) ^ N * (b - a) := (div_lt_iff₀ hba).mp hlen
    have hm_cast : ((m : ℝ) + 1) = (⌊a * (8 : ℝ) ^ N⌋ : ℝ) + 2 := by
      push_cast [m]
      ring
    rw [hm_cast]
    linarith

/-- On every nonempty open interval $(a, b)$ and for every bound $M \in \mathbb{R}$,
`oscillatingDerivReal` admits points $s < t$ in $(a, b)$ with difference quotient strictly greater
than $M$. -/
theorem exists_slope_gt_oscillatingDerivReal {a b : ℝ} (hab : a < b) (M : ℝ) :
    ∃ s ∈ Set.Ioo a b, ∃ t ∈ Set.Ioo a b,
      s < t ∧ M < (oscillatingDerivReal t - oscillatingDerivReal s) / (t - s) := by
  obtain ⟨N, m, hM, hu₀_gt, hu₂_lt⟩ := exists_dyadic_level_and_index hab M
  have h8pos : (0 : ℝ) < (8 : ℝ) ^ N := pow_pos (by norm_num) N
  have h8ne : (8 : ℝ) ^ N ≠ 0 := h8pos.ne'
  let u₀ : ℝ := (m : ℝ) / (8 : ℝ) ^ N
  let u₁ : ℝ := ((m : ℝ) + 1 / 2) / (8 : ℝ) ^ N
  have hu₀_lt_u₁ : u₀ < u₁ := by
    dsimp [u₀, u₁]
    gcongr
    linarith
  have hu₁_lt_b : u₁ < b := by
    have hu₁_lt_u₂ : u₁ < ((m : ℝ) + 1) / (8 : ℝ) ^ N := by
      dsimp [u₁]
      gcongr
      linarith
    exact hu₁_lt_u₂.trans hu₂_lt
  have hu₀_eq : u₀ = (((2 * m : ℤ) : ℝ) / 2) / (8 : ℝ) ^ N := by
    dsimp [u₀]
    push_cast
    ring
  have hu₁_eq : u₁ = (((2 * m + 1 : ℤ) : ℝ) / 2) / (8 : ℝ) ^ N := by
    dsimp [u₁]
    push_cast
    ring
  have hval₀ : oscillatingDerivReal u₀ = ∑ k ∈ Finset.range N, dyadicTerm k u₀ := by
    rw [hu₀_eq, oscillatingDerivReal_half_div_pow_eight, ← hu₀_eq]
    have hterm : dyadicTerm N u₀ = 0 := by
      have hm : (8 : ℝ) ^ N * u₀ = (m : ℝ) := by
        dsimp [u₀]
        field_simp [h8ne]
      rw [dyadicTerm, hm, dyadicTent_intCast, mul_zero]
    rw [hterm, add_zero]
  have hval₁ :
      oscillatingDerivReal u₁ =
        (∑ k ∈ Finset.range N, dyadicTerm k u₁) + (2 : ℝ)⁻¹ ^ N * (1 / 2) := by
    rw [hu₁_eq, oscillatingDerivReal_half_div_pow_eight, ← hu₁_eq]
    congr 1
    have hm : (8 : ℝ) ^ N * u₁ = (m : ℝ) + 1 / 2 := by
      dsimp [u₁]
      field_simp [h8ne]
    rw [dyadicTerm, hm, dyadicTent_intCast_add_half]
  have hstep : u₁ - u₀ = (1 / 2 : ℝ) / (8 : ℝ) ^ N := by
    dsimp [u₀, u₁]
    ring
  have hmain : (2 : ℝ)⁻¹ ^ N * (1 / 2) = (4 : ℝ) ^ N * (u₁ - u₀) := by
    rw [hstep]
    field_simp [h8ne]
    rw [← mul_pow]
    norm_num
  have hlip := abs_sum_dyadicTerm_sub_le N u₁ u₀
  rw [abs_of_pos (sub_pos.mpr hu₀_lt_u₁)] at hlip
  have hlow :
      -(1 / 3 : ℝ) * (4 : ℝ) ^ N * (u₁ - u₀) ≤
        (∑ k ∈ Finset.range N, dyadicTerm k u₁) - (∑ k ∈ Finset.range N, dyadicTerm k u₀) := by
    linarith [(abs_le.mp hlip).1]
  have hdiff :
      (2 / 3 : ℝ) * (4 : ℝ) ^ N * (u₁ - u₀) ≤
        oscillatingDerivReal u₁ - oscillatingDerivReal u₀ := by
    rw [hval₁, hval₀, hmain]
    linarith
  refine ⟨u₀, ⟨hu₀_gt, hu₀_lt_u₁.trans hu₁_lt_b⟩, u₁, ⟨hu₀_gt.trans hu₀_lt_u₁, hu₁_lt_b⟩,
    hu₀_lt_u₁, ?_⟩
  have hquo : (2 / 3 : ℝ) * (4 : ℝ) ^ N ≤
      (oscillatingDerivReal u₁ - oscillatingDerivReal u₀) / (u₁ - u₀) :=
    (le_div_iff₀ (sub_pos.mpr hu₀_lt_u₁)).mpr hdiff
  exact hM.trans_le hquo

/-- On every nonempty open interval $(a, b)$ and for every bound $M \in \mathbb{R}$,
`oscillatingDerivReal` admits points $s < t$ in $(a, b)$ with difference quotient strictly less
than $-M$. -/
theorem exists_slope_lt_oscillatingDerivReal {a b : ℝ} (hab : a < b) (M : ℝ) :
    ∃ s ∈ Set.Ioo a b, ∃ t ∈ Set.Ioo a b,
      s < t ∧ (oscillatingDerivReal t - oscillatingDerivReal s) / (t - s) < -M := by
  obtain ⟨N, m, hM, hu₀_gt, hu₂_lt⟩ := exists_dyadic_level_and_index hab M
  have h8pos : (0 : ℝ) < (8 : ℝ) ^ N := pow_pos (by norm_num) N
  have h8ne : (8 : ℝ) ^ N ≠ 0 := h8pos.ne'
  let u₁ : ℝ := ((m : ℝ) + 1 / 2) / (8 : ℝ) ^ N
  let u₂ : ℝ := ((m : ℝ) + 1) / (8 : ℝ) ^ N
  have ha_lt_u₁ : a < u₁ := by
    have hu₀_lt_u₁ : (m : ℝ) / (8 : ℝ) ^ N < u₁ := by
      dsimp [u₁]
      gcongr
      linarith
    exact hu₀_gt.trans hu₀_lt_u₁
  have hu₁_lt_u₂ : u₁ < u₂ := by
    dsimp [u₁, u₂]
    gcongr
    linarith
  have hu₁_eq : u₁ = (((2 * m + 1 : ℤ) : ℝ) / 2) / (8 : ℝ) ^ N := by
    dsimp [u₁]
    push_cast
    ring
  have hu₂_eq : u₂ = (((2 * m + 2 : ℤ) : ℝ) / 2) / (8 : ℝ) ^ N := by
    dsimp [u₂]
    push_cast
    ring
  have hval₁ :
      oscillatingDerivReal u₁ =
        (∑ k ∈ Finset.range N, dyadicTerm k u₁) + (2 : ℝ)⁻¹ ^ N * (1 / 2) := by
    rw [hu₁_eq, oscillatingDerivReal_half_div_pow_eight, ← hu₁_eq]
    congr 1
    have hm : (8 : ℝ) ^ N * u₁ = (m : ℝ) + 1 / 2 := by
      dsimp [u₁]
      field_simp [h8ne]
    rw [dyadicTerm, hm, dyadicTent_intCast_add_half]
  have hval₂ : oscillatingDerivReal u₂ = ∑ k ∈ Finset.range N, dyadicTerm k u₂ := by
    rw [hu₂_eq, oscillatingDerivReal_half_div_pow_eight, ← hu₂_eq]
    have hterm : dyadicTerm N u₂ = 0 := by
      have hm : (8 : ℝ) ^ N * u₂ = (((m + 1 : ℤ) : ℝ)) := by
        dsimp [u₂]
        push_cast
        field_simp [h8ne]
      rw [dyadicTerm, hm, dyadicTent_intCast, mul_zero]
    rw [hterm, add_zero]
  have hstep : u₂ - u₁ = (1 / 2 : ℝ) / (8 : ℝ) ^ N := by
    dsimp [u₁, u₂]
    ring
  have hmain : (2 : ℝ)⁻¹ ^ N * (1 / 2) = (4 : ℝ) ^ N * (u₂ - u₁) := by
    rw [hstep]
    field_simp [h8ne]
    rw [← mul_pow]
    norm_num
  have hlip := abs_sum_dyadicTerm_sub_le N u₂ u₁
  rw [abs_of_pos (sub_pos.mpr hu₁_lt_u₂)] at hlip
  have hhigh :
      (∑ k ∈ Finset.range N, dyadicTerm k u₂) - (∑ k ∈ Finset.range N, dyadicTerm k u₁) ≤
        (1 / 3 : ℝ) * (4 : ℝ) ^ N * (u₂ - u₁) :=
    (abs_le.mp hlip).2
  have hdiff :
      oscillatingDerivReal u₂ - oscillatingDerivReal u₁ ≤
        -(2 / 3 : ℝ) * (4 : ℝ) ^ N * (u₂ - u₁) := by
    rw [hval₂, hval₁, hmain]
    linarith
  refine ⟨u₁, ⟨ha_lt_u₁, hu₁_lt_u₂.trans hu₂_lt⟩, u₂, ⟨ha_lt_u₁.trans hu₁_lt_u₂, hu₂_lt⟩,
    hu₁_lt_u₂, ?_⟩
  have hquo :
      (oscillatingDerivReal u₂ - oscillatingDerivReal u₁) / (u₂ - u₁) ≤
        -(2 / 3 : ℝ) * (4 : ℝ) ^ N :=
    (div_le_iff₀ (sub_pos.mpr hu₁_lt_u₂)).mpr hdiff
  linarith

/-- One-dimensional $C^1$ primitive $g(t) = \int_0^t h(u)\,du$ of
`oscillatingDerivReal`. -/
noncomputable def oscillatingC1Real (t : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..t, oscillatingDerivReal u

/-- Explicit interval-integral definition of `oscillatingC1Real`. -/
lemma oscillatingC1Real_def (t : ℝ) :
    oscillatingC1Real t = ∫ u in (0 : ℝ)..t, oscillatingDerivReal u := by
  rfl

@[simp]
lemma oscillatingC1Real_zero : oscillatingC1Real 0 = 0 := by
  simp [oscillatingC1Real_def]

/-- `oscillatingC1Real` has derivative `oscillatingDerivReal t` at every
$t \in \mathbb{R}$. -/
theorem hasDerivAt_oscillatingC1Real (t : ℝ) :
    HasDerivAt oscillatingC1Real (oscillatingDerivReal t) t :=
  (continuous_oscillatingDerivReal.integral_hasStrictDerivAt (0 : ℝ) t).hasDerivAt

@[simp]
lemma deriv_oscillatingC1Real : deriv oscillatingC1Real = oscillatingDerivReal := by
  ext t
  exact (hasDerivAt_oscillatingC1Real t).deriv

/-- `oscillatingC1Real` is $C^1$ on $\mathbb{R}$. -/
@[fun_prop]
theorem contDiff_oscillatingC1Real : ContDiff ℝ 1 oscillatingC1Real := by
  rw [contDiff_one_iff_deriv]
  exact ⟨fun t ↦ (hasDerivAt_oscillatingC1Real t).differentiableAt,
    by simpa using continuous_oscillatingDerivReal⟩

/-- Continuity of `oscillatingC1Real`. -/
@[fun_prop]
lemma continuous_oscillatingC1Real : Continuous oscillatingC1Real :=
  contDiff_oscillatingC1Real.continuous

end OscillatingReal

/-! ### Higher-dimensional graph extension and failure of the inner uniform ball condition -/

section NowhereRegularGraph

/-- Extension of `oscillatingC1Real` to a $C^1$ function
$f_n \colon \mathbb{R}^{n-1} \to \mathbb{R}$ depending on the first horizontal coordinate when
$2 \le n$ (and identically $0$ when $n \le 1$). -/
noncomputable def nowhereRegularGraphFun (n : ℕ) (y : EuclideanSpace ℝ (Fin (n - 1))) : ℝ :=
  if h : 0 < n - 1 then oscillatingC1Real (y ⟨0, h⟩) else 0

/-- Explicit definition of `nowhereRegularGraphFun`. -/
lemma nowhereRegularGraphFun_def (n : ℕ) (y : EuclideanSpace ℝ (Fin (n - 1))) :
    nowhereRegularGraphFun n y =
      if h : 0 < n - 1 then oscillatingC1Real (y ⟨0, h⟩) else 0 := by
  rfl

@[simp, grind =]
lemma nowhereRegularGraphFun_of_two_le {n : ℕ} (hn : 2 ≤ n)
    (y : EuclideanSpace ℝ (Fin (n - 1))) :
    nowhereRegularGraphFun n y = oscillatingC1Real (y ⟨0, by omega⟩) := by
  rw [nowhereRegularGraphFun_def, dite_eq_left (by omega)]

@[simp, grind =]
lemma nowhereRegularGraphFun_of_le_one {n : ℕ} (hn : n ≤ 1)
    (y : EuclideanSpace ℝ (Fin (n - 1))) :
    nowhereRegularGraphFun n y = 0 := by
  rw [nowhereRegularGraphFun_def, dite_eq_right (by omega)]

/-- For every ambient dimension $n \in \mathbb{N}$, `nowhereRegularGraphFun n` is
$C^1$ on $\mathbb{R}^{n-1}$. -/
@[fun_prop]
theorem contDiff_nowhereRegularGraphFun (n : ℕ) :
    ContDiff ℝ 1 (nowhereRegularGraphFun n) := by
  by_cases h : 0 < n - 1
  · have heq : nowhereRegularGraphFun n =
        fun y : EuclideanSpace ℝ (Fin (n - 1)) ↦
          oscillatingC1Real (EuclideanSpace.proj ⟨0, h⟩ y) := by
      ext y
      simp [nowhereRegularGraphFun_def, h]
    rw [heq]
    have hproj : ContDiff ℝ 1 (EuclideanSpace.proj (𝕜 := ℝ) (⟨0, h⟩ : Fin (n - 1))) :=
      ContinuousLinearMap.contDiff _
    exact contDiff_oscillatingC1Real.comp hproj
  · have heq : nowhereRegularGraphFun n = fun _ ↦ (0 : ℝ) := by
      ext y
      simp [nowhereRegularGraphFun_def, h]
    rw [heq]
    exact contDiff_const

/-- Continuity of `nowhereRegularGraphFun n`. -/
@[fun_prop]
lemma continuous_nowhereRegularGraphFun (n : ℕ) :
    Continuous (nowhereRegularGraphFun n) :=
  (contDiff_nowhereRegularGraphFun n).continuous

/-- If $\psi \colon \mathbb{R} \to \mathbb{R}$ satisfies $\psi(0) = 0$, $\psi(\tau) \le 0$ for
$\tau \in (0, 1)$, and $\psi'(0) = L$, then $L \le 0$. -/
private lemma nonpos_of_hasDerivAt_zero_of_Ioo {ψ : ℝ → ℝ} {L : ℝ}
    (hderiv : HasDerivAt ψ L 0) (h0 : ψ 0 = 0)
    (hle : ∀ τ ∈ Set.Ioo (0 : ℝ) 1, ψ τ ≤ 0) : L ≤ 0 := by
  have htend := hderiv.tendsto_slope_zero_right
  have hev : ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ⁻¹ • (ψ (0 + τ) - ψ 0) ≤ 0 := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with τ hτ
    rw [zero_add, h0, sub_zero, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hτ.1.le) (hle τ hτ)
  exact le_of_tendsto htend hev

/-- Curve in $\Sigma_f \subseteq \mathbb{R}^n$ obtained by varying the $0$-th horizontal coordinate
of $y_0 \in \mathbb{R}^{n-1}$ while keeping coordinates $1, \dots, n - 2$ fixed. -/
private noncomputable def coordZeroCurve {n : ℕ} (hn : 2 ≤ n)
    (y₀ : EuclideanSpace ℝ (Fin (n - 1))) (g : ℝ → ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin n) :=
  hypersurfaceGraphPoint
    (y₀ + (t - y₀ ⟨0, by omega⟩) • EuclideanSpace.single ⟨0, by omega⟩ 1) (g t)

private lemma coordZeroCurve_apply_zero {n : ℕ} (hn : 2 ≤ n)
    (y₀ : EuclideanSpace ℝ (Fin (n - 1))) (g : ℝ → ℝ) (t : ℝ) :
    coordZeroCurve hn y₀ g t ⟨0, by omega⟩ = t := by
  have h0 : (0 : ℕ) < n - 1 := by omega
  rw [coordZeroCurve, hypersurfaceGraphPoint_apply_lt _ _ ⟨0, by omega⟩ h0]
  simp

private lemma coordZeroCurve_apply_last {n : ℕ} (hn : 2 ≤ n)
    (y₀ : EuclideanSpace ℝ (Fin (n - 1))) (g : ℝ → ℝ) (t : ℝ) :
    coordZeroCurve hn y₀ g t ⟨n - 1, by omega⟩ = g t :=
  hypersurfaceGraphPoint_apply_last (by omega) _ (g t)

private lemma coordZeroCurve_apply_other {n : ℕ} (hn : 2 ≤ n)
    (y₀ : EuclideanSpace ℝ (Fin (n - 1))) (g : ℝ → ℝ) (t : ℝ)
    {i : Fin n} (hi₀ : i ≠ ⟨0, by omega⟩) (hi_lt : i.1 < n - 1) :
    coordZeroCurve hn y₀ g t i = y₀ ⟨i.1, hi_lt⟩ := by
  rw [coordZeroCurve, hypersurfaceGraphPoint_apply_lt _ _ i hi_lt]
  have hj_ne : (⟨i.1, hi_lt⟩ : Fin (n - 1)) ≠ ⟨0, by omega⟩ := by
    intro heq
    exact hi₀ (Fin.ext (by simpa using congrArg Fin.val heq))
  simp [hj_ne]

private lemma coordZeroCurve_mem_hypersurfaceGraph {n : ℕ} (hn : 2 ≤ n)
    {g : ℝ → ℝ} {f : EuclideanSpace ℝ (Fin (n - 1)) → ℝ}
    (hf : ∀ y : EuclideanSpace ℝ (Fin (n - 1)), f y = g (y ⟨0, by omega⟩))
    (y₀ : EuclideanSpace ℝ (Fin (n - 1))) (t : ℝ) :
    coordZeroCurve hn y₀ g t ∈ hypersurfaceGraph f := by
  rw [coordZeroCurve]
  have hft :
      f (y₀ + (t - y₀ ⟨0, by omega⟩) • EuclideanSpace.single ⟨0, by omega⟩ 1) = g t := by
    rw [hf]
    simp
  rw [← hft]
  exact hypersurfaceGraphPoint_mem_hypersurfaceGraph f _

private lemma coordZeroCurve_self {n : ℕ} (hn : 2 ≤ n)
    {g : ℝ → ℝ} {f : EuclideanSpace ℝ (Fin (n - 1)) → ℝ}
    (hf : ∀ y : EuclideanSpace ℝ (Fin (n - 1)), f y = g (y ⟨0, by omega⟩))
    (y₀ : EuclideanSpace ℝ (Fin (n - 1))) :
    coordZeroCurve hn y₀ g (y₀ ⟨0, by omega⟩) = hypersurfaceGraphPoint y₀ (f y₀) := by
  rw [coordZeroCurve, sub_self, zero_smul, add_zero, ← hf y₀]

private lemma continuous_coordZeroCurve {n : ℕ} (hn : 2 ≤ n)
    (y₀ : EuclideanSpace ℝ (Fin (n - 1))) {g : ℝ → ℝ} (hg : Continuous g) :
    Continuous (coordZeroCurve hn y₀ g) := by
  refine continuous_hypersurfaceGraphPoint.comp (Continuous.prodMk ?_ hg)
  fun_prop

private lemma hv_trans_of_touching_ball {n : ℕ} (hn : 2 ≤ n)
    {g : ℝ → ℝ} {f : EuclideanSpace ℝ (Fin (n - 1)) → ℝ}
    (hf : ∀ y : EuclideanSpace ℝ (Fin (n - 1)), f y = g (y ⟨0, by omega⟩))
    (y₀ : EuclideanSpace ℝ (Fin (n - 1))) {t ρ : ℝ} (hρ : 0 < ρ)
    {c : EuclideanSpace ℝ (Fin n)}
    (hc_sub : Metric.ball c ρ ⊆ strictEpigraph (by omega) f)
    (hc_norm : ‖coordZeroCurve hn y₀ g t - c‖ = ρ)
    {i : Fin n} (hi₀ : i ≠ ⟨0, by omega⟩) (hiL : i ≠ ⟨n - 1, by omega⟩) :
    (c - coordZeroCurve hn y₀ g t) i = 0 := by
  have hn1 : 1 ≤ n := by omega
  let p : EuclideanSpace ℝ (Fin n) := coordZeroCurve hn y₀ g t
  let v : EuclideanSpace ℝ (Fin n) := c - p
  have hv_norm : ‖v‖ = ρ := by
    dsimp [v, p]
    rw [norm_sub_rev]
    exact hc_norm
  have hv_sq : ∑ k : Fin n, (v k) ^ 2 = ρ ^ 2 := by
    have hnsq := EuclideanSpace.norm_sq_eq v
    rw [hv_norm] at hnsq
    simpa [Real.norm_eq_abs, sq_abs] using hnsq.symm
  have hi_lt : i.1 < n - 1 := by
    by_contra hge
    exact hiL (Fin.ext (by dsimp; omega))
  let j : Fin (n - 1) := ⟨i.1, hi_lt⟩
  have hj_ne : j ≠ ⟨0, by omega⟩ := by
    intro hjeq
    exact hi₀ (Fin.ext (by simpa using congrArg Fin.val hjeq))
  let yBase := y₀ + (t - y₀ ⟨0, by omega⟩) • EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
  let y' : EuclideanSpace ℝ (Fin (n - 1)) := yBase + (v i) • EuclideanSpace.single j 1
  let q : EuclideanSpace ℝ (Fin n) := hypersurfaceGraphPoint y' (g t)
  have hq_mem : q ∈ hypersurfaceGraph f := by
    have hfy' : f y' = g t := by
      rw [hf]
      simp [y', yBase, hj_ne.symm]
    dsimp [q]
    rw [← hfy']
    exact hypersurfaceGraphPoint_mem_hypersurfaceGraph f y'
  have hρ_le : ρ ≤ ‖q - c‖ := by
    have hq_not : q ∉ Metric.ball c ρ := by
      intro hqb
      have hq_epi := (mem_strictEpigraph_iff hn1).mp (hc_sub hqb)
      have hq_eq := (mem_hypersurfaceGraph_iff_of_one_le hn1).mp hq_mem
      linarith
    rw [Metric.mem_ball, dist_eq_norm] at hq_not
    exact not_lt.mp hq_not
  have hqc_i : (q - c) i = 0 := by
    have hqi : q i = p i + v i := by
      dsimp [q, p, coordZeroCurve]
      rw [hypersurfaceGraphPoint_apply_lt _ _ i hi_lt,
        hypersurfaceGraphPoint_apply_lt _ _ i hi_lt]
      simp [y', yBase, PiLp.single_apply, j]
    simp [PiLp.sub_apply, hqi, v]
  have hqc_ne : ∀ k : Fin n, k ≠ i → (q - c) k = -v k := by
    intro k hk
    have hqk : q k = p k := by
      dsimp [q, p, coordZeroCurve]
      by_cases hk_lt : k.1 < n - 1
      · rw [hypersurfaceGraphPoint_apply_lt _ _ k hk_lt,
          hypersurfaceGraphPoint_apply_lt _ _ k hk_lt]
        have hkj : (⟨k.1, hk_lt⟩ : Fin (n - 1)) ≠ j := by
          intro heq
          exact hk (Fin.ext (by simpa using congrArg Fin.val heq))
        simp [y', yBase, PiLp.single_apply, hkj]
      · have hkL : k = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hkL, hypersurfaceGraphPoint_apply_last hn1, hypersurfaceGraphPoint_apply_last hn1]
    simp [PiLp.sub_apply, hqk, v]
  have hqc_sq : ‖q - c‖ ^ 2 + (v i) ^ 2 = ρ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, ← hv_sq]
    have hsplit := (Finset.add_sum_erase Finset.univ (fun k ↦ (v k) ^ 2)
      (Finset.mem_univ i)).symm
    have hsplit_q := (Finset.add_sum_erase Finset.univ (fun k ↦ ‖(q - c) k‖ ^ 2)
      (Finset.mem_univ i)).symm
    rw [hsplit_q, hsplit, hqc_i]
    have herase : ∑ k ∈ Finset.univ.erase i, ‖(q - c) k‖ ^ 2 =
        ∑ k ∈ Finset.univ.erase i, (v k) ^ 2 := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [hqc_ne k (Finset.ne_of_mem_erase hk), Real.norm_eq_abs, abs_neg, sq_abs]
    rw [herase]
    norm_num
  have hρ_sq_le : ρ ^ 2 ≤ ‖q - c‖ ^ 2 := pow_le_pow_left₀ hρ.le hρ_le 2
  nlinarith

/-- Pointwise quadratic upper bound on $g(u) - g(t) - g'(t)(u - t)$ induced by an open ball
$B(c, \rho) \subseteq \mathrm{strictEpigraph}(f)$ touching $\Sigma_f$ at
`coordZeroCurve hn y₀ g t`. -/
private lemma touching_ball_strictEpigraph_bound {n : ℕ} (hn : 2 ≤ n)
    {g g' : ℝ → ℝ} (hg : ∀ u, HasDerivAt g (g' u) u)
    {f : EuclideanSpace ℝ (Fin (n - 1)) → ℝ}
    (hf : ∀ y : EuclideanSpace ℝ (Fin (n - 1)), f y = g (y ⟨0, by omega⟩))
    (y₀ : EuclideanSpace ℝ (Fin (n - 1))) {t ρ : ℝ} (hρ : 0 < ρ)
    {c : EuclideanSpace ℝ (Fin n)}
    (hc_sub : Metric.ball c ρ ⊆ strictEpigraph (by omega) f)
    (hc_norm : ‖coordZeroCurve hn y₀ g t - c‖ = ρ) :
    ∃ vL : ℝ, 0 ≤ vL ∧ ρ ^ 2 = (1 + (g' t) ^ 2) * vL ^ 2 ∧
      ∀ u : ℝ, 2 * vL * ((g u - g t) - g' t * (u - t)) ≤ (u - t) ^ 2 + (g u - g t) ^ 2 := by
  have hn1 : 1 ≤ n := by omega
  let idx₀ : Fin n := ⟨0, by omega⟩
  let idxL : Fin n := ⟨n - 1, by omega⟩
  have hidx_ne : idx₀ ≠ idxL := fun heq ↦ by
    have := congrArg Fin.val heq
    dsimp [idx₀, idxL] at this
    omega
  let p : EuclideanSpace ℝ (Fin n) := coordZeroCurve hn y₀ g t
  let v : EuclideanSpace ℝ (Fin n) := c - p
  have hv_norm : ‖v‖ = ρ := by
    dsimp [v, p]
    rw [norm_sub_rev]
    exact hc_norm
  have hv_sq : ∑ i : Fin n, (v i) ^ 2 = ρ ^ 2 := by
    have hnsq := EuclideanSpace.norm_sq_eq v
    rw [hv_norm] at hnsq
    simpa [Real.norm_eq_abs, sq_abs] using hnsq.symm
  have hv_trans : ∀ i : Fin n, i ≠ idx₀ → i ≠ idxL → v i = 0 :=
    fun i hi₀ hiL ↦ hv_trans_of_touching_ball hn hf y₀ hρ hc_sub hc_norm hi₀ hiL
  have hv_pair_sq : (v idx₀) ^ 2 + (v idxL) ^ 2 = ρ ^ 2 := by
    rw [← hv_sq]
    have hsub : ∑ i : Fin n, (v i) ^ 2 = ∑ i ∈ ({idx₀, idxL} : Finset (Fin n)), (v i) ^ 2 := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_).symm
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      rw [hv_trans i hi.1 hi.2, sq, mul_zero]
    rw [hsub, Finset.sum_pair hidx_ne]
  have hineq_all : ∀ u : ℝ,
      2 * ((u - t) * v idx₀ + (g u - g t) * v idxL) ≤ (u - t) ^ 2 + (g u - g t) ^ 2 := by
    intro u
    let pu := coordZeroCurve hn y₀ g u
    have hρ_le : ρ ≤ ‖pu - c‖ := by
      have hnot : pu ∉ Metric.ball c ρ := by
        intro hub
        have hepi := (mem_strictEpigraph_iff hn1).mp (hc_sub hub)
        have heq := (mem_hypersurfaceGraph_iff_of_one_le hn1).mp
          (coordZeroCurve_mem_hypersurfaceGraph hn hf y₀ u)
        linarith
      rw [Metric.mem_ball, dist_eq_norm] at hnot
      exact not_lt.mp hnot
    have hρ_sq_le : ρ ^ 2 ≤ ‖pu - c‖ ^ 2 := pow_le_pow_left₀ hρ.le hρ_le 2
    have hpc_sq : ‖pu - c‖ ^ 2 = ((u - t) - v idx₀) ^ 2 + ((g u - g t) - v idxL) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hsub : ∑ i : Fin n, ‖(pu - c) i‖ ^ 2 =
          ∑ i ∈ ({idx₀, idxL} : Finset (Fin n)), ‖(pu - c) i‖ ^ 2 := by
        refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_).symm
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        have hi_lt : i.1 < n - 1 := by
          by_contra hge
          exact hi.2 (Fin.ext (by dsimp [idxL]; omega))
        have hsame : pu i = p i := by
          rw [coordZeroCurve_apply_other hn y₀ g u hi.1 hi_lt,
            coordZeroCurve_apply_other hn y₀ g t hi.1 hi_lt]
        have hv0 := hv_trans i hi.1 hi.2
        have hzero : (pu - c) i = 0 := by
          simp only [PiLp.sub_apply, v] at hv0 ⊢
          linarith
        simp [hzero]
      rw [hsub, Finset.sum_pair hidx_ne]
      have h0_val : (pu - c) idx₀ = (u - t) - v idx₀ := by
        have hpu0 : pu idx₀ = u := coordZeroCurve_apply_zero hn y₀ g u
        have hp0 : p idx₀ = t := coordZeroCurve_apply_zero hn y₀ g t
        simp only [PiLp.sub_apply, v, hpu0, hp0]
        ring
      have hL_val : (pu - c) idxL = (g u - g t) - v idxL := by
        have hpuL : pu idxL = g u := coordZeroCurve_apply_last hn y₀ g u
        have hpL : p idxL = g t := coordZeroCurve_apply_last hn y₀ g t
        simp only [PiLp.sub_apply, v, hpuL, hpL]
        ring
      simp [h0_val, hL_val, Real.norm_eq_abs, sq_abs]
    nlinarith [hv_pair_sq, hρ_sq_le, hpc_sq]
  have hv₀_eq : v idx₀ = -g' t * v idxL := by
    let φ : ℝ → ℝ := fun u ↦
      (u - t) ^ 2 + (g u - g t) ^ 2 - 2 * ((u - t) * v idx₀ + (g u - g t) * v idxL)
    have hφ_min : IsLocalMin φ t := by
      refine Filter.Eventually.of_forall fun u ↦ ?_
      have h := hineq_all u
      dsimp [φ]
      linarith
    have hφ_deriv :
        HasDerivAt φ
          (2 * (t - t) ^ (2 - 1) * 1 + 2 * (g t - g t) ^ (2 - 1) * g' t -
            2 * (1 * v idx₀ + g' t * v idxL)) t := by
      have hd1 := ((hasDerivAt_id t).sub_const t).pow 2
      have hd2 := ((hg t).sub_const (g t)).pow 2
      have hd3 := (((hasDerivAt_id t).sub_const t).mul_const (v idx₀)).add
        (((hg t).sub_const (g t)).mul_const (v idxL))
      exact (hd1.add hd2).sub (hd3.const_mul 2)
    have hzero := hφ_min.hasDerivAt_eq_zero hφ_deriv
    norm_num at hzero
    linarith
  have hvL_nonneg : 0 ≤ v idxL := by
    let ψ : ℝ → ℝ := fun τ ↦ g (t + τ * v idx₀) - (g t + τ * v idxL)
    have hψ_le : ∀ τ ∈ Set.Ioo (0 : ℝ) 1, ψ τ ≤ 0 := by
      intro τ hτ
      let z : EuclideanSpace ℝ (Fin n) := p + τ • v
      have hz_ball : z ∈ Metric.ball c ρ := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hsub : z - c = (τ - 1) • v := by
          dsimp [z, v]
          module
        rw [hsub, norm_smul, hv_norm, Real.norm_eq_abs, abs_of_neg (by linarith [hτ.2])]
        nlinarith [hτ.1, hρ]
      have hz_epi := (mem_strictEpigraph_iff hn1).mp (hc_sub hz_ball)
      have hz_init : euclideanInit z ⟨0, by omega⟩ = t + τ * v idx₀ := by
        have hp0 : p idx₀ = t := coordZeroCurve_apply_zero hn y₀ g t
        rw [euclideanInit_apply]
        change (p + τ • v) idx₀ = t + τ * v idx₀
        simp [hp0]
      have hz_last : euclideanLast hn1 z = g t + τ * v idxL := by
        have hpL : p idxL = g t := coordZeroCurve_apply_last hn y₀ g t
        rw [euclideanLast_def]
        change (p + τ • v) idxL = g t + τ * v idxL
        simp [hpL]
      rw [hf, hz_init, hz_last] at hz_epi
      dsimp [ψ]
      linarith
    have hψ_deriv : HasDerivAt ψ (g' t * v idx₀ - v idxL) 0 := by
      have hin : HasDerivAt (fun τ : ℝ ↦ t + τ * v idx₀) (1 * v idx₀) 0 :=
        ((hasDerivAt_id (0 : ℝ)).mul_const (v idx₀)).const_add t
      have hg0 : HasDerivAt g (g' t) (t + (0 : ℝ) * v idx₀) := by
        rw [zero_mul, add_zero]
        exact hg t
      have hcomp : HasDerivAt (fun τ : ℝ ↦ g (t + τ * v idx₀)) (g' t * (1 * v idx₀)) 0 :=
        hg0.comp (0 : ℝ) hin
      have hlin : HasDerivAt (fun τ : ℝ ↦ g t + τ * v idxL) (1 * v idxL) 0 :=
        ((hasDerivAt_id (0 : ℝ)).mul_const (v idxL)).const_add (g t)
      have hsub :
          HasDerivAt (fun τ : ℝ ↦ g (t + τ * v idx₀) - (g t + τ * v idxL))
            (g' t * (1 * v idx₀) - 1 * v idxL) 0 := hcomp.sub hlin
      simpa [ψ] using hsub
    have hslope_le := nonpos_of_hasDerivAt_zero_of_Ioo hψ_deriv (by simp [ψ]) hψ_le
    have hprod : 0 ≤ (1 + (g' t) ^ 2) * v idxL := by
      rw [hv₀_eq] at hslope_le
      nlinarith
    exact nonneg_of_mul_nonneg_right hprod (by positivity)
  refine ⟨v idxL, hvL_nonneg, ?_, ?_⟩
  · rw [← hv_pair_sq, hv₀_eq]
    ring
  · intro u
    have hu := hineq_all u
    rw [hv₀_eq] at hu
    linarith

/-- Core geometric obstruction: for $2 \le n$ and any $C^1$ function $g \colon \mathbb{R} \to
\mathbb{R}$ whose continuous derivative $g'$ has unbounded upper difference quotients on every
nonempty open interval, the strict epigraph of $f(y) = g(y_0)$ fails
`HasInnerUniformBallCondition` on every nonempty open subset of $\Sigma_f$. -/
private theorem not_hasInnerUniformBallCondition_strictEpigraph_coordZero {n : ℕ} (hn : 2 ≤ n)
    {g g' : ℝ → ℝ} (hg : ∀ t, HasDerivAt g (g' t) t) (hg' : Continuous g')
    (hosc : ∀ {a b : ℝ}, a < b → ∀ M : ℝ,
      ∃ s ∈ Set.Ioo a b, ∃ t ∈ Set.Ioo a b, s < t ∧ M < (g' t - g' s) / (t - s))
    {f : EuclideanSpace ℝ (Fin (n - 1)) → ℝ}
    (hf : ∀ y : EuclideanSpace ℝ (Fin (n - 1)), f y = g (y ⟨0, by omega⟩))
    {W : Set ↥(hypersurfaceGraph f)} (hW_open : IsOpen W) (hW_ne : W.Nonempty) :
    ¬ HasInnerUniformBallCondition (strictEpigraph (by omega) f) (Subtype.val '' W) := by
  have hn1 : 1 ≤ n := by omega
  intro hball
  obtain ⟨ρ, hρ, hball_pt⟩ := (hasInnerUniformBallCondition_iff_sphere hn1).mp hball
  obtain ⟨⟨p₀, hp₀_mem⟩, hp₀W⟩ := hW_ne
  obtain ⟨V, hV_open, rfl⟩ := isOpen_induced_iff.mp hW_open
  obtain ⟨y₀, rfl⟩ := mem_hypersurfaceGraph_iff.mp hp₀_mem
  have hg_cont : Continuous g := continuous_iff_continuousAt.mpr fun t ↦ (hg t).continuousAt
  have hpre_open : IsOpen (coordZeroCurve hn y₀ g ⁻¹' V) :=
    hV_open.preimage (continuous_coordZeroCurve hn y₀ hg_cont)
  let t₀ : ℝ := y₀ ⟨0, by omega⟩
  have ht₀_mem : t₀ ∈ coordZeroCurve hn y₀ g ⁻¹' V := by
    change coordZeroCurve hn y₀ g t₀ ∈ V
    rw [coordZeroCurve_self hn hf y₀]
    exact hp₀W
  obtain ⟨δ, hδ, hball_V⟩ := Metric.isOpen_iff.mp hpre_open t₀ ht₀_mem
  let a₁ : ℝ := t₀ - δ / 2
  let b₁ : ℝ := t₀ + δ / 2
  have ha₁b₁ : a₁ < b₁ := by dsimp [a₁, b₁]; linarith
  have hIcc_sub : Set.Icc a₁ b₁ ⊆ coordZeroCurve hn y₀ g ⁻¹' V := by
    intro t ht
    refine hball_V ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    dsimp [a₁, b₁] at ht
    constructor <;> linarith [ht.1, ht.2]
  obtain ⟨B₀, hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc a₁ b₁)
    hg'.continuousOn
  let B : ℝ := max B₀ 0
  have hB_nonneg : 0 ≤ B := le_max_right B₀ 0
  have hB_bound : ∀ u ∈ Set.Icc a₁ b₁, ‖g' u‖ ≤ B :=
    fun u hu ↦ (hB₀ u hu).trans (le_max_left B₀ 0)
  have hg_lip :
      ∀ s ∈ Set.Icc a₁ b₁, ∀ t ∈ Set.Icc a₁ b₁, (g s - g t) ^ 2 ≤ B ^ 2 * (s - t) ^ 2 := by
    intro s hs t ht
    have hmv := (convex_Icc a₁ b₁).norm_image_sub_le_of_norm_deriv_le
      (fun u _ ↦ (hg u).differentiableAt)
      (fun u hu ↦ by rw [(hg u).deriv]; exact hB_bound u hu) ht hs
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmv
    have hsq : |g s - g t| ^ 2 ≤ (B * |s - t|) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hmv 2
    simpa [mul_pow, sq_abs] using hsq
  have hquad : ∀ s ∈ Set.Ioo a₁ b₁, ∀ t ∈ Set.Ioo a₁ b₁,
      2 * ρ * ((g s - g t) - g' t * (s - t)) ≤ (1 + B) * (1 + B ^ 2) * (s - t) ^ 2 := by
    intro s hs t ht
    have ht_W : coordZeroCurve hn y₀ g t ∈
        Subtype.val '' (Subtype.val ⁻¹' V : Set ↥(hypersurfaceGraph f)) :=
      ⟨⟨coordZeroCurve hn y₀ g t, coordZeroCurve_mem_hypersurfaceGraph hn hf y₀ t⟩,
        hIcc_sub (Set.Ioo_subset_Icc_self ht), rfl⟩
    obtain ⟨c, hc_sub, hc_norm⟩ := hball_pt (coordZeroCurve hn y₀ g t) ht_W
    obtain ⟨vL, hvL_nonneg, hvL_sq, hineq⟩ :=
      touching_ball_strictEpigraph_bound hn hg hf y₀ hρ hc_sub hc_norm
    have hg't_sq : (g' t) ^ 2 ≤ B ^ 2 := by
      have hBt := hB_bound t (Set.Ioo_subset_Icc_self ht)
      rw [Real.norm_eq_abs] at hBt
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hBt 2
    have hvL_lower : ρ ≤ (1 + B) * vL := by
      have h2 : 1 + (g' t) ^ 2 ≤ (1 + B) ^ 2 := by nlinarith [hg't_sq, hB_nonneg]
      have h3 : ρ ^ 2 ≤ ((1 + B) * vL) ^ 2 := by
        calc
          ρ ^ 2 = (1 + (g' t) ^ 2) * vL ^ 2 := hvL_sq
          _ ≤ (1 + B) ^ 2 * vL ^ 2 := by gcongr
          _ = ((1 + B) * vL) ^ 2 := by ring
      have habs := sq_le_sq.mp h3
      rwa [abs_of_pos hρ, abs_of_nonneg (mul_nonneg (by positivity) hvL_nonneg)] at habs
    have hstep1 :
        2 * vL * ((g s - g t) - g' t * (s - t)) ≤ (1 + B ^ 2) * (s - t) ^ 2 := by
      have hgs := hg_lip s (Set.Ioo_subset_Icc_self hs) t (Set.Ioo_subset_Icc_self ht)
      linarith [hineq s, hgs]
    by_cases hrem : (g s - g t) - g' t * (s - t) ≤ 0
    · have hrhs : 0 ≤ (1 + B) * (1 + B ^ 2) * (s - t) ^ 2 := by positivity
      nlinarith [hρ, hrem, hrhs]
    · push Not at hrem
      nlinarith [hvL_lower, hstep1, hrem, hB_nonneg]
  let M : ℝ := (1 + B) * (1 + B ^ 2) / ρ
  obtain ⟨s, hs, t, ht, hst, hM_lt⟩ := hosc ha₁b₁ M
  have hq1 := hquad t ht s hs
  have hq2 := hquad s hs t ht
  have hsum : 2 * ρ * ((g' t - g' s) * (t - s)) ≤
      2 * (1 + B) * (1 + B ^ 2) * (t - s) ^ 2 := by
    nlinarith [hq1, hq2]
  have hts_pos : 0 < t - s := sub_pos.mpr hst
  have hquo_le : (g' t - g' s) / (t - s) ≤ M := by
    dsimp [M]
    rw [div_le_div_iff₀ hts_pos hρ]
    nlinarith [hsum, hts_pos]
  linarith

/-- For $2 \le n$, the strict epigraph above `nowhereRegularGraphFun n` fails
`HasInnerUniformBallCondition` on every nonempty open subset of its graph. -/
theorem not_hasInnerUniformBallCondition_strictEpigraph_nowhereRegularGraphFun
    {n : ℕ} (hn : 2 ≤ n)
    {W : Set ↥(hypersurfaceGraph (nowhereRegularGraphFun n))}
    (hW_open : IsOpen W) (hW_ne : W.Nonempty) :
    ¬ HasInnerUniformBallCondition
        (strictEpigraph (by omega) (nowhereRegularGraphFun n)) (Subtype.val '' W) :=
  not_hasInnerUniformBallCondition_strictEpigraph_coordZero hn
    hasDerivAt_oscillatingC1Real continuous_oscillatingDerivReal
    (fun hab M ↦ exists_slope_gt_oscillatingDerivReal hab M)
    (nowhereRegularGraphFun_of_two_le hn) hW_open hW_ne

/-- For $2 \le n$, the strict hypograph below `nowhereRegularGraphFun n` fails
`HasInnerUniformBallCondition` on every nonempty open subset of its graph. -/
theorem not_hasInnerUniformBallCondition_strictHypograph_nowhereRegularGraphFun
    {n : ℕ} (hn : 2 ≤ n)
    {W : Set ↥(hypersurfaceGraph (nowhereRegularGraphFun n))}
    (hW_open : IsOpen W) (hW_ne : W.Nonempty) :
    ¬ HasInnerUniformBallCondition
        (strictHypograph (by omega) (nowhereRegularGraphFun n)) (Subtype.val '' W) := by
  have hn1 : 1 ≤ n := by omega
  let f₁ := nowhereRegularGraphFun n
  let f₂ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ := fun y ↦ -oscillatingC1Real (y ⟨0, by omega⟩)
  let R : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ hypersurfaceGraphPoint (euclideanInit x) (-euclideanLast hn1 x)
  have hR_inv : ∀ x, R (R x) = x := by
    intro x
    dsimp [R]
    rw [euclideanInit_hypersurfaceGraphPoint, euclideanLast_hypersurfaceGraphPoint hn1, neg_neg,
      hypersurfaceGraphPoint_euclideanInit_euclideanLast hn1]
  have hR_cont : Continuous R :=
    continuous_hypersurfaceGraphPoint.comp
      (continuous_euclideanInit.prodMk (continuous_euclideanLast hn1).neg)
  have hR_norm : ∀ x z, ‖R x - R z‖ = ‖x - z‖ := by
    intro x z
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i.1 < n - 1
    · simp [R, PiLp.sub_apply, hi]
    · have hiL : i = ⟨n - 1, by omega⟩ := Fin.ext (by simp; omega)
      rw [hiL]
      simp only [R, PiLp.sub_apply, hypersurfaceGraphPoint_apply_last hn1, euclideanLast_def,
        Real.norm_eq_abs]
      rw [show -x ⟨n - 1, by omega⟩ - -z ⟨n - 1, by omega⟩ =
        -(x ⟨n - 1, by omega⟩ - z ⟨n - 1, by omega⟩) by ring, abs_neg]
  have hf₁₂ : ∀ y, f₂ y = -f₁ y := fun y ↦ by simp [f₁, f₂, nowhereRegularGraphFun_of_two_le hn]
  have hR_graph : ∀ x, x ∈ hypersurfaceGraph f₂ ↔ R x ∈ hypersurfaceGraph f₁ := by
    intro x
    rw [mem_hypersurfaceGraph_iff_of_one_le hn1, mem_hypersurfaceGraph_iff_of_one_le hn1]
    dsimp [R]
    rw [euclideanInit_hypersurfaceGraphPoint, euclideanLast_hypersurfaceGraphPoint hn1, hf₁₂]
    constructor <;> intro h <;> linarith
  have hR_epi : ∀ x, x ∈ strictHypograph hn1 f₁ ↔ R x ∈ strictEpigraph hn1 f₂ := by
    intro x
    rw [mem_strictHypograph_iff hn1, mem_strictEpigraph_iff hn1]
    dsimp [R]
    rw [euclideanInit_hypersurfaceGraphPoint, euclideanLast_hypersurfaceGraphPoint hn1, hf₁₂]
    constructor <;> intro h <;> linarith
  obtain ⟨V, hV_open, rfl⟩ := isOpen_induced_iff.mp hW_open
  obtain ⟨⟨p₀, hp₀_mem⟩, hp₀V⟩ := hW_ne
  let W₂ : Set ↥(hypersurfaceGraph f₂) := Subtype.val ⁻¹' (R ⁻¹' V)
  have hW₂_open : IsOpen W₂ := (hV_open.preimage hR_cont).preimage continuous_subtype_val
  have hW₂_ne : W₂.Nonempty := by
    have hp₀' : R p₀ ∈ hypersurfaceGraph f₂ := by
      rw [hR_graph, hR_inv]
      exact hp₀_mem
    refine ⟨⟨R p₀, hp₀'⟩, ?_⟩
    change R (R p₀) ∈ V
    rw [hR_inv]
    exact hp₀V
  have hnot_epi : ¬ HasInnerUniformBallCondition (strictEpigraph hn1 f₂) (Subtype.val '' W₂) := by
    refine not_hasInnerUniformBallCondition_strictEpigraph_coordZero hn
      (g := fun t ↦ -oscillatingC1Real t) (g' := fun t ↦ -oscillatingDerivReal t)
      (fun t ↦ (hasDerivAt_oscillatingC1Real t).neg)
      continuous_oscillatingDerivReal.neg ?_ (fun _ ↦ rfl) hW₂_open hW₂_ne
    intro a b hab M
    obtain ⟨s, hs, t, ht, hst, hlt⟩ := exists_slope_lt_oscillatingDerivReal hab M
    refine ⟨s, hs, t, ht, hst, ?_⟩
    have hneg : (-oscillatingDerivReal t - -oscillatingDerivReal s) / (t - s) =
        -((oscillatingDerivReal t - oscillatingDerivReal s) / (t - s)) := by ring
    rw [hneg]
    linarith
  intro hhypo
  apply hnot_epi
  rw [hasInnerUniformBallCondition_iff_sphere hn1] at hhypo ⊢
  obtain ⟨ρ, hρ, hball⟩ := hhypo
  refine ⟨ρ, hρ, ?_⟩
  rintro a' ⟨⟨a', ha'_mem⟩, ha'V, rfl⟩
  have ha_mem : R a' ∈ hypersurfaceGraph f₁ := (hR_graph a').mp ha'_mem
  have ha_W : R a' ∈ Subtype.val '' (Subtype.val ⁻¹' V : Set ↥(hypersurfaceGraph f₁)) :=
    ⟨⟨R a', ha_mem⟩, ha'V, rfl⟩
  obtain ⟨c, hc_sub, hc_norm⟩ := hball (R a') ha_W
  refine ⟨R c, ?_, ?_⟩
  · intro z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have hRz_ball : R z ∈ Metric.ball c ρ := by
      rw [Metric.mem_ball, dist_eq_norm, ← hR_inv c, hR_norm]
      simpa [hR_inv] using hz
    have hRz_hypo := hc_sub hRz_ball
    rw [hR_epi, hR_inv] at hRz_hypo
    exact hRz_hypo
  · change ‖a' - R c‖ = ρ
    have hnorm : ‖R a' - R (R c)‖ = ‖a' - R c‖ := hR_norm a' (R c)
    rw [hR_inv c] at hnorm
    rw [← hnorm]
    exact hc_norm

end NowhereRegularGraph

/-! ### One-dimensional counterexample ($n = 1$) -/

section DimensionOneCounterexample

/-- For $n = 1$, every positive parallel set $\delta_\Sigma^{-1}(r)$ ($r > 0$) of the graph
$\Sigma = \mathrm{hypersurfaceGraph}(f) \subseteq \mathbb{R}^1$ of any function
$f \colon \mathbb{R}^{1-1} \to \mathbb{R}$ is a $C^1$-hypersurface. -/
theorem isC1Hypersurface_parallelSet_hypersurfaceGraph_fin_one
    (f : EuclideanSpace ℝ (Fin (1 - 1)) → ℝ) {r : ℝ} (hr : 0 < r) :
    IsC1Hypersurface
      {x : EuclideanSpace ℝ (Fin 1) | Metric.infDist x (hypersurfaceGraph (n := 1) f) = r} := by
  let p₀ : EuclideanSpace ℝ (Fin 1) := hypersurfaceGraphPoint 0 (f 0)
  let S : Set (EuclideanSpace ℝ (Fin 1)) :=
    {x : EuclideanSpace ℝ (Fin 1) | Metric.infDist x (hypersurfaceGraph (n := 1) f) = r}
  have hgraph : hypersurfaceGraph (n := 1) f = {p₀} := by
    ext x
    rw [mem_hypersurfaceGraph_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨y, rfl⟩
      have hy0 : y = 0 := by
        ext i
        exact absurd i.2 (by omega)
      rw [hy0]
    · rintro rfl
      exact ⟨0, rfl⟩
  have hnorm1 : ∀ v : EuclideanSpace ℝ (Fin 1), ‖v‖ = |v 0| := by
    intro v
    rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_one, Real.norm_eq_abs]
  have hmem_S : ∀ x : EuclideanSpace ℝ (Fin 1), x ∈ S ↔ |x 0 - p₀ 0| = r := by
    intro x
    change Metric.infDist x (hypersurfaceGraph (n := 1) f) = r ↔ |x 0 - p₀ 0| = r
    rw [hgraph, Metric.infDist_singleton, dist_eq_norm, hnorm1, PiLp.sub_apply]
  rw [isC1Hypersurface_iff]
  refine ⟨?_, ?_⟩
  · refine ⟨p₀ + r • EuclideanSpace.single 0 1, ?_⟩
    rw [hmem_S]
    simp [abs_of_pos hr]
  · rw [isLocalC1Hypersurface_iff]
    intro a ha
    have ha_abs : |a 0 - p₀ 0| = r := (hmem_S a).mp ha
    let U : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball a r
    let τ : EuclideanSpace ℝ (Fin 1) ≃ₜ EuclideanSpace ℝ (Fin 1) :=
      { toFun := fun y ↦ y - a
        invFun := fun z ↦ z + a
        left_inv := fun y ↦ sub_add_cancel y a
        right_inv := fun z ↦ add_sub_cancel_right z a
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    let σ := τ.toOpenPartialHomeomorph.restrOpen U Metric.isOpen_ball
    have hUS : U ∩ S = {a} := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hxU, hxS⟩
        have hx_lt : |x 0 - a 0| < r := by
          rw [Metric.mem_ball, dist_eq_norm, hnorm1, PiLp.sub_apply] at hxU
          exact hxU
        have hx_abs : |x 0 - p₀ 0| = r := (hmem_S x).mp hxS
        have hsq : (x 0 - p₀ 0) ^ 2 = (a 0 - p₀ 0) ^ 2 := by
          rw [← sq_abs (x 0 - p₀ 0), ← sq_abs (a 0 - p₀ 0), hx_abs, ha_abs]
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with heq | hneg
        · ext i
          have hi : i = 0 := Subsingleton.elim i 0
          rw [hi]
          linarith
        · exfalso
          have hdiff : x 0 - a 0 = 2 * (x 0 - p₀ 0) := by linarith
          have habs2 : |x 0 - a 0| = 2 * r := by
            rw [hdiff, abs_mul, abs_of_pos two_pos, hx_abs]
          linarith
      · rintro rfl
        exact ⟨Metric.mem_ball_self hr, ha⟩
    refine ⟨U, ⊥, σ, Metric.isOpen_ball, Metric.mem_ball_self hr, ?_, ?_, ?_, ?_, ?_⟩
    · simp [σ]
    · simp
    · change ContDiffOn ℝ 1 (fun y ↦ y - a) U
      exact (contDiff_id.sub contDiff_const).contDiffOn
    · change ContDiffOn ℝ 1 (fun z ↦ z + a) (σ '' U)
      exact (contDiff_id.add contDiff_const).contDiffOn
    · rw [hUS]
      have h0U : (0 : EuclideanSpace ℝ (Fin 1)) ∈ σ '' U :=
        ⟨a, Metric.mem_ball_self hr, sub_self a⟩
      have hσa : σ a = 0 := sub_self a
      ext z
      rw [Set.image_singleton, hσa, Set.mem_singleton_iff, Set.mem_inter_iff,
        SetLike.mem_coe, Submodule.mem_bot]
      exact ⟨fun hz ↦ ⟨hz, hz ▸ h0U⟩, fun hz ↦ hz.1⟩

/-- For $n = 1$, there exists no $C^1$ function $f \colon \mathbb{R}^{1-1} \to \mathbb{R}$ whose
graph $\Sigma = \mathrm{hypersurfaceGraph}(f) \subseteq \mathbb{R}^1$ has nowhere $C^1$-regular
parallel sets $\delta_\Sigma^{-1}(r)$ for all $r > 0$. -/
theorem not_exists_graph_parallelSet_isNowhereC1Regular_fin_one :
    ¬ ∃ f : EuclideanSpace ℝ (Fin (1 - 1)) → ℝ, ContDiff ℝ 1 f ∧
      ∀ r > 0, IsNowhereC1Regular
        {x : EuclideanSpace ℝ (Fin 1) | Metric.infDist x (hypersurfaceGraph (n := 1) f) = r} := by
  rintro ⟨f, _, hnowhere⟩
  have h1 := isNowhereC1Regular_iff.mp (hnowhere 1 zero_lt_one) Set.univ isOpen_univ
  rw [Set.univ_inter] at h1
  exact h1 (isC1Hypersurface_parallelSet_hypersurfaceGraph_fin_one f zero_lt_one)

end DimensionOneCounterexample

end Papers.arxiv_2604_26764

end
