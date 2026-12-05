module

/- Source paper attribution (adapted work):
   Title: The Winding Number at the Critical Hölder Exponent 1/3:
     Failure of Universal Fourier Summation
   Authors: Rupert L. Frank, Paata Ivanisvili
   Source: arXiv:2607.25862 (July 28, 2026), https://arxiv.org/abs/2607.25862
   Copyright © 2026 Rupert L. Frank, Paata Ivanisvili.
   License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/ and
     https://creativecommons.org/licenses/by/4.0/legalcode).
   Adaptation & disclaimer: Adapted into Lean 4 as an AI-generated formalization,
     provided without warranties (see Section 5 of CC BY 4.0) and without
     endorsement by the original authors. -/

public import Papers.arxiv_2607_25862.CircleDegreeHolder

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Weighted Sine Banach Space $Y$, Hyperplane $Y_0$, and Balanced Atomic Decomposition

This module implements the weighted sine Banach space
$Y = \{H(t) = \sum_{n \ge 1} h_n \sin(nt) : \|H\|_Y = \sum_{n \ge 1} n^3 |h_n| < \infty\}$,
its closed codimension-one hyperplane $Y_0 = \{H \in Y : \sum_{n \ge 1} n h_n = 0\}$, the
triangle atoms $E_{r,s}(t) = \sin(rt) + \sin(st) - \sin((r+s)t)$, and the recursive balanced
binary-tree decomposition of Lemma 2.2 (`lem:balanced-decomp`).

## Main declarations

* `Papers.arxiv_2607_25862.WeightedSineSpace`: the Banach space $Y$ with norm
  $\|H\|_Y = \sum_{n=0}^\infty n^3 |h_n|$ ($h_0 = 0$).
* `Papers.arxiv_2607_25862.WeightedSineSpace.evalReal`,
  `Papers.arxiv_2607_25862.WeightedSineSpace.eval`: pointwise and continuous periodic
  evaluation $H(t) = \sum_{n \ge 1} h_n \sin(nt)$ on $\mathbb{R}$ and $\mathbb{T}$.
* `Papers.arxiv_2607_25862.WeightedSineSpace.slopeCLM`,
  `Papers.arxiv_2607_25862.ZeroSlopeSineSpace`: the continuous linear functional
  $H \mapsto H'(0) = \sum_{n \ge 1} n h_n$ and its closed kernel $Y_0$.
* `Papers.arxiv_2607_25862.triangleAtom`,
  `Papers.arxiv_2607_25862.triangleAtomZero`,
  `Papers.arxiv_2607_25862.norm_triangleAtom_le`: triangle atoms $E_{r,s} \in Y_0$ and
  $\|E_{r,s}\|_Y \le 2(r+s)^3$.
* `Papers.arxiv_2607_25862.IsBalancedPair`,
  `Papers.arxiv_2607_25862.balancedTreePairs`,
  `Papers.arxiv_2607_25862.balancedTreePairs_cost_le`,
  `Papers.arxiv_2607_25862.balanced_atomic_decomposition`: recursive binary tree $\mathcal{T}_n$,
  tree cost bound $C_n \le \frac{3}{2} n^3$, and Lemma 2.2.

## Source correspondence

* `Brezis_5.6_V4.tex` (`arXiv:2607.25862`, July 28, 2026):
  * Section 2.1.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal NNReal Real

namespace Papers.arxiv_2607_25862

/-! ### 1. Weighted Sine Banach Space $Y$ -/

/-- The weighted sine Banach space $Y$ of sequences $(h_n)_{n \ge 0}$ with $h_0 = 0$ and
$\|H\|_Y = \sum_{n=0}^\infty n^3 |h_n| < \infty$, representing
$H(t) = \sum_{n \ge 1} h_n \sin(nt)$. -/
structure WeightedSineSpace where
  /-- Sine Fourier coefficients $(h_n)_{n \ge 0}$. -/
  coeff : ℕ → ℝ
  /-- Vanishing of the $n = 0$ coefficient. -/
  coeff_zero : coeff 0 = 0
  /-- Weighted $\ell^1$ summability $\sum_{n=0}^\infty n^3 |h_n| < \infty$. -/
  summable_cube : Summable (fun n : ℕ ↦ (n : ℝ) ^ 3 * |coeff n|)

namespace WeightedSineSpace

@[ext]
theorem ext {H K : WeightedSineSpace} (h : ∀ n : ℕ, H.coeff n = K.coeff n) : H = K := by
  cases H with
  | mk c0 cz cs =>
    cases K with
    | mk d0 dz ds =>
      have hcd : c0 = d0 := funext h
      subst hcd
      rfl

instance instZero : Zero WeightedSineSpace where
  zero := ⟨fun _ ↦ 0, rfl, by simp [summable_zero]⟩

instance instAdd : Add WeightedSineSpace where
  add H K :=
    { coeff := fun n ↦ H.coeff n + K.coeff n
      coeff_zero := by simp [H.coeff_zero, K.coeff_zero]
      summable_cube := by
        refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
          (H.summable_cube.add K.summable_cube)
        calc (n : ℝ) ^ 3 * |H.coeff n + K.coeff n|
            ≤ (n : ℝ) ^ 3 * (|H.coeff n| + |K.coeff n|) := by
              gcongr
              exact abs_add_le _ _
          _ = (n : ℝ) ^ 3 * |H.coeff n| + (n : ℝ) ^ 3 * |K.coeff n| := by ring }

instance instNeg : Neg WeightedSineSpace where
  neg H :=
    { coeff := fun n ↦ -H.coeff n
      coeff_zero := by simp [H.coeff_zero]
      summable_cube := by
        refine H.summable_cube.congr fun n ↦ ?_
        rw [abs_neg] }

instance instSub : Sub WeightedSineSpace where
  sub H K :=
    { coeff := fun n ↦ H.coeff n - K.coeff n
      coeff_zero := by simp [H.coeff_zero, K.coeff_zero]
      summable_cube := by
        refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
          (H.summable_cube.add K.summable_cube)
        calc (n : ℝ) ^ 3 * |H.coeff n - K.coeff n|
            ≤ (n : ℝ) ^ 3 * (|H.coeff n| + |K.coeff n|) := by
              gcongr
              exact abs_sub _ _
          _ = (n : ℝ) ^ 3 * |H.coeff n| + (n : ℝ) ^ 3 * |K.coeff n| := by ring }

instance instSMulReal : SMul ℝ WeightedSineSpace where
  smul c H :=
    { coeff := fun n ↦ c * H.coeff n
      coeff_zero := by simp [H.coeff_zero]
      summable_cube := by
        refine (H.summable_cube.mul_left |c|).congr fun n ↦ ?_
        rw [abs_mul]
        ring }

instance instSMulNat : SMul ℕ WeightedSineSpace where
  smul k H :=
    { coeff := fun n ↦ (k : ℝ) * H.coeff n
      coeff_zero := by simp [H.coeff_zero]
      summable_cube := by
        refine (H.summable_cube.mul_left (k : ℝ)).congr fun n ↦ ?_
        rw [abs_mul, Nat.abs_cast]
        ring }

instance instSMulInt : SMul ℤ WeightedSineSpace where
  smul z H :=
    { coeff := fun n ↦ (z : ℝ) * H.coeff n
      coeff_zero := by simp [H.coeff_zero]
      summable_cube := by
        refine (H.summable_cube.mul_left |(z : ℝ)|).congr fun n ↦ ?_
        rw [abs_mul]
        ring }

@[simp] theorem coeff_zero_apply (n : ℕ) : (0 : WeightedSineSpace).coeff n = 0 := rfl
@[simp] theorem coeff_add (H K : WeightedSineSpace) (n : ℕ) :
    (H + K).coeff n = H.coeff n + K.coeff n := rfl
@[simp] theorem coeff_neg (H : WeightedSineSpace) (n : ℕ) :
    (-H).coeff n = -H.coeff n := rfl
@[simp] theorem coeff_sub (H K : WeightedSineSpace) (n : ℕ) :
    (H - K).coeff n = H.coeff n - K.coeff n := rfl
@[simp] theorem coeff_smul (c : ℝ) (H : WeightedSineSpace) (n : ℕ) :
    (c • H).coeff n = c * H.coeff n := rfl

/-- The $Y$-norm $\|H\|_Y = \sum_{n=0}^\infty n^3 |h_n|$. -/
def normVal (H : WeightedSineSpace) : ℝ :=
  ∑' n : ℕ, (n : ℝ) ^ 3 * |H.coeff n|

private lemma normVal_eq_zero_iff (H : WeightedSineSpace) : normVal H = 0 ↔ H = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · ext n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact H.coeff_zero
    · have hterm : (n : ℝ) ^ 3 * |H.coeff n| = 0 := by
        have hle := H.summable_cube.le_tsum n fun _ _ ↦ by positivity
        change (n : ℝ) ^ 3 * |H.coeff n| ≤ normVal H at hle
        rw [h] at hle
        exact le_antisymm hle (by positivity)
      have hn3 : (n : ℝ) ^ 3 ≠ 0 := by positivity
      have habs : |H.coeff n| = 0 := (mul_eq_zero.mp hterm).resolve_left hn3
      exact abs_eq_zero.mp habs
  · subst h
    simp [normVal]

private lemma normVal_add_le (H K : WeightedSineSpace) :
    normVal (H + K) ≤ normVal H + normVal K := by
  rw [normVal, normVal, normVal, ← H.summable_cube.tsum_add K.summable_cube]
  refine (H + K).summable_cube.tsum_le_tsum (fun n ↦ ?_) (H.summable_cube.add K.summable_cube)
  calc (n : ℝ) ^ 3 * |H.coeff n + K.coeff n|
      ≤ (n : ℝ) ^ 3 * (|H.coeff n| + |K.coeff n|) := by
        gcongr
        exact abs_add_le _ _
    _ = (n : ℝ) ^ 3 * |H.coeff n| + (n : ℝ) ^ 3 * |K.coeff n| := by ring

private lemma normVal_neg (H : WeightedSineSpace) : normVal (-H) = normVal H := by
  simp [normVal, abs_neg]

instance instNormedAddCommGroup : NormedAddCommGroup WeightedSineSpace where
  add := (· + ·)
  zero := 0
  neg := (-·)
  sub := (· - ·)
  sub_eq_add_neg H K := ext fun n ↦ sub_eq_add_neg _ _
  add_assoc H K L := ext fun n ↦ add_assoc _ _ _
  zero_add H := ext fun n ↦ zero_add _
  add_zero H := ext fun n ↦ add_zero _
  nsmul k H := k • H
  nsmul_zero H := ext fun n ↦ by
    change ((0 : ℕ) : ℝ) * H.coeff n = (0 : WeightedSineSpace).coeff n
    simp
  nsmul_succ k H := ext fun n ↦ by
    change ((k + 1 : ℕ) : ℝ) * H.coeff n = (k : ℝ) * H.coeff n + H.coeff n
    push_cast
    ring
  zsmul z H := z • H
  zsmul_zero' H := ext fun n ↦ by
    change ((0 : ℤ) : ℝ) * H.coeff n = (0 : WeightedSineSpace).coeff n
    simp
  zsmul_succ' k H := ext fun n ↦ by
    change ((k.succ : ℤ) : ℝ) * H.coeff n = (k : ℝ) * H.coeff n + H.coeff n
    push_cast
    ring
  zsmul_neg' k H := ext fun n ↦ by
    change ((Int.negSucc k : ℤ) : ℝ) * H.coeff n = -(((k + 1 : ℕ) : ℝ) * H.coeff n)
    push_cast
    ring
  neg_add_cancel H := ext fun n ↦ neg_add_cancel _
  add_comm H K := ext fun n ↦ add_comm _ _
  norm := normVal
  dist H K := normVal (H - K)
  dist_self H := by
    have h : H - H = 0 := ext fun n ↦ sub_self _
    rw [h]
    exact (normVal_eq_zero_iff 0).mpr rfl
  dist_comm H K := by
    have h : H - K = -(K - H) := ext fun n ↦ (neg_sub _ _).symm
    rw [h]
    exact normVal_neg (K - H)
  dist_triangle H K L := by
    have h : H - L = (H - K) + (K - L) := ext fun n ↦ (sub_add_sub_cancel _ _ _).symm
    rw [h]
    exact normVal_add_le _ _
  eq_of_dist_eq_zero {H K} h := by
    change normVal (H - K) = 0 at h
    have h0 : H - K = 0 := (normVal_eq_zero_iff (H - K)).mp h
    ext n
    exact sub_eq_zero.mp (congrArg (fun W : WeightedSineSpace ↦ W.coeff n) h0)
  dist_eq H K := by
    change normVal (H - K) = normVal (-H + K)
    have h : -H + K = -(H - K) := ext fun n ↦ by
      change -H.coeff n + K.coeff n = -(H.coeff n - K.coeff n)
      ring
    rw [h, normVal_neg]

instance instModule : Module ℝ WeightedSineSpace where
  one_smul _ := ext fun _ ↦ one_mul _
  mul_smul _ _ _ := ext fun _ ↦ mul_assoc _ _ _
  smul_zero a := ext fun _ ↦ mul_zero a
  smul_add _ _ _ := ext fun _ ↦ mul_add _ _ _
  add_smul _ _ _ := ext fun _ ↦ add_mul _ _ _
  zero_smul _ := ext fun _ ↦ zero_mul _

theorem norm_def (H : WeightedSineSpace) :
    ‖H‖ = ∑' n : ℕ, (n : ℝ) ^ 3 * |H.coeff n| := rfl

theorem term_le_norm (H : WeightedSineSpace) (n : ℕ) :
    (n : ℝ) ^ 3 * |H.coeff n| ≤ ‖H‖ :=
  H.summable_cube.le_tsum n fun _ _ ↦ by positivity

theorem abs_coeff_le_norm (H : WeightedSineSpace) {n : ℕ} (hn : 1 ≤ n) :
    |H.coeff n| ≤ ‖H‖ := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have hn3 : (1 : ℝ) ≤ (n : ℝ) ^ 3 := by nlinarith
  calc |H.coeff n| = 1 * |H.coeff n| := (one_mul _).symm
    _ ≤ (n : ℝ) ^ 3 * |H.coeff n| := mul_le_mul_of_nonneg_right hn3 (abs_nonneg _)
    _ ≤ ‖H‖ := term_le_norm H n

instance instNormedSpace : NormedSpace ℝ WeightedSineSpace where
  norm_smul_le c H := by
    rw [norm_def, norm_def, ← tsum_mul_left]
    refine le_of_eq (tsum_congr fun n ↦ ?_)
    rw [coeff_smul, abs_mul, Real.norm_eq_abs]
    ring

/-- $Y$ is a complete normed space (Banach space). -/
instance instCompleteSpace : CompleteSpace WeightedSineSpace := by
  refine Metric.complete_of_cauchySeq_tendsto fun H hH ↦ ?_
  have hcauchy_coeff (n : ℕ) : CauchySeq (fun k ↦ (H k).coeff n) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [(H _).coeff_zero]
      exact cauchySeq_const 0
    · rw [Metric.cauchySeq_iff] at hH ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hH ε hε
      refine ⟨N, fun k hk m hm ↦ ?_⟩
      calc dist ((H k).coeff n) ((H m).coeff n)
          = |(H k - H m).coeff n| := Real.dist_eq _ _
        _ ≤ ‖H k - H m‖ := abs_coeff_le_norm (H k - H m) hn
        _ = dist (H k) (H m) := (dist_eq_norm _ _).symm
        _ < ε := hN k hk m hm
  choose c hc using fun n ↦ cauchySeq_tendsto_of_complete (hcauchy_coeff n)
  have hc0 : c 0 = 0 := by
    have h0 := hc 0
    simp only [(H _).coeff_zero] at h0
    exact tendsto_nhds_unique h0 tendsto_const_nhds
  have htail_bound : ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ M : ℕ,
      ∑ n ∈ Finset.range M, (n : ℝ) ^ 3 * |(H k).coeff n - c n| ≤ ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.cauchySeq_iff.mp hH) (ε / 2) (by positivity)
    refine ⟨N, fun k hk M ↦ ?_⟩
    have hlim :
        Tendsto (fun m ↦ ∑ n ∈ Finset.range M,
            (n : ℝ) ^ 3 * |(H k).coeff n - (H m).coeff n|)
          atTop (𝓝 (∑ n ∈ Finset.range M, (n : ℝ) ^ 3 * |(H k).coeff n - c n|)) := by
      induction (Finset.range M) using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact (tendsto_const_nhds.mul ((tendsto_const_nhds.sub (hc a)).abs)).add ih
    refine le_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop N] with m hm
    calc ∑ n ∈ Finset.range M, (n : ℝ) ^ 3 * |(H k).coeff n - (H m).coeff n|
        ≤ ∑' n : ℕ, (n : ℝ) ^ 3 * |(H k - H m).coeff n| :=
          (H k - H m).summable_cube.sum_le_tsum (Finset.range M) fun _ _ ↦ by positivity
      _ = ‖H k - H m‖ := (norm_def _).symm
      _ = dist (H k) (H m) := (dist_eq_norm (H k) (H m)).symm
      _ ≤ ε / 2 := (hN k hk m hm).le
      _ ≤ ε := by linarith
  obtain ⟨N₁, hN₁⟩ := htail_bound 1 zero_lt_one
  have hdiff_summable : Summable (fun n : ℕ ↦ (n : ℝ) ^ 3 * |(H N₁).coeff n - c n|) :=
    summable_of_sum_range_le (fun _ ↦ by positivity) (hN₁ N₁ le_rfl)
  have hc_summable : Summable (fun n : ℕ ↦ (n : ℝ) ^ 3 * |c n|) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
      ((H N₁).summable_cube.add hdiff_summable)
    calc (n : ℝ) ^ 3 * |c n|
        ≤ (n : ℝ) ^ 3 * (|(H N₁).coeff n| + |(H N₁).coeff n - c n|) := by
          gcongr
          calc |c n| = |(H N₁).coeff n - ((H N₁).coeff n - c n)| := by ring_nf
            _ ≤ |(H N₁).coeff n| + |(H N₁).coeff n - c n| := abs_sub _ _
      _ = (n : ℝ) ^ 3 * |(H N₁).coeff n| + (n : ℝ) ^ 3 * |(H N₁).coeff n - c n| := by ring
  let Hlim : WeightedSineSpace := ⟨c, hc0, hc_summable⟩
  refine ⟨Hlim, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := htail_bound (ε / 2) (by positivity)
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [dist_eq_norm, norm_def]
  have htsum_le : (∑' n : ℕ, (n : ℝ) ^ 3 * |(H k - Hlim).coeff n|) ≤ ε / 2 :=
    (H k - Hlim).summable_cube.tsum_le_of_sum_range_le (hN k hk)
  exact htsum_le.trans_lt (half_lt_self hε)

/-- Real-line evaluation $H(t) = \sum_{n=0}^\infty h_n \sin(nt)$ for $H \in Y$. -/
def evalReal (H : WeightedSineSpace) (t : ℝ) : ℝ :=
  ∑' n : ℕ, H.coeff n * Real.sin ((n : ℝ) * t)

private lemma abs_coeff_mul_sin_le_term (H : WeightedSineSpace) (t : ℝ) (n : ℕ) :
    ‖H.coeff n * Real.sin ((n : ℝ) * t)‖ ≤ (n : ℝ) ^ 3 * |H.coeff n| := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [H.coeff_zero]
  · rw [Real.norm_eq_abs, abs_mul]
    have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ 3 := by nlinarith
    calc |H.coeff n| * |Real.sin ((n : ℝ) * t)|
        ≤ |H.coeff n| * 1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)
      _ = 1 * |H.coeff n| := by ring
      _ ≤ (n : ℝ) ^ 3 * |H.coeff n| := mul_le_mul_of_nonneg_right hn1 (abs_nonneg _)

theorem summable_evalReal (H : WeightedSineSpace) (t : ℝ) :
    Summable (fun n : ℕ ↦ H.coeff n * Real.sin ((n : ℝ) * t)) :=
  Summable.of_norm_bounded H.summable_cube (H.abs_coeff_mul_sin_le_term t)

theorem abs_evalReal_le_norm (H : WeightedSineSpace) (t : ℝ) :
    |H.evalReal t| ≤ ‖H‖ := by
  rw [evalReal, norm_def]
  exact (norm_tsum_le_tsum_norm (summable_evalReal H t).norm).trans
    ((summable_evalReal H t).norm.tsum_le_tsum (H.abs_coeff_mul_sin_le_term t) H.summable_cube)

theorem evalReal_def (H : WeightedSineSpace) (t : ℝ) :
    H.evalReal t = ∑' n : ℕ, H.coeff n * Real.sin ((n : ℝ) * t) := rfl

theorem periodic_evalReal (H : WeightedSineSpace) :
    Function.Periodic H.evalReal (2 * Real.pi) := fun t ↦ by
  dsimp only [evalReal]
  congr 1
  ext n
  congr 1
  rw [show (n : ℝ) * (t + 2 * Real.pi) = (n : ℝ) * t + (n : ℤ) * (2 * Real.pi) by
    push_cast; ring]
  exact Real.sin_add_int_mul_two_pi ((n : ℝ) * t) n

theorem continuous_evalReal (H : WeightedSineSpace) : Continuous H.evalReal :=
  continuous_tsum (fun _ ↦ continuous_const.mul
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)))
    H.summable_cube (fun n t ↦ H.abs_coeff_mul_sin_le_term t n)

/-- Evaluation of $H \in Y$ as a continuous function on $\mathbb{T} = \mathrm{AddCircle}(2\pi)$. -/
def eval (H : WeightedSineSpace) : C(Torus, ℝ) :=
  liftPeriodic H.evalReal H.periodic_evalReal H.continuous_evalReal

@[simp]
theorem eval_coe (H : WeightedSineSpace) (t : ℝ) : H.eval (t : Torus) = H.evalReal t :=
  liftPeriodic_coe _ _ _ t

@[simp]
theorem evalReal_zero (t : ℝ) : (0 : WeightedSineSpace).evalReal t = 0 := by
  simp [evalReal]

@[simp]
theorem evalReal_neg (H : WeightedSineSpace) (t : ℝ) :
    (-H).evalReal t = -H.evalReal t := by
  simp only [evalReal, coeff_neg, neg_mul, tsum_neg]

@[simp]
theorem evalReal_add (H K : WeightedSineSpace) (t : ℝ) :
    (H + K).evalReal t = H.evalReal t + K.evalReal t := by
  simp only [evalReal, coeff_add, add_mul]
  exact (summable_evalReal H t).tsum_add (summable_evalReal K t)

@[simp]
theorem evalReal_sub (H K : WeightedSineSpace) (t : ℝ) :
    (H - K).evalReal t = H.evalReal t - K.evalReal t := by
  simp only [evalReal, coeff_sub, sub_mul]
  exact (summable_evalReal H t).tsum_sub (summable_evalReal K t)

@[simp]
theorem evalReal_smul (c : ℝ) (H : WeightedSineSpace) (t : ℝ) :
    (c • H).evalReal t = c * H.evalReal t := by
  simp only [evalReal, coeff_smul, mul_assoc, tsum_mul_left]

/-! ### 2. Closed Hyperplane $Y_0 = \{H \in Y : \sum_{n \ge 1} n h_n = 0\}$ -/

/-- Derivative at the origin $H'(0) = \sum_{n=0}^\infty n h_n$ for $H \in Y$. -/
def slope (H : WeightedSineSpace) : ℝ :=
  ∑' n : ℕ, (n : ℝ) * H.coeff n

theorem slope_def (H : WeightedSineSpace) :
    H.slope = ∑' n : ℕ, (n : ℝ) * H.coeff n := rfl

theorem summable_slope (H : WeightedSineSpace) :
    Summable (fun n : ℕ ↦ (n : ℝ) * H.coeff n) := by
  refine Summable.of_norm_bounded H.summable_cube fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
  have hn : (n : ℝ) ≤ (n : ℝ) ^ 3 := by
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp
    · have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hpos
      have h2 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      nlinarith
  exact mul_le_mul_of_nonneg_right hn (abs_nonneg _)

theorem abs_slope_le_norm (H : WeightedSineSpace) : |H.slope| ≤ ‖H‖ := by
  rw [slope, norm_def]
  refine (norm_tsum_le_tsum_norm (summable_slope H).norm).trans
    ((summable_slope H).norm.tsum_le_tsum (fun n ↦ ?_) H.summable_cube)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
  have hn : (n : ℝ) ≤ (n : ℝ) ^ 3 := by
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp
    · have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hpos
      have h2 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      nlinarith
  exact mul_le_mul_of_nonneg_right hn (abs_nonneg _)

/-- The slope functional $H \mapsto \sum_{n=0}^\infty n h_n$ as a bounded linear functional on
$Y$. -/
def slopeCLM : WeightedSineSpace →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := slope
      map_add' := fun H K ↦ by
        simp only [slope, coeff_add, mul_add]
        exact (summable_slope H).tsum_add (summable_slope K)
      map_smul' := fun c H ↦ by
        simp only [slope, coeff_smul, RingHom.id_apply, smul_eq_mul]
        have h : (fun n : ℕ ↦ (n : ℝ) * (c * H.coeff n)) =
            fun n : ℕ ↦ c * ((n : ℝ) * H.coeff n) := by ext n; ring
        rw [h, tsum_mul_left] }
    (1 : ℝ)
    (fun H ↦ by simpa [Real.norm_eq_abs] using abs_slope_le_norm H)

end WeightedSineSpace

/-- Equation (`eq:Y0-definition`): the closed hyperplane
$Y_0 = \{H \in Y : \sum_{n \ge 1} n h_n = 0\}$. -/
abbrev ZeroSlopeSineSpace : Submodule ℝ WeightedSineSpace :=
  LinearMap.ker (WeightedSineSpace.slopeCLM : WeightedSineSpace →ₗ[ℝ] ℝ)

instance instCompleteSpaceZeroSlopeSineSpace : CompleteSpace ZeroSlopeSineSpace :=
  (ContinuousLinearMap.isClosed_ker WeightedSineSpace.slopeCLM).completeSpace_coe

/-! ### 3. Triangle Atoms $E_{r,s}$ and Balanced Binary Tree Decomposition (Lemma 2.2) -/

/-- Equation (`eq:Ers`): the triangle atom
$E_{r,s}(t) = \sin(rt) + \sin(st) - \sin((r+s)t)$ in $Y$ for $r, s \ge 1$. -/
def triangleAtom (r s : ℕ) : WeightedSineSpace where
  coeff n :=
    if 1 ≤ r ∧ 1 ≤ s then
      (if n = r then (1 : ℝ) else 0) + (if n = s then (1 : ℝ) else 0) -
        (if n = r + s then (1 : ℝ) else 0)
    else 0
  coeff_zero := by
    by_cases h : 1 ≤ r ∧ 1 ≤ s
    · rcases h with ⟨hr, hs⟩
      simp [hr, hs, Nat.ne_of_lt (by omega : 0 < r), Nat.ne_of_lt (by omega : 0 < s),
        Nat.ne_of_lt (by omega : 0 < r + s)]
    · simp [h]
  summable_cube := by
    refine summable_of_ne_finset_zero (s := {r, s, r + s}) fun n hn ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    simp [hn.1, hn.2.1, hn.2.2]

theorem triangleAtom_coeff_eq {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (n : ℕ) :
    (triangleAtom r s).coeff n =
      (if n = r then (1 : ℝ) else 0) + (if n = s then (1 : ℝ) else 0) -
        (if n = r + s then (1 : ℝ) else 0) := by
  simp [triangleAtom, hr, hs]

private lemma sum_triangleAtom_coeff_mul {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (w : ℕ → ℝ) :
    (∑' n : ℕ, w n * (triangleAtom r s).coeff n) = w r + w s - w (r + s) := by
  rw [tsum_eq_sum (s := {r, s, r + s})]
  · simp_rw [triangleAtom_coeff_eq hr hs]
    have hr0 : ¬ r = 0 := by omega
    have hs0 : ¬ s = 0 := by omega
    by_cases hrs : r = s
    · subst hrs
      have hpair : ({r, r, r + r} : Finset ℕ) = {r, r + r} := by
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      have hne : r ≠ r + r := by omega
      rw [hpair, Finset.sum_pair hne]
      simp [hr0]
      ring
    · have h2 : s ≠ r + s := by omega
      rw [Finset.sum_insert (by simp [hrs]; omega), Finset.sum_pair h2]
      simp [hrs, Ne.symm hrs, hr0, hs0]
      ring
  · intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    simp [triangleAtom_coeff_eq hr hs, hn.1, hn.2.1, hn.2.2]

theorem evalReal_triangleAtom {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (t : ℝ) :
    (triangleAtom r s).evalReal t =
      Real.sin ((r : ℝ) * t) + Real.sin ((s : ℝ) * t) - Real.sin (((r + s : ℕ) : ℝ) * t) := by
  rw [WeightedSineSpace.evalReal]
  simpa [mul_comm] using sum_triangleAtom_coeff_mul hr hs (fun k ↦ Real.sin ((k : ℝ) * t))

theorem triangleAtom_mem_zeroSlope {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    triangleAtom r s ∈ ZeroSlopeSineSpace := by
  rw [LinearMap.mem_ker]
  simp only [ContinuousLinearMap.coe_coe]
  change WeightedSineSpace.slope (triangleAtom r s) = 0
  rw [WeightedSineSpace.slope, sum_triangleAtom_coeff_mul hr hs (fun k ↦ (k : ℝ))]
  push_cast
  ring

/-- The triangle atom $E_{r,s}$ viewed as an element of $Y_0$. -/
def triangleAtomZero {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) : ZeroSlopeSineSpace :=
  ⟨triangleAtom r s, triangleAtom_mem_zeroSlope hr hs⟩

/-- Equation (`eq:normers`): $\|E_{r,s}\|_Y = r^3 + s^3 + (r + s)^3 \le 2(r + s)^3$. -/
theorem norm_triangleAtom_eq {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    ‖triangleAtom r s‖ = (r : ℝ) ^ 3 + (s : ℝ) ^ 3 + ((r + s : ℕ) : ℝ) ^ 3 := by
  rw [WeightedSineSpace.norm_def, tsum_eq_sum (s := {r, s, r + s})]
  · simp_rw [triangleAtom_coeff_eq hr hs]
    by_cases hrs : r = s
    · subst hrs
      have hpair : ({r, r, r + r} : Finset ℕ) = {r, r + r} := by
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      have hne : r ≠ r + r := by omega
      have hr0 : r ≠ 0 := by omega
      rw [hpair, Finset.sum_pair hne]
      simp [hr0]
      norm_num
      ring
    · have h2 : s ≠ r + s := by omega
      have hr0 : r ≠ 0 := by omega
      have hs0 : s ≠ 0 := by omega
      rw [Finset.sum_insert (by simp [hrs]; omega), Finset.sum_pair h2]
      simp [hrs, Ne.symm hrs, hr0, hs0]
      ring
  · intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    simp [triangleAtom_coeff_eq hr hs, hn.1, hn.2.1, hn.2.2]

theorem norm_triangleAtom_le {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    ‖triangleAtom r s‖ ≤ 2 * ((r + s : ℕ) : ℝ) ^ 3 := by
  rw [norm_triangleAtom_eq hr hs]
  push_cast
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  nlinarith [sq_nonneg (r : ℝ), sq_nonneg (s : ℝ), mul_nonneg hr0 hs0]

/-- A pair $(r, s)$ of positive integers is *balanced* if $1 \le r \le s \le r + 1$. -/
def IsBalancedPair (r s : ℕ) : Prop :=
  1 ≤ r ∧ r ≤ s ∧ s ≤ r + 1

/-- Balanced integer split $r = \lfloor N/2 \rfloor$, $s = \lceil N/2 \rceil$ for $N \ge 2$. -/
def balancedSplit (n : ℕ) : ℕ × ℕ :=
  (n / 2, (n + 1) / 2)

theorem isBalancedPair_balancedSplit {n : ℕ} (hn : 2 ≤ n) :
    IsBalancedPair (balancedSplit n).1 (balancedSplit n).2 := by
  dsimp only [IsBalancedPair, balancedSplit]
  omega

theorem balancedSplit_sum {n : ℕ} :
    (balancedSplit n).1 + (balancedSplit n).2 = n := by
  dsimp only [balancedSplit]
  omega

/-- The auxiliary element $G_n(t) = \sin(nt) - n\sin t \in Y_0$ ($G_0 = G_1 = 0$). -/
def sineDiffAtom (n : ℕ) : WeightedSineSpace where
  coeff k :=
    if 2 ≤ n then
      (if k = n then (1 : ℝ) else 0) - (if k = 1 then (n : ℝ) else 0)
    else 0
  coeff_zero := by
    by_cases h : 2 ≤ n
    · have hn0 : ¬ (0 : ℕ) = n := by omega
      simp [h, hn0]
    · simp [h]
  summable_cube := by
    refine summable_of_ne_finset_zero (s := {1, n}) fun k hk ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [hk.1, hk.2]

theorem sineDiffAtom_coeff (n k : ℕ) :
    (sineDiffAtom n).coeff k =
      if 2 ≤ n then
        (if k = n then (1 : ℝ) else 0) - (if k = 1 then (n : ℝ) else 0)
      else 0 := rfl

theorem sineDiffAtom_zero : sineDiffAtom 0 = 0 := by
  ext k; simp [sineDiffAtom]

theorem sineDiffAtom_one : sineDiffAtom 1 = 0 := by
  ext k; simp [sineDiffAtom]

/-- Equation (`eq:G-recursion`): for $r, s \ge 1$ and $n = r + s$,
$G_{r+s} = G_r + G_s - E_{r,s}$. -/
theorem sineDiffAtom_add_eq {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    sineDiffAtom (r + s) = sineDiffAtom r + sineDiffAtom s - triangleAtom r s := by
  ext k
  simp only [WeightedSineSpace.coeff_sub, WeightedSineSpace.coeff_add, sineDiffAtom,
    triangleAtom_coeff_eq hr hs]
  by_cases hr1 : r = 1 <;> by_cases hs1 : s = 1
  · subst hr1 hs1
    simp only [Nat.reduceAdd, le_refl, ↓reduceIte, Nat.not_ofNat_le_one, add_zero]
    by_cases hk1 : k = 1 <;> by_cases hk2 : k = 2 <;> simp [hk1, hk2] <;> ring
  · subst hr1
    have hs2 : 2 ≤ s := by omega
    have h1s : 2 ≤ 1 + s := by omega
    simp only [Nat.not_ofNat_le_one, ↓reduceIte, hs2, h1s, zero_add]
    by_cases hk1 : k = 1 <;> by_cases hks : k = s <;> by_cases hk1s : k = 1 + s
    · omega
    · omega
    · omega
    · subst hk1
      have h1_s : (1 : ℕ) ≠ s := by omega
      simp [h1_s]
      ring
    · omega
    · have hs_ne1 : ¬ s = 1 := by omega
      simp [hks, hs_ne1]
    · have hs0 : ¬ s = 0 := by omega
      simp [hk1s, hs0]
    · simp [hk1, hks, hk1s]
  · subst hs1
    have hr2 : 2 ≤ r := by omega
    have hr1' : 2 ≤ r + 1 := by omega
    simp only [Nat.not_ofNat_le_one, ↓reduceIte, hr2, hr1', add_zero]
    by_cases hk1 : k = 1 <;> by_cases hkr : k = r <;> by_cases hkr1 : k = r + 1
    · omega
    · omega
    · omega
    · subst hk1
      have h1_r : (1 : ℕ) ≠ r := by omega
      simp [h1_r]
      ring
    · omega
    · have hr_ne1 : ¬ r = 1 := by omega
      simp [hkr, hr_ne1]
    · have hr0 : ¬ r = 0 := by omega
      simp [hkr1, hr0]
    · simp [hk1, hkr, hkr1]
  · have hr2 : 2 ≤ r := by omega
    have hs2 : 2 ≤ s := by omega
    have hrs2 : 2 ≤ r + s := by omega
    simp only [hr2, hs2, hrs2, ↓reduceIte]
    by_cases hk1 : k = 1
    · subst hk1
      have h1r : (1 : ℕ) ≠ r := by omega
      have h1s : (1 : ℕ) ≠ s := by omega
      have h1rs : (1 : ℕ) ≠ r + s := by omega
      simp [h1r, h1s, h1rs]
      ring
    · simp [hk1]

/-- Recursive list of balanced pairs $(r_v, s_v)$ at internal vertices of the binary tree
$\mathcal{T}_n$ (empty for $n \le 1$; `(r, s) :: (T_r ++ T_s)` for $n = r + s \ge 2$). -/
def balancedTreePairs : ℕ → List (ℕ × ℕ)
  | 0 => []
  | 1 => []
  | n + 2 =>
      let p := balancedSplit (n + 2)
      p :: (balancedTreePairs p.1 ++ balancedTreePairs p.2)
termination_by n => n
decreasing_by
  all_goals
    dsimp [balancedSplit]
    omega

theorem balancedTreePairs_unfold {n : ℕ} (hn : 2 ≤ n) :
    balancedTreePairs n =
      balancedSplit n ::
        (balancedTreePairs (balancedSplit n).1 ++ balancedTreePairs (balancedSplit n).2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [add_comm 2 k]
  simp [balancedTreePairs]

theorem isBalancedPair_of_mem_balancedTreePairs :
    ∀ (n : ℕ) {p : ℕ × ℕ}, p ∈ balancedTreePairs n → IsBalancedPair p.1 p.2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p hp
    rcases lt_or_ge n 2 with hn2 | hn2
    · interval_cases n <;> simp [balancedTreePairs] at hp
    · rw [balancedTreePairs_unfold hn2, List.mem_cons, List.mem_append] at hp
      rcases hp with rfl | hleft | hright
      · exact isBalancedPair_balancedSplit hn2
      · have hlt : (balancedSplit n).1 < n := by dsimp [balancedSplit]; omega
        exact ih _ hlt hleft
      · have hlt : (balancedSplit n).2 < n := by dsimp [balancedSplit]; omega
        exact ih _ hlt hright

/-- Equation (`eq:G-tree`): $G_n = -\sum_{v \in \mathcal{T}_n} E_{r_v, s_v}$. -/
theorem sineDiffAtom_eq_neg_sum_balancedTreePairs :
    ∀ n : ℕ, sineDiffAtom n =
      -((balancedTreePairs n).map (fun p ↦ triangleAtom p.1 p.2)).sum := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases lt_or_ge n 2 with hn2 | hn2
    · interval_cases n
      · simp [sineDiffAtom_zero, balancedTreePairs]
      · simp [sineDiffAtom_one, balancedTreePairs]
    · rw [balancedTreePairs_unfold hn2]
      have hsum : (balancedSplit n).1 + (balancedSplit n).2 = n := balancedSplit_sum
      have hbal := isBalancedPair_balancedSplit hn2
      have hr1 : 1 ≤ (balancedSplit n).1 := hbal.1
      have hs1 : 1 ≤ (balancedSplit n).2 := hbal.1.trans hbal.2.1
      have hl : (balancedSplit n).1 < n := by dsimp [balancedSplit]; omega
      have hr : (balancedSplit n).2 < n := by dsimp [balancedSplit]; omega
      calc sineDiffAtom n
          = sineDiffAtom ((balancedSplit n).1 + (balancedSplit n).2) := by rw [hsum]
        _ = sineDiffAtom (balancedSplit n).1 + sineDiffAtom (balancedSplit n).2 -
              triangleAtom (balancedSplit n).1 (balancedSplit n).2 :=
            sineDiffAtom_add_eq hr1 hs1
        _ = -((balancedTreePairs (balancedSplit n).1).map (fun p ↦ triangleAtom p.1 p.2)).sum +
              -((balancedTreePairs (balancedSplit n).2).map (fun p ↦ triangleAtom p.1 p.2)).sum -
              triangleAtom (balancedSplit n).1 (balancedSplit n).2 := by
            rw [ih _ hl, ih _ hr]
        _ = -((balancedSplit n ::
              (balancedTreePairs (balancedSplit n).1 ++
                balancedTreePairs (balancedSplit n).2)).map
              (fun p ↦ triangleAtom p.1 p.2)).sum := by
            ext k
            simp only [List.map_cons, List.map_append, List.sum_cons,
              WeightedSineSpace.coeff_neg, WeightedSineSpace.coeff_sub,
              WeightedSineSpace.coeff_add]
            have happ :
                ((balancedTreePairs (balancedSplit n).1).map (fun p ↦ triangleAtom p.1 p.2) ++
                  (balancedTreePairs (balancedSplit n).2).map
                    (fun p ↦ triangleAtom p.1 p.2)).sum.coeff k =
                ((balancedTreePairs (balancedSplit n).1).map
                  (fun p ↦ triangleAtom p.1 p.2)).sum.coeff k +
                ((balancedTreePairs (balancedSplit n).2).map
                  (fun p ↦ triangleAtom p.1 p.2)).sum.coeff k := by
              rw [List.sum_append]
              rfl
            rw [happ]
            ring

/-- Equation (`eq:tree-cost`):
$C_n := \sum_{v \in \mathcal{T}_n} (r_v + s_v)^3 \le \frac{3}{2} n^3$. -/
theorem balancedTreePairs_cost_le :
    ∀ n : ℕ,
      (((balancedTreePairs n).map (fun p ↦ ((p.1 + p.2 : ℕ) : ℝ) ^ 3)).sum) ≤
        (3 / 2 : ℝ) * (n : ℝ) ^ 3 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases lt_or_ge n 2 with hn2 | hn2
    · interval_cases n
      · simp [balancedTreePairs]
      · simp [balancedTreePairs]; norm_num
    · rw [balancedTreePairs_unfold hn2]
      have hsum : (balancedSplit n).1 + (balancedSplit n).2 = n := balancedSplit_sum
      have hbal := isBalancedPair_balancedSplit hn2
      have hl : (balancedSplit n).1 < n := by dsimp [balancedSplit]; omega
      have hr : (balancedSplit n).2 < n := by dsimp [balancedSplit]; omega
      simp only [List.map_cons, List.map_append, List.sum_cons, List.sum_append, hsum]
      have ihl := ih _ hl
      have ihr := ih _ hr
      have hbal_r : (1 : ℝ) ≤ ((balancedSplit n).1 : ℝ) := by exact_mod_cast hbal.1
      have hbal_rs : ((balancedSplit n).1 : ℝ) ≤ ((balancedSplit n).2 : ℝ) := by
        exact_mod_cast hbal.2.1
      have hbal_sr : ((balancedSplit n).2 : ℝ) ≤ ((balancedSplit n).1 : ℝ) + 1 := by
        exact_mod_cast hbal.2.2
      have hsum_r : ((balancedSplit n).1 : ℝ) + ((balancedSplit n).2 : ℝ) = (n : ℝ) := by
        exact_mod_cast hsum
      have hcubic : 3 * (((balancedSplit n).1 : ℝ) ^ 3 + ((balancedSplit n).2 : ℝ) ^ 3) ≤
          (n : ℝ) ^ 3 := by
        set r : ℝ := ((balancedSplit n).1 : ℝ)
        set s : ℝ := ((balancedSplit n).2 : ℝ)
        have hfact : 0 ≤ (r + s) * (2 * r - s) * (2 * s - r) :=
          mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
        rw [← hsum_r]
        linarith
      linarith

/-- Equation (`eq:H-by-G`): every $H \in Y_0$ decomposes in $Y$ as
$H = \sum_{n=0}^\infty h_{n+2} G_{n+2}$. -/
theorem hasSum_sineDiffAtom_of_mem_zeroSlope {H : WeightedSineSpace}
    (hH : H ∈ ZeroSlopeSineSpace) :
    HasSum (fun n : ℕ ↦ H.coeff (n + 2) • sineDiffAtom (n + 2)) H := by
  have hslope : WeightedSineSpace.slope H = 0 := by
    have hker := LinearMap.mem_ker.mp hH
    simpa [WeightedSineSpace.slopeCLM] using hker
  have hnorm_G (n : ℕ) : ‖sineDiffAtom (n + 2)‖ ≤ 2 * ((n + 2 : ℕ) : ℝ) ^ 3 := by
    rw [WeightedSineSpace.norm_def, tsum_eq_sum (s := {1, n + 2})]
    · have hne : (1 : ℕ) ≠ n + 2 := by omega
      have hne' : n + 2 ≠ (1 : ℕ) := hne.symm
      rw [Finset.sum_pair hne]
      simp only [sineDiffAtom, le_add_iff_nonneg_left, zero_le, ↓reduceIte, Nat.cast_one,
        one_pow, one_mul, hne, hne', zero_sub, abs_neg, sub_zero, abs_one, mul_one]
      rw [abs_of_nonneg (Nat.cast_nonneg (n + 2))]
      push_cast
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith [sq_nonneg (n : ℝ)]
    · intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [sineDiffAtom, hk.1, hk.2]
  have hsummable_Y : Summable (fun n : ℕ ↦ H.coeff (n + 2) • sineDiffAtom (n + 2)) := by
    have : NormSMulClass ℝ WeightedSineSpace := NormedSpace.toNormSMulClass
    have hmaj : Summable (fun n : ℕ ↦ 2 * (((n + 2 : ℕ) : ℝ) ^ 3 * |H.coeff (n + 2)|)) :=
      (H.summable_cube.comp_injective (fun i j hij ↦ by omega)).mul_left 2
    refine Summable.of_norm_bounded hmaj fun n ↦ ?_
    rw [norm_smul, Real.norm_eq_abs]
    calc |H.coeff (n + 2)| * ‖sineDiffAtom (n + 2)‖
        ≤ |H.coeff (n + 2)| * (2 * ((n + 2 : ℕ) : ℝ) ^ 3) :=
          mul_le_mul_of_nonneg_left (hnorm_G n) (abs_nonneg _)
      _ = 2 * (((n + 2 : ℕ) : ℝ) ^ 3 * |H.coeff (n + 2)|) := by ring
  have heq : (∑' n : ℕ, H.coeff (n + 2) • sineDiffAtom (n + 2)) = H := by
    ext k
    let hcoeff_clm : WeightedSineSpace →L[ℝ] ℝ :=
      LinearMap.mkContinuous
        { toFun := fun K : WeightedSineSpace ↦ K.coeff k
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
        (1 : ℝ)
        (fun K : WeightedSineSpace ↦ by
          rcases Nat.eq_zero_or_pos k with rfl | hk
          · simp [K.coeff_zero]
          · simpa [Real.norm_eq_abs] using K.abs_coeff_le_norm hk)
    have hcomm := (hcoeff_clm.hasSum hsummable_Y.hasSum).tsum_eq
    simp only [hcoeff_clm, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk] at hcomm
    rw [← hcomm]
    rcases eq_or_ne k 0 with rfl | hk0
    · simp [(sineDiffAtom _).coeff_zero, H.coeff_zero]
    rcases eq_or_ne k 1 with rfl | hk1
    · have hterm1 (n : ℕ) :
          (H.coeff (n + 2) • sineDiffAtom (n + 2)).coeff 1 =
            -(((n + 2 : ℕ) : ℝ) * H.coeff (n + 2)) := by
        simp [sineDiffAtom]
        ring
      simp_rw [hterm1]
      have hdecomp : H.slope =
          (∑ x ∈ ({0, 1} : Finset ℕ), (x : ℝ) * H.coeff x) +
            ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) * H.coeff (n + 2) := by
        rw [WeightedSineSpace.slope, ← H.summable_slope.sum_add_tsum_nat_add 2]
        have hrange : Finset.range 2 = ({0, 1} : Finset ℕ) := by decide
        rw [hrange]
      rw [hslope, Finset.sum_pair (by omega)] at hdecomp
      simp only [Nat.cast_zero, zero_mul, Nat.cast_one, one_mul, zero_add] at hdecomp
      rw [tsum_neg]
      linarith
    · have hk2 : 2 ≤ k := by omega
      rw [tsum_eq_single (k - 2)]
      · have heq_idx : k - 2 + 2 = k := by omega
        simp [sineDiffAtom, heq_idx, hk1, hk2]
      · intro n hn
        have hne : k ≠ n + 2 := by omega
        simp [sineDiffAtom, hne, hk1]
  have hsum := hsummable_Y.hasSum
  rwa [heq] at hsum

/-- Index type $\Gamma = \{(n, v) : n \ge 2,\, v \in \mathcal{T}_n\}$ for the balanced atomic
decomposition in Lemma 2.2. -/
abbrev BalancedIndex : Type :=
  Σ n : ℕ, Fin (balancedTreePairs (n + 2)).length

/-- Left index $r_\gamma$ of the balanced pair attached to $\gamma \in \Gamma$. -/
def balancedLeft (γ : BalancedIndex) : ℕ :=
  ((balancedTreePairs (γ.1 + 2)).get γ.2).1

/-- Right index $s_\gamma$ of the balanced pair attached to $\gamma \in \Gamma$. -/
def balancedRight (γ : BalancedIndex) : ℕ :=
  ((balancedTreePairs (γ.1 + 2)).get γ.2).2

theorem isBalancedPair_balancedIndex (γ : BalancedIndex) :
    IsBalancedPair (balancedLeft γ) (balancedRight γ) :=
  isBalancedPair_of_mem_balancedTreePairs (γ.1 + 2) (List.get_mem _ _)

/-- Linear coefficient-selection map $a_\gamma(H) = -h_{\gamma.1 + 2}$ of Lemma 2.2. -/
def balancedCoeff (H : WeightedSineSpace) (γ : BalancedIndex) : ℝ :=
  -H.coeff (γ.1 + 2)

theorem balancedCoeff_def (H : WeightedSineSpace) (γ : BalancedIndex) :
    balancedCoeff H γ = -H.coeff (γ.1 + 2) := rfl

@[simp]
theorem balancedCoeff_add (H K : WeightedSineSpace) (γ : BalancedIndex) :
    balancedCoeff (H + K) γ = balancedCoeff H γ + balancedCoeff K γ := by
  simp only [balancedCoeff, WeightedSineSpace.coeff_add]
  ring

@[simp]
theorem balancedCoeff_smul (c : ℝ) (H : WeightedSineSpace) (γ : BalancedIndex) :
    balancedCoeff (c • H) γ = c * balancedCoeff H γ := by
  simp only [balancedCoeff, WeightedSineSpace.coeff_smul]
  ring

/-- Bundled linear map $Y_0 \ni H \mapsto (a_\gamma(H))_{\gamma \in \Gamma}$ of Lemma 2.2. -/
def balancedCoeffLM : ZeroSlopeSineSpace →ₗ[ℝ] (BalancedIndex → ℝ) where
  toFun H := balancedCoeff H.1
  map_add' H K := funext fun γ ↦ balancedCoeff_add H.1 K.1 γ
  map_smul' c H := funext fun γ ↦ balancedCoeff_smul c H.1 γ

@[simp]
theorem balancedCoeffLM_apply (H : ZeroSlopeSineSpace) (γ : BalancedIndex) :
    balancedCoeffLM H γ = balancedCoeff H.1 γ := rfl

/-- Lemma 2.2 (`lem:balanced-decomp`, Balanced atomic decomposition):
There exist a countable index set $\Gamma$, balanced pairs $(r_\gamma, s_\gamma)$ for each
$\gamma \in \Gamma$, and a linear map $H \mapsto (a_\gamma(H))_{\gamma \in \Gamma}$ such that
for every $H \in Y_0$:
1. $H = \sum_{\gamma \in \Gamma} a_\gamma(H) E_{r_\gamma, s_\gamma}$ in $Y$, and
2. $\sum_{\gamma \in \Gamma} |a_\gamma(H)| (r_\gamma + s_\gamma)^3 \le \frac{3}{2} \|H\|_Y$. -/
theorem balanced_atomic_decomposition {H : WeightedSineSpace} (hH : H ∈ ZeroSlopeSineSpace) :
    Summable (fun γ : BalancedIndex ↦
      |balancedCoeffLM ⟨H, hH⟩ γ| * ((balancedLeft γ + balancedRight γ : ℕ) : ℝ) ^ 3) ∧
    (∑' γ : BalancedIndex,
      |balancedCoeffLM ⟨H, hH⟩ γ| * ((balancedLeft γ + balancedRight γ : ℕ) : ℝ) ^ 3) ≤
      (3 / 2 : ℝ) * ‖H‖ ∧
    HasSum (fun γ : BalancedIndex ↦
      balancedCoeffLM ⟨H, hH⟩ γ • triangleAtom (balancedLeft γ) (balancedRight γ)) H := by
  have : NormSMulClass ℝ WeightedSineSpace := NormedSpace.toNormSMulClass
  have hfiber_cost (n : ℕ) :
      (∑ i : Fin (balancedTreePairs (n + 2)).length,
        |balancedCoeff H ⟨n, i⟩| *
          ((balancedLeft ⟨n, i⟩ + balancedRight ⟨n, i⟩ : ℕ) : ℝ) ^ 3) ≤
        (3 / 2 : ℝ) * (((n + 2 : ℕ) : ℝ) ^ 3 * |H.coeff (n + 2)|) := by
    simp only [balancedCoeff, balancedLeft, balancedRight, abs_neg]
    rw [← Finset.mul_sum]
    have hlist_sum :
        (∑ i : Fin (balancedTreePairs (n + 2)).length,
          ((((balancedTreePairs (n + 2)).get i).1 +
            ((balancedTreePairs (n + 2)).get i).2 : ℕ) : ℝ) ^ 3) =
        ((balancedTreePairs (n + 2)).map (fun p ↦ ((p.1 + p.2 : ℕ) : ℝ) ^ 3)).sum := by
      rw [← List.sum_ofFn]
      congr 1
      refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ by simp
    rw [hlist_sum]
    have hcost := balancedTreePairs_cost_le (n + 2)
    calc |H.coeff (n + 2)| *
            ((balancedTreePairs (n + 2)).map (fun p ↦ ((p.1 + p.2 : ℕ) : ℝ) ^ 3)).sum
        ≤ |H.coeff (n + 2)| * ((3 / 2 : ℝ) * ((n + 2 : ℕ) : ℝ) ^ 3) :=
          mul_le_mul_of_nonneg_left hcost (abs_nonneg _)
      _ = (3 / 2 : ℝ) * (((n + 2 : ℕ) : ℝ) ^ 3 * |H.coeff (n + 2)|) := by ring
  have hbase_summable :
      Summable (fun n : ℕ ↦ (3 / 2 : ℝ) * (((n + 2 : ℕ) : ℝ) ^ 3 * |H.coeff (n + 2)|)) :=
    (H.summable_cube.comp_injective (fun i j hij ↦ by omega)).mul_left (3 / 2 : ℝ)
  have hcost_summable :
      Summable (fun γ : BalancedIndex ↦
        |balancedCoeff H γ| * ((balancedLeft γ + balancedRight γ : ℕ) : ℝ) ^ 3) := by
    rw [summable_sigma_of_nonneg (fun _ ↦ by positivity)]
    refine ⟨fun n ↦ (hasSum_fintype _).summable, ?_⟩
    simp_rw [tsum_fintype]
    exact Summable.of_nonneg_of_le (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
      hfiber_cost hbase_summable
  simp only [balancedCoeffLM_apply]
  refine ⟨hcost_summable, ?_, ?_⟩
  · rw [hcost_summable.tsum_sigma' (fun _ ↦ (hasSum_fintype _).summable)]
    simp_rw [tsum_fintype]
    have hsum_le :
        (∑' n : ℕ, ∑ i : Fin (balancedTreePairs (n + 2)).length,
          |balancedCoeff H ⟨n, i⟩| *
            ((balancedLeft ⟨n, i⟩ + balancedRight ⟨n, i⟩ : ℕ) : ℝ) ^ 3) ≤
        ∑' n : ℕ, (3 / 2 : ℝ) * (((n + 2 : ℕ) : ℝ) ^ 3 * |H.coeff (n + 2)|) :=
      Summable.tsum_le_tsum hfiber_cost
        (Summable.of_nonneg_of_le (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
          hfiber_cost hbase_summable) hbase_summable
    rw [tsum_mul_left] at hsum_le
    have htail_le :
        (∑' n : ℕ, ((n + 2 : ℕ) : ℝ) ^ 3 * |H.coeff (n + 2)|) ≤ ‖H‖ := by
      rw [WeightedSineSpace.norm_def, ← H.summable_cube.sum_add_tsum_nat_add 2]
      linarith [Finset.sum_nonneg (s := Finset.range 2)
        (f := fun k : ℕ ↦ (k : ℝ) ^ 3 * |H.coeff k|) (fun _ _ ↦ by positivity)]
    linarith
  · have hY_summable :
        Summable (fun γ : BalancedIndex ↦
          balancedCoeff H γ • triangleAtom (balancedLeft γ) (balancedRight γ)) := by
      refine Summable.of_norm_bounded
        (f := fun γ : BalancedIndex ↦
          balancedCoeff H γ • triangleAtom (balancedLeft γ) (balancedRight γ))
        (hcost_summable.mul_left 2) fun γ ↦ ?_
      have hbal := isBalancedPair_balancedIndex γ
      rw [norm_smul, Real.norm_eq_abs]
      have hatom := norm_triangleAtom_le hbal.1 (hbal.1.trans hbal.2.1)
      calc |balancedCoeff H γ| * ‖triangleAtom (balancedLeft γ) (balancedRight γ)‖
          ≤ |balancedCoeff H γ| * (2 * ((balancedLeft γ + balancedRight γ : ℕ) : ℝ) ^ 3) :=
            mul_le_mul_of_nonneg_left hatom (abs_nonneg _)
        _ = 2 * (|balancedCoeff H γ| *
              ((balancedLeft γ + balancedRight γ : ℕ) : ℝ) ^ 3) := by ring
    have hfiber_eq (n : ℕ) :
        (∑' i : Fin (balancedTreePairs (n + 2)).length,
          balancedCoeff H ⟨n, i⟩ • triangleAtom (balancedLeft ⟨n, i⟩) (balancedRight ⟨n, i⟩)) =
        H.coeff (n + 2) • sineDiffAtom (n + 2) := by
      rw [tsum_fintype]
      have hlist_sum :
          (∑ i : Fin (balancedTreePairs (n + 2)).length,
            triangleAtom ((balancedTreePairs (n + 2)).get i).1
              ((balancedTreePairs (n + 2)).get i).2) =
          ((balancedTreePairs (n + 2)).map (fun p ↦ triangleAtom p.1 p.2)).sum := by
        rw [← List.sum_ofFn]
        congr 1
        refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ by simp
      simp only [balancedCoeff, balancedLeft, balancedRight, ← Finset.smul_sum, hlist_sum]
      rw [sineDiffAtom_eq_neg_sum_balancedTreePairs (n + 2), smul_neg, neg_smul]
    have hsigma :
        (∑' γ : BalancedIndex,
          balancedCoeff H γ • triangleAtom (balancedLeft γ) (balancedRight γ)) = H := by
      rw [hY_summable.tsum_sigma' (fun _ ↦ (hasSum_fintype _).summable)]
      simp_rw [hfiber_eq]
      exact (hasSum_sineDiffAtom_of_mem_zeroSlope hH).tsum_eq
    have hsum := hY_summable.hasSum
    rwa [hsigma] at hsum

end Papers.arxiv_2607_25862
