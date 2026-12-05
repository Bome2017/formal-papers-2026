module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasil Zhelinski, "On Necessary and
   Sufficient Conditions for Fixed Point Convergence: A Contractive Iteration Principle",
   arXiv:2601.10669 (v1), https://arxiv.org/abs/2601.10669. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2601_10669.ContractiveIteration
public import Papers.arxiv_2601_10669.DifferentiableIterates

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Example 1 Contraction Verification and Theorem 7 Error Bounds

Formalization of the entry-step, contraction-order, universal iterative contraction verification,
and Theorem 7 concrete a priori error estimates for Example 1 in Section 4 of
Vasil Zhelinski, *On Necessary and Sufficient Conditions for Fixed Point Convergence: A Contractive
Iteration Principle* (`arXiv:2601.10669v1`), proven under standard Lean axioms.

## Main declarations

- `exampleOneEntryStep`, `iterate_exampleOneMap_mem_Icc_neg_one_three`: explicit entry bound
  $N_x$ after which iterates enter $[-1, 3]$.
- `exampleOneStepOrder`, `exampleOneContractionOrder`, `abs_prod_deriv_exampleOneMap_le`,
  `dist_iterate_exampleOneContractionOrder_le`: contraction iterate order $P(a, b)$ and
  derivative-product contraction on $[a, b]$.
- `exampleOneSelfStep`, `exampleOneSelfStep_pos`, `dist_exampleOneSelfStep_add_le`: the paper's
  explicit self-step witness $N_x^x = P(\min\{x, -1\}, \max\{x, 3\})$ for `exampleOneMap`.
- `isUniversalIterativeContraction_exampleOneMap`: verification that `exampleOneMap` is a
  universal iterative contraction map on $\mathbb{R}$ with constant $k = 0.62$.
- `existsUnique_fixedPt_exampleOneMap`: unique globally attracting fixed point $\alpha$ via
  Theorem 5.
- `selfOrbitSeqOf_exampleOneMap_eight_point_five`: proof that the self-step orbit indices
  starting from $u = 8.5$ are $p_n = 9 + n$ for $n \ge 1$ ($p_1 = 10, p_2 = 11, p_3 = 12, \dots$).
- `dist_fixedPt_exampleOneMap_concrete_le`, `sSup_dist_fixedPt_exampleOneMap_concrete_le`,
  `orbitBoundOf_exampleOneMap_eight_point_five_le`: Theorem 7 error bounds along
  $p_n = 9 + n$ and explicit upper bound $M_{8.5} \le 25$, alongside the direct estimate
  `dist_fixedPt_exampleOneMap_iterate_eight_point_five_le`.

## Source correspondence

- `arXiv:2601.10669v1`, `Zhelinski.tex`
- Example 1 (`\label{e1e5}` and contraction order $P(a, b)$): `exampleOneEntryStep`,
  `iterate_exampleOneMap_mem_Icc_neg_one_three`, `exampleOneContractionOrder`,
  `exampleOneSelfStep`, `isUniversalIterativeContraction_exampleOneMap`
- Theorem 5: `existsUnique_fixedPt_exampleOneMap`
- Theorem 7: `selfOrbitSeqOf_exampleOneMap_eight_point_five`,
  `dist_fixedPt_exampleOneMap_concrete_le`, `sSup_dist_fixedPt_exampleOneMap_concrete_le`,
  `orbitBoundOf_exampleOneMap_eight_point_five_le`,
  `dist_fixedPt_exampleOneMap_selfOrbitSequence_eight_point_five_le`,
  `dist_fixedPt_exampleOneMap_iterate_eight_point_five_le`
-/

@[expose] public section

namespace Papers.arxiv_2601_10669

open Filter Function Set
open scoped Topology

section ExampleOneError

/-- Entry step count $N_x \in \mathbb{N}_0$ after which iterates of `exampleOneMap` starting at $x$
enter $[-1, 3]$: $N_x = 0$ for $x \in [-1, 3]$, $N_x = \lceil \mathrm{dist}(x, -1) / 0.99 \rceil$
for $x < -1$, and $N_x = \lceil (x - 3) / 0.99 \rceil$ for $x > 3$. -/
noncomputable def exampleOneEntryStep (x : ℝ) : ℕ :=
  if x < -1 then Nat.ceil (dist x (-1) / 0.99)
  else if 3 < x then Nat.ceil ((x - 3) / 0.99)
  else 0

lemma exampleOneEntryStep_of_lt_neg_one {x : ℝ} (hx : x < -1) :
    exampleOneEntryStep x = Nat.ceil (dist x (-1) / 0.99) :=
  ite_eq_left_iff.mpr fun h ↦ absurd hx h

lemma exampleOneEntryStep_of_gt_three {x : ℝ} (hx : 3 < x) :
    exampleOneEntryStep x = Nat.ceil ((x - 3) / 0.99) := by
  have hnot : ¬ x < -1 := by linarith
  rw [exampleOneEntryStep, ite_eq_right_iff.mpr fun h ↦ absurd h hnot,
    ite_eq_left_iff.mpr fun h ↦ absurd hx h]

lemma exampleOneEntryStep_of_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 3) :
    exampleOneEntryStep x = 0 := by
  have h1 : ¬ x < -1 := not_lt.mpr hx.1
  have h2 : ¬ 3 < x := not_lt.mpr hx.2
  rw [exampleOneEntryStep, ite_eq_right_iff.mpr fun h ↦ absurd h h1,
    ite_eq_right_iff.mpr fun h ↦ absurd h h2]

/-- On $[a, b]$, $N_x \le \max(N_a, N_b)$. -/
theorem exampleOneEntryStep_le_max {a b x : ℝ} (hx : x ∈ Set.Icc a b) :
    exampleOneEntryStep x ≤ max (exampleOneEntryStep a) (exampleOneEntryStep b) := by
  rcases lt_or_ge x (-1) with hx_lt | hx_ge1
  · have ha_lt : a < -1 := lt_of_le_of_lt hx.1 hx_lt
    rw [exampleOneEntryStep_of_lt_neg_one hx_lt, exampleOneEntryStep_of_lt_neg_one ha_lt]
    refine le_max_of_le_left (Nat.ceil_mono ?_)
    have hd1 : dist x (-1) = -1 - x := by rw [Real.dist_eq, abs_of_neg (by linarith)]; ring
    have hd2 : dist a (-1) = -1 - a := by rw [Real.dist_eq, abs_of_neg (by linarith)]; ring
    rw [hd1, hd2]
    gcongr
    linarith [hx.1]
  · rcases lt_or_ge 3 x with hx_gt | hx_le3
    · have hb_gt : 3 < b := lt_of_lt_of_le hx_gt hx.2
      rw [exampleOneEntryStep_of_gt_three hx_gt, exampleOneEntryStep_of_gt_three hb_gt]
      refine le_max_of_le_right (Nat.ceil_mono ?_)
      gcongr
      exact hx.2
    · rw [exampleOneEntryStep_of_mem_Icc ⟨hx_ge1, hx_le3⟩]
      exact Nat.zero_le _

/-- Capture into $[-1, 3]$: for all $x \in \mathbb{R}$ and $n \ge N_x$,
$T^{[n]} x \in [-1, 3]$. -/
theorem iterate_exampleOneMap_mem_Icc_neg_one_three (x : ℝ) {n : ℕ}
    (hn : exampleOneEntryStep x ≤ n) :
    exampleOneMap^[n] x ∈ Set.Icc (-1 : ℝ) 3 := by
  suffices hN : exampleOneMap^[exampleOneEntryStep x] x ∈ Set.Icc (-1 : ℝ) 3 by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [add_comm, iterate_add_apply]
    exact (mapsTo_exampleOneMap_Icc le_rfl le_rfl).iterate k hN
  set N := exampleOneEntryStep x
  rcases lt_or_ge x (-1) with hx_lt | hx_ge1
  · have hN_eq : N = Nat.ceil (dist x (-1) / 0.99) := exampleOneEntryStep_of_lt_neg_one hx_lt
    have hupper_all : ∀ m : ℕ, exampleOneMap^[m] x ≤ 3 := by
      intro m
      induction m with
      | zero => simp only [iterate_zero, id_eq]; linarith
      | succ m ih =>
        rw [iterate_succ_apply']
        rcases lt_or_ge (exampleOneMap^[m] x) (-1) with hm_lt | hm_ge
        · linarith [(exampleOneMap_sub_self_mem_Icc_of_lt_neg_one hm_lt).2]
        · exact ((mapsTo_exampleOneMap_Icc le_rfl le_rfl) ⟨hm_ge, ih⟩).2
    by_contra hnot
    have hN_lt : exampleOneMap^[N] x < -1 := by
      by_contra hge
      exact hnot ⟨not_lt.mp hge, hupper_all N⟩
    have hstep : ∀ m ≤ N, x + 0.99 * (m : ℝ) ≤ exampleOneMap^[m] x := by
      intro m hm
      induction m with
      | zero => simp
      | succ m ih =>
        have hm_lt_N : m < N := Nat.lt_of_succ_le hm
        have hm_lt1 : exampleOneMap^[m] x < -1 := by
          by_contra hm_ge
          have hN_in := (mapsTo_exampleOneMap_Icc le_rfl le_rfl).iterate (N - m)
            ⟨not_lt.mp hm_ge, hupper_all m⟩
          rw [← iterate_add_apply, Nat.sub_add_cancel hm_lt_N.le] at hN_in
          linarith [hN_in.1]
        rw [iterate_succ_apply']
        have hinc := (exampleOneMap_sub_self_mem_Icc_of_lt_neg_one hm_lt1).1
        have hih := ih hm_lt_N.le
        push_cast
        linarith
    have hceil : dist x (-1) / 0.99 ≤ (N : ℝ) := by
      rw [hN_eq]; exact Nat.le_ceil _
    have hd : dist x (-1) = -1 - x := by rw [Real.dist_eq, abs_of_neg (by linarith)]; ring
    rw [hd] at hceil
    have hmul : -1 - x ≤ (N : ℝ) * 0.99 :=
      (div_le_iff₀ (by norm_num : (0 : ℝ) < 0.99)).mp hceil
    linarith [hstep N le_rfl]
  · rcases lt_or_ge 3 x with hx_gt | hx_le3
    · have hN_eq : N = Nat.ceil ((x - 3) / 0.99) := exampleOneEntryStep_of_gt_three hx_gt
      have hlower_all : ∀ m : ℕ, -1 ≤ exampleOneMap^[m] x := by
        intro m
        induction m with
        | zero => simp only [iterate_zero, id_eq]; linarith
        | succ m ih =>
          rw [iterate_succ_apply']
          rcases lt_or_ge 3 (exampleOneMap^[m] x) with hm_gt | hm_le
          · linarith [(exampleOneMap_sub_self_mem_Icc_of_gt_three hm_gt).1]
          · exact ((mapsTo_exampleOneMap_Icc le_rfl le_rfl) ⟨ih, hm_le⟩).1
      by_contra hnot
      have hN_gt : 3 < exampleOneMap^[N] x := by
        by_contra hle
        exact hnot ⟨hlower_all N, not_lt.mp hle⟩
      have hstep : ∀ m ≤ N, exampleOneMap^[m] x ≤ x - 0.99 * (m : ℝ) := by
        intro m hm
        induction m with
        | zero => simp
        | succ m ih =>
          have hm_lt_N : m < N := Nat.lt_of_succ_le hm
          have hm_gt3 : 3 < exampleOneMap^[m] x := by
            by_contra hm_le
            have hN_in := (mapsTo_exampleOneMap_Icc le_rfl le_rfl).iterate (N - m)
              ⟨hlower_all m, not_lt.mp hm_le⟩
            rw [← iterate_add_apply, Nat.sub_add_cancel hm_lt_N.le] at hN_in
            linarith [hN_in.2]
          rw [iterate_succ_apply']
          have hdec := (exampleOneMap_sub_self_mem_Icc_of_gt_three hm_gt3).2
          have hih := ih hm_lt_N.le
          push_cast
          linarith
      have hceil : (x - 3) / 0.99 ≤ (N : ℝ) := by
        rw [hN_eq]; exact Nat.le_ceil _
      have hmul : x - 3 ≤ (N : ℝ) * 0.99 :=
        (div_le_iff₀ (by norm_num : (0 : ℝ) < 0.99)).mp hceil
      linarith [hstep N le_rfl]
    · have hN_eq : N = 0 := exampleOneEntryStep_of_mem_Icc ⟨hx_ge1, hx_le3⟩
      simpa [hN_eq] using ⟨hx_ge1, hx_le3⟩

/-- Individual iterate order $N + \lceil \log_{0.62}(0.62 / 1.25^N) \rceil$ associated to an
entry step $N$. -/
noncomputable def exampleOneStepOrder (N : ℕ) : ℕ :=
  N + Nat.ceil (Real.logb 0.62 (0.62 / (1.25 : ℝ) ^ N))

/-- Contraction iterate order $P(a, b)$ on $[a, b]$ from Example 1:
$P(a, b) = \max\bigl(N_a + \lceil \log_{0.62}(0.62 / 1.25^{N_a}) \rceil,\,
N_b + \lceil \log_{0.62}(0.62 / 1.25^{N_b}) \rceil\bigr)$. -/
noncomputable def exampleOneContractionOrder (a b : ℝ) : ℕ :=
  max (exampleOneStepOrder (exampleOneEntryStep a)) (exampleOneStepOrder (exampleOneEntryStep b))

private lemma one_le_exampleOneStepOrder (N : ℕ) : 1 ≤ exampleOneStepOrder N := by
  have hlog : 1 ≤ Real.logb 0.62 (0.62 / (1.25 : ℝ) ^ N) := by
    rw [Real.logb]
    have hlog_neg : Real.log 0.62 < 0 := Real.log_neg (by norm_num) (by norm_num)
    rw [le_div_iff_of_neg hlog_neg, one_mul]
    exact Real.log_le_log (div_pos (by norm_num) (pow_pos (by norm_num) N))
      (div_le_self (by norm_num) (one_le_pow₀ (by norm_num)))
  have hceil : 1 ≤ Nat.ceil (Real.logb 0.62 (0.62 / (1.25 : ℝ) ^ N)) :=
    Nat.one_le_iff_ne_zero.mpr (by
      intro h0
      have hle0 : Real.logb 0.62 (0.62 / (1.25 : ℝ) ^ N) ≤ 0 := by
        have h := Nat.le_ceil (Real.logb 0.62 (0.62 / (1.25 : ℝ) ^ N))
        simpa [h0] using h
      linarith)
  exact le_add_of_nonneg_of_le (Nat.zero_le N) hceil

/-- For all $a, b \in \mathbb{R}$, $P(a, b) \ge 1$. -/
theorem one_le_exampleOneContractionOrder (a b : ℝ) : 1 ≤ exampleOneContractionOrder a b :=
  le_max_of_le_left (one_le_exampleOneStepOrder _)

private lemma monotone_exampleOneStepOrder : Monotone exampleOneStepOrder := by
  intro m n hmn
  refine add_le_add hmn (Nat.ceil_mono ?_)
  rw [Real.logb, Real.logb, div_eq_mul_inv, div_eq_mul_inv]
  have hlog_neg : Real.log 0.62 < 0 := Real.log_neg (by norm_num) (by norm_num)
  exact mul_le_mul_of_nonpos_right
    (Real.log_le_log (div_pos (by norm_num) (pow_pos (by norm_num) n))
      (div_le_div_of_nonneg_left (by norm_num) (pow_pos (by norm_num) m)
        (pow_le_pow_right₀ (by norm_num) hmn)))
    (inv_nonpos.mpr hlog_neg.le)

private lemma pow_mul_pow_le_of_stepOrder_le {N P : ℕ} (hP : exampleOneStepOrder N ≤ P) :
    (1.25 : ℝ) ^ N * (0.62 : ℝ) ^ (P - N) ≤ 0.62 := by
  have hceil_le : Nat.ceil (Real.logb 0.62 (0.62 / (1.25 : ℝ) ^ N)) ≤ P - N :=
    Nat.le_sub_of_add_le' hP
  have hlog_le : Real.logb 0.62 (0.62 / (1.25 : ℝ) ^ N) ≤ ((P - N : ℕ) : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr hceil_le)
  rw [Real.logb] at hlog_le
  have hlog_neg : Real.log 0.62 < 0 := Real.log_neg (by norm_num) (by norm_num)
  have hmul_le : ((P - N : ℕ) : ℝ) * Real.log 0.62 ≤ Real.log (0.62 / (1.25 : ℝ) ^ N) :=
    (div_le_iff_of_neg hlog_neg).mp hlog_le
  rw [← Real.log_pow] at hmul_le
  have hpow_le : (0.62 : ℝ) ^ (P - N) ≤ 0.62 / (1.25 : ℝ) ^ N :=
    (Real.log_le_log_iff (pow_pos (by norm_num) _)
      (div_pos (by norm_num) (pow_pos (by norm_num) N))).mp hmul_le
  rw [mul_comm]
  exact (le_div_iff₀ (pow_pos (by norm_num) N)).mp hpow_le

/-- Derivative-product bound on $[a, b]$:
$\left|\prod_{i=0}^{P(a, b) - 1} T'(T^{[i]} x)\right| \le 0.62$ for all $x \in [a, b]$. -/
theorem abs_prod_deriv_exampleOneMap_le {a b x : ℝ} (hx : x ∈ Set.Icc a b) :
    |∏ i ∈ Finset.range (exampleOneContractionOrder a b),
      deriv exampleOneMap (exampleOneMap^[i] x)| ≤ 0.62 := by
  set N := exampleOneEntryStep x
  set P := exampleOneContractionOrder a b
  have hN_le_max : N ≤ max (exampleOneEntryStep a) (exampleOneEntryStep b) :=
    exampleOneEntryStep_le_max hx
  have hstep_le : exampleOneStepOrder N ≤ P := by
    rcases le_max_iff.mp hN_le_max with hNa | hNb
    · exact (monotone_exampleOneStepOrder hNa).trans (le_max_left _ _)
    · exact (monotone_exampleOneStepOrder hNb).trans (le_max_right _ _)
  have hNP : N ≤ P := (Nat.le_add_right N _).trans hstep_le
  have hP_split : P = N + (P - N) := (Nat.add_sub_of_le hNP).symm
  rw [hP_split, Finset.prod_range_add, abs_mul]
  have hhead : |∏ i ∈ Finset.range N, deriv exampleOneMap (exampleOneMap^[i] x)| ≤
      (1.25 : ℝ) ^ N := by
    rw [Finset.abs_prod]
    calc
      ∏ i ∈ Finset.range N, |deriv exampleOneMap (exampleOneMap^[i] x)|
          ≤ ∏ _i ∈ Finset.range N, (1.25 : ℝ) := by
        gcongr with i hi
        exact abs_deriv_exampleOneMap_le _
      _ = (1.25 : ℝ) ^ N := by simp
  have htail : |∏ i ∈ Finset.range (P - N), deriv exampleOneMap (exampleOneMap^[N + i] x)| ≤
      (0.62 : ℝ) ^ (P - N) := by
    rw [Finset.abs_prod]
    calc
      ∏ i ∈ Finset.range (P - N), |deriv exampleOneMap (exampleOneMap^[N + i] x)|
          ≤ ∏ _i ∈ Finset.range (P - N), (0.62 : ℝ) := by
        gcongr with i hi
        exact abs_deriv_exampleOneMap_le_of_mem_Icc
          (iterate_exampleOneMap_mem_Icc_neg_one_three x (Nat.le_add_right N i))
      _ = (0.62 : ℝ) ^ (P - N) := by simp
  calc
    |∏ i ∈ Finset.range N, deriv exampleOneMap (exampleOneMap^[i] x)| *
        |∏ i ∈ Finset.range (P - N), deriv exampleOneMap (exampleOneMap^[N + i] x)|
        ≤ (1.25 : ℝ) ^ N * (0.62 : ℝ) ^ (P - N) :=
      mul_le_mul hhead htail (abs_nonneg _) (pow_nonneg (by norm_num) N)
    _ ≤ 0.62 := pow_mul_pow_le_of_stepOrder_le hstep_le

/-- Contraction of `exampleOneMap^[P(a, b)]` on $[a, b]$ via Proposition 1. -/
theorem dist_iterate_exampleOneContractionOrder_le {a b u v : ℝ} (ha : a ≤ -1) (hb : 3 ≤ b)
    (hu : u ∈ Set.Icc a b) (hv : v ∈ Set.Icc a b) :
    dist (exampleOneMap^[exampleOneContractionOrder a b] u)
      (exampleOneMap^[exampleOneContractionOrder a b] v) ≤ 0.62 * dist u v :=
  dist_iterate_le_of_prod_deriv_le (convex_Icc a b) (mapsTo_exampleOneMap_Icc ha hb)
    (fun x _ ↦ differentiable_exampleOneMap x) (exampleOneContractionOrder a b)
    (fun _ hx ↦ abs_prod_deriv_exampleOneMap_le hx) hu hv

/-- The paper's explicit self-step witness $N_x^x = P(\min\{x, -1\}, \max\{x, 3\})$ for
Example 1. -/
noncomputable def exampleOneSelfStep (x : ℝ) : ℕ :=
  exampleOneContractionOrder (min x (-1)) (max x 3)

/-- Positivity of the explicit self-step witness $N_x^x \ge 1$. -/
theorem exampleOneSelfStep_pos (x : ℝ) : 0 < exampleOneSelfStep x :=
  one_le_exampleOneContractionOrder (min x (-1)) (max x 3)

/-- Self-contraction inequality along the explicit witness `exampleOneSelfStep`:
$\mathrm{dist}(T^{[N_x^x]} x, T^{[N_x^x + n]} x) \le 0.62\,\mathrm{dist}(x, T^{[n]} x)$
for all $x \in \mathbb{R}$ and $n \ge 1$. -/
theorem dist_exampleOneSelfStep_add_le (x : ℝ) (n : ℕ) (hn : 0 < n) :
    dist (exampleOneMap^[exampleOneSelfStep x] x)
      (exampleOneMap^[exampleOneSelfStep x + n] x) ≤ 0.62 * dist x (exampleOneMap^[n] x) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  set a : ℝ := min x (-1)
  set b : ℝ := max x 3
  have ha : a ≤ -1 := min_le_right _ _
  have hb : 3 ≤ b := le_max_right _ _
  have hx : x ∈ Set.Icc a b := ⟨min_le_left _ _, le_max_left _ _⟩
  have hxn : exampleOneMap^[1 + m] x ∈ Set.Icc a b :=
    (mapsTo_exampleOneMap_Icc ha hb).iterate (1 + m) hx
  rw [iterate_add_apply]
  exact dist_iterate_exampleOneContractionOrder_le ha hb hx hxn

/-- `exampleOneMap` is a universal iterative contraction map on `ℝ` with constant $k = 0.62$. -/
theorem isUniversalIterativeContraction_exampleOneMap :
    IsUniversalIterativeContraction 0.62 exampleOneMap := by
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · intro x y _
    set a : ℝ := min (min x y) (-1)
    set b : ℝ := max (max x y) 3
    have ha : a ≤ -1 := min_le_right _ _
    have hb : 3 ≤ b := le_max_right _ _
    have hx : x ∈ Set.Icc a b :=
      ⟨(min_le_left _ _).trans (min_le_left x y), (le_max_left x y).trans (le_max_left _ _)⟩
    have hy : y ∈ Set.Icc a b :=
      ⟨(min_le_left _ _).trans (min_le_right x y), (le_max_right x y).trans (le_max_left _ _)⟩
    exact ⟨exampleOneContractionOrder a b, one_le_exampleOneContractionOrder a b,
      dist_iterate_exampleOneContractionOrder_le ha hb hx hy⟩
  · exact fun x ↦ ⟨exampleOneSelfStep x, exampleOneSelfStep_pos x, dist_exampleOneSelfStep_add_le x⟩

/-- Existence, uniqueness, and global orbit convergence of the fixed point $\alpha \in \mathbb{R}$
of `exampleOneMap`, obtained via Theorem 5 (`\label{t1}`,
`universalIterativeContraction_iff_existsUnique_fixedPt`). -/
theorem existsUnique_fixedPt_exampleOneMap :
    ∃ α : ℝ, IsFixedPt exampleOneMap α ∧ (∀ β : ℝ, IsFixedPt exampleOneMap β → β = α) ∧
      ∀ x : ℝ, Tendsto (fun n ↦ exampleOneMap^[n] x) atTop (𝓝 α) :=
  (universalIterativeContraction_iff_existsUnique_fixedPt
    (by norm_num) (by norm_num) exampleOneMap).mp
    isUniversalIterativeContraction_exampleOneMap

private lemma exampleOneStepOrder_zero : exampleOneStepOrder 0 = 1 := by
  unfold exampleOneStepOrder
  have hlog_neg : Real.log 0.62 < 0 := Real.log_neg (by norm_num) (by norm_num)
  have hlogb : Real.logb 0.62 (0.62 / (1.25 : ℝ) ^ 0) = 1 := by
    simp [Real.logb, div_self hlog_neg.ne]
  rw [hlogb]
  norm_num

/-- Explicit contraction order $P(-1, 8.5) = 10$ for the initial approximation $u = 8.5$. -/
theorem exampleOneContractionOrder_neg_one_eight_point_five :
    exampleOneContractionOrder (-1) 8.5 = 10 := by
  have hN1 : exampleOneEntryStep (-1) = 0 :=
    exampleOneEntryStep_of_mem_Icc ⟨le_rfl, by norm_num⟩
  have hN2 : exampleOneEntryStep 8.5 = 6 := by
    rw [exampleOneEntryStep_of_gt_three (by norm_num)]
    exact Nat.ceil_eq_iff (by norm_num) |>.mpr ⟨by norm_num, by norm_num⟩
  have hlog_neg : Real.log 0.62 < 0 := Real.log_neg (by norm_num) (by norm_num)
  have hS2 : exampleOneStepOrder 6 = 10 := by
    unfold exampleOneStepOrder
    have hceil : Nat.ceil (Real.logb 0.62 (0.62 / (1.25 : ℝ) ^ 6)) = 4 := by
      refine Nat.ceil_eq_iff (by norm_num) |>.mpr ⟨?_, ?_⟩
      · rw [Real.logb, lt_div_iff_of_neg hlog_neg, ← Real.log_pow]
        exact Real.log_lt_log (div_pos (by norm_num) (by norm_num)) (by norm_num)
      · rw [Real.logb, div_le_iff_of_neg hlog_neg, ← Real.log_pow]
        exact Real.log_le_log (pow_pos (by norm_num) 4) (by norm_num)
    omega
  rw [exampleOneContractionOrder, hN1, hN2, exampleOneStepOrder_zero, hS2]
  norm_num

/-- Explicit contraction order $P(-1, 3) = 1$ once iterates lie inside $[-1, 3]$. -/
theorem exampleOneContractionOrder_neg_one_three :
    exampleOneContractionOrder (-1) 3 = 1 := by
  have hN1 : exampleOneEntryStep (-1) = 0 :=
    exampleOneEntryStep_of_mem_Icc ⟨le_rfl, by norm_num⟩
  have hN2 : exampleOneEntryStep 3 = 0 :=
    exampleOneEntryStep_of_mem_Icc ⟨by norm_num, le_rfl⟩
  rw [exampleOneContractionOrder, hN1, hN2, exampleOneStepOrder_zero, max_self]

/-- Once $x \in [-1, 3]$, the explicit self-step witness satisfies $N_x^x = P(-1, 3) = 1$. -/
theorem exampleOneSelfStep_of_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 3) :
    exampleOneSelfStep x = 1 := by
  rw [exampleOneSelfStep, min_eq_right hx.1, max_eq_right hx.2,
    exampleOneContractionOrder_neg_one_three]

/-- At the initial point $u = 8.5$, the explicit self-step witness equals $10$. -/
theorem exampleOneSelfStep_eight_point_five : exampleOneSelfStep 8.5 = 10 := by
  have hmin : min (8.5 : ℝ) (-1) = -1 := min_eq_right (by norm_num)
  have hmax : max (8.5 : ℝ) 3 = 8.5 := max_eq_left (by norm_num)
  rw [exampleOneSelfStep, hmin, hmax, exampleOneContractionOrder_neg_one_eight_point_five]

/-- Concrete self-step subsequence indices $p_0 = 0, p_1 = 10, p_2 = 11, p_3 = 12, \dots$
($p_n = 9 + n$ for $n \ge 1$) generated by `exampleOneSelfStep` starting at $u = 8.5$. -/
theorem selfOrbitSeqOf_exampleOneMap_eight_point_five {n : ℕ} (hn : 1 ≤ n) :
    selfOrbitSeqOf exampleOneMap exampleOneSelfStep 8.5 n = 9 + n := by
  have hEntry : exampleOneEntryStep 8.5 = 6 := by
    rw [exampleOneEntryStep_of_gt_three (by norm_num)]
    exact Nat.ceil_eq_iff (by norm_num) |>.mpr ⟨by norm_num, by norm_num⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction m with
  | zero =>
    rw [add_zero, selfOrbitSeqOf_succ, selfOrbitSeqOf_zero, iterate_zero, id_eq, zero_add,
      exampleOneSelfStep_eight_point_five]
  | succ m ih =>
    have hprev : selfOrbitSeqOf exampleOneMap exampleOneSelfStep 8.5 (1 + m) = 9 + (1 + m) :=
      ih (Nat.le_add_right 1 m)
    have hmem : exampleOneMap^[9 + (1 + m)] 8.5 ∈ Set.Icc (-1 : ℝ) 3 :=
      iterate_exampleOneMap_mem_Icc_neg_one_three 8.5 (by omega)
    rw [show 1 + (m + 1) = (1 + m) + 1 by ring, selfOrbitSeqOf_succ, hprev,
      exampleOneSelfStep_of_mem_Icc hmem]
    ring

/-- Application of Theorem 7 (`\label{t2}`, `dist_fixedPt_selfOrbitSeqOf_le`) to `exampleOneMap`
with the concrete witness `exampleOneSelfStep` along $p_n = 9 + n$ ($n \ge 1$) starting from
$u = 8.5$. -/
theorem dist_fixedPt_exampleOneMap_concrete_le {α : ℝ} (hα : IsFixedPt exampleOneMap α)
    {n : ℕ} (hn : 1 ≤ n) :
    dist α (exampleOneMap^[9 + n] 8.5) ≤
      (0.62 : ℝ) ^ n *
        orbitBoundOf 0.62 exampleOneMap exampleOneSelfStep exampleOneSelfStep_pos 8.5 := by
  obtain ⟨β, _, huniq, hlim⟩ := existsUnique_fixedPt_exampleOneMap
  obtain rfl : α = β := huniq α hα
  have h := dist_fixedPt_selfOrbitSeqOf_le (k := (0.62 : ℝ)) (T := exampleOneMap)
    (N := exampleOneSelfStep) (by norm_num) (by norm_num) exampleOneSelfStep_pos
    dist_exampleOneSelfStep_add_le (hlim 8.5) n
  rwa [selfOrbitSeqOf_exampleOneMap_eight_point_five hn] at h

/-- Application of Theorem 7 (`\label{t2}`, `sSup_dist_fixedPt_iterate_of_le`) to `exampleOneMap`
with the concrete witness `exampleOneSelfStep` along $p_n = 9 + n$ ($n \ge 1$) starting from
$u = 8.5$. -/
theorem sSup_dist_fixedPt_exampleOneMap_concrete_le {α : ℝ} (hα : IsFixedPt exampleOneMap α)
    {n : ℕ} (hn : 1 ≤ n) :
    sSup {d : ℝ | ∃ i ≥ 9 + n, d = dist α (exampleOneMap^[i] 8.5)} ≤
      2 * (0.62 : ℝ) ^ n *
        orbitBoundOf 0.62 exampleOneMap exampleOneSelfStep exampleOneSelfStep_pos 8.5 := by
  obtain ⟨β, _, huniq, hlim⟩ := existsUnique_fixedPt_exampleOneMap
  obtain rfl : α = β := huniq α hα
  have h := sSup_dist_fixedPt_iterate_of_le (k := (0.62 : ℝ)) (T := exampleOneMap)
    (N := exampleOneSelfStep) (by norm_num) (by norm_num) exampleOneSelfStep_pos
    dist_exampleOneSelfStep_add_le (hlim 8.5) n
  rwa [selfOrbitSeqOf_exampleOneMap_eight_point_five hn] at h

/-- Explicit upper bound $M_{8.5} \le 25$ on the Theorem 7 orbit majorant for
`exampleOneMap` with witness `exampleOneSelfStep` starting at $u = 8.5$. -/
theorem orbitBoundOf_exampleOneMap_eight_point_five_le :
    orbitBoundOf 0.62 exampleOneMap exampleOneSelfStep exampleOneSelfStep_pos 8.5 ≤ 25 := by
  have horbit : ∀ m : ℕ, exampleOneMap^[m] 8.5 ∈ Set.Icc (-1 : ℝ) 8.5 := fun m ↦
    (mapsTo_exampleOneMap_Icc le_rfl (by norm_num : (3 : ℝ) ≤ 8.5)).iterate m
      ⟨by norm_num, le_rfl⟩
  have hdist_le : ∀ m : ℕ, dist (8.5 : ℝ) (exampleOneMap^[m] 8.5) ≤ 9.5 := by
    intro m
    have hm := horbit m
    rw [Real.dist_eq, abs_le]
    exact ⟨by linarith [hm.2], by linarith [hm.1]⟩
  refine max_le ?_ ?_
  · refine Finset.sup'_le _ _ fun m _ ↦ (hdist_le m).trans (by norm_num)
  · rw [dist_comm]
    have hmul :
        (1 - (0.62 : ℝ))⁻¹ * dist (8.5 : ℝ) (exampleOneMap^[exampleOneSelfStep 8.5] 8.5) ≤
          (1 - (0.62 : ℝ))⁻¹ * 9.5 :=
      mul_le_mul_of_nonneg_left (hdist_le (exampleOneSelfStep 8.5)) (by norm_num)
    linarith

/-- Application of Theorem 7 (`\label{t2}`, `dist_fixedPt_selfOrbitSequence_le`) to `exampleOneMap`
starting from $u = 8.5$. -/
theorem dist_fixedPt_exampleOneMap_selfOrbitSequence_eight_point_five_le
    {α : ℝ} (hα : IsFixedPt exampleOneMap α) (n : ℕ) :
    dist α (exampleOneMap^[isUniversalIterativeContraction_exampleOneMap.selfOrbitSequence 8.5 n]
      8.5) ≤ (0.62 : ℝ) ^ n * isUniversalIterativeContraction_exampleOneMap.orbitBound 8.5 := by
  obtain ⟨β, _, huniq, hlim⟩ := existsUnique_fixedPt_exampleOneMap
  have hαβ : α = β := huniq α hα
  subst hαβ
  exact isUniversalIterativeContraction_exampleOneMap.dist_fixedPt_selfOrbitSequence_le
    (hlim 8.5) n

/-- Explicit geometric error estimate along the concrete subsequence $p_1 = 10, p_2 = 11,
p_3 = 12, \dots$ ($p_n = 9 + n$ for $n \ge 1$) starting from $u = 8.5$. -/
theorem dist_fixedPt_exampleOneMap_iterate_eight_point_five_le
    {α : ℝ} (hα : IsFixedPt exampleOneMap α) {n : ℕ} (hn : 1 ≤ n) :
    dist α (exampleOneMap^[9 + n] 8.5) ≤ (0.62 : ℝ) ^ n * 9.5 := by
  have hα_mem : α ∈ Set.Icc (-1 : ℝ) 3 := by
    obtain ⟨β, _, huniq, hlim⟩ := existsUnique_fixedPt_exampleOneMap
    have hαβ : α = β := huniq α hα
    subst hαβ
    refine isClosed_Icc.mem_of_tendsto (hlim 0) (Eventually.of_forall fun m ↦ ?_)
    exact (mapsTo_exampleOneMap_Icc le_rfl le_rfl).iterate m ⟨by norm_num, by norm_num⟩
  have hα_in_big : α ∈ Set.Icc (-1 : ℝ) 8.5 := ⟨hα_mem.1, hα_mem.2.trans (by norm_num)⟩
  have hu_in_big : (8.5 : ℝ) ∈ Set.Icc (-1 : ℝ) 8.5 := ⟨by norm_num, le_rfl⟩
  have h10 : dist α (exampleOneMap^[10] 8.5) ≤ 0.62 * 9.5 := by
    have hstep := dist_iterate_exampleOneContractionOrder_le (le_rfl : (-1 : ℝ) ≤ -1)
      (by norm_num : (3 : ℝ) ≤ 8.5) hα_in_big hu_in_big
    rw [exampleOneContractionOrder_neg_one_eight_point_five, hα.iterate 10] at hstep
    have hdist : dist α (8.5 : ℝ) ≤ 9.5 := by
      rw [Real.dist_eq, abs_le]
      exact ⟨by linarith [hα_mem.1], by linarith [hα_mem.2]⟩
    exact hstep.trans (mul_le_mul_of_nonneg_left hdist (by norm_num))
  have h10_mem : exampleOneMap^[10] 8.5 ∈ Set.Icc (-1 : ℝ) 3 := by
    refine iterate_exampleOneMap_mem_Icc_neg_one_three 8.5 ?_
    rw [exampleOneEntryStep_of_gt_three (by norm_num)]
    have : Nat.ceil (((8.5 : ℝ) - 3) / 0.99) = 6 :=
      Nat.ceil_eq_iff (by norm_num) |>.mpr ⟨by norm_num, by norm_num⟩
    omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have htail : ∀ k : ℕ, dist α (exampleOneMap^[10 + k] 8.5) ≤ (0.62 : ℝ) ^ (1 + k) * 9.5 := by
    intro k
    induction k with
    | zero => simpa using h10
    | succ k ih =>
      have hk_mem : exampleOneMap^[10 + k] 8.5 ∈ Set.Icc (-1 : ℝ) 3 := by
        have hiter := (mapsTo_exampleOneMap_Icc le_rfl le_rfl).iterate k h10_mem
        rwa [← iterate_add_apply, Nat.add_comm k 10] at hiter
      have h1 := dist_iterate_exampleOneContractionOrder_le (le_rfl : (-1 : ℝ) ≤ -1)
        (le_rfl : (3 : ℝ) ≤ 3) hα_mem hk_mem
      rw [exampleOneContractionOrder_neg_one_three, hα.iterate 1, iterate_one,
        ← iterate_succ_apply' exampleOneMap (10 + k) 8.5] at h1
      have hidx : 10 + (k + 1) = (10 + k) + 1 := by ring
      rw [hidx]
      calc
        dist α (exampleOneMap^[(10 + k) + 1] 8.5)
            ≤ 0.62 * dist α (exampleOneMap^[10 + k] 8.5) := h1
        _ ≤ 0.62 * ((0.62 : ℝ) ^ (1 + k) * 9.5) :=
          mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (0.62 : ℝ) ^ (1 + (k + 1)) * 9.5 := by
          rw [show 1 + (k + 1) = (1 + k) + 1 by ring, pow_succ']; ring
  simpa only [show 9 + (1 + m) = 10 + m by ring] using htail m

end ExampleOneError

end Papers.arxiv_2601_10669
