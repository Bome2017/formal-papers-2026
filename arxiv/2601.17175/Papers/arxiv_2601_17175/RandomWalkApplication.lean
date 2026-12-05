module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael J. Klass, Victor H. de la Pena,
   "Beyond Wald's Equation and the Optional Sampling Theorem", arXiv:2601.17175 (v2),
   https://arxiv.org/abs/2601.17175. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomWalk.ReflectionPrinciple.RunningMax
public import Mathlib.Probability.Martingale.Basic

import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Data.Nat.Choose.Central
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.InfinitePi
import Papers.arxiv_2601_17175.OvershootFramework
import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Simple Symmetric Random Walk Illustration and Polynomial Martingales

This module formalizes a clean simple symmetric random walk illustration of Theorem 3.2 and
Corollary 3.4 (exact reflection-principle identities, survival and moment formulas, and sharp
asymptotic limits), together with Section 6 on quadratic and unit-variance polynomial martingales
(`arXiv:2601.17175 (v2)`, `arXiv.tex:284-291`) of Klass and de la Peña,
*Beyond Wald's Equation and the Optional Sampling Theorem*.

## Main declarations

- `Papers.arxiv_2601_17175.symmHalf`, `Papers.arxiv_2601_17175.srwLaw`,
  `Papers.arxiv_2601_17175.srwFirstPos`, `Papers.arxiv_2601_17175.srwHitOne`,
  `Papers.arxiv_2601_17175.stoppedValue_srwHitOne_eq_one`,
  `Papers.arxiv_2601_17175.stoppedValue_srwFirstPos_eq_one_of_unit_step`,
  `Papers.arxiv_2601_17175.ae_srwFirstPos_lt_top`,
  `Papers.arxiv_2601_17175.ae_srwLaw_start_zero_and_unit_step`,
  `Papers.arxiv_2601_17175.ae_stoppedValue_srwFirstPos_eq_one`: canonical Markov-chain
  path law of the simple symmetric random walk on `ℤ` started at `0` and its first positive crossing
  time $T = \inf\{n \ge 0 : M_n > 0\} = \inf\{n \ge 0 : M_n = 1\}$ with $T < \infty$ a.s. and
  $M_T = 1$ a.s.
- `Papers.arxiv_2601_17175.srwLaw_real_srwFirstPos_gt_inter_eval_neg`,
  `Papers.arxiv_2601_17175.srwLaw_real_srwFirstPos_gt_inter_eval_neg_eq_sub`,
  `Papers.arxiv_2601_17175.srwLaw_real_srwFirstPos_gt_eq_add`,
  `Papers.arxiv_2601_17175.srwLaw_real_srwFirstPos_gt_eq_choose`,
  `Papers.arxiv_2601_17175.integral_srw_indicator_srwFirstPos_gt`,
  `Papers.arxiv_2601_17175.integral_abs_srw_eval_even`,
  `Papers.arxiv_2601_17175.integral_abs_srw_eval_odd`,
  `Papers.arxiv_2601_17175.integral_sq_srw_indicator_srwFirstPos_gt_eq`,
  `Papers.arxiv_2601_17175.integral_sq_srw_indicator_srwFirstPos_gt_even`,
  `Papers.arxiv_2601_17175.integral_sq_srw_indicator_srwFirstPos_gt_odd`: joint reflection
  identity $P(T > n, M_n = -k) = P(M_n = k) - P(M_n = k + 2)$ and exact closed-form survival,
  first-moment, absolute-moment, and second-moment formulas on $\{T > n\}$.
- `Papers.arxiv_2601_17175.tendsto_sqrt_mul_srwFirstPos_gt`,
  `Papers.arxiv_2601_17175.tendsto_srwFirstPos_gt_zero`,
  `Papers.arxiv_2601_17175.tendsto_integral_srw_indicator_srwFirstPos_gt`,
  `Papers.arxiv_2601_17175.tendsto_integral_sq_srw_indicator_srwFirstPos_gt_div_sqrt`,
  `Papers.arxiv_2601_17175.tendsto_srwFirstPos_gt_mul_integral_sq`: sharp asymptotic
  limits $\sqrt{n} P(T > n) \to \sqrt{2/\pi}$, $E[M_n I(T > n)] \to -1$ (illustrating
  Theorem 3.2 with $L = 1$), $E[M_n^2 I(T > n)]/\sqrt{n} \to 2\sqrt{2/\pi}$, and
  $P(T > n) E[M_n^2 I(T > n)] \to 4/\pi$ (illustrating Corollary 3.4).
- `Papers.arxiv_2601_17175.quadraticMartingale`,
  `Papers.arxiv_2601_17175.martingale_partialSum_of_condExp_eq_zero`,
  `Papers.arxiv_2601_17175.martingale_quadraticMartingale`,
  `Papers.arxiv_2601_17175.unitVarQuadraticMartingale`,
  `Papers.arxiv_2601_17175.martingale_unitVarQuadraticMartingale`,
  `Papers.arxiv_2601_17175.exists_rademacher_polynomial_martingale_witness`: Section 6 degree-2
  polynomial martingales $M_n = S_n^2 - \sum_{j=1}^n X_j^2$ and $M_n^* = S_n^2 - n$
  (`arXiv:2601.17175 (v2)`, Section 6, `arXiv.tex:284-291`).
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Real TauCeti.Probability
open scoped ENNReal MeasureTheory Topology

namespace Papers.arxiv_2601_17175

/-! ### 1. Simple symmetric random walk and first positive crossing time -/

/-- The symmetric step probability `1 / 2` in `unitInterval`. -/
noncomputable def symmHalf : unitInterval :=
  ⟨1 / 2, by constructor <;> norm_num⟩

/-- Coercion of `symmHalf` to `ℝ` is `1 / 2`. -/
@[simp]
theorem coe_symmHalf : (symmHalf : ℝ) = 1 / 2 := by rfl

/-- Canonical Markov-chain path law of the simple symmetric random walk on `ℤ` started at `0`. -/
noncomputable def srwLaw : Measure (ℕ → ℤ) :=
  markovChainLaw (Measure.dirac 0) (integerWalk symmHalf)

/-- Definitional expansion of `srwLaw`. -/
theorem srwLaw_def : srwLaw = markovChainLaw (Measure.dirac 0) (integerWalk symmHalf) := by rfl

instance : IsProbabilityMeasure srwLaw := by
  dsimp [srwLaw]; infer_instance

/-- First positive crossing time $T = \inf\{n \ge 0 : M_n > 0\}$ of a lattice trajectory
`ω : ℕ → ℤ`. -/
noncomputable def srwFirstPos (ω : ℕ → ℤ) : WithTop ℕ :=
  hittingAfter (fun k w ↦ w k) (Set.Ioi 0) 0 ω

/-- Definitional expansion of `srwFirstPos`. -/
theorem srwFirstPos_def (ω : ℕ → ℤ) :
    srwFirstPos ω = hittingAfter (fun k w ↦ w k) (Set.Ioi 0) 0 ω := by rfl

/-- First hitting time of `{1}` from time `0` for a lattice trajectory `ω : ℕ → ℤ`. -/
noncomputable def srwHitOne (ω : ℕ → ℤ) : WithTop ℕ :=
  hittingAfter (fun k w ↦ w k) {1} 0 ω

/-- Definitional expansion of `srwHitOne`. -/
theorem srwHitOne_def (ω : ℕ → ℤ) :
    srwHitOne ω = hittingAfter (fun k w ↦ w k) {1} 0 ω := by rfl

/-- Whenever `srwHitOne ω ≠ ⊤`, the stopped position at `srwHitOne` equals `1`. -/
theorem stoppedValue_srwHitOne_eq_one {ω : ℕ → ℤ} (h : srwHitOne ω ≠ ⊤) :
    stoppedValue (fun k w ↦ w k) srwHitOne ω = 1 :=
  hittingAfter_mem_set_of_ne_top h

/-- Characterization of `{srwFirstPos ≤ n}` as reaching level `≥ 1` by time `n`. -/
theorem srwFirstPos_le_iff (ω : ℕ → ℤ) (n : ℕ) :
    srwFirstPos ω ≤ (n : WithTop ℕ) ↔ ∃ k ≤ n, 1 ≤ ω k := by
  rw [srwFirstPos_def]
  have hiff : hittingAfter (fun k w ↦ w k) (Set.Ioi (0 : ℤ)) 0 ω ≤ (n : WithTop ℕ) ↔
      ∃ k ∈ Set.Icc 0 n, ω k ∈ Set.Ioi (0 : ℤ) :=
    @MeasureTheory.hittingAfter_le_iff (ℕ → ℤ) ℤ ℕ _ (fun k w ↦ w k) (Set.Ioi 0) 0 n ω _
  rw [hiff]
  refine ⟨fun ⟨k, hk, hpos⟩ ↦ ⟨k, hk.2, hpos⟩,
    fun ⟨k, hkn, hk1⟩ ↦ ⟨k, ⟨Nat.zero_le k, hkn⟩, hk1⟩⟩

/-- Characterization of `{srwFirstPos > n}` as staying `≤ 0` through time `n`. -/
theorem lt_srwFirstPos_iff (ω : ℕ → ℤ) (n : ℕ) :
    (n : WithTop ℕ) < srwFirstPos ω ↔ ∀ k ≤ n, ω k ≤ 0 := by
  rw [← not_le, srwFirstPos_le_iff]
  push Not
  exact forall₂_congr fun _ _ ↦ ⟨fun h ↦ by omega, fun h ↦ by omega⟩

/-- On any unit-step trajectory starting at `ω 0 ≤ 0`, the first positive crossing time
`srwFirstPos` coincides with `srwHitOne`. -/
theorem srwFirstPos_eq_srwHitOne_of_unit_step {ω : ℕ → ℤ} (h0 : ω 0 ≤ 0)
    (hstep : ∀ k, |ω (k + 1) - ω k| ≤ 1) :
    srwFirstPos ω = srwHitOne ω := by
  refine le_antisymm ?_ ?_
  · cases h : srwHitOne ω with
    | top => exact le_top
    | coe n =>
      have hmem : ω n = 1 := by
        have hm := hittingAfter_mem_set_of_ne_top (u := fun k (w : ℕ → ℤ) ↦ w k)
          (s := {1}) (n := 0) (ω := ω) (by rw [← srwHitOne_def]; simp [h])
        rw [← srwHitOne_def, h] at hm
        exact hm
      exact (srwFirstPos_le_iff ω n).mpr ⟨n, le_rfl, by omega⟩
  · cases h : srwFirstPos ω with
    | top => exact le_top
    | coe n =>
      have hle : srwFirstPos ω ≤ (n : WithTop ℕ) := by simp [h]
      obtain ⟨k, hkn, hk1⟩ := (srwFirstPos_le_iff ω n).mp hle
      obtain ⟨m, hmk, hm1⟩ := exists_eq_of_unit_step (f := ω) (a := 1) (r := k)
        (by omega) hk1 (fun j _ ↦ hstep j)
      rw [srwHitOne_def]
      exact (hittingAfter_le_of_mem (Nat.zero_le m) hm1).trans
        (WithTop.coe_le_coe.mpr (hmk.trans hkn))

/-- On any unit-step trajectory starting at `ω 0 ≤ 0`, whenever `srwFirstPos ω ≠ ⊤`, the stopped
position at `srwFirstPos` is `1`. -/
theorem stoppedValue_srwFirstPos_eq_one_of_unit_step {ω : ℕ → ℤ} (h0 : ω 0 ≤ 0)
    (hstep : ∀ k, |ω (k + 1) - ω k| ≤ 1) (hfin : srwFirstPos ω ≠ ⊤) :
    stoppedValue (fun k w ↦ w k) srwFirstPos ω = 1 := by
  have heq := srwFirstPos_eq_srwHitOne_of_unit_step h0 hstep
  simpa only [stoppedValue, heq] using stoppedValue_srwHitOne_eq_one (heq ▸ hfin)

/-- Under `srwLaw`, `{srwFirstPos ≤ n}` and `{srwHitOne ≤ n}` have equal measure. -/
theorem srwLaw_srwFirstPos_le_eq_srwHitOne_le (n : ℕ) :
    srwLaw {ω | srwFirstPos ω ≤ (n : WithTop ℕ)} =
      srwLaw {ω | srwHitOne ω ≤ (n : WithTop ℕ)} := by
  have hset1 : {ω : ℕ → ℤ | srwFirstPos ω ≤ (n : WithTop ℕ)} = {ω | ∃ k ≤ n, 1 ≤ ω k} := by
    ext ω; exact srwFirstPos_le_iff ω n
  have hset2 : {ω : ℕ → ℤ | srwHitOne ω ≤ (n : WithTop ℕ)} =
      {ω | hittingAfter (fun k w ↦ w k) {1} 0 ω ≤ (n : WithTop ℕ)} := by
    ext ω; simp [srwHitOne_def]
  rw [hset1, hset2, srwLaw_def]
  exact (integerWalk_markovChainLaw_hittingAfter_le_eq_exists_ge symmHalf (by omega) n).symm

/-! ### 2. Reflection identity and exact survival, first-moment, and second-moment identities -/

private lemma srwLaw_prefix_event (n : ℕ) (Q : (Fin (n + 1) → ℤ) → Prop) [DecidablePred Q] :
    srwLaw {ω | Q (fun i : Fin (n + 1) ↦ ω i.1)} =
      #{ε : Fin n → Bool | Q (fun i : Fin (n + 1) ↦ binaryWalkPos 0 ε i.1)} •
        ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := by
  rw [srwLaw_def, markovChainLaw_integerWalk_prefix_event symmHalf 0 n Q, ← sum_const]
  refine sum_congr rfl fun ε _ ↦ ?_
  have hle : #{j : Fin n | ε j = true} ≤ n := by
    simpa using card_filter_le (univ : Finset (Fin n)) (fun j : Fin n ↦ ε j = true)
  rw [coe_symmHalf, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← pow_add, Nat.add_sub_of_le hle]

private lemma srwLaw_real_prefix_event (n : ℕ) (Q : (Fin (n + 1) → ℤ) → Prop) [DecidablePred Q] :
    srwLaw.real {ω | Q (fun i : Fin (n + 1) ↦ ω i.1)} =
      (#{ε : Fin n → Bool | Q (fun i : Fin (n + 1) ↦ binaryWalkPos 0 ε i.1)} : ℝ) *
        (1 / 2 : ℝ) ^ n := by
  rw [measureReal_def, srwLaw_prefix_event n Q, ENNReal.toReal_nsmul,
    ENNReal.toReal_ofReal (by positivity), nsmul_eq_mul]

private lemma measurableSet_srwFirstPos_le (n : ℕ) :
    MeasurableSet {ω : ℕ → ℤ | srwFirstPos ω ≤ (n : WithTop ℕ)} := by
  have heq : {ω : ℕ → ℤ | srwFirstPos ω ≤ (n : WithTop ℕ)} =
      ⋃ i : Fin (n + 1), (fun ω : ℕ → ℤ ↦ ω i.1) ⁻¹' Set.Ici 1 := by
    ext ω
    simp only [Set.mem_ofPred_eq, srwFirstPos_le_iff, Set.mem_iUnion, Set.mem_preimage, Set.mem_Ici]
    exact ⟨fun ⟨k, hkn, hk1⟩ ↦ ⟨⟨k, Nat.lt_succ_of_le hkn⟩, hk1⟩,
      fun ⟨i, hi⟩ ↦ ⟨i.1, Nat.lt_succ_iff.mp i.2, hi⟩⟩
  rw [heq]
  exact MeasurableSet.iUnion fun i ↦ (measurable_pi_apply i.1) MeasurableSet.of_discrete

private lemma measurableSet_srwFirstPos_gt (n : ℕ) :
    MeasurableSet {ω : ℕ → ℤ | (n : WithTop ℕ) < srwFirstPos ω} := by
  have heq : {ω : ℕ → ℤ | (n : WithTop ℕ) < srwFirstPos ω} =
      {ω | srwFirstPos ω ≤ (n : WithTop ℕ)}ᶜ := by ext ω; simp
  rw [heq]
  exact (measurableSet_srwFirstPos_le n).compl

private lemma measurableSet_eval_eq (n : ℕ) (z : ℤ) :
    MeasurableSet {ω : ℕ → ℤ | ω n = z} :=
  measurableSet_eq_fun (measurable_pi_apply n) measurable_const

/-- Reflection symmetry of the marginal distribution of `ω n` under `srwLaw`. -/
theorem srwLaw_real_eval_neg (n : ℕ) (z : ℤ) :
    srwLaw.real {ω | ω n = -z} = srwLaw.real {ω | ω n = z} := by
  classical
  change srwLaw.real {ω | ω (Fin.last n).1 = -z} = srwLaw.real {ω | ω (Fin.last n).1 = z}
  rw [srwLaw_real_prefix_event n (fun w ↦ w (Fin.last n) = -z),
    srwLaw_real_prefix_event n (fun w ↦ w (Fin.last n) = z)]
  congr 2
  refine card_bij (fun ε _ ↦ fun j ↦ !ε j) ?_ ?_ ?_
  · intro ε hε
    have hend : binaryWalkPos 0 ε n = -z := (mem_filter.mp hε).2
    have hneg := binaryWalkPos_neg 0 ε n
    simp only [neg_zero, hend, neg_neg] at hneg
    exact mem_filter.mpr ⟨mem_univ _, hneg⟩
  · intro ε₁ _ ε₂ _ h
    ext j
    simpa using congrArg Bool.not (congrFun h j)
  · intro ε hε
    have hend : binaryWalkPos 0 ε n = z := (mem_filter.mp hε).2
    have hneg := binaryWalkPos_neg 0 ε n
    simp only [neg_zero, hend] at hneg
    refine ⟨fun j ↦ !ε j, mem_filter.mpr ⟨mem_univ _, hneg⟩, ?_⟩
    ext j; simp

/-- Outside `[-(n : ℤ), (n : ℤ)]`, `ω n` has zero probability under `srwLaw`. -/
theorem srwLaw_real_eval_eq_zero_of_gt (n : ℕ) {z : ℤ} (hz : (n : ℤ) < |z|) :
    srwLaw.real {ω | ω n = z} = 0 := by
  classical
  change srwLaw.real {ω | ω (Fin.last n).1 = z} = 0
  rw [srwLaw_real_prefix_event n (fun w ↦ w (Fin.last n) = z)]
  have hempty : ({ε : Fin n → Bool | binaryWalkPos 0 ε (Fin.last n).1 = z} : Finset _) = ∅ := by
    ext ε
    simp only [mem_filter, mem_univ, true_and, Fin.val_last, notMem_empty, iff_false]
    intro hend
    rw [binaryWalkPos_end] at hend
    have hle : #{j : Fin n | ε j = true} ≤ n := by
      simpa using card_filter_le (univ : Finset (Fin n)) (fun j : Fin n ↦ ε j = true)
    have habs : |z| ≤ (n : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
    omega
  rw [hempty]; simp

private lemma srwLaw_not_mem_Icc_eq_zero (n : ℕ) :
    srwLaw {ω | ω n ∉ Finset.Icc (-(n : ℤ)) (n : ℤ)} = 0 := by
  classical
  change srwLaw {ω | ω (Fin.last n).1 ∉ Finset.Icc (-(n : ℤ)) (n : ℤ)} = 0
  rw [srwLaw_prefix_event n (fun w ↦ w (Fin.last n) ∉ Finset.Icc (-(n : ℤ)) (n : ℤ))]
  have hempty : ({ε : Fin n → Bool |
      binaryWalkPos 0 ε (Fin.last n).1 ∉ Finset.Icc (-(n : ℤ)) (n : ℤ)} : Finset _) = ∅ := by
    ext ε
    simp only [mem_filter, mem_univ, true_and, Fin.val_last, Finset.mem_Icc, not_and_or, not_le,
      notMem_empty, iff_false]
    rw [binaryWalkPos_end]
    have hle : #{j : Fin n | ε j = true} ≤ n := by
      simpa using card_filter_le (univ : Finset (Fin n)) (fun j : Fin n ↦ ε j = true)
    omega
  rw [hempty]; simp

/-- If `z + n` is odd, `P(M_n = z) = 0`. -/
theorem srwLaw_real_eval_eq_zero_of_parity (n : ℕ) {z : ℤ} (h : (z + (n : ℤ)) % 2 ≠ 0) :
    srwLaw.real {ω | ω n = z} = 0 := by
  classical
  change srwLaw.real {ω | ω (Fin.last n).1 = z} = 0
  rw [srwLaw_real_prefix_event n (fun w ↦ w (Fin.last n) = z)]
  have hempty : ({ε : Fin n → Bool | binaryWalkPos 0 ε (Fin.last n).1 = z} : Finset _) = ∅ := by
    ext ε
    simp only [mem_filter, mem_univ, true_and, Fin.val_last, notMem_empty, iff_false]
    intro hend
    rw [binaryWalkPos_end] at hend
    exact h (by omega)
  rw [hempty]; simp

/-- Exact binomial formula for `P(M_n = 2u - n)` under `srwLaw`. -/
theorem srwLaw_real_eval_two_mul_sub (n u : ℕ) :
    srwLaw.real {ω | ω n = 2 * (u : ℤ) - (n : ℤ)} =
      (n.choose u : ℝ) * (1 / 2 : ℝ) ^ n := by
  by_cases hu : u ≤ n
  · rw [measureReal_def, srwLaw_def, Measure.markovChainLaw_setOf_apply_eq_comp,
      Measure.dirac_bind (Kernel.measurable _)]
    have hsing := integerWalk_pow_apply_singleton symmHalf n u 0
    simp only [zero_add, coe_symmHalf] at hsing
    rw [hsing, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, mul_assoc, ← pow_add,
      Nat.add_sub_of_le hu, ENNReal.toReal_ofReal (by positivity)]
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hu), Nat.cast_zero, zero_mul]
    exact srwLaw_real_eval_eq_zero_of_gt n (by rw [abs_of_pos (by omega)]; omega)

/-- Exact return probability at an even step `2m`: `P(M_{2m} = 0) = (2m).choose m * (1/2)^(2m)`. -/
theorem srwLaw_real_eval_zero_even (m : ℕ) :
    srwLaw.real {ω | ω (2 * m) = 0} = ((2 * m).choose m : ℝ) * (1 / 2 : ℝ) ^ (2 * m) := by
  have h := srwLaw_real_eval_two_mul_sub (2 * m) m
  have h0 : 2 * (m : ℤ) - ((2 * m : ℕ) : ℤ) = 0 := by push_cast; ring
  rwa [h0] at h

/-- At an even step `2m`, `P(M_{2m} = 1) = 0`. -/
theorem srwLaw_real_eval_one_even (m : ℕ) :
    srwLaw.real {ω | ω (2 * m) = 1} = 0 :=
  srwLaw_real_eval_eq_zero_of_parity (2 * m) (by omega)

/-- At an odd step `2m + 1`, `P(M_{2m+1} = 0) = 0`. -/
theorem srwLaw_real_eval_zero_odd (m : ℕ) :
    srwLaw.real {ω | ω (2 * m + 1) = 0} = 0 :=
  srwLaw_real_eval_eq_zero_of_parity (2 * m + 1) (by omega)

/-- At an odd step `2m + 1`, `P(M_{2m+1} = 1) = (2m + 1).choose m * (1/2)^(2m+1)`. -/
theorem srwLaw_real_eval_one_odd (m : ℕ) :
    srwLaw.real {ω | ω (2 * m + 1) = 1} =
      ((2 * m + 1).choose m : ℝ) * (1 / 2 : ℝ) ^ (2 * m + 1) := by
  have h := srwLaw_real_eval_two_mul_sub (2 * m + 1) (m + 1)
  have h1 : 2 * ((m + 1 : ℕ) : ℤ) - ((2 * m + 1 : ℕ) : ℤ) = 1 := by push_cast; ring
  have hsymm : (2 * m + 1).choose (m + 1) = (2 * m + 1).choose m := by
    rw [← Nat.choose_symm (by omega : m + 1 ≤ 2 * m + 1)]
    congr 1; omega
  rwa [h1, hsymm] at h

/-- Combined central binomial identity
`P(M_n = 0) + P(M_n = 1) = n.choose (n / 2) * (1 / 2) ^ n`. -/
theorem srwLaw_real_eval_zero_add_one (n : ℕ) :
    srwLaw.real {ω | ω n = 0} + srwLaw.real {ω | ω n = 1} =
      (n.choose (n / 2) : ℝ) * (1 / 2 : ℝ) ^ n := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rw [srwLaw_real_eval_zero_even, srwLaw_real_eval_one_even, add_zero,
      Nat.mul_div_right m two_pos]
  · rw [srwLaw_real_eval_zero_odd, srwLaw_real_eval_one_odd, zero_add,
      show (2 * m + 1) / 2 = m by omega]

/-- Joint reflection principle on `{T ≤ n}`: for every `k : ℕ`,
`P(T ≤ n, M_n = -k) = P(M_n = k + 2)`. -/
theorem srwLaw_real_srwFirstPos_le_inter_eval_neg (n k : ℕ) :
    srwLaw.real ({ω | srwFirstPos ω ≤ (n : WithTop ℕ)} ∩ {ω | ω n = -(k : ℤ)}) =
      srwLaw.real {ω | ω n = (k : ℤ) + 2} := by
  have hset : {ω : ℕ → ℤ | srwFirstPos ω ≤ (n : WithTop ℕ)} = {ω | ∃ m ≤ n, 1 ≤ ω m} := by
    ext ω; exact srwFirstPos_le_iff ω n
  rw [hset, srwLaw_def]
  have h := integerWalk_markovChainLaw_real_max_ge_inter_eq (p := symmHalf) coe_symmHalf
    (x := 0) (a := 1) (y := -(k : ℤ)) (by omega) (by omega) n
  have h2 : (2 : ℤ) * 1 - -(k : ℤ) = (k : ℤ) + 2 := by ring
  rwa [h2] at h

/-- Joint reflection identity on `{T > n}` (`-k` form):
`P(T > n, M_n = -k) = P(M_n = -k) - P(M_n = k + 2)`. -/
theorem srwLaw_real_srwFirstPos_gt_inter_eval_neg (n k : ℕ) :
    srwLaw.real ({ω | (n : WithTop ℕ) < srwFirstPos ω} ∩ {ω | ω n = -(k : ℤ)}) =
      srwLaw.real {ω | ω n = -(k : ℤ)} - srwLaw.real {ω | ω n = (k : ℤ) + 2} := by
  have hunion : {ω : ℕ → ℤ | ω n = -(k : ℤ)} =
      ({ω | srwFirstPos ω ≤ (n : WithTop ℕ)} ∩ {ω | ω n = -(k : ℤ)}) ∪
        ({ω | (n : WithTop ℕ) < srwFirstPos ω} ∩ {ω | ω n = -(k : ℤ)}) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff]
    exact ⟨fun h ↦ (le_or_gt (srwFirstPos ω) (n : WithTop ℕ)).imp (fun h1 ↦ ⟨h1, h⟩)
      (fun h2 ↦ ⟨h2, h⟩), fun h ↦ h.elim And.right And.right⟩
  have hdisj : Disjoint ({ω : ℕ → ℤ | srwFirstPos ω ≤ (n : WithTop ℕ)} ∩ {ω | ω n = -(k : ℤ)})
      ({ω | (n : WithTop ℕ) < srwFirstPos ω} ∩ {ω | ω n = -(k : ℤ)}) :=
    Set.disjoint_left.mpr fun ω h1 h2 ↦
      not_lt_of_ge (show srwFirstPos ω ≤ (n : WithTop ℕ) from h1.1) h2.1
  have hmeas : MeasurableSet
      ({ω : ℕ → ℤ | (n : WithTop ℕ) < srwFirstPos ω} ∩ {ω | ω n = -(k : ℤ)}) :=
    (measurableSet_srwFirstPos_gt n).inter (measurableSet_eval_eq n (-(k : ℤ)))
  have hadd : srwLaw.real {ω | ω n = -(k : ℤ)} =
      srwLaw.real ({ω | srwFirstPos ω ≤ (n : WithTop ℕ)} ∩ {ω | ω n = -(k : ℤ)}) +
        srwLaw.real ({ω | (n : WithTop ℕ) < srwFirstPos ω} ∩ {ω | ω n = -(k : ℤ)}) := by
    conv_lhs => rw [hunion]
    exact measureReal_union hdisj hmeas
  rw [srwLaw_real_srwFirstPos_le_inter_eval_neg] at hadd
  linarith

/-- Joint reflection identity on `{T > n}` (symmetric `+k` difference form):
`P(T > n, M_n = -k) = P(M_n = k) - P(M_n = k + 2)`. -/
theorem srwLaw_real_srwFirstPos_gt_inter_eval_neg_eq_sub (n k : ℕ) :
    srwLaw.real ({ω | (n : WithTop ℕ) < srwFirstPos ω} ∩ {ω | ω n = -(k : ℤ)}) =
      srwLaw.real {ω | ω n = (k : ℤ)} - srwLaw.real {ω | ω n = (k : ℤ) + 2} := by
  rw [srwLaw_real_srwFirstPos_gt_inter_eval_neg, srwLaw_real_eval_neg]

private lemma srwLaw_real_srwFirstPos_gt_inter_eval_neg_natCast (n k : ℕ) :
    srwLaw.real ({ω | (n : WithTop ℕ) < srwFirstPos ω} ∩ {ω | ω n = -(k : ℤ)}) =
      srwLaw.real {ω | ω n = (k : ℤ)} - srwLaw.real {ω | ω n = ((k + 2 : ℕ) : ℤ)} := by
  rw [srwLaw_real_srwFirstPos_gt_inter_eval_neg_eq_sub]
  push_cast; rfl

private lemma integrable_finset_sum_srwLaw {α : Type*} (s : Finset α) (f : α → (ℕ → ℤ) → ℝ)
    (hf : ∀ a ∈ s, Integrable (f a) srwLaw) :
    Integrable (fun ω ↦ ∑ a ∈ s, f a ω) srwLaw := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma integral_finset_sum_srwLaw {α : Type*} (s : Finset α) (f : α → (ℕ → ℤ) → ℝ)
    (hf : ∀ a ∈ s, Integrable (f a) srwLaw) :
    ∫ ω, (∑ a ∈ s, f a ω) ∂srwLaw = ∑ a ∈ s, ∫ ω, f a ω ∂srwLaw := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_srwLaw s f fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)),
      ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)]

/-- Master decomposition of expectations on `{T > n}` over terminal levels `M_n = -k`
(`0 ≤ k ≤ n`). -/
theorem integral_indicator_srwFirstPos_gt (n : ℕ) (g : ℤ → ℝ) :
    ∫ ω, {ω | (n : WithTop ℕ) < srwFirstPos ω}.indicator (fun ω ↦ g (ω n)) ω ∂srwLaw =
      ∑ k ∈ Finset.range (n + 1),
        g (-(k : ℤ)) *
          srwLaw.real ({ω | (n : WithTop ℕ) < srwFirstPos ω} ∩ {ω | ω n = -(k : ℤ)}) := by
  have hae : (fun ω : ℕ → ℤ ↦
        {ω | (n : WithTop ℕ) < srwFirstPos ω}.indicator (fun ω ↦ g (ω n)) ω) =ᵐ[srwLaw]
      fun ω ↦ ∑ k ∈ Finset.range (n + 1),
        ({ω | (n : WithTop ℕ) < srwFirstPos ω} ∩ {ω | ω n = -(k : ℤ)}).indicator
          (fun _ ↦ g (-(k : ℤ))) ω := by
    have hnull : ∀ᵐ ω ∂srwLaw, ω n ∈ Finset.Icc (-(n : ℤ)) (n : ℤ) := by
      rw [ae_iff]; exact srwLaw_not_mem_Icc_eq_zero n
    filter_upwards [hnull] with ω hω
    rcases Finset.mem_Icc.mp hω with ⟨hlo, _⟩
    by_cases hgt : (n : WithTop ℕ) < srwFirstPos ω
    · have hle0 : ω n ≤ 0 := (lt_srwFirstPos_iff ω n).mp hgt n le_rfl
      set k₀ : ℕ := (-ω n).toNat
      have hk₀_eq : ω n = -(k₀ : ℤ) := by omega
      have hk₀_mem : k₀ ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
      rw [Set.indicator_of_mem hgt, Finset.sum_eq_single k₀]
      · have hmem₀ : ω ∈ {ω : ℕ → ℤ | (n : WithTop ℕ) < srwFirstPos ω} ∩
            {ω | ω n = -(k₀ : ℤ)} := ⟨hgt, hk₀_eq⟩
        rw [Set.indicator_of_mem hmem₀, hk₀_eq]
      · intro k _ hne
        refine Set.indicator_of_notMem (fun (h : (n : WithTop ℕ) < srwFirstPos ω ∧
            ω n = -(k : ℤ)) ↦ hne ?_) _
        have hk_eq : ω n = -(k : ℤ) := h.2
        omega
      · intro hnot; exact absurd hk₀_mem hnot
    · rw [Set.indicator_of_notMem hgt, Finset.sum_eq_zero]
      intro k _
      exact Set.indicator_of_notMem (fun (h : (n : WithTop ℕ) < srwFirstPos ω ∧
        ω n = -(k : ℤ)) ↦ hgt h.1) _
  rw [integral_congr_ae hae, integral_finset_sum_srwLaw]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_indicator_const _
      ((measurableSet_srwFirstPos_gt n).inter (measurableSet_eval_eq n (-(k : ℤ)))),
      smul_eq_mul, mul_comm]
  · intro k _
    exact (integrable_const _).indicator
      ((measurableSet_srwFirstPos_gt n).inter (measurableSet_eval_eq n (-(k : ℤ))))

private lemma integral_srw_eval_eq_sum_Icc (n : ℕ) (g : ℤ → ℝ) :
    ∫ ω, g (ω n) ∂srwLaw =
      ∑ z ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), g z * srwLaw.real {ω | ω n = z} := by
  have hae : (fun ω : ℕ → ℤ ↦ g (ω n)) =ᵐ[srwLaw]
      fun ω ↦ ∑ z ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
        {ω | ω n = z}.indicator (fun _ ↦ g z) ω := by
    have hnull : ∀ᵐ ω ∂srwLaw, ω n ∈ Finset.Icc (-(n : ℤ)) (n : ℤ) := by
      rw [ae_iff]; exact srwLaw_not_mem_Icc_eq_zero n
    filter_upwards [hnull] with ω hω
    rw [Finset.sum_eq_single (ω n)]
    · have hmem : ω ∈ {w : ℕ → ℤ | w n = ω n} := rfl
      rw [Set.indicator_of_mem hmem]
    · intro z _ hne
      have hnot : ω ∉ {w : ℕ → ℤ | w n = z} := fun (h : ω n = z) ↦ hne h.symm
      exact Set.indicator_of_notMem hnot _
    · intro hnot; exact absurd hω hnot
  rw [integral_congr_ae hae, integral_finset_sum_srwLaw]
  · refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [integral_indicator_const _ (measurableSet_eval_eq n z), smul_eq_mul, mul_comm]
  · intro z _
    exact (integrable_const _).indicator (measurableSet_eval_eq n z)

private lemma sum_Icc_neg_to_nat_of_even (F : ℤ → ℝ) (hF : ∀ k : ℕ, F (-(k : ℤ)) = F (k : ℤ))
    (n : ℕ) :
    ∑ z ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), F z =
      2 * (∑ k ∈ Finset.range (n + 1), F (k : ℤ)) - F 0 := by
  induction n with
  | zero =>
    have h0 : Finset.Icc (-((0 : ℕ) : ℤ)) ((0 : ℕ) : ℤ) = {0} := rfl
    rw [h0]; simp; ring
  | succ n ih =>
    have hins : Finset.Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ) =
        insert (-((n + 1 : ℕ) : ℤ))
          (insert ((n + 1 : ℕ) : ℤ) (Finset.Icc (-(n : ℤ)) (n : ℤ))) := by
      ext z
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot1 : -((n + 1 : ℕ) : ℤ) ∉
        insert ((n + 1 : ℕ) : ℤ) (Finset.Icc (-(n : ℤ)) (n : ℤ)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hnot2 : ((n + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(n : ℤ)) (n : ℤ) := by
      simp only [Finset.mem_Icc]; omega
    rw [hins, Finset.sum_insert hnot1, Finset.sum_insert hnot2, ih, hF (n + 1),
      Finset.sum_range_succ _ (n + 1)]
    ring

private lemma two_mul_sum_srwLaw_real_eval_sub_zero (n : ℕ) :
    2 * (∑ k ∈ Finset.range (n + 1), srwLaw.real {ω | ω n = (k : ℤ)}) -
        srwLaw.real {ω | ω n = 0} = 1 := by
  have h1 : ∫ _ : ℕ → ℤ, (1 : ℝ) ∂srwLaw = 1 := by simp
  have h2 := integral_srw_eval_eq_sum_Icc n (fun _ ↦ (1 : ℝ))
  simp only [one_mul] at h2
  rw [sum_Icc_neg_to_nat_of_even (fun z ↦ srwLaw.real {ω | ω n = z})
    (fun k ↦ srwLaw_real_eval_neg n (k : ℤ)) n] at h2
  linarith

private lemma sum_range_sub_add_two (f : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (f k - f (k + 2)) =
      f 0 + f 1 - f (n + 1) - f (n + 2) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

private lemma sum_range_mul_sub_add_two (f : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (k : ℝ) * (f k - f (k + 2)) =
      2 * (∑ k ∈ Finset.range (n + 1), f k) - 2 * f 0 - f 1 -
        ((n : ℝ) - 1) * f (n + 1) - (n : ℝ) * f (n + 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ _ (n + 1), ih, Finset.sum_range_succ f (n + 1)]
    push_cast; ring

private lemma sum_range_sq_mul_sub_add_two (f : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (k : ℝ) ^ 2 * (f k - f (k + 2)) =
      4 * (∑ k ∈ Finset.range (n + 1), (k : ℝ) * f k) -
        4 * (∑ k ∈ Finset.range (n + 1), f k) + 4 * f 0 + f 1 -
        ((n : ℝ) - 1) ^ 2 * f (n + 1) - (n : ℝ) ^ 2 * f (n + 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ _ (n + 1), ih, Finset.sum_range_succ _ (n + 1),
      Finset.sum_range_succ _ (n + 1)]
    push_cast; ring

/-- Survival probability identity: `P(T > n) = P(M_n = 0) + P(M_n = 1)`. -/
theorem srwLaw_real_srwFirstPos_gt_eq_add (n : ℕ) :
    srwLaw.real {ω | (n : WithTop ℕ) < srwFirstPos ω} =
      srwLaw.real {ω | ω n = 0} + srwLaw.real {ω | ω n = 1} := by
  have hint := integral_indicator_srwFirstPos_gt n (fun _ ↦ (1 : ℝ))
  rw [integral_indicator_const _ (measurableSet_srwFirstPos_gt n), smul_eq_mul, mul_one] at hint
  simp_rw [one_mul, srwLaw_real_srwFirstPos_gt_inter_eval_neg_natCast] at hint
  rw [hint, sum_range_sub_add_two (fun k : ℕ ↦ srwLaw.real {ω | ω n = (k : ℤ)}) n,
    srwLaw_real_eval_eq_zero_of_gt n (z := ((n + 1 : ℕ) : ℤ)) (by rw [abs_of_nonneg] <;> omega),
    srwLaw_real_eval_eq_zero_of_gt n (z := ((n + 2 : ℕ) : ℤ)) (by rw [abs_of_nonneg] <;> omega)]
  simp

/-- Closed-form survival probability: `P(T > n) = n.choose (n / 2) * (1 / 2) ^ n`. -/
theorem srwLaw_real_srwFirstPos_gt_eq_choose (n : ℕ) :
    srwLaw.real {ω | (n : WithTop ℕ) < srwFirstPos ω} =
      (n.choose (n / 2) : ℝ) * (1 / 2 : ℝ) ^ n := by
  rw [srwLaw_real_srwFirstPos_gt_eq_add, srwLaw_real_eval_zero_add_one]

/-- Complement identity `P(T ≤ n) = 1 - P(T > n)`. -/
theorem srwLaw_real_srwFirstPos_le_eq_one_sub (n : ℕ) :
    srwLaw.real {ω | srwFirstPos ω ≤ (n : WithTop ℕ)} =
      1 - srwLaw.real {ω | (n : WithTop ℕ) < srwFirstPos ω} := by
  have hunion : (Set.univ : Set (ℕ → ℤ)) =
      {ω | srwFirstPos ω ≤ (n : WithTop ℕ)} ∪ {ω | (n : WithTop ℕ) < srwFirstPos ω} := by
    ext ω; simp [le_or_gt]
  have hdisj : Disjoint {ω : ℕ → ℤ | srwFirstPos ω ≤ (n : WithTop ℕ)}
      {ω | (n : WithTop ℕ) < srwFirstPos ω} :=
    Set.disjoint_left.mpr fun ω h1 h2 ↦
      not_lt_of_ge (show srwFirstPos ω ≤ (n : WithTop ℕ) from h1) h2
  have h1 : (1 : ℝ) = srwLaw.real {ω | srwFirstPos ω ≤ (n : WithTop ℕ)} +
      srwLaw.real {ω | (n : WithTop ℕ) < srwFirstPos ω} := by
    rw [← probReal_univ (μ := srwLaw), hunion,
      measureReal_union hdisj (measurableSet_srwFirstPos_gt n)]
  linarith

/-- Exact first moment on `{T > n}`: `E[M_n I(T > n)] = -P(T ≤ n) = -(1 - P(T > n))`. -/
theorem integral_srw_indicator_srwFirstPos_gt (n : ℕ) :
    ∫ ω, {ω | (n : WithTop ℕ) < srwFirstPos ω}.indicator (fun ω ↦ (ω n : ℝ)) ω ∂srwLaw =
      -srwLaw.real {ω | srwFirstPos ω ≤ (n : WithTop ℕ)} := by
  rw [integral_indicator_srwFirstPos_gt n (fun z ↦ (z : ℝ))]
  have hneg : ∑ k ∈ Finset.range (n + 1),
        ((-(k : ℤ) : ℤ) : ℝ) *
          srwLaw.real ({ω | (n : WithTop ℕ) < srwFirstPos ω} ∩ {ω | ω n = -(k : ℤ)}) =
      -∑ k ∈ Finset.range (n + 1), (k : ℝ) *
        (srwLaw.real {ω | ω n = (k : ℤ)} - srwLaw.real {ω | ω n = ((k + 2 : ℕ) : ℤ)}) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [srwLaw_real_srwFirstPos_gt_inter_eval_neg_natCast]
    push_cast; ring
  rw [hneg, sum_range_mul_sub_add_two (fun k : ℕ ↦ srwLaw.real {ω | ω n = (k : ℤ)}) n,
    srwLaw_real_eval_eq_zero_of_gt n (z := ((n + 1 : ℕ) : ℤ)) (by rw [abs_of_nonneg] <;> omega),
    srwLaw_real_eval_eq_zero_of_gt n (z := ((n + 2 : ℕ) : ℤ)) (by rw [abs_of_nonneg] <;> omega)]
  have htot := two_mul_sum_srwLaw_real_eval_sub_zero n
  have hsurv := srwLaw_real_srwFirstPos_gt_eq_add n
  have hle := srwLaw_real_srwFirstPos_le_eq_one_sub n
  simp only [Nat.cast_zero, Nat.cast_one, mul_zero, sub_zero] at *
  linarith

private lemma sum_positive_binom_telescope (n : ℕ) :
    ∑ u ∈ Finset.range (n + 1),
        (if n < 2 * u then (2 * (u : ℝ) - (n : ℝ)) * (n.choose u : ℝ) else 0) =
      ((n - n / 2 : ℕ) : ℝ) * (n.choose (n / 2) : ℝ) := by
  let F (u : ℕ) : ℝ := if n < 2 * u then (u : ℝ) * (n.choose u : ℝ) else 0
  have hF0 : F 0 = 0 := by simp [F]
  have hFn1 : F (n + 1) = 0 := by simp [F]
  have htel : ∑ u ∈ Finset.range (n + 1), (F u - F (u + 1)) = 0 := by
    rw [Finset.sum_range_sub' F (n + 1), hF0, hFn1, sub_self]
  have hterm : ∀ u ∈ Finset.range (n + 1),
      F u - F (u + 1) =
        (if n < 2 * u then (2 * (u : ℝ) - (n : ℝ)) * (n.choose u : ℝ) else 0) -
          (if u = n / 2 then ((n - n / 2 : ℕ) : ℝ) * (n.choose (n / 2) : ℝ) else 0) := by
    intro u hu
    have hun : u ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
    have habs : ((u + 1 : ℕ) : ℝ) * (n.choose (u + 1) : ℝ) =
        ((n - u : ℕ) : ℝ) * (n.choose u : ℝ) := by
      have h := congrArg (Nat.cast (R := ℝ)) (Nat.choose_succ_right_eq n u)
      push_cast at h ⊢; linarith
    dsimp only [F]
    rcases lt_trichotomy u (n / 2) with hlt | rfl | hgt
    · have h1 : ¬ n < 2 * u := by omega
      have h2 : ¬ n < 2 * (u + 1) := by omega
      have h3 : u ≠ n / 2 := hlt.ne
      simp [h1, h2, h3]
    · have h1 : ¬ n < 2 * (n / 2) := by omega
      have h2 : n < 2 * (n / 2 + 1) := by omega
      simp only [h1, h2, ↓reduceIte, zero_sub, neg_inj]
      exact habs
    · have h1 : n < 2 * u := by omega
      have h2 : n < 2 * (u + 1) := by omega
      have h3 : u ≠ n / 2 := hgt.ne'
      simp only [h1, h2, h3, ↓reduceIte, sub_zero]
      rw [habs, Nat.cast_sub hun]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib,
    Finset.sum_ite_eq' (Finset.range (n + 1)) (n / 2)
      (fun _ ↦ ((n - n / 2 : ℕ) : ℝ) * (n.choose (n / 2) : ℝ))] at htel
  have hmem : n / 2 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
  simp only [hmem, ↓reduceIte] at htel
  linarith

private lemma sum_mul_srwLaw_real_eval (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (k : ℝ) * srwLaw.real {ω | ω n = (k : ℤ)} =
      ((n - n / 2 : ℕ) : ℝ) * srwLaw.real {ω | (n : WithTop ℕ) < srwFirstPos ω} := by
  rw [srwLaw_real_srwFirstPos_gt_eq_choose, ← mul_assoc,
    ← sum_positive_binom_telescope n, Finset.sum_mul]
  let S₁ : Finset ℕ :=
    (Finset.range (n + 1)).filter fun k ↦ k ≠ 0 ∧ ((k : ℤ) + (n : ℤ)) % 2 = 0
  let S₂ : Finset ℕ := (Finset.range (n + 1)).filter fun u ↦ n < 2 * u
  have h1 : ∑ k ∈ Finset.range (n + 1), (k : ℝ) * srwLaw.real {ω | ω n = (k : ℤ)} =
      ∑ k ∈ S₁, (k : ℝ) * srwLaw.real {ω | ω n = (k : ℤ)} := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs with h
    · rfl
    · push Not at h
      by_cases hk0 : k = 0
      · simp [hk0]
      · rw [srwLaw_real_eval_eq_zero_of_parity n (h hk0), mul_zero]
  have h2 : ∑ u ∈ Finset.range (n + 1),
        (if n < 2 * u then (2 * (u : ℝ) - (n : ℝ)) * (n.choose u : ℝ) else 0) * (1 / 2 : ℝ) ^ n =
      ∑ u ∈ S₂, (2 * (u : ℝ) - (n : ℝ)) * ((n.choose u : ℝ) * (1 / 2 : ℝ) ^ n) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    split_ifs <;> ring
  rw [h1, h2]
  refine Finset.sum_bij (fun k _ ↦ (k + n) / 2) ?_ ?_ ?_ ?_
  · intro k hk
    rcases Finset.mem_filter.mp hk with ⟨hkr, hk0, hpar⟩
    have hkn : k < n + 1 := Finset.mem_range.mp hkr
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩
  · intro k₁ hk₁ k₂ hk₂ heq
    rcases Finset.mem_filter.mp hk₁ with ⟨_, _, hp₁⟩
    rcases Finset.mem_filter.mp hk₂ with ⟨_, _, hp₂⟩
    omega
  · intro u hu
    rcases Finset.mem_filter.mp hu with ⟨hur, hnu⟩
    have hun : u < n + 1 := Finset.mem_range.mp hur
    refine ⟨2 * u - n, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, by omega⟩,
      by omega⟩
  · intro k hk
    rcases Finset.mem_filter.mp hk with ⟨hkr, _, hpar⟩
    have hkn : k < n + 1 := Finset.mem_range.mp hkr
    have hu_eq : 2 * (((k + n) / 2 : ℕ) : ℤ) - (n : ℤ) = (k : ℤ) := by omega
    have hu_real : 2 * (((k + n) / 2 : ℕ) : ℝ) - (n : ℝ) = (k : ℝ) := by
      exact_mod_cast hu_eq
    rw [← srwLaw_real_eval_two_mul_sub n ((k + n) / 2), hu_eq, hu_real]

/-- Exact first absolute moment formula: `E[|M_n|] = 2 * (n - n / 2) * P(T > n)`. -/
theorem integral_abs_srw_eval (n : ℕ) :
    ∫ ω, |(ω n : ℝ)| ∂srwLaw =
      2 * ((n - n / 2 : ℕ) : ℝ) * srwLaw.real {ω | (n : WithTop ℕ) < srwFirstPos ω} := by
  rw [integral_srw_eval_eq_sum_Icc n (fun z ↦ |(z : ℝ)|),
    sum_Icc_neg_to_nat_of_even (fun z ↦ |(z : ℝ)| * srwLaw.real {ω | ω n = z})
      (fun k ↦ by rw [Int.cast_neg, abs_neg, srwLaw_real_eval_neg]) n]
  have hsum : ∑ k ∈ Finset.range (n + 1), |((k : ℤ) : ℝ)| * srwLaw.real {ω | ω n = (k : ℤ)} =
      ∑ k ∈ Finset.range (n + 1), (k : ℝ) * srwLaw.real {ω | ω n = (k : ℤ)} := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg k)]
  rw [hsum, sum_mul_srwLaw_real_eval]
  simp [mul_assoc]

/-- Exact first absolute moment at an even horizon `n = 2m`: `E[|M_{2m}|] = 2m P(T > 2m)`. -/
theorem integral_abs_srw_eval_even (m : ℕ) :
    ∫ ω, |(ω (2 * m) : ℝ)| ∂srwLaw =
      2 * (m : ℝ) * srwLaw.real {ω | ((2 * m : ℕ) : WithTop ℕ) < srwFirstPos ω} := by
  rw [integral_abs_srw_eval (2 * m), show 2 * m - 2 * m / 2 = m by omega]

/-- Exact first absolute moment at an odd horizon `n = 2m - 1` (`1 ≤ m`):
`E[|M_{2m-1}|] = 2m P(T > 2m - 1)`. -/
theorem integral_abs_srw_eval_odd {m : ℕ} (hm : 1 ≤ m) :
    ∫ ω, |(ω (2 * m - 1) : ℝ)| ∂srwLaw =
      2 * (m : ℝ) * srwLaw.real {ω | ((2 * m - 1 : ℕ) : WithTop ℕ) < srwFirstPos ω} := by
  rw [integral_abs_srw_eval (2 * m - 1), show 2 * m - 1 - (2 * m - 1) / 2 = m by omega]

/-- General decomposition of the second moment on `{T > n}`:
`E[M_n^2 I(T > n)] = 2 E[|M_n|] - 2 P(T ≤ n) - P(M_n = 1)`. -/
theorem integral_sq_srw_indicator_srwFirstPos_gt_eq (n : ℕ) :
    ∫ ω, {ω | (n : WithTop ℕ) < srwFirstPos ω}.indicator (fun ω ↦ (ω n : ℝ) ^ 2) ω ∂srwLaw =
      2 * (∫ ω, |(ω n : ℝ)| ∂srwLaw) -
        2 * srwLaw.real {ω | srwFirstPos ω ≤ (n : WithTop ℕ)} -
        srwLaw.real {ω | ω n = 1} := by
  rw [integral_indicator_srwFirstPos_gt n (fun z ↦ (z : ℝ) ^ 2)]
  have hsq : ∑ k ∈ Finset.range (n + 1),
        ((-(k : ℤ) : ℤ) : ℝ) ^ 2 *
          srwLaw.real ({ω | (n : WithTop ℕ) < srwFirstPos ω} ∩ {ω | ω n = -(k : ℤ)}) =
      ∑ k ∈ Finset.range (n + 1), (k : ℝ) ^ 2 *
        (srwLaw.real {ω | ω n = (k : ℤ)} - srwLaw.real {ω | ω n = ((k + 2 : ℕ) : ℤ)}) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [srwLaw_real_srwFirstPos_gt_inter_eval_neg_natCast]
    push_cast; ring
  rw [hsq, sum_range_sq_mul_sub_add_two (fun k : ℕ ↦ srwLaw.real {ω | ω n = (k : ℤ)}) n,
    srwLaw_real_eval_eq_zero_of_gt n (z := ((n + 1 : ℕ) : ℤ)) (by rw [abs_of_nonneg] <;> omega),
    srwLaw_real_eval_eq_zero_of_gt n (z := ((n + 2 : ℕ) : ℤ)) (by rw [abs_of_nonneg] <;> omega)]
  have htot := two_mul_sum_srwLaw_real_eval_sub_zero n
  have hsurv := srwLaw_real_srwFirstPos_gt_eq_add n
  have hle := srwLaw_real_srwFirstPos_le_eq_one_sub n
  have habs := integral_abs_srw_eval n
  have hmul := sum_mul_srwLaw_real_eval n
  simp only [Nat.cast_zero, Nat.cast_one, mul_zero, sub_zero] at *
  linarith

/-- Closed-form second moment on `{T > 2m}` at even horizon `n = 2m`:
`E[M_{2m}^2 I(T > 2m)] = (4m + 2) P(T > 2m) - 2 = (2(2m) + 2) P(T > 2m) - 2`. -/
theorem integral_sq_srw_indicator_srwFirstPos_gt_even (m : ℕ) :
    ∫ ω, {ω | ((2 * m : ℕ) : WithTop ℕ) < srwFirstPos ω}.indicator
        (fun ω ↦ (ω (2 * m) : ℝ) ^ 2) ω ∂srwLaw =
      (4 * (m : ℝ) + 2) * srwLaw.real {ω | ((2 * m : ℕ) : WithTop ℕ) < srwFirstPos ω} - 2 := by
  rw [integral_sq_srw_indicator_srwFirstPos_gt_eq (2 * m), integral_abs_srw_eval_even m,
    srwLaw_real_srwFirstPos_le_eq_one_sub (2 * m), srwLaw_real_eval_one_even m]
  ring

/-- Closed-form second moment on `{T > 2m - 1}` at odd horizon `n = 2m - 1` (`1 ≤ m`):
`E[M_{2m-1}^2 I(T > 2m - 1)] = (4m + 1) P(T > 2m - 1) - 2 = (2(2m - 1) + 3) P(T > 2m - 1) - 2`. -/
theorem integral_sq_srw_indicator_srwFirstPos_gt_odd {m : ℕ} (hm : 1 ≤ m) :
    ∫ ω, {ω | ((2 * m - 1 : ℕ) : WithTop ℕ) < srwFirstPos ω}.indicator
        (fun ω ↦ (ω (2 * m - 1) : ℝ) ^ 2) ω ∂srwLaw =
      (4 * (m : ℝ) + 1) *
        srwLaw.real {ω | ((2 * m - 1 : ℕ) : WithTop ℕ) < srwFirstPos ω} - 2 := by
  have hm' : 2 * m - 1 = 2 * (m - 1) + 1 := by omega
  have hp0 : srwLaw.real {ω | ω (2 * m - 1) = 0} = 0 := by
    rw [hm']; exact srwLaw_real_eval_zero_odd (m - 1)
  have hp1 : srwLaw.real {ω | ω (2 * m - 1) = 1} =
      srwLaw.real {ω | ((2 * m - 1 : ℕ) : WithTop ℕ) < srwFirstPos ω} := by
    rw [srwLaw_real_srwFirstPos_gt_eq_add (2 * m - 1), hp0, zero_add]
  rw [integral_sq_srw_indicator_srwFirstPos_gt_eq (2 * m - 1), integral_abs_srw_eval_odd hm,
    srwLaw_real_srwFirstPos_le_eq_one_sub (2 * m - 1), hp1]
  ring

/-- Alternative `(2n + 3) P(T > n) - 2` form of the odd-horizon second moment for `n = 2m - 1`
(`1 ≤ m`). -/
theorem integral_sq_srw_indicator_srwFirstPos_gt_odd' {m : ℕ} (hm : 1 ≤ m) :
    ∫ ω, {ω | ((2 * m - 1 : ℕ) : WithTop ℕ) < srwFirstPos ω}.indicator
        (fun ω ↦ (ω (2 * m - 1) : ℝ) ^ 2) ω ∂srwLaw =
      (2 * ((2 * m - 1 : ℕ) : ℝ) + 3) *
        srwLaw.real {ω | ((2 * m - 1 : ℕ) : WithTop ℕ) < srwFirstPos ω} - 2 := by
  rw [integral_sq_srw_indicator_srwFirstPos_gt_odd hm, Nat.cast_sub (by omega : 1 ≤ 2 * m)]
  push_cast; ring

/-- Unified exact second-moment sandwich valid for every `n : ℕ`:
`(2n + 2) P(T > n) - 2 ≤ E[M_n^2 I(T > n)] ≤ (2n + 3) P(T > n) - 2`. -/
theorem integral_sq_srw_indicator_srwFirstPos_gt_bounds (n : ℕ) :
    (2 * (n : ℝ) + 2) * srwLaw.real {ω | (n : WithTop ℕ) < srwFirstPos ω} - 2 ≤
        ∫ ω, {ω | (n : WithTop ℕ) < srwFirstPos ω}.indicator (fun ω ↦ (ω n : ℝ) ^ 2) ω ∂srwLaw ∧
      ∫ ω, {ω | (n : WithTop ℕ) < srwFirstPos ω}.indicator (fun ω ↦ (ω n : ℝ) ^ 2) ω ∂srwLaw ≤
        (2 * (n : ℝ) + 3) * srwLaw.real {ω | (n : WithTop ℕ) < srwFirstPos ω} - 2 := by
  have hnn : 0 ≤ srwLaw.real {ω | (n : WithTop ℕ) < srwFirstPos ω} := measureReal_nonneg
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rw [integral_sq_srw_indicator_srwFirstPos_gt_even m]
    have hcast : 2 * ((2 * m : ℕ) : ℝ) = 4 * (m : ℝ) := by push_cast; ring
    rw [hcast]
    exact ⟨le_rfl, by linarith⟩
  · have h := integral_sq_srw_indicator_srwFirstPos_gt_odd' (m := m + 1) (by omega)
    rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega] at h
    rw [h]
    exact ⟨by linarith, le_rfl⟩

/-! ### 3. Sharp asymptotic limits for the simple symmetric random walk -/

private lemma srwFirstPos_gt_even_eq_stirling {m : ℕ} (hm : m ≠ 0) :
    √(π * (m : ℝ)) * srwLaw.real {ω | ((2 * m : ℕ) : WithTop ℕ) < srwFirstPos ω} =
      √π * Stirling.stirlingSeq (2 * m) / (Stirling.stirlingSeq m) ^ 2 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
  rw [srwLaw_real_srwFirstPos_gt_eq_choose (2 * m), Nat.mul_div_right m two_pos]
  have hcb : ((2 * m).choose m : ℝ) = ((2 * m).factorial : ℝ) / ((m.factorial : ℝ) ^ 2) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
    rw [show 2 * m - m = m by omega] at hnat
    have hreal : ((2 * m).choose m : ℝ) * (m.factorial : ℝ) * (m.factorial : ℝ) =
        ((2 * m).factorial : ℝ) := by
      simpa only [Nat.cast_mul] using congrArg (Nat.cast (R := ℝ)) hnat
    have hfac_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    field_simp [hfac_ne]; linarith
  dsimp only [Stirling.stirlingSeq]
  rw [hcb, Nat.cast_mul, Nat.cast_ofNat]
  have h2pow : (1 / 2 : ℝ) ^ (2 * m) = ((4 : ℝ) ^ m)⁻¹ := by
    rw [pow_mul, show (1 / 2 : ℝ) ^ 2 = (4 : ℝ)⁻¹ by norm_num, inv_pow]
  have h4m : (4 : ℝ) ^ m = (2 : ℝ) ^ (2 * m) := by rw [pow_mul]; norm_num
  have h2m_pow : ((2 * (m : ℝ)) / Real.exp 1) ^ (2 * m) =
      (4 : ℝ) ^ m * ((m : ℝ) / Real.exp 1) ^ (2 * m) := by
    rw [mul_div_assoc, mul_pow, ← h4m]
  have hm_pow2 : ((m : ℝ) / Real.exp 1) ^ (2 * m) = (((m : ℝ) / Real.exp 1) ^ m) ^ 2 := by
    rw [← pow_mul, mul_comm]
  have hsqrt4 : √(2 * (2 * (m : ℝ))) = 2 * √(m : ℝ) := by
    rw [show 2 * (2 * (m : ℝ)) = 4 * (m : ℝ) by ring, Real.sqrt_mul (by norm_num),
      show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
  have hsqrt2_sq : (√(2 * (m : ℝ))) ^ 2 = 2 * (m : ℝ) := Real.sq_sqrt (by positivity)
  have hden_sq : ((m.factorial : ℝ) / (√(2 * (m : ℝ)) * ((m : ℝ) / Real.exp 1) ^ m)) ^ 2 =
      (m.factorial : ℝ) ^ 2 / (2 * (m : ℝ) * (((m : ℝ) / Real.exp 1) ^ m) ^ 2) := by
    rw [div_pow, mul_pow, hsqrt2_sq]
  rw [h2pow, h2m_pow, hm_pow2, hsqrt4, Real.sqrt_mul Real.pi_pos.le, hden_sq]
  have hfac_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hpow_ne : ((m : ℝ) / Real.exp 1) ^ m ≠ 0 := by positivity
  have h4_ne : (4 : ℝ) ^ m ≠ 0 := by positivity
  have hsqm_ne : √(m : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hm_pos).ne'
  have hsqm_sq : √(m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt hm_pos.le
  field_simp [hfac_ne, hpow_ne, h4_ne, hsqm_ne, hm_pos.ne']
  rw [hsqm_sq]

private lemma tendsto_sqrt_pi_mul_srwFirstPos_gt_even :
    Tendsto (fun m : ℕ ↦
      √(π * (m : ℝ)) * srwLaw.real {ω | ((2 * m : ℕ) : WithTop ℕ) < srwFirstPos ω})
      atTop (𝓝 1) := by
  have hlim : Tendsto (fun m : ℕ ↦
      √π * Stirling.stirlingSeq (2 * m) / (Stirling.stirlingSeq m) ^ 2) atTop (𝓝 1) := by
    have h2m : Tendsto (fun m : ℕ ↦ Stirling.stirlingSeq (2 * m)) atTop (𝓝 (√π)) :=
      Stirling.tendsto_stirlingSeq_sqrt_pi.comp (tendsto_id.const_mul_atTop' two_pos)
    have hnum : Tendsto (fun m : ℕ ↦ √π * Stirling.stirlingSeq (2 * m)) atTop (𝓝 (√π * √π)) :=
      tendsto_const_nhds.mul h2m
    have hden := Stirling.tendsto_stirlingSeq_sqrt_pi.pow 2
    have hne : (√π) ^ 2 ≠ 0 := pow_ne_zero 2 (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hdiv := hnum.div hden hne
    rwa [show √π * √π / (√π) ^ 2 = 1 by rw [← sq, div_self hne]] at hdiv
  refine hlim.congr' (eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩)
  exact (srwFirstPos_gt_even_eq_stirling (by omega)).symm

private lemma srwFirstPos_gt_odd_eq_even (m : ℕ) :
    srwLaw.real {ω | ((2 * m + 1 : ℕ) : WithTop ℕ) < srwFirstPos ω} =
      ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) *
        srwLaw.real {ω | ((2 * m : ℕ) : WithTop ℕ) < srwFirstPos ω} := by
  rw [srwLaw_real_srwFirstPos_gt_eq_choose (2 * m + 1),
    srwLaw_real_srwFirstPos_gt_eq_choose (2 * m),
    show (2 * m + 1) / 2 = m by omega, Nat.mul_div_right m two_pos]
  have hsymm : (2 * m + 1).choose m = (2 * m + 1).choose (m + 1) := by
    rw [← Nat.choose_symm (by omega : m + 1 ≤ 2 * m + 1)]; congr 1; omega
  have habs := congrArg (Nat.cast (R := ℝ)) (Nat.add_one_mul_choose_eq (2 * m) m)
  rw [← hsymm] at habs
  push_cast at habs
  rw [pow_succ]
  have hne : (2 * (m : ℝ) + 2) ≠ 0 := by positivity
  field_simp [hne]; linarith

private lemma tendsto_atTop_of_even_of_odd {u : ℕ → ℝ} {L : ℝ}
    (heven : Tendsto (fun m : ℕ ↦ u (2 * m)) atTop (𝓝 L))
    (hodd : Tendsto (fun m : ℕ ↦ u (2 * m + 1)) atTop (𝓝 L)) :
    Tendsto u atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop] at heven hodd ⊢
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := heven ε hε
  obtain ⟨N₁, hN₁⟩ := hodd ε hε
  refine ⟨2 * max N₀ N₁ + 1, fun n hn ↦ ?_⟩
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · exact hN₀ m ((le_max_left N₀ N₁).trans (by omega))
  · exact hN₁ m ((le_max_right N₀ N₁).trans (by omega))

/-- Tail-probability asymptotic for the simple symmetric random walk:
$\lim_{n\to\infty} \sqrt{n} P(T > n) = \sqrt{2 / \pi}$. -/
theorem tendsto_sqrt_mul_srwFirstPos_gt :
    Tendsto (fun n : ℕ ↦ √(n : ℝ) * srwLaw.real {ω | (n : WithTop ℕ) < srwFirstPos ω})
      atTop (𝓝 (√(2 / π))) := by
  have heven : Tendsto (fun m : ℕ ↦
      √((2 * m : ℕ) : ℝ) * srwLaw.real {ω | ((2 * m : ℕ) : WithTop ℕ) < srwFirstPos ω})
      atTop (𝓝 (√(2 / π))) := by
    have hmul : Tendsto (fun m : ℕ ↦
        √(2 / π) * (√(π * (m : ℝ)) *
          srwLaw.real {ω | ((2 * m : ℕ) : WithTop ℕ) < srwFirstPos ω}))
        atTop (𝓝 (√(2 / π) * 1)) :=
      tendsto_const_nhds.mul tendsto_sqrt_pi_mul_srwFirstPos_gt_even
    rw [mul_one] at hmul
    refine hmul.congr fun m ↦ ?_
    have hsq : √(2 / π) * √(π * (m : ℝ)) = √((2 * m : ℕ) : ℝ) := by
      rw [← Real.sqrt_mul (by positivity), Nat.cast_mul, Nat.cast_ofNat, ← mul_assoc,
        div_mul_cancel₀ _ Real.pi_pos.ne']
    rw [← mul_assoc, hsq]
  refine tendsto_atTop_of_even_of_odd heven ?_
  have hinv : Tendsto (fun m : ℕ ↦ (1 : ℝ) / (m : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat 1
  have h1 : Tendsto (fun m : ℕ ↦ (1 : ℝ) + (1 / 2 : ℝ) * ((1 : ℝ) / (m : ℝ)))
      atTop (𝓝 (1 + (1 / 2 : ℝ) * 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)
  rw [mul_zero, add_zero] at h1
  have h2 : Tendsto (fun m : ℕ ↦ (1 : ℝ) + (1 : ℝ) / (m : ℝ)) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add hinv
  rw [add_zero] at h2
  have hfac : Tendsto (fun m : ℕ ↦
      √((1 : ℝ) + (1 / 2 : ℝ) * ((1 : ℝ) / (m : ℝ))) *
        (((1 : ℝ) + (1 / 2 : ℝ) * ((1 : ℝ) / (m : ℝ))) / ((1 : ℝ) + (1 : ℝ) / (m : ℝ))))
      atTop (𝓝 (√1 * (1 / 1))) :=
    h1.sqrt.mul (h1.div h2 one_ne_zero)
  rw [Real.sqrt_one, div_one, mul_one] at hfac
  have hprod := hfac.mul heven
  rw [one_mul] at hprod
  refine hprod.congr' (eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩)
  dsimp only
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hsq : √((1 : ℝ) + (1 / 2 : ℝ) * ((1 : ℝ) / (m : ℝ))) * √((2 * m : ℕ) : ℝ) =
      √((2 * m + 1 : ℕ) : ℝ) := by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    push_cast
    field_simp [hm_pos.ne']
  have hrat :
      ((1 : ℝ) + (1 / 2 : ℝ) * ((1 : ℝ) / (m : ℝ))) / ((1 : ℝ) + (1 : ℝ) / (m : ℝ)) =
        (2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2) := by
    have hden : (2 * (m : ℝ) + 2) ≠ 0 := by positivity
    have hden' : (1 : ℝ) + (1 : ℝ) / (m : ℝ) ≠ 0 := by positivity
    field_simp [hm_pos.ne', hden, hden']
  rw [srwFirstPos_gt_odd_eq_even m, ← hsq, ← hrat]
  ring

/-- Survival probability vanishes as $n \to \infty$: $\lim_{n\to\infty} P(T > n) = 0$. -/
theorem tendsto_srwFirstPos_gt_zero :
    Tendsto (fun n : ℕ ↦ srwLaw.real {ω | (n : WithTop ℕ) < srwFirstPos ω}) atTop (𝓝 0) := by
  have hinv : Tendsto (fun n : ℕ ↦ (√(n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hprod := hinv.mul tendsto_sqrt_mul_srwFirstPos_gt
  rw [zero_mul] at hprod
  refine hprod.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  have hne : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
  exact inv_mul_cancel_left₀ hne _

/-- The first positive crossing time `srwFirstPos` is almost surely finite under `srwLaw`. -/
theorem ae_srwFirstPos_lt_top : ∀ᵐ ω ∂srwLaw, srwFirstPos ω < ⊤ := by
  rw [ae_iff]
  have hset : {ω : ℕ → ℤ | ¬ srwFirstPos ω < ⊤} =
      ⋂ n : ℕ, {ω | (n : WithTop ℕ) < srwFirstPos ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, not_lt, top_le_iff, Set.mem_iInter]
    constructor
    · intro htop n
      rw [htop]
      exact WithTop.coe_lt_top n
    · intro hall
      cases h : srwFirstPos ω with
      | top => rfl
      | coe m =>
        have hm := hall m
        rw [h] at hm
        exact absurd hm (lt_irrefl _)
  have hreal_le : srwLaw.real {ω | ¬ srwFirstPos ω < ⊤} ≤ 0 := by
    refine ge_of_tendsto tendsto_srwFirstPos_gt_zero (Filter.Eventually.of_forall fun n ↦ ?_)
    rw [hset]
    exact measureReal_mono (Set.iInter_subset _ n)
  have hreal_eq : srwLaw.real {ω | ¬ srwFirstPos ω < ⊤} = 0 :=
    le_antisymm hreal_le measureReal_nonneg
  rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hreal_eq
  exact hreal_eq.resolve_right (measure_ne_top srwLaw _)

/-- Under `srwLaw`, trajectories almost surely start at `0` and take steps of size at most `1`. -/
theorem ae_srwLaw_start_zero_and_unit_step :
    ∀ᵐ ω ∂srwLaw, ω 0 = 0 ∧ ∀ k : ℕ, |ω (k + 1) - ω k| ≤ 1 := by
  refine Filter.Eventually.and ?_ (ae_all_iff.mpr fun k ↦ ?_)
  · rw [ae_iff]
    classical
    change srwLaw {ω | (fun i : Fin 1 ↦ ω i.1) 0 ≠ 0} = 0
    rw [srwLaw_prefix_event 0 (fun w ↦ w 0 ≠ 0)]
    have hempty : ({ε : Fin 0 → Bool |
        (fun i : Fin 1 ↦ binaryWalkPos 0 ε i.1) 0 ≠ 0} : Finset _) = ∅ := by
      ext ε
      simp [binaryWalkPos_zero]
    rw [hempty]
    simp
  · rw [ae_iff]
    classical
    let Q : (Fin (k + 2) → ℤ) → Prop :=
      fun w ↦ ¬ |w ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ -
        w ⟨k, Nat.lt_succ_of_lt (Nat.lt_succ_self k)⟩| ≤ 1
    change srwLaw {ω | Q (fun i : Fin (k + 2) ↦ ω i.1)} = 0
    rw [srwLaw_prefix_event (k + 1) Q]
    have hempty : ({ε : Fin (k + 1) → Bool |
        Q (fun i : Fin (k + 2) ↦ binaryWalkPos 0 ε i.1)} : Finset _) = ∅ := by
      ext ε
      simp only [Q, mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_not]
      exact abs_binaryWalkPos_succ_sub_le_one 0 ε k
    rw [hempty]
    simp

/-- Under `srwLaw`, the stopped position at the first positive crossing time `srwFirstPos` is
almost surely equal to `1`. -/
theorem ae_stoppedValue_srwFirstPos_eq_one :
    ∀ᵐ ω ∂srwLaw, stoppedValue (fun k w ↦ w k) srwFirstPos ω = 1 := by
  filter_upwards [ae_srwFirstPos_lt_top, ae_srwLaw_start_zero_and_unit_step] with ω hlt ⟨h0, hstep⟩
  exact stoppedValue_srwFirstPos_eq_one_of_unit_step h0.le hstep hlt.ne

/-- First-moment asymptotic on $\{T > n\}$:
$\lim_{n\to\infty} E[M_n I(T > n)] = -1$, illustrating Theorem 3.2 with $L = 1$. -/
theorem tendsto_integral_srw_indicator_srwFirstPos_gt :
    Tendsto (fun n : ℕ ↦
      ∫ ω, {ω | (n : WithTop ℕ) < srwFirstPos ω}.indicator (fun ω ↦ (ω n : ℝ)) ω ∂srwLaw)
      atTop (𝓝 (-1)) := by
  have h : Tendsto (fun n : ℕ ↦ -(1 - srwLaw.real {ω | (n : WithTop ℕ) < srwFirstPos ω}))
      atTop (𝓝 (-(1 - 0))) :=
    (tendsto_const_nhds.sub tendsto_srwFirstPos_gt_zero).neg
  rw [sub_zero] at h
  refine h.congr fun n ↦ ?_
  rw [integral_srw_indicator_srwFirstPos_gt, srwLaw_real_srwFirstPos_le_eq_one_sub]

/-- Normalized second-moment asymptotic on $\{T > n\}$:
$\lim_{n\to\infty} E[M_n^2 I(T > n)] / \sqrt{n} = 2 \sqrt{2 / \pi}$. -/
theorem tendsto_integral_sq_srw_indicator_srwFirstPos_gt_div_sqrt :
    Tendsto (fun n : ℕ ↦
      (∫ ω, {ω | (n : WithTop ℕ) < srwFirstPos ω}.indicator (fun ω ↦ (ω n : ℝ) ^ 2) ω ∂srwLaw) /
        √(n : ℝ))
      atTop (𝓝 (2 * √(2 / π))) := by
  have hinv : Tendsto (fun n : ℕ ↦ (√(n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hmain : Tendsto (fun n : ℕ ↦
      2 * (√(n : ℝ) * srwLaw.real {ω | (n : WithTop ℕ) < srwFirstPos ω}))
      atTop (𝓝 (2 * √(2 / π))) :=
    tendsto_const_nhds.mul tendsto_sqrt_mul_srwFirstPos_gt
  have hlo : Tendsto (fun n : ℕ ↦
      2 * (√(n : ℝ) * srwLaw.real {ω | (n : WithTop ℕ) < srwFirstPos ω}) +
        (2 * srwLaw.real {ω | (n : WithTop ℕ) < srwFirstPos ω} - 2) * (√(n : ℝ))⁻¹)
      atTop (𝓝 (2 * √(2 / π))) := by
    simpa using hmain.add
      (((tendsto_const_nhds.mul tendsto_srwFirstPos_gt_zero).sub tendsto_const_nhds).mul hinv)
  have hhi : Tendsto (fun n : ℕ ↦
      2 * (√(n : ℝ) * srwLaw.real {ω | (n : WithTop ℕ) < srwFirstPos ω}) +
        (3 * srwLaw.real {ω | (n : WithTop ℕ) < srwFirstPos ω} - 2) * (√(n : ℝ))⁻¹)
      atTop (𝓝 (2 * √(2 / π))) := by
    simpa using hmain.add
      (((tendsto_const_nhds.mul tendsto_srwFirstPos_gt_zero).sub tendsto_const_nhds).mul hinv)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
    (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩) (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  · have hpos : (0 : ℝ) < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
    have hbd := (integral_sq_srw_indicator_srwFirstPos_gt_bounds n).1
    have hdiv := div_le_div_of_nonneg_right hbd hpos.le
    refine (le_of_eq ?_).trans hdiv
    field_simp [hpos.ne']
    rw [Real.sq_sqrt (Nat.cast_nonneg n)]; ring
  · have hpos : (0 : ℝ) < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
    have hbd := (integral_sq_srw_indicator_srwFirstPos_gt_bounds n).2
    have hdiv := div_le_div_of_nonneg_right hbd hpos.le
    refine hdiv.trans (le_of_eq ?_)
    field_simp [hpos.ne']
    rw [Real.sq_sqrt (Nat.cast_nonneg n)]; ring

/-- Product asymptotic on $\{T > n\}$ (illustrating Corollary 3.4):
$\lim_{n\to\infty} P(T > n) E[M_n^2 I(T > n)] = 4 / \pi$. -/
theorem tendsto_srwFirstPos_gt_mul_integral_sq :
    Tendsto (fun n : ℕ ↦
      srwLaw.real {ω | (n : WithTop ℕ) < srwFirstPos ω} *
        ∫ ω, {ω | (n : WithTop ℕ) < srwFirstPos ω}.indicator (fun ω ↦ (ω n : ℝ) ^ 2) ω ∂srwLaw)
      atTop (𝓝 (4 / π)) := by
  have hprod :=
    tendsto_sqrt_mul_srwFirstPos_gt.mul tendsto_integral_sq_srw_indicator_srwFirstPos_gt_div_sqrt
  have hval : √(2 / π) * (2 * √(2 / π)) = 4 / π := by
    calc √(2 / π) * (2 * √(2 / π))
        = 2 * (√(2 / π) * √(2 / π)) := by ring
      _ = 2 * (2 / π) := by rw [Real.mul_self_sqrt (by positivity)]
      _ = 4 / π := by ring
  rw [hval] at hprod
  refine hprod.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  have hne : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
  field_simp [hne]

/-! ### 4. Section 6 — Polynomial martingales and Rademacher witness -/

section PolynomialMartingales

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}

/-- The degree-2 quadratic martingale $M_n = S_n^2 - \sum_{j=0}^{n-1} X_j^2$ associated with
increment sequence `X : ℕ → Ω → ℝ` and partial sums $S_n = \sum_{j=0}^{n-1} X_j$
(`arXiv:2601.17175 (v2)`, Section 6, `arXiv.tex:284-291`). -/
def quadraticMartingale (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (∑ j ∈ Finset.range n, X j ω) ^ 2 - ∑ j ∈ Finset.range n, (X j ω) ^ 2

/-- Definitional expansion of `quadraticMartingale`. -/
theorem quadraticMartingale_def (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    quadraticMartingale X n ω =
      (∑ j ∈ Finset.range n, X j ω) ^ 2 - ∑ j ∈ Finset.range n, (X j ω) ^ 2 := by rfl

/-- At time `0`, `quadraticMartingale X 0` is identically `0`. -/
@[simp]
theorem quadraticMartingale_zero (X : ℕ → Ω → ℝ) (ω : Ω) :
    quadraticMartingale X 0 ω = 0 := by
  simp [quadraticMartingale_def]

/-- One-step recursion for `quadraticMartingale`. -/
theorem quadraticMartingale_succ (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    quadraticMartingale X (n + 1) ω =
      quadraticMartingale X n ω + 2 * (∑ j ∈ Finset.range n, X j ω) * X n ω := by
  simp only [quadraticMartingale_def, Finset.sum_range_succ]
  ring

/-- Algebraic increment identity for `quadraticMartingale`:
$M_{n+1} - M_n = 2 S_n X_n$. -/
theorem quadraticMartingale_succ_sub (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    quadraticMartingale X (n + 1) ω - quadraticMartingale X n ω =
      2 * (∑ j ∈ Finset.range n, X j ω) * X n ω := by
  rw [quadraticMartingale_succ]; ring

/-- The unit-variance quadratic martingale $M_n^* = S_n^2 - n$ associated with a partial-sum
process `S : ℕ → Ω → ℝ` (`arXiv:2601.17175 (v2)`, Section 6, `arXiv.tex:284-291`). -/
def unitVarQuadraticMartingale (S : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (S n ω) ^ 2 - (n : ℝ)

/-- Definitional expansion of `unitVarQuadraticMartingale`. -/
theorem unitVarQuadraticMartingale_def (S : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    unitVarQuadraticMartingale S n ω = (S n ω) ^ 2 - (n : ℝ) := by rfl

/-- At time `0`, `unitVarQuadraticMartingale S 0 ω = (S 0 ω) ^ 2`. -/
@[simp]
theorem unitVarQuadraticMartingale_zero (S : ℕ → Ω → ℝ) (ω : Ω) :
    unitVarQuadraticMartingale S 0 ω = (S 0 ω) ^ 2 := by
  simp [unitVarQuadraticMartingale_def]

/-- Algebraic increment identity for `unitVarQuadraticMartingale` on partial sums
$S_n = \sum_{j=0}^{n-1} X_j$: $M_{n+1}^* - M_n^* = (M_{n+1} - M_n) + (X_n^2 - 1)$. -/
theorem unitVarQuadraticMartingale_succ_sub (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    unitVarQuadraticMartingale (fun k ω ↦ ∑ j ∈ Finset.range k, X j ω) (n + 1) ω -
        unitVarQuadraticMartingale (fun k ω ↦ ∑ j ∈ Finset.range k, X j ω) n ω =
      (quadraticMartingale X (n + 1) ω - quadraticMartingale X n ω) + ((X n ω) ^ 2 - 1) := by
  simp only [unitVarQuadraticMartingale_def, quadraticMartingale_succ_sub, Finset.sum_range_succ,
    Nat.cast_add, Nat.cast_one]
  ring

private lemma stronglyAdapted_partialSum {ℱ : Filtration ℕ m₀} {X : ℕ → Ω → ℝ}
    (hX_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (X n)) :
    StronglyAdapted ℱ (fun n ω ↦ ∑ j ∈ Finset.range n, X j ω) := fun n ↦ by
  induction n with
  | zero => simp [stronglyMeasurable_const]
  | succ n ih =>
    simp_rw [Finset.sum_range_succ]
    exact (ih.mono (ℱ.mono (Nat.le_succ n))).add (hX_meas n)

private lemma integrable_partialSum {X : ℕ → Ω → ℝ}
    (hX_int : ∀ n, Integrable (X n) μ) (n : ℕ) :
    Integrable (fun ω ↦ ∑ j ∈ Finset.range n, X j ω) μ := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp_rw [Finset.sum_range_succ]
    exact ih.add (hX_int n)

private lemma memLp_partialSum {X : ℕ → Ω → ℝ}
    (hX_lp : ∀ n, MemLp (X n) 2 μ) (n : ℕ) :
    MemLp (fun ω ↦ ∑ j ∈ Finset.range n, X j ω) 2 μ := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp_rw [Finset.sum_range_succ]
    exact ih.add (hX_lp n)

/-- If `X n` is `ℱ (n + 1)`-strongly measurable, integrable, and satisfies `μ[X n | ℱ n] =ᵐ[μ] 0`,
then the partial sums $S_n = \sum_{j < n} X_j$ form a martingale with respect to `ℱ`. -/
theorem martingale_partialSum_of_condExp_eq_zero [IsFiniteMeasure μ] {ℱ : Filtration ℕ m₀}
    {X : ℕ → Ω → ℝ} (hX_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (X n))
    (hX_int : ∀ n, Integrable (X n) μ)
    (hX_mean : ∀ n, μ[X n | ℱ n] =ᵐ[μ] 0) :
    Martingale (fun n ω ↦ ∑ j ∈ Finset.range n, X j ω) ℱ μ := by
  refine martingale_of_condExp_sub_eq_zero_nat (stronglyAdapted_partialSum hX_meas)
    (integrable_partialSum hX_int) fun n ↦ ?_
  have hsub : (fun ω ↦ ∑ j ∈ Finset.range (n + 1), X j ω) -
      (fun ω ↦ ∑ j ∈ Finset.range n, X j ω) = X n := by
    ext ω; simp [Finset.sum_range_succ]
  rw [hsub]
  exact hX_mean n

private lemma integrable_quadraticMartingale {X : ℕ → Ω → ℝ}
    (hX_lp : ∀ n, MemLp (X n) 2 μ) (n : ℕ) :
    Integrable (quadraticMartingale X n) μ :=
  (memLp_partialSum hX_lp n).integrable_sq.sub
    (integrable_partialSum (fun j ↦ (hX_lp j).integrable_sq) n)

private lemma condExp_quadraticMartingale_sub_eq_zero [IsFiniteMeasure μ] {ℱ : Filtration ℕ m₀}
    {X : ℕ → Ω → ℝ} (hX_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (X n))
    (hX_lp : ∀ n, MemLp (X n) 2 μ)
    (hX_mean : ∀ n, μ[X n | ℱ n] =ᵐ[μ] 0) (n : ℕ) :
    μ[quadraticMartingale X (n + 1) - quadraticMartingale X n | ℱ n] =ᵐ[μ] 0 := by
  have hsub : quadraticMartingale X (n + 1) - quadraticMartingale X n =
      (fun ω ↦ 2 * ∑ j ∈ Finset.range n, X j ω) * X n := by
    ext ω; exact quadraticMartingale_succ_sub X n ω
  have hprod_int : Integrable ((fun ω ↦ 2 * ∑ j ∈ Finset.range n, X j ω) * X n) μ := by
    rw [← hsub]
    exact (integrable_quadraticMartingale hX_lp (n + 1)).sub
      (integrable_quadraticMartingale hX_lp n)
  have h2S_meas : StronglyMeasurable[ℱ n] (fun ω ↦ 2 * ∑ j ∈ Finset.range n, X j ω) :=
    stronglyMeasurable_const.mul (stronglyAdapted_partialSum hX_meas n)
  have hXn_int : Integrable (X n) μ := (hX_lp n).integrable one_le_two
  rw [hsub]
  refine (condExp_mul_of_stronglyMeasurable_left h2S_meas hprod_int hXn_int).trans ?_
  filter_upwards [hX_mean n] with ω hω
  simp [Pi.mul_apply, hω]

/-- **Section 6 Quadratic Martingale Theorem** (`arXiv:2601.17175 (v2)`, Section 6,
`arXiv.tex:284-291`): for any square-integrable adapted martingale difference sequence `X`
(`μ[X n | ℱ n] =ᵐ[μ] 0`), $M_n = S_n^2 - \sum_{j < n} X_j^2$ is a martingale with respect to `ℱ`. -/
theorem martingale_quadraticMartingale [IsFiniteMeasure μ] {ℱ : Filtration ℕ m₀}
    {X : ℕ → Ω → ℝ} (hX_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (X n))
    (hX_lp : ∀ n, MemLp (X n) 2 μ)
    (hX_mean : ∀ n, μ[X n | ℱ n] =ᵐ[μ] 0) :
    Martingale (quadraticMartingale X) ℱ μ := by
  have hadp : StronglyAdapted ℱ (quadraticMartingale X) := fun n ↦
    ((stronglyAdapted_partialSum hX_meas n).pow 2).sub
      (stronglyAdapted_partialSum (X := fun j ω ↦ (X j ω) ^ 2) (fun j ↦ (hX_meas j).pow 2) n)
  exact martingale_of_condExp_sub_eq_zero_nat hadp
    (integrable_quadraticMartingale hX_lp)
    (condExp_quadraticMartingale_sub_eq_zero hX_meas hX_lp hX_mean)

/-- Every `quadraticMartingale X n` has mean zero (`∫ ω, quadraticMartingale X n ω ∂μ = 0`). -/
theorem integral_quadraticMartingale_eq_zero [IsFiniteMeasure μ] {ℱ : Filtration ℕ m₀}
    {X : ℕ → Ω → ℝ} (hX_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (X n))
    (hX_lp : ∀ n, MemLp (X n) 2 μ)
    (hX_mean : ∀ n, μ[X n | ℱ n] =ᵐ[μ] 0) (n : ℕ) :
    ∫ ω, quadraticMartingale X n ω ∂μ = 0 := by
  have hmart := martingale_quadraticMartingale hX_meas hX_lp hX_mean
  have heq := hmart.setIntegral_eq (Nat.zero_le n) MeasurableSet.univ
  simp only [Measure.restrict_univ, quadraticMartingale_zero, integral_zero] at heq
  exact heq.symm

/-- **Section 6 Unit-Variance Quadratic Martingale Theorem** (`arXiv:2601.17175 (v2)`, Section 6,
`arXiv.tex:284-291`): if in addition each increment has unit conditional variance
`μ[fun ω ↦ (X n ω) ^ 2 | ℱ n] =ᵐ[μ] 1`, then $M_n^* = S_n^2 - n$ is a martingale with respect
to `ℱ`. -/
theorem martingale_unitVarQuadraticMartingale [IsFiniteMeasure μ] {ℱ : Filtration ℕ m₀}
    {X : ℕ → Ω → ℝ} (hX_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (X n))
    (hX_lp : ∀ n, MemLp (X n) 2 μ)
    (hX_mean : ∀ n, μ[X n | ℱ n] =ᵐ[μ] 0)
    (hX_var : ∀ n, μ[fun ω ↦ (X n ω) ^ 2 | ℱ n] =ᵐ[μ] fun _ ↦ (1 : ℝ)) :
    Martingale (unitVarQuadraticMartingale (fun n ω ↦ ∑ j ∈ Finset.range n, X j ω)) ℱ μ := by
  let S : ℕ → Ω → ℝ := fun n ω ↦ ∑ j ∈ Finset.range n, X j ω
  have hadp : StronglyAdapted ℱ (unitVarQuadraticMartingale S) := fun n ↦
    ((stronglyAdapted_partialSum hX_meas n).pow 2).sub stronglyMeasurable_const
  have hint : ∀ n, Integrable (unitVarQuadraticMartingale S n) μ := fun n ↦
    ((memLp_partialSum hX_lp n).integrable_sq).sub (integrable_const _)
  refine martingale_of_condExp_sub_eq_zero_nat hadp hint fun n ↦ ?_
  have hsub : unitVarQuadraticMartingale S (n + 1) - unitVarQuadraticMartingale S n =
      (quadraticMartingale X (n + 1) - quadraticMartingale X n) +
        ((fun ω ↦ (X n ω) ^ 2) - fun _ ↦ (1 : ℝ)) := by
    ext ω; exact unitVarQuadraticMartingale_succ_sub X n ω
  have hq_int : Integrable (quadraticMartingale X (n + 1) - quadraticMartingale X n) μ :=
    (integrable_quadraticMartingale hX_lp (n + 1)).sub (integrable_quadraticMartingale hX_lp n)
  have hsq_int : Integrable (fun ω ↦ (X n ω) ^ 2) μ := (hX_lp n).integrable_sq
  have hc_int : Integrable (fun _ : Ω ↦ (1 : ℝ)) μ := integrable_const 1
  rw [hsub]
  refine (condExp_add hq_int (hsq_int.sub hc_int) (ℱ n)).trans ?_
  have hdiff : μ[(fun ω ↦ (X n ω) ^ 2) - (fun _ ↦ (1 : ℝ)) | ℱ n] =ᵐ[μ] 0 := by
    refine (condExp_sub hsq_int hc_int (ℱ n)).trans ?_
    have hconst : μ[fun _ : Ω ↦ (1 : ℝ) | ℱ n] = fun _ ↦ (1 : ℝ) :=
      condExp_const (ℱ.le n) (1 : ℝ)
    filter_upwards [hX_var n] with ω hω
    simp [Pi.sub_apply, hω, hconst]
  filter_upwards [condExp_quadraticMartingale_sub_eq_zero hX_meas hX_lp hX_mean n, hdiff] with
    ω h1 h2
  simp [Pi.add_apply, h1, h2]

/-- Every `unitVarQuadraticMartingale S n` has mean zero (`∫ ω, M_n^* ω ∂μ = 0`). -/
theorem integral_unitVarQuadraticMartingale_eq_zero [IsFiniteMeasure μ] {ℱ : Filtration ℕ m₀}
    {X : ℕ → Ω → ℝ} (hX_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (X n))
    (hX_lp : ∀ n, MemLp (X n) 2 μ)
    (hX_mean : ∀ n, μ[X n | ℱ n] =ᵐ[μ] 0)
    (hX_var : ∀ n, μ[fun ω ↦ (X n ω) ^ 2 | ℱ n] =ᵐ[μ] fun _ ↦ (1 : ℝ)) (n : ℕ) :
    ∫ ω, unitVarQuadraticMartingale (fun k ω ↦ ∑ j ∈ Finset.range k, X j ω) n ω ∂μ = 0 := by
  have hmart := martingale_unitVarQuadraticMartingale hX_meas hX_lp hX_mean hX_var
  have heq := hmart.setIntegral_eq (Nat.zero_le n) MeasurableSet.univ
  simp only [Measure.restrict_univ, unitVarQuadraticMartingale_zero, Finset.range_zero,
    Finset.sum_empty, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    integral_zero] at heq
  exact heq.symm

/-- Concrete non-vacuity witness instantiating `martingale_partialSum_of_condExp_eq_zero`,
`martingale_quadraticMartingale`, and `martingale_unitVarQuadraticMartingale` on the i.i.d.
Rademacher simple symmetric random walk
`(ℕ → ℝ, Measure.infinitePi (fun _ ↦ rademacherMeasure))`. -/
theorem exists_rademacher_polynomial_martingale_witness :
    ∃ (P : Measure (ℕ → ℝ)) (ℱ : Filtration ℕ inferInstance) (X : ℕ → (ℕ → ℝ) → ℝ),
      IsProbabilityMeasure P ∧
      (∀ n, StronglyMeasurable[ℱ (n + 1)] (X n)) ∧
      (∀ n, MemLp (X n) 2 P) ∧
      (∀ n, P[X n | ℱ n] =ᵐ[P] 0) ∧
      (∀ n, P[fun ω ↦ (X n ω) ^ 2 | ℱ n] =ᵐ[P] fun _ ↦ (1 : ℝ)) ∧
      Martingale (fun n ω ↦ ∑ j ∈ Finset.range n, X j ω) ℱ P ∧
      Martingale (quadraticMartingale X) ℱ P ∧
      Martingale (unitVarQuadraticMartingale (fun n ω ↦ ∑ j ∈ Finset.range n, X j ω)) ℱ P := by
  let ρ : Measure ℝ := TauCeti.Probability.rademacherMeasure
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ ρ
  let X : ℕ → (ℕ → ℝ) → ℝ := fun j ω ↦ ω j
  have hX_m (k : ℕ) : Measurable (X k) := measurable_pi_apply k
  let ℱ : Filtration ℕ inferInstance := seqNaturalFiltration X hX_m
  have hmp (n : ℕ) : MeasurePreserving (X n) P ρ :=
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ρ) n
  have hind : iIndepFun X P :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ ρ) (X := fun _ (x : ℝ) ↦ x) fun _ ↦ measurable_id
  have hae_pm (n : ℕ) : ∀ᵐ ω ∂P, X n ω = 1 ∨ X n ω = -1 :=
    TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure (hmp n).map_eq
  have hX_meas (n : ℕ) : StronglyMeasurable[ℱ (n + 1)] (X n) := by
    have hcomap : StronglyMeasurable[MeasurableSpace.comap (X n) inferInstance] (X n) :=
      stronglyMeasurable_id.comp_measurable (Measurable.of_comap_le le_rfl)
    refine hcomap.mono ?_
    rw [seqNaturalFiltration_apply]
    exact le_iSup₂_of_le n (Nat.lt_succ_self n) le_rfl
  have hX_lp (n : ℕ) : MemLp (X n) 2 P := by
    refine MemLp.of_bound (hX_m n).aestronglyMeasurable 1 ?_
    filter_upwards [hae_pm n] with ω hω
    rcases hω with h | h <;> simp [h]
  have hX_mean (n : ℕ) : P[X n | ℱ n] =ᵐ[P] 0 := by
    have hcomap : StronglyMeasurable[MeasurableSpace.comap (X n) inferInstance] (X n) :=
      stronglyMeasurable_id.comp_measurable (Measurable.of_comap_le le_rfl)
    have hind_n := indep_comap_seqNaturalFiltration hX_m hind n
    have hce := condExp_indep_eq (hX_m n).comap_le (ℱ.le n) hcomap hind_n
    have hint0 : ∫ ω, X n ω ∂P = 0 := by
      have h := integral_map (hX_m n).aemeasurable (f := fun x : ℝ ↦ x)
        measurable_id.aestronglyMeasurable (μ := P)
      rw [(hmp n).map_eq, TauCeti.Probability.integral_id_rademacherMeasure] at h
      exact h.symm
    rw [hint0] at hce
    exact hce
  have hX_var (n : ℕ) : P[fun ω ↦ (X n ω) ^ 2 | ℱ n] =ᵐ[P] fun _ ↦ (1 : ℝ) := by
    have hsq1 : (fun ω ↦ (X n ω) ^ 2) =ᵐ[P] fun _ ↦ (1 : ℝ) := by
      filter_upwards [hae_pm n] with ω hω
      rcases hω with h | h <;> simp [h]
    refine (condExp_congr_ae hsq1).trans ?_
    rw [condExp_const (ℱ.le n) (1 : ℝ)]
  exact ⟨P, ℱ, X, inferInstance, hX_meas, hX_lp, hX_mean, hX_var,
    martingale_partialSum_of_condExp_eq_zero
      hX_meas (fun n ↦ (hX_lp n).integrable one_le_two) hX_mean,
    martingale_quadraticMartingale hX_meas hX_lp hX_mean,
    martingale_unitVarQuadraticMartingale hX_meas hX_lp hX_mean hX_var⟩

end PolynomialMartingales

end Papers.arxiv_2601_17175
