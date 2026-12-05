module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tushin Mallick, Ashish Kundu, Ramana
   Kompella, "Aquaman: A Transparent Proxy Architecture for Quantum Resilient Key
   Establishment", arXiv:2605.06932, https://arxiv.org/abs/2605.06932. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Defs.Filter

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Order.ConditionallyCompletePartialOrder.Basic
import Mathlib.Topology.Order.Compact

/-!
# Formal Capacity Model for Multi-Path Key Establishment

This module formalizes the formal capacity model from Section 5.4 (`\label{sec:heterogeneity}`,
`main.tex:857-940`) of *Aquaman: A Transparent Proxy Architecture for Quantum Resilient Key
Establishment* (`arXiv:2605.06932`).

## Main definitions

* `Papers.arxiv_2605_06932.feasibleCapacities`: the set of adversary capacity vectors
  `c : Fin d → ℝ` with `c i ∈ [0, 1]` and budget constraint `∑ i, c i ≤ B` (`eq:budget`).
* `Papers.arxiv_2605_06932.unconstrainedCapacities`: the nonnegative budget simplex
  `{c : Fin d → ℝ | (∀ i, 0 ≤ c i) ∧ ∑ i, c i ≤ B}` without the upper cap `c i ≤ 1`.
* `Papers.arxiv_2605_06932.convexCostCapacities`: feasible capacity vectors under per-type
  cost `φ(c) = c ^ k` (`∑ i, (c i) ^ k ≤ B`).
* `Papers.arxiv_2605_06932.recoveryProb` and `Papers.arxiv_2605_06932.natRecoveryProb`:
  key recovery probability `∏ i, (c i) ^ (alloc i)` (`eq:rec`).
* `Papers.arxiv_2605_06932.uniformAlloc`: uniform fragment distribution `n_i = n / d`.
* `Papers.arxiv_2605_06932.maxRecoveryProb`, `maxRecoveryProbUniform`, and
  `maxRecoveryProbConvexCost`: worst-case recovery probabilities over feasible capacity vectors.
* `Papers.arxiv_2605_06932.lagrangianFormula`: the Lagrangian expression
  `(B / n) ^ n * ∏ i, (alloc i) ^ (alloc i)` (`main.tex:905`).

## Main results

* `isGreatest_recoveryProb_uniform` & `maxRecoveryProbUniform_eq`: Theorem 1 (`\label{thm:decay}`,
  `main.tex:884-900`), proving `P_rec^*(d) = (B / d) ^ n`, together with integer-fragment version
  `isGreatest_natRecoveryProb_uniform`, strict monotonicity, and convergence to `0` as `d → ∞`.
* `isGreatest_recoveryProb_unconstrained`, `maxRecoveryProb_le_lagrangianFormula`, and
  `maxRecoveryProb_eq_lagrangianFormula_iff`: sharp analysis of the Lagrangian formula
  (`main.tex:903-908`), showing it is exact without the box cap `c i ≤ 1`, is always an upper
  bound on `[0, 1]^d`, and achieves equality on `[0, 1]^d` iff `∀ i, B * alloc i ≤ n`.
* `lagrangianFormula_counterexample_boundary` and `lagrangianFormula_counterexample_pos`:
  concrete counterexamples showing the box-constrained maximum can be strictly below
  `lagrangianFormula` when `B ∈ (1, d)` (even for strictly positive fragment allocations).
* `lagrangianFormula_uniform_le`, `lagrangianFormula_uniform_lt_of_ne`, `uniform_minimax_le`,
  and `uniform_minimax_strict`: defender-optimality (and strict uniqueness) of uniform fragment
  allocation both via strict convexity of `x ↦ x * log x` on the Lagrangian expression and
  unconditionally under the exact box constraint `c ∈ [0, 1]^d` for all `B ∈ (0, d)`.
* `required_diversity_le` & `maxRecoveryProbUniform_le_iff_diversity`: Corollary 1
  (`\label{cor:diversity}`, `main.tex:910-914`), `P_rec^*(d) ≤ ε ↔ d ≥ B * ε ^ (-1 / n)`.
* `example_smartphone_d4` & `example_smartphone_d8`: worked example (`main.tex:917-923`).
* `isGreatest_recoveryProb_convexCost`, `maxRecoveryProbConvexCost_eq`,
  `maxRecoveryProbConvexCost_strictAnti`, and `tendsto_maxRecoveryProbConvexCost_zero`:
  convex-cost generalization (`main.tex:926-929`) for `φ(c) = c ^ k`, `k ≥ 1` (proved for `0 < k`).
-/

public section

namespace Papers.arxiv_2605_06932

open scoped BigOperators
open Filter Topology

/-! ### Core definitions -/

/-- The feasible set of adversary capacity vectors `c ∈ [0, 1]^d` satisfying the budget
constraint `∑ i, c i ≤ B` (`eq:budget`, `main.tex:869-873`). -/
def feasibleCapacities (d : ℕ) (B : ℝ) : Set (Fin d → ℝ) :=
  {c | (∀ i, c i ∈ Set.Icc (0 : ℝ) 1) ∧ ∑ i, c i ≤ B}

/-- The nonnegative budget simplex `{c : Fin d → ℝ | (∀ i, 0 ≤ c i) ∧ ∑ i, c i ≤ B}`,
obtained by relaxing the per-channel upper bound `c i ≤ 1`. -/
def unconstrainedCapacities (d : ℕ) (B : ℝ) : Set (Fin d → ℝ) :=
  {c | (∀ i, 0 ≤ c i) ∧ ∑ i, c i ≤ B}

/-- The feasible set of adversary capacity vectors `c ∈ [0, 1]^d` under the convex per-type
cost constraint `∑ i, (c i) ^ k ≤ B` (`main.tex:926-929`). -/
def convexCostCapacities (d : ℕ) (B k : ℝ) : Set (Fin d → ℝ) :=
  {c | (∀ i, c i ∈ Set.Icc (0 : ℝ) 1) ∧ ∑ i, (c i) ^ k ≤ B}

/-- Key recovery probability `P_rec(c, alloc) = ∏ i, (c i) ^ (alloc i)` for a capacity vector `c`
and fragment allocation `alloc` (`eq:rec`, `main.tex:879-881`). -/
noncomputable def recoveryProb {d : ℕ} (c : Fin d → ℝ) (alloc : Fin d → ℝ) : ℝ :=
  ∏ i, (c i) ^ (alloc i)

/-- Key recovery probability `∏ i, (c i) ^ (alloc i)` for natural-number fragment counts
`alloc : Fin d → ℕ` (`eq:rec`, `main.tex:879-881`). -/
def natRecoveryProb {d : ℕ} (c : Fin d → ℝ) (alloc : Fin d → ℕ) : ℝ :=
  ∏ i, (c i) ^ (alloc i)

/-- Uniform fragment distribution assigning `n / d` fragments to each of the `d` medium types
(`main.tex:886`). -/
noncomputable def uniformAlloc (d : ℕ) (n : ℝ) : Fin d → ℝ :=
  fun _ ↦ n / (d : ℝ)

/-- Maximum recovery probability `P_rec^*(alloc)` over feasible capacity vectors
`c ∈ feasibleCapacities d B` (`main.tex:887-891`). -/
noncomputable def maxRecoveryProb (d : ℕ) (B : ℝ) (alloc : Fin d → ℝ) : ℝ :=
  sSup ((fun c ↦ recoveryProb c alloc) '' feasibleCapacities d B)

/-- Maximum recovery probability `P_rec^*(d)` under uniform fragment allocation `n_i = n / d`
(`main.tex:890`). -/
noncomputable def maxRecoveryProbUniform (d : ℕ) (B n : ℝ) : ℝ :=
  maxRecoveryProb d B (uniformAlloc d n)

/-- Maximum recovery probability `P_rec^*(d)` under uniform fragment allocation and convex
per-type cost `φ(c) = c ^ k` (`main.tex:926-929`). -/
noncomputable def maxRecoveryProbConvexCost (d : ℕ) (B k n : ℝ) : ℝ :=
  sSup ((fun c ↦ recoveryProb c (uniformAlloc d n)) '' convexCostCapacities d B k)

/-- The unconstrained Lagrangian expression `(B / n) ^ n * ∏ i, (alloc i) ^ (alloc i)` from
`main.tex:905`. -/
noncomputable def lagrangianFormula (d : ℕ) (B n : ℝ) (alloc : Fin d → ℝ) : ℝ :=
  (B / n) ^ n * ∏ i, (alloc i) ^ (alloc i)

/-! ### Basic semantic API -/

/-- Membership characterization for `feasibleCapacities`. -/
theorem mem_feasibleCapacities_iff {d : ℕ} {B : ℝ} {c : Fin d → ℝ} :
    c ∈ feasibleCapacities d B ↔ (∀ i, c i ∈ Set.Icc (0 : ℝ) 1) ∧ ∑ i, c i ≤ B :=
  Iff.rfl

/-- Membership characterization for `unconstrainedCapacities`. -/
theorem mem_unconstrainedCapacities_iff {d : ℕ} {B : ℝ} {c : Fin d → ℝ} :
    c ∈ unconstrainedCapacities d B ↔ (∀ i, 0 ≤ c i) ∧ ∑ i, c i ≤ B :=
  Iff.rfl

/-- Membership characterization for `convexCostCapacities`. -/
theorem mem_convexCostCapacities_iff {d : ℕ} {B k : ℝ} {c : Fin d → ℝ} :
    c ∈ convexCostCapacities d B k ↔ (∀ i, c i ∈ Set.Icc (0 : ℝ) 1) ∧ ∑ i, (c i) ^ k ≤ B :=
  Iff.rfl

/-- Every box-constrained feasible capacity vector lies in the unconstrained budget simplex. -/
theorem feasibleCapacities_subset_unconstrained (d : ℕ) (B : ℝ) :
    feasibleCapacities d B ⊆ unconstrainedCapacities d B :=
  fun _ ⟨hIcc, hsum⟩ ↦ ⟨fun i ↦ (hIcc i).1, hsum⟩

/-- For linear per-type cost `k = 1`, `convexCostCapacities` reduces to `feasibleCapacities`. -/
@[simp]
theorem convexCostCapacities_one (d : ℕ) (B : ℝ) :
    convexCostCapacities d B 1 = feasibleCapacities d B := by
  ext c
  simp only [mem_convexCostCapacities_iff, mem_feasibleCapacities_iff, Real.rpow_one]

/-- The zero capacity vector is feasible whenever `0 ≤ B`. -/
theorem zero_mem_feasibleCapacities {d : ℕ} {B : ℝ} (hB : 0 ≤ B) :
    (0 : Fin d → ℝ) ∈ feasibleCapacities d B := by
  refine ⟨fun _ ↦ ⟨le_rfl, zero_le_one⟩, ?_⟩
  simpa using hB

/-- `feasibleCapacities d B` is nonempty whenever `0 ≤ B`. -/
theorem feasibleCapacities_nonempty {d : ℕ} {B : ℝ} (hB : 0 ≤ B) :
    (feasibleCapacities d B).Nonempty :=
  ⟨0, zero_mem_feasibleCapacities hB⟩

/-- The equal-capacity vector `c_i = B / d` is feasible whenever `0 < d` and `0 ≤ B ≤ d`. -/
theorem const_div_mem_feasibleCapacities {d : ℕ} {B : ℝ}
    (hd : 0 < d) (hB0 : 0 ≤ B) (hBd : B ≤ (d : ℝ)) :
    (fun _ : Fin d ↦ B / (d : ℝ)) ∈ feasibleCapacities d B := by
  have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  refine ⟨fun _ ↦ ⟨div_nonneg hB0 hdpos.le, (div_le_one hdpos).mpr hBd⟩, ?_⟩
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_div_cancel₀ B hdpos.ne']

/-- The box-constrained feasible set `feasibleCapacities d B` is compact. -/
theorem isCompact_feasibleCapacities (d : ℕ) (B : ℝ) : IsCompact (feasibleCapacities d B) := by
  have hbox : IsCompact (Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hcont : Continuous (fun c : Fin d → ℝ ↦ ∑ i, c i) := by fun_prop
  have hclosed : IsClosed {c : Fin d → ℝ | ∑ i, c i ≤ B} :=
    isClosed_le hcont continuous_const
  have heq : feasibleCapacities d B =
      (Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) ∩ {c : Fin d → ℝ | ∑ i, c i ≤ B} := by
    ext c
    simp only [mem_feasibleCapacities_iff, Set.mem_inter_iff, Set.mem_pi, Set.mem_univ,
      forall_const, Set.mem_ofPred_eq]
  rw [heq]
  exact hbox.inter_right hclosed

/-- Natural-number recovery probability equals real-power recovery probability on cast counts. -/
theorem natRecoveryProb_eq_recoveryProb {d : ℕ} (c : Fin d → ℝ) (alloc : Fin d → ℕ) :
    natRecoveryProb c alloc = recoveryProb c (fun i ↦ (alloc i : ℝ)) := by
  simp only [natRecoveryProb, recoveryProb, Real.rpow_natCast]

/-- `recoveryProb c alloc` is nonnegative whenever all capacities `c i` are nonnegative. -/
theorem recoveryProb_nonneg {d : ℕ} {c alloc : Fin d → ℝ} (hc : ∀ i, 0 ≤ c i) :
    0 ≤ recoveryProb c alloc :=
  Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hc i) _

/-- `recoveryProb c alloc ≤ 1` whenever `c i ∈ [0, 1]` and `0 ≤ alloc i`. -/
theorem recoveryProb_le_one {d : ℕ} {c alloc : Fin d → ℝ}
    (hc : ∀ i, c i ∈ Set.Icc (0 : ℝ) 1) (ha : ∀ i, 0 ≤ alloc i) :
    recoveryProb c alloc ≤ 1 := by
  unfold recoveryProb
  have h : ∀ s : Finset (Fin d), 0 ≤ ∏ i ∈ s, (c i) ^ (alloc i) ∧
      ∏ i ∈ s, (c i) ^ (alloc i) ≤ 1 := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s has ih =>
      rw [Finset.prod_insert has]
      have ha0 : 0 ≤ (c a) ^ (alloc a) := Real.rpow_nonneg (hc a).1 _
      have ha1 : (c a) ^ (alloc a) ≤ 1 := Real.rpow_le_one (hc a).1 (hc a).2 (ha a)
      exact ⟨mul_nonneg ha0 ih.1,
        le_trans (mul_le_mul_of_nonneg_left ih.2 ha0) (by simpa using ha1)⟩
  exact (h Finset.univ).2

/-- Evaluating `recoveryProb` at a constant nonnegative capacity vector `fun _ ↦ r` collapses to
`r ^ (∑ i, alloc i)` when all `alloc i ≥ 0`. -/
theorem recoveryProb_const {d : ℕ} {r : ℝ} {alloc : Fin d → ℝ}
    (hr : 0 ≤ r) (ha : ∀ i, 0 ≤ alloc i) :
    recoveryProb (fun _ ↦ r) alloc = r ^ (∑ i, alloc i) := by
  rcases hr.eq_or_lt with rfl | hrpos
  · by_cases hall : ∀ i, alloc i = 0
    · simp [recoveryProb, hall]
    · push Not at hall
      rcases hall with ⟨j, hj⟩
      have hjpos : 0 < alloc j := lt_of_le_of_ne (ha j) (Ne.symm hj)
      have hsumpos : 0 < ∑ i, alloc i :=
        lt_of_lt_of_le hjpos (Finset.single_le_sum (fun i _ ↦ ha i) (Finset.mem_univ j))
      rw [Real.zero_rpow hsumpos.ne']
      exact Finset.prod_eq_zero (Finset.mem_univ j) (Real.zero_rpow hj)
  · simp only [recoveryProb, Real.rpow_sum_of_pos hrpos]

/-- `c ↦ recoveryProb c alloc` is continuous when all fragment weights are nonnegative. -/
@[fun_prop]
theorem continuous_recoveryProb {d : ℕ} {alloc : Fin d → ℝ} (ha : ∀ i, 0 ≤ alloc i) :
    Continuous (fun c : Fin d → ℝ ↦ recoveryProb c alloc) := by
  unfold recoveryProb
  have h : ∀ i : Fin d, Continuous (fun c : Fin d → ℝ ↦ (c i) ^ (alloc i)) :=
    fun i ↦ (Real.continuous_rpow_const (ha i)).comp (continuous_apply i)
  fun_prop

/-- The uniform allocation has nonnegative entries whenever `0 ≤ n`. -/
theorem uniformAlloc_nonneg {d : ℕ} {n : ℝ} (hn : 0 ≤ n) (i : Fin d) :
    0 ≤ uniformAlloc d n i :=
  div_nonneg hn (Nat.cast_nonneg d)

/-- The uniform allocation sums to `n` whenever `0 < d`. -/
theorem sum_uniformAlloc {d : ℕ} {n : ℝ} (hd : 0 < d) :
    ∑ i : Fin d, uniformAlloc d n i = n := by
  have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  simp only [uniformAlloc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_div_cancel₀ n hdpos.ne'

/-- For any `0 ≤ B` and nonnegative allocation `alloc`, `recoveryProb · alloc` attains a
maximum on `feasibleCapacities d B`. -/
theorem exists_isGreatest_recoveryProb {d : ℕ} {B : ℝ} {alloc : Fin d → ℝ}
    (hB : 0 ≤ B) (ha : ∀ i, 0 ≤ alloc i) :
    ∃ c ∈ feasibleCapacities d B,
      IsGreatest ((fun c' ↦ recoveryProb c' alloc) '' feasibleCapacities d B)
        (recoveryProb c alloc) := by
  obtain ⟨c, hc, hmax⟩ := (isCompact_feasibleCapacities d B).exists_isMaxOn
    (feasibleCapacities_nonempty hB) (continuous_recoveryProb ha).continuousOn
  refine ⟨c, hc, ⟨c, hc, rfl⟩, ?_⟩
  rintro _ ⟨c', hc', rfl⟩
  exact hmax hc'

/-- For any feasible `c` and nonnegative allocation `alloc`, `recoveryProb c alloc` is bounded
above by `maxRecoveryProb d B alloc`. -/
theorem recoveryProb_le_maxRecoveryProb {d : ℕ} {B : ℝ} {c alloc : Fin d → ℝ}
    (hc : c ∈ feasibleCapacities d B) (ha : ∀ i, 0 ≤ alloc i) :
    recoveryProb c alloc ≤ maxRecoveryProb d B alloc := by
  have hB : 0 ≤ B := le_trans (Finset.sum_nonneg fun i _ ↦ (hc.1 i).1) hc.2
  obtain ⟨c₀, _, hgreatest⟩ := exists_isGreatest_recoveryProb hB ha
  rw [maxRecoveryProb, hgreatest.csSup_eq]
  exact hgreatest.2 ⟨c, hc, rfl⟩

/-- `maxRecoveryProb d B alloc` is attained at some feasible capacity vector when `0 ≤ B` and
`0 ≤ alloc i`. -/
theorem exists_maxRecoveryProb_eq {d : ℕ} {B : ℝ} {alloc : Fin d → ℝ}
    (hB : 0 ≤ B) (ha : ∀ i, 0 ≤ alloc i) :
    ∃ c ∈ feasibleCapacities d B, recoveryProb c alloc = maxRecoveryProb d B alloc := by
  obtain ⟨c, hc, hgreatest⟩ := exists_isGreatest_recoveryProb hB ha
  exact ⟨c, hc, hgreatest.csSup_eq.symm⟩

/-! ### Weighted AM-GM core bounds -/

private lemma finset_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ) (r : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, (f i) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has, Finset.prod_insert has,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

private lemma prod_rpow_self_pos {d : ℕ} {n : ℝ} {alloc : Fin d → ℝ}
    (ha : ∀ i, 0 ≤ alloc i) :
    0 < ∏ i : Fin d, (alloc i) ^ (alloc i / n) := by
  refine Finset.prod_pos fun i _ ↦ ?_
  rcases (ha i).eq_or_lt with h0 | hpos
  · simp [← h0]
  · exact Real.rpow_pos_of_pos hpos _

private lemma weighted_amgm_recovery_bound {d : ℕ} {B n : ℝ} {c alloc : Fin d → ℝ}
    (hB : 0 < B) (hn : 0 < n) (ha : ∀ i, 0 ≤ alloc i) (hsum : ∑ i, alloc i = n)
    (hc : c ∈ unconstrainedCapacities d B) :
    recoveryProb c alloc ≤ lagrangianFormula d B n alloc := by
  let w : Fin d → ℝ := fun i ↦ alloc i / n
  let z : Fin d → ℝ := fun i ↦ if alloc i = 0 then 0 else c i / alloc i
  have hw0 : ∀ i ∈ (Finset.univ : Finset (Fin d)), 0 ≤ w i :=
    fun i _ ↦ div_nonneg (ha i) hn.le
  have hw1 : ∑ i ∈ (Finset.univ : Finset (Fin d)), w i = 1 := by
    simp only [w, ← Finset.sum_div, hsum, div_self hn.ne']
  have hz0 : ∀ i ∈ (Finset.univ : Finset (Fin d)), 0 ≤ z i := by
    intro i _
    dsimp only [z]
    split_ifs with h0
    · exact le_rfl
    · exact div_nonneg (hc.1 i) (ha i)
  have hamgm : ∏ i, z i ^ w i ≤ ∑ i, w i * z i :=
    Real.geom_mean_le_arith_mean_weighted Finset.univ w z hw0 hw1 hz0
  have hsum_wz : ∑ i, w i * z i ≤ B / n := by
    have hterm : ∀ i : Fin d, w i * z i ≤ c i / n := by
      intro i
      dsimp only [w, z]
      split_ifs with h0
      · simp only [h0, zero_div, mul_zero]
        exact div_nonneg (hc.1 i) hn.le
      · have hcancel : (alloc i / n) * (c i / alloc i) = c i / n := by field_simp
        exact hcancel.le
    calc ∑ i, w i * z i ≤ ∑ i, c i / n := Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (∑ i, c i) / n := (Finset.sum_div ..).symm
      _ ≤ B / n := div_le_div_of_nonneg_right hc.2 hn.le
  have hfactor : ∀ i : Fin d,
      (c i) ^ (alloc i / n) = z i ^ w i * (alloc i) ^ (alloc i / n) := by
    intro i
    dsimp only [w, z]
    split_ifs with h0
    · simp [h0]
    · rw [← Real.mul_rpow (div_nonneg (hc.1 i) (ha i)) (ha i), div_mul_cancel₀ _ h0]
  have hprod_eq : ∏ i, (c i) ^ (alloc i / n) =
      (∏ i, z i ^ w i) * ∏ i, (alloc i) ^ (alloc i / n) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ hfactor i
  have hbase_le : ∏ i, (c i) ^ (alloc i / n) ≤ (B / n) * ∏ i, (alloc i) ^ (alloc i / n) := by
    rw [hprod_eq]
    exact mul_le_mul_of_nonneg_right (hamgm.trans hsum_wz) (prod_rpow_self_pos ha).le
  have hpow := Real.rpow_le_rpow (Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hc.1 i) _)
    hbase_le hn.le
  have hlhs : (∏ i, (c i) ^ (alloc i / n)) ^ n = recoveryProb c alloc := by
    rw [finset_prod_rpow _ _ _ (fun i _ ↦ Real.rpow_nonneg (hc.1 i) _)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Real.rpow_mul (hc.1 i), div_mul_cancel₀ _ hn.ne']
  have hrhs : ((B / n) * ∏ i, (alloc i) ^ (alloc i / n)) ^ n = lagrangianFormula d B n alloc := by
    rw [Real.mul_rpow (div_nonneg hB.le hn.le) (prod_rpow_self_pos ha).le,
      finset_prod_rpow _ _ _ (fun i _ ↦ Real.rpow_nonneg (ha i) _)]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Real.rpow_mul (ha i), div_mul_cancel₀ _ hn.ne']
  rwa [hlhs, hrhs] at hpow

private lemma weighted_amgm_recovery_strict {d : ℕ} {B n : ℝ} {c alloc : Fin d → ℝ}
    (hB : 0 < B) (hn : 0 < n) (ha : ∀ i, 0 ≤ alloc i) (hsum : ∑ i, alloc i = n)
    (hc : c ∈ unconstrainedCapacities d B)
    (hne : ∃ j, alloc j ≠ 0 ∧ c j ≠ B * alloc j / n) :
    recoveryProb c alloc < lagrangianFormula d B n alloc := by
  let w : Fin d → ℝ := fun i ↦ alloc i / n
  let z : Fin d → ℝ := fun i ↦ if alloc i = 0 then 0 else c i / alloc i
  have hw0 : ∀ i ∈ (Finset.univ : Finset (Fin d)), 0 ≤ w i :=
    fun i _ ↦ div_nonneg (ha i) hn.le
  have hw1 : ∑ i ∈ (Finset.univ : Finset (Fin d)), w i = 1 := by
    simp only [w, ← Finset.sum_div, hsum, div_self hn.ne']
  have hz0 : ∀ i ∈ (Finset.univ : Finset (Fin d)), 0 ≤ z i := by
    intro i _
    dsimp only [z]
    split_ifs with h0
    · exact le_rfl
    · exact div_nonneg (hc.1 i) (ha i)
  have hsum_wz : ∑ i, w i * z i ≤ B / n := by
    have hterm : ∀ i : Fin d, w i * z i ≤ c i / n := by
      intro i
      dsimp only [w, z]
      split_ifs with h0
      · simp only [h0, zero_div, mul_zero]
        exact div_nonneg (hc.1 i) hn.le
      · have hcancel : (alloc i / n) * (c i / alloc i) = c i / n := by field_simp
        exact hcancel.le
    calc ∑ i, w i * z i ≤ ∑ i, c i / n := Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (∑ i, c i) / n := (Finset.sum_div ..).symm
      _ ≤ B / n := div_le_div_of_nonneg_right hc.2 hn.le
  have hstrict : ∏ i, z i ^ w i < B / n := by
    rcases hsum_wz.lt_or_eq with hlt | heq
    · exact lt_of_le_of_lt
        (Real.geom_mean_le_arith_mean_weighted Finset.univ w z hw0 hw1 hz0) hlt
    · rw [← heq]
      rw [Real.geom_mean_lt_arith_mean_weighted_iff_of_nonneg' Finset.univ w z hw0 hw1 hz0]
      rcases hne with ⟨j, hj0, hjne⟩
      refine ⟨j, Finset.mem_univ j, div_ne_zero hj0 hn.ne', ?_⟩
      rw [heq]
      dsimp only [z]
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hj0 h))]
      intro hdiv
      apply hjne
      have : c j = (B / n) * alloc j := (div_eq_iff hj0).mp hdiv
      rw [this, div_mul_eq_mul_div]
  have hfactor : ∀ i : Fin d,
      (c i) ^ (alloc i / n) = z i ^ w i * (alloc i) ^ (alloc i / n) := by
    intro i
    dsimp only [w, z]
    split_ifs with h0
    · simp [h0]
    · rw [← Real.mul_rpow (div_nonneg (hc.1 i) (ha i)) (ha i), div_mul_cancel₀ _ h0]
  have hprod_eq : ∏ i, (c i) ^ (alloc i / n) =
      (∏ i, z i ^ w i) * ∏ i, (alloc i) ^ (alloc i / n) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ hfactor i
  have hbase_lt : ∏ i, (c i) ^ (alloc i / n) < (B / n) * ∏ i, (alloc i) ^ (alloc i / n) := by
    rw [hprod_eq]
    exact mul_lt_mul_of_pos_right hstrict (prod_rpow_self_pos ha)
  have hpow := Real.rpow_lt_rpow (Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hc.1 i) _)
    hbase_lt hn
  have hlhs : (∏ i, (c i) ^ (alloc i / n)) ^ n = recoveryProb c alloc := by
    rw [finset_prod_rpow _ _ _ (fun i _ ↦ Real.rpow_nonneg (hc.1 i) _)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Real.rpow_mul (hc.1 i), div_mul_cancel₀ _ hn.ne']
  have hrhs : ((B / n) * ∏ i, (alloc i) ^ (alloc i / n)) ^ n = lagrangianFormula d B n alloc := by
    rw [Real.mul_rpow (div_nonneg hB.le hn.le) (prod_rpow_self_pos ha).le,
      finset_prod_rpow _ _ _ (fun i _ ↦ Real.rpow_nonneg (ha i) _)]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Real.rpow_mul (ha i), div_mul_cancel₀ _ hn.ne']
  rwa [hlhs, hrhs] at hpow

/-- Evaluating `lagrangianFormula` at the uniform allocation `n_i = n / d` gives `(B / d) ^ n`. -/
theorem lagrangianFormula_uniform {d : ℕ} {B n : ℝ} (hd : 0 < d) (hB : 0 < B) (hn : 0 < n) :
    lagrangianFormula d B n (uniformAlloc d n) = (B / (d : ℝ)) ^ n := by
  have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  unfold lagrangianFormula uniformAlloc
  have hprod : ∏ _i : Fin d, (n / (d : ℝ)) ^ (n / (d : ℝ)) = (n / (d : ℝ)) ^ n := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hn.le hdpos.le),
      div_mul_cancel₀ n hdpos.ne']
  rw [hprod, ← Real.mul_rpow (div_nonneg hB.le hn.le) (div_nonneg hn.le hdpos.le)]
  congr 1
  field_simp

/-! ### Theorem 1: Recovery decays in the diversity dimension -/

/-- **Theorem 1** (`\label{thm:decay}`, `main.tex:884-900`): with uniform fragment distribution
`n_i = n / d`, the maximum recovery probability over capacity vectors `c ∈ [0, 1]^d` satisfying
`∑ i, c i ≤ B` (`B ∈ (0, d)`) is `(B / d) ^ n`, attained at `c_i = B / d`. -/
theorem isGreatest_recoveryProb_uniform {d : ℕ} {B n : ℝ}
    (hd : 0 < d) (hB0 : 0 < B) (hBd : B < (d : ℝ)) (hn : 0 ≤ n) :
    IsGreatest ((fun c ↦ recoveryProb c (uniformAlloc d n)) '' feasibleCapacities d B)
      ((B / (d : ℝ)) ^ n) := by
  have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  constructor
  · refine ⟨fun _ ↦ B / (d : ℝ), const_div_mem_feasibleCapacities hd hB0.le hBd.le, ?_⟩
    dsimp only
    rw [recoveryProb_const (div_nonneg hB0.le hdpos.le) (uniformAlloc_nonneg hn),
      sum_uniformAlloc hd]
  · rintro _ ⟨c, hc, rfl⟩
    rcases hn.eq_or_lt with rfl | hnpos
    · simp [recoveryProb, uniformAlloc]
    · calc recoveryProb c (uniformAlloc d n)
          ≤ lagrangianFormula d B n (uniformAlloc d n) :=
            weighted_amgm_recovery_bound hB0 hnpos (uniformAlloc_nonneg hnpos.le)
              (sum_uniformAlloc hd) (feasibleCapacities_subset_unconstrained d B hc)
        _ = (B / (d : ℝ)) ^ n := lagrangianFormula_uniform hd hB0 hnpos

/-- **Theorem 1 (supremum form)** (`\label{thm:decay}`, `main.tex:884-900`):
`maxRecoveryProbUniform d B n = (B / d) ^ n`. -/
theorem maxRecoveryProbUniform_eq {d : ℕ} {B n : ℝ}
    (hd : 0 < d) (hB0 : 0 < B) (hBd : B < (d : ℝ)) (hn : 0 ≤ n) :
    maxRecoveryProbUniform d B n = (B / (d : ℝ)) ^ n :=
  (isGreatest_recoveryProb_uniform hd hB0 hBd hn).csSup_eq

/-- **Theorem 1 (exact natural-number fragments)** (`\label{thm:decay}`, `main.tex:884-900`):
when `n = d * m` with `m` fragments assigned to each of the `d` medium types, the maximum
recovery probability over `feasibleCapacities d B` is `(B / d) ^ (d * m)`. -/
theorem isGreatest_natRecoveryProb_uniform {d m : ℕ} {B : ℝ}
    (hd : 0 < d) (hB0 : 0 < B) (hBd : B < (d : ℝ)) :
    IsGreatest ((fun c ↦ natRecoveryProb c (fun _ : Fin d ↦ m)) '' feasibleCapacities d B)
      ((B / (d : ℝ)) ^ (d * m)) := by
  have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have halloc : (fun _ : Fin d ↦ (m : ℝ)) = uniformAlloc d ((d * m : ℕ) : ℝ) := by
    funext _
    simp only [uniformAlloc, Nat.cast_mul, mul_div_cancel_left₀ _ hdpos.ne']
  have himg : ((fun c ↦ natRecoveryProb c (fun _ : Fin d ↦ m)) '' feasibleCapacities d B) =
      ((fun c ↦ recoveryProb c (uniformAlloc d ((d * m : ℕ) : ℝ))) '' feasibleCapacities d B) := by
    ext y
    constructor
    · rintro ⟨c, hc, rfl⟩
      exact ⟨c, hc, by dsimp only; rw [natRecoveryProb_eq_recoveryProb, halloc]⟩
    · rintro ⟨c, hc, rfl⟩
      exact ⟨c, hc, by dsimp only; rw [natRecoveryProb_eq_recoveryProb, halloc]⟩
  rw [himg, ← Real.rpow_natCast]
  exact isGreatest_recoveryProb_uniform hd hB0 hBd (Nat.cast_nonneg _)

/-- Strict decay of `maxRecoveryProbUniform` in the diversity dimension `d` for `B < d₁ < d₂`
and `0 < n` (`main.tex:884-892`). -/
theorem maxRecoveryProbUniform_strictAnti {d₁ d₂ : ℕ} {B n : ℝ}
    (hB0 : 0 < B) (hBd₁ : B < (d₁ : ℝ)) (hd₁₂ : d₁ < d₂) (hn : 0 < n) :
    maxRecoveryProbUniform d₂ B n < maxRecoveryProbUniform d₁ B n := by
  have hd₁ : 0 < d₁ := Nat.cast_pos.mp (hB0.trans hBd₁)
  have hd₂ : 0 < d₂ := lt_trans hd₁ hd₁₂
  have hBd₂ : B < (d₂ : ℝ) := lt_trans hBd₁ (Nat.cast_lt.mpr hd₁₂)
  rw [maxRecoveryProbUniform_eq hd₂ hB0 hBd₂ hn.le,
    maxRecoveryProbUniform_eq hd₁ hB0 hBd₁ hn.le]
  refine Real.rpow_lt_rpow (div_nonneg hB0.le (Nat.cast_nonneg d₂)) ?_ hn
  exact div_lt_div_of_pos_left hB0 (Nat.cast_pos.mpr hd₁) (Nat.cast_lt.mpr hd₁₂)

/-- Asymptotic decay of `maxRecoveryProbUniform d B n` to `0` as `d → ∞` for fixed `0 < B`,
`0 < n` (`main.tex:884-892`). -/
theorem tendsto_maxRecoveryProbUniform_zero {B n : ℝ} (hB0 : 0 < B) (hn : 0 < n) :
    Tendsto (fun d : ℕ ↦ maxRecoveryProbUniform d B n) atTop (𝓝 0) := by
  have hdiv : Tendsto (fun d : ℕ ↦ B / (d : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hpow : Tendsto (fun d : ℕ ↦ (B / (d : ℝ)) ^ n) atTop (𝓝 0) := by
    have hcomp := (Real.continuous_rpow_const hn.le).continuousAt.tendsto.comp hdiv
    simpa [Function.comp_def, Real.zero_rpow hn.ne'] using hcomp
  refine hpow.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop ⌈B⌉₊] with d hd
  have hBd : B < (d : ℝ) := lt_of_le_of_lt (Nat.le_ceil B) (Nat.cast_lt.mpr hd)
  have hdpos : 0 < d := Nat.cast_pos.mp (hB0.trans hBd)
  exact (maxRecoveryProbUniform_eq hdpos hB0 hBd hn.le).symm

/-! ### Lagrangian analysis, box-constraint formalization notes, and minimax optimality -/

/-- Unconstrained Lagrangian identity (`main.tex:903-905`): over `unconstrainedCapacities d B`
(without the box cap `c i ≤ 1`), the maximum recovery probability for any nonnegative allocation
summing to `n > 0` is `lagrangianFormula d B n alloc = (B / n) ^ n * ∏ i, (alloc i) ^ (alloc i)`. -/
theorem isGreatest_recoveryProb_unconstrained {d : ℕ} {B n : ℝ} {alloc : Fin d → ℝ}
    (hB : 0 < B) (hn : 0 < n) (ha : ∀ i, 0 ≤ alloc i) (hsum : ∑ i, alloc i = n) :
    IsGreatest ((fun c ↦ recoveryProb c alloc) '' unconstrainedCapacities d B)
      (lagrangianFormula d B n alloc) := by
  constructor
  · refine ⟨fun i ↦ B * alloc i / n, ?_, ?_⟩
    · refine ⟨fun i ↦ div_nonneg (mul_nonneg hB.le (ha i)) hn.le, ?_⟩
      rw [← Finset.sum_div, ← Finset.mul_sum, hsum, mul_div_cancel_right₀ B hn.ne']
    · unfold recoveryProb lagrangianFormula
      have hterm : ∀ i : Fin d,
          (B * alloc i / n) ^ (alloc i) = (B / n) ^ (alloc i) * (alloc i) ^ (alloc i) := by
        intro i
        rw [mul_div_right_comm, Real.mul_rpow (div_nonneg hB.le hn.le) (ha i)]
      simp_rw [hterm]
      rw [Finset.prod_mul_distrib, ← Real.rpow_sum_of_pos (div_pos hB hn), hsum]
  · rintro _ ⟨c, hc, rfl⟩
    exact weighted_amgm_recovery_bound hB hn ha hsum hc

/-- Under the box constraint `c ∈ [0, 1]^d`, the Lagrangian formula is always an upper bound
on `maxRecoveryProb d B alloc` (`main.tex:903-905`). -/
theorem maxRecoveryProb_le_lagrangianFormula {d : ℕ} {B n : ℝ} {alloc : Fin d → ℝ}
    (hB : 0 < B) (hn : 0 < n) (ha : ∀ i, 0 ≤ alloc i) (hsum : ∑ i, alloc i = n) :
    maxRecoveryProb d B alloc ≤ lagrangianFormula d B n alloc := by
  obtain ⟨c, hc, heq⟩ := exists_maxRecoveryProb_eq hB.le ha
  rw [← heq]
  exact weighted_amgm_recovery_bound hB hn ha hsum (feasibleCapacities_subset_unconstrained d B hc)

/-- Exact characterization of when the Lagrangian formula (`main.tex:905`) equals the true
box-constrained maximum `maxRecoveryProb d B alloc`: equality holds if and only if
`∀ i, B * alloc i ≤ n` (so the unconstrained maximizer `c_i^* = B * alloc i / n` lies in
`[0, 1]^d`). -/
theorem maxRecoveryProb_eq_lagrangianFormula_iff {d : ℕ} {B n : ℝ} {alloc : Fin d → ℝ}
    (hB : 0 < B) (hn : 0 < n) (ha : ∀ i, 0 ≤ alloc i) (hsum : ∑ i, alloc i = n) :
    maxRecoveryProb d B alloc = lagrangianFormula d B n alloc ↔ ∀ i, B * alloc i ≤ n := by
  constructor
  · intro heq i
    by_contra hlt
    push Not at hlt
    have hi_pos : 0 < alloc i := by
      by_contra hle
      push Not at hle
      have h0 : alloc i = 0 := le_antisymm hle (ha i)
      rw [h0, mul_zero] at hlt
      exact not_lt_of_ge hn.le hlt
    obtain ⟨c, hc, hc_eq⟩ := exists_maxRecoveryProb_eq hB.le ha
    have hne : c i ≠ B * alloc i / n := by
      have hgt1 : 1 < B * alloc i / n := (one_lt_div hn).mpr hlt
      exact ne_of_lt (lt_of_le_of_lt (hc.1 i).2 hgt1)
    have hlt_max : recoveryProb c alloc < lagrangianFormula d B n alloc :=
      weighted_amgm_recovery_strict hB hn ha hsum
        (feasibleCapacities_subset_unconstrained d B hc) ⟨i, hi_pos.ne', hne⟩
    rw [hc_eq, heq] at hlt_max
    exact lt_irrefl _ hlt_max
  · intro hcap
    apply le_antisymm (maxRecoveryProb_le_lagrangianFormula hB hn ha hsum)
    have hc_mem : (fun i ↦ B * alloc i / n) ∈ feasibleCapacities d B := by
      refine ⟨fun i ↦ ⟨div_nonneg (mul_nonneg hB.le (ha i)) hn.le, (div_le_one hn).mpr (hcap i)⟩,
        ?_⟩
      rw [← Finset.sum_div, ← Finset.mul_sum, hsum, mul_div_cancel_right₀ B hn.ne']
    have hval : recoveryProb (fun i ↦ B * alloc i / n) alloc = lagrangianFormula d B n alloc := by
      unfold recoveryProb lagrangianFormula
      have hterm : ∀ i : Fin d,
          (B * alloc i / n) ^ (alloc i) = (B / n) ^ (alloc i) * (alloc i) ^ (alloc i) := by
        intro i
        rw [mul_div_right_comm, Real.mul_rpow (div_nonneg hB.le hn.le) (ha i)]
      simp_rw [hterm]
      rw [Finset.prod_mul_distrib, ← Real.rpow_sum_of_pos (div_pos hB hn), hsum]
    rw [← hval]
    exact recoveryProb_le_maxRecoveryProb hc_mem ha

/-- Concrete boundary counterexample to unconditional equality in the Lagrangian formula
(`main.tex:905`) under `c ∈ [0, 1]^d`: with `d = 2`, `B = 3 / 2 ∈ (0, 2)`, `n = 2`, and
allocation `![2, 0]`, the true box-constrained maximum is `1`, whereas `lagrangianFormula`
evaluates to `9 / 4 > 1`. -/
theorem lagrangianFormula_counterexample_boundary :
    (0 < (3 / 2 : ℝ) ∧ (3 / 2 : ℝ) < (2 : ℕ)) ∧
    (∀ i : Fin 2, 0 ≤ (![2, 0] : Fin 2 → ℝ) i) ∧
    (∑ i : Fin 2, (![2, 0] : Fin 2 → ℝ) i = 2) ∧
    maxRecoveryProb 2 (3 / 2) (![2, 0] : Fin 2 → ℝ) = 1 ∧
    lagrangianFormula 2 (3 / 2) 2 (![2, 0] : Fin 2 → ℝ) = 9 / 4 ∧
    maxRecoveryProb 2 (3 / 2) (![2, 0] : Fin 2 → ℝ) <
      lagrangianFormula 2 (3 / 2) 2 (![2, 0] : Fin 2 → ℝ) := by
  let alloc : Fin 2 → ℝ := ![2, 0]
  have ha : ∀ i, 0 ≤ alloc i := by
    intro i
    fin_cases i <;> norm_num [alloc]
  have hsum : ∑ i, alloc i = 2 := by
    simp [Fin.sum_univ_two, alloc]
  have hmax : maxRecoveryProb 2 (3 / 2) alloc = 1 := by
    apply le_antisymm
    · obtain ⟨c, hc, heq⟩ := exists_maxRecoveryProb_eq (by norm_num : (0 : ℝ) ≤ 3 / 2) ha
      rw [← heq]
      exact recoveryProb_le_one hc.1 ha
    · have hc : (![1, 0] : Fin 2 → ℝ) ∈ feasibleCapacities 2 (3 / 2) := by
        refine ⟨fun i ↦ ?_, ?_⟩
        · fin_cases i <;> norm_num
        · norm_num [Fin.sum_univ_two]
      have hval : recoveryProb (![1, 0] : Fin 2 → ℝ) alloc = 1 := by
        simp [recoveryProb, Fin.prod_univ_two, alloc]
      rw [← hval]
      exact recoveryProb_le_maxRecoveryProb hc ha
  have hlag : lagrangianFormula 2 (3 / 2) 2 alloc = 9 / 4 := by
    unfold lagrangianFormula
    simp only [Fin.prod_univ_two, alloc, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.rpow_zero, mul_one]
    norm_num
  refine ⟨⟨by norm_num, by norm_num⟩, ha, hsum, hmax, hlag, ?_⟩
  linarith

/-- Concrete strictly positive counterexample to unconditional equality in the Lagrangian formula
(`main.tex:905`) using the paper's own parameter regime (`d = 4`, `B = 2`, `n = 8`,
`main.tex:917-920`) and strictly positive allocation `![5, 1, 1, 1]`: the true box-constrained
maximum is `1 / 27`, strictly less than `lagrangianFormula 4 2 8 ![5, 1, 1, 1] = 3125 / 65536`. -/
theorem lagrangianFormula_counterexample_pos :
    (0 < (2 : ℝ) ∧ (2 : ℝ) < (4 : ℕ)) ∧
    (∀ i : Fin 4, 0 < (![5, 1, 1, 1] : Fin 4 → ℝ) i) ∧
    (∑ i : Fin 4, (![5, 1, 1, 1] : Fin 4 → ℝ) i = 8) ∧
    maxRecoveryProb 4 2 (![5, 1, 1, 1] : Fin 4 → ℝ) = 1 / 27 ∧
    lagrangianFormula 4 2 8 (![5, 1, 1, 1] : Fin 4 → ℝ) = 3125 / 65536 ∧
    maxRecoveryProb 4 2 (![5, 1, 1, 1] : Fin 4 → ℝ) <
      lagrangianFormula 4 2 8 (![5, 1, 1, 1] : Fin 4 → ℝ) := by
  let alloc : Fin 4 → ℝ := ![5, 1, 1, 1]
  have hapos : ∀ i, 0 < alloc i := by
    intro i
    fin_cases i <;> norm_num [alloc]
  have ha : ∀ i, 0 ≤ alloc i := fun i ↦ (hapos i).le
  have hsum : ∑ i, alloc i = 8 := by
    norm_num [Fin.sum_univ_four, alloc]
  have hmax : maxRecoveryProb 4 2 alloc = 1 / 27 := by
    apply le_antisymm
    · obtain ⟨c, hc, heq⟩ := exists_maxRecoveryProb_eq (by norm_num : (0 : ℝ) ≤ 2) ha
      rw [← heq]
      have hrec : recoveryProb c alloc = c 0 ^ 5 * (c 1 * c 2 * c 3) := by
        have h0 : alloc 0 = 5 := by norm_num [alloc]
        have h1 : alloc 1 = 1 := by norm_num [alloc]
        have h2 : alloc 2 = 1 := by norm_num [alloc]
        have h3 : alloc 3 = 1 := by norm_num [alloc]
        unfold recoveryProb
        rw [Fin.prod_univ_four, h0, h1, h2, h3, Real.rpow_one, Real.rpow_one, Real.rpow_one]
        have h5 : (c 0) ^ (5 : ℝ) = (c 0) ^ (5 : ℕ) := by simp
        rw [h5]
        ring
      rw [hrec]
      have hc0_0 : 0 ≤ c 0 := (hc.1 0).1
      have hc0_1 : c 0 ≤ 1 := (hc.1 0).2
      have hc1_0 : 0 ≤ c 1 := (hc.1 1).1
      have hc2_0 : 0 ≤ c 2 := (hc.1 2).1
      have hc3_0 : 0 ≤ c 3 := (hc.1 3).1
      have hsumc : c 0 + c 1 + c 2 + c 3 ≤ 2 := by
        have := hc.2
        rw [Fin.sum_univ_four] at this
        linarith
      -- AM-GM on (c 1, c 2, c 3): c 1 * c 2 * c 3 ≤ ((c 1 + c 2 + c 3) / 3) ^ 3
      have hamgm3 : c 1 * c 2 * c 3 ≤ ((2 - c 0) / 3) ^ 3 := by
        let v : Fin 3 → ℝ := ![c 1, c 2, c 3]
        have hv0_eq : v 0 = c 1 := rfl
        have hv1_eq : v 1 = c 2 := rfl
        have hv2_eq : v 2 = c 3 := rfl
        have hv0 : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ v i := by
          intro i _
          fin_cases i <;> simpa [v]
        have h3 := Real.geom_mean_le_arith_mean_weighted Finset.univ
          (fun _ : Fin 3 ↦ (1 / 3 : ℝ)) v (fun _ _ ↦ by norm_num)
          (by norm_num [Fin.sum_univ_three]) hv0
        have h3pow := pow_le_pow_left₀
          (Finset.prod_nonneg fun i hi ↦ Real.rpow_nonneg (hv0 i hi) _) h3 3
        have hlhs3 : (∏ i : Fin 3, (v i) ^ (1 / 3 : ℝ)) ^ 3 = c 1 * c 2 * c 3 := by
          rw [Fin.prod_univ_three, hv0_eq, hv1_eq, hv2_eq, mul_pow, mul_pow]
          have hr : ∀ x : ℝ, 0 ≤ x → (x ^ (1 / 3 : ℝ)) ^ 3 = x := fun x hx ↦ by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
            norm_num
          rw [hr _ hc1_0, hr _ hc2_0, hr _ hc3_0]
        rw [hlhs3] at h3pow
        have hrhs3 : ∑ i : Fin 3, (1 / 3 : ℝ) * v i ≤ (2 - c 0) / 3 := by
          rw [Fin.sum_univ_three, hv0_eq, hv1_eq, hv2_eq]
          linarith
        have hsum_nonneg : 0 ≤ ∑ i : Fin 3, (1 / 3 : ℝ) * v i :=
          Finset.sum_nonneg fun i hi ↦ mul_nonneg (by norm_num) (hv0 i hi)
        exact h3pow.trans (pow_le_pow_left₀ hsum_nonneg hrhs3 3)
      -- Elementary polynomial bound: t^5 * (2 - t)^3 ≤ 1 for t ∈ [0, 1]
      -- since with s = 1 - t ∈ [0, 1], t^5 (2 - t)^3 = (1 - s)^2 (1 - s^2)^3 ≤ 1.
      have hpoly : c 0 ^ 5 * (2 - c 0) ^ 3 ≤ 1 := by
        set s := 1 - c 0
        have hs0 : 0 ≤ s := by linarith
        have hs1 : s ≤ 1 := by linarith
        have hfac : c 0 ^ 5 * (2 - c 0) ^ 3 = (1 - s) ^ 2 * (1 - s ^ 2) ^ 3 := by
          dsimp only [s]; ring
        rw [hfac]
        have h1 : (1 - s) ^ 2 ≤ 1 := by nlinarith
        have h2 : 0 ≤ 1 - s ^ 2 := by nlinarith
        have h3 : (1 - s ^ 2) ^ 3 ≤ 1 := pow_le_one₀ h2 (by nlinarith)
        calc (1 - s) ^ 2 * (1 - s ^ 2) ^ 3
            ≤ 1 * (1 - s ^ 2) ^ 3 := mul_le_mul_of_nonneg_right h1 (pow_nonneg h2 3)
          _ ≤ 1 := by linarith
      calc c 0 ^ 5 * (c 1 * c 2 * c 3)
          ≤ c 0 ^ 5 * ((2 - c 0) / 3) ^ 3 :=
            mul_le_mul_of_nonneg_left hamgm3 (pow_nonneg hc0_0 5)
        _ = (c 0 ^ 5 * (2 - c 0) ^ 3) / 27 := by ring
        _ ≤ 1 / 27 := div_le_div_of_nonneg_right hpoly (by norm_num)
    · have hc : (![1, 1 / 3, 1 / 3, 1 / 3] : Fin 4 → ℝ) ∈ feasibleCapacities 4 2 := by
        refine ⟨fun i ↦ ?_, ?_⟩
        · fin_cases i <;> norm_num
        · norm_num [Fin.sum_univ_four]
      have hval : recoveryProb (![1, 1 / 3, 1 / 3, 1 / 3] : Fin 4 → ℝ) alloc = 1 / 27 := by
        have h0 : alloc 0 = 5 := by norm_num [alloc]
        have h1 : alloc 1 = 1 := by norm_num [alloc]
        have h2 : alloc 2 = 1 := by norm_num [alloc]
        have h3 : alloc 3 = 1 := by norm_num [alloc]
        unfold recoveryProb
        rw [Fin.prod_univ_four, h0, h1, h2, h3]
        norm_num
      rw [← hval]
      exact recoveryProb_le_maxRecoveryProb hc ha
  have hlag : lagrangianFormula 4 2 8 alloc = 3125 / 65536 := by
    have h0 : alloc 0 = 5 := by norm_num [alloc]
    have h1 : alloc 1 = 1 := by norm_num [alloc]
    have h2 : alloc 2 = 1 := by norm_num [alloc]
    have h3 : alloc 3 = 1 := by norm_num [alloc]
    unfold lagrangianFormula
    rw [Fin.prod_univ_four, h0, h1, h2, h3]
    have h5 : (5 : ℝ) ^ (5 : ℝ) = (5 : ℝ) ^ (5 : ℕ) := by simp
    have h8 : ((2 : ℝ) / 8) ^ (8 : ℝ) = ((2 : ℝ) / 8) ^ (8 : ℕ) := by simp
    rw [h5, h8]
    norm_num
  refine ⟨⟨by norm_num, by norm_num⟩, hapos, hsum, hmax, hlag, ?_⟩
  change maxRecoveryProb 4 2 alloc < lagrangianFormula 4 2 8 alloc
  linarith

/-- Strict-convexity minimization of the Lagrangian formula (`main.tex:905-908`): by strict
convexity of `x ↦ x * log x` on `[0, ∞)`, `lagrangianFormula d B n alloc` is minimized over
nonnegative allocations summing to `n` at the uniform allocation `uniformAlloc d n`. -/
theorem lagrangianFormula_uniform_le {d : ℕ} {B n : ℝ} {alloc : Fin d → ℝ}
    (hd : 0 < d) (hB : 0 < B) (hn : 0 < n) (ha : ∀ i, 0 ≤ alloc i) (hsum : ∑ i, alloc i = n) :
    lagrangianFormula d B n (uniformAlloc d n) ≤ lagrangianFormula d B n alloc := by
  have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  -- Compare logs of the product factors using Jensen's inequality on `x ↦ x * log x`.
  have hjensen := Real.convexOn_mul_log.map_sum_le
    (t := Finset.univ) (w := fun _ : Fin d ↦ (1 : ℝ) / (d : ℝ)) (p := alloc)
    (fun _ _ ↦ div_nonneg zero_le_one hdpos.le)
    (by simp [Finset.sum_const, hdpos.ne'])
    (fun i _ ↦ ha i)
  simp only [smul_eq_mul] at hjensen
  have havg : ∑ i : Fin d, (1 / (d : ℝ)) * alloc i = n / (d : ℝ) := by
    rw [← Finset.mul_sum, hsum, one_div, inv_mul_eq_div]
  rw [havg] at hjensen
  have hmul : (d : ℝ) * ((n / (d : ℝ)) * Real.log (n / (d : ℝ))) ≤
      ∑ i : Fin d, alloc i * Real.log (alloc i) := by
    have h1 := mul_le_mul_of_nonneg_left hjensen hdpos.le
    rw [Finset.mul_sum] at h1
    have h2 : ∑ i : Fin d, (d : ℝ) * ((1 / (d : ℝ)) * (alloc i * Real.log (alloc i))) =
        ∑ i : Fin d, alloc i * Real.log (alloc i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      field_simp
    rwa [h2] at h1
  have hexp := Real.exp_le_exp.mpr hmul
  have hlhs_exp : Real.exp ((d : ℝ) * ((n / (d : ℝ)) * Real.log (n / (d : ℝ)))) =
      ∏ _i : Fin d, (n / (d : ℝ)) ^ (n / (d : ℝ)) := by
    have hnd : 0 < n / (d : ℝ) := div_pos hn hdpos
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.rpow_natCast, ← Real.rpow_mul hnd.le, Real.rpow_def_of_pos hnd]
    congr 1
    ring
  have hrhs_exp : Real.exp (∑ i : Fin d, alloc i * Real.log (alloc i)) =
      ∏ i : Fin d, (alloc i) ^ (alloc i) := by
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rcases (ha i).eq_or_lt with h0 | hpos
    · simp [← h0]
    · rw [Real.rpow_def_of_pos hpos, mul_comm]
  rw [hlhs_exp, hrhs_exp] at hexp
  unfold lagrangianFormula uniformAlloc
  exact mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg (div_nonneg hB.le hn.le) n)

/-- Strict uniqueness of the uniform minimizer of `lagrangianFormula` (`main.tex:905-908`),
following from `Real.strictConvexOn_mul_log`. -/
theorem lagrangianFormula_uniform_lt_of_ne {d : ℕ} {B n : ℝ} {alloc : Fin d → ℝ}
    (hd : 0 < d) (hB : 0 < B) (hn : 0 < n) (ha : ∀ i, 0 ≤ alloc i) (hsum : ∑ i, alloc i = n)
    (hne : alloc ≠ uniformAlloc d n) :
    lagrangianFormula d B n (uniformAlloc d n) < lagrangianFormula d B n alloc := by
  have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hex : ∃ j ∈ (Finset.univ : Finset (Fin d)),
      ∃ k ∈ (Finset.univ : Finset (Fin d)), alloc j ≠ alloc k := by
    by_contra hall
    push Not at hall
    have h0 : Fin d := ⟨0, hd⟩
    have hconst : ∀ i : Fin d, alloc i = alloc h0 := fun i ↦ hall i (Finset.mem_univ i) h0
      (Finset.mem_univ h0)
    have hsum' : (d : ℝ) * alloc h0 = n := by
      rw [← hsum]
      simp only [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hval : alloc h0 = n / (d : ℝ) := (eq_div_iff hdpos.ne').mpr (by linarith)
    apply hne
    funext i
    rw [hconst i, hval]
    rfl
  have hjensen := Real.strictConvexOn_mul_log.map_sum_lt
    (t := Finset.univ) (w := fun _ : Fin d ↦ (1 : ℝ) / (d : ℝ)) (p := alloc)
    (fun _ _ ↦ div_pos zero_lt_one hdpos)
    (by simp [Finset.sum_const, hdpos.ne'])
    (fun i _ ↦ ha i) hex
  simp only [smul_eq_mul] at hjensen
  have havg : ∑ i : Fin d, (1 / (d : ℝ)) * alloc i = n / (d : ℝ) := by
    rw [← Finset.mul_sum, hsum, one_div, inv_mul_eq_div]
  rw [havg] at hjensen
  have hmul : (d : ℝ) * ((n / (d : ℝ)) * Real.log (n / (d : ℝ))) <
      ∑ i : Fin d, alloc i * Real.log (alloc i) := by
    have h1 := mul_lt_mul_of_pos_left hjensen hdpos
    rw [Finset.mul_sum] at h1
    have h2 : ∑ i : Fin d, (d : ℝ) * ((1 / (d : ℝ)) * (alloc i * Real.log (alloc i))) =
        ∑ i : Fin d, alloc i * Real.log (alloc i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      field_simp
    rwa [h2] at h1
  have hexp := Real.exp_lt_exp.mpr hmul
  have hlhs_exp : Real.exp ((d : ℝ) * ((n / (d : ℝ)) * Real.log (n / (d : ℝ)))) =
      ∏ _i : Fin d, (n / (d : ℝ)) ^ (n / (d : ℝ)) := by
    have hnd : 0 < n / (d : ℝ) := div_pos hn hdpos
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.rpow_natCast, ← Real.rpow_mul hnd.le, Real.rpow_def_of_pos hnd]
    congr 1
    ring
  have hrhs_exp : Real.exp (∑ i : Fin d, alloc i * Real.log (alloc i)) =
      ∏ i : Fin d, (alloc i) ^ (alloc i) := by
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rcases (ha i).eq_or_lt with h0 | hpos
    · simp [← h0]
    · rw [Real.rpow_def_of_pos hpos, mul_comm]
  rw [hlhs_exp, hrhs_exp] at hexp
  unfold lagrangianFormula uniformAlloc
  exact mul_lt_mul_of_pos_left hexp (Real.rpow_pos_of_pos (div_pos hB hn) n)

/-- **Defender-optimality of uniform allocation (minimax theorem)** (`main.tex:903-908`):
unconditionally under the box constraint `c ∈ [0, 1]^d` and for every `B ∈ (0, d)`, uniform
fragment distribution `n_i = n / d` minimizes `maxRecoveryProb d B alloc` over all nonnegative
allocations summing to `n`. -/
theorem uniform_minimax_le {d : ℕ} {B n : ℝ} {alloc : Fin d → ℝ}
    (hd : 0 < d) (hB0 : 0 < B) (hBd : B < (d : ℝ)) (hn : 0 ≤ n)
    (ha : ∀ i, 0 ≤ alloc i) (hsum : ∑ i, alloc i = n) :
    maxRecoveryProbUniform d B n ≤ maxRecoveryProb d B alloc := by
  have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  rw [maxRecoveryProbUniform_eq hd hB0 hBd hn]
  have hval : recoveryProb (fun _ : Fin d ↦ B / (d : ℝ)) alloc = (B / (d : ℝ)) ^ n := by
    rw [recoveryProb_const (div_nonneg hB0.le hdpos.le) ha, hsum]
  rw [← hval]
  exact recoveryProb_le_maxRecoveryProb (const_div_mem_feasibleCapacities hd hB0.le hBd.le) ha

/-- **Strict uniqueness of the defender's minimax strategy** (`main.tex:903-908`): under the true
box constraint `c ∈ [0, 1]^d` and for every `B ∈ (0, d)` and `n > 0`, any non-uniform fragment
allocation suffers a strictly higher worst-case recovery probability than `uniformAlloc d n`. -/
theorem uniform_minimax_strict {d : ℕ} {B n : ℝ} {alloc : Fin d → ℝ}
    (hd : 0 < d) (hB0 : 0 < B) (hBd : B < (d : ℝ)) (hn : 0 < n)
    (ha : ∀ i, 0 ≤ alloc i) (hsum : ∑ i, alloc i = n) (hne : alloc ≠ uniformAlloc d n) :
    maxRecoveryProbUniform d B n < maxRecoveryProb d B alloc := by
  have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  -- Step 1: Extract two indices `i, j` with `alloc i > alloc j`.
  have havg_sum : ∑ k : Fin d, uniformAlloc d n k = ∑ k : Fin d, alloc k := by
    rw [sum_uniformAlloc hd, hsum]
  have hex_gt : ∃ i : Fin d, n / (d : ℝ) < alloc i := by
    by_contra hle
    push Not at hle
    have heq : ∀ k ∈ (Finset.univ : Finset (Fin d)), alloc k = uniformAlloc d n k :=
      (Finset.sum_eq_sum_iff_of_le (fun k _ ↦ hle k)).mp havg_sum.symm
    exact hne (funext fun k ↦ heq k (Finset.mem_univ k))
  have hex_lt : ∃ j : Fin d, alloc j < n / (d : ℝ) := by
    by_contra hge
    push Not at hge
    have heq : ∀ k ∈ (Finset.univ : Finset (Fin d)), uniformAlloc d n k = alloc k :=
      (Finset.sum_eq_sum_iff_of_le (fun k _ ↦ hge k)).mp havg_sum
    exact hne (funext fun k ↦ (heq k (Finset.mem_univ k)).symm)
  rcases hex_gt with ⟨i, hi⟩
  rcases hex_lt with ⟨j, hj⟩
  have hij_lt : alloc j < alloc i := lt_trans hj hi
  have hij : i ≠ j := fun h ↦ lt_irrefl _ (h ▸ hij_lt)
  -- Step 2: Perturb the interior point `r = B / d ∈ (0, 1)` along coordinates `i` and `j`.
  set r : ℝ := B / (d : ℝ)
  have hr0 : 0 < r := div_pos hB0 hdpos
  have hr1 : r < 1 := (div_lt_one hdpos).mpr hBd
  let ψ : ℝ → ℝ := fun δ ↦ alloc i * Real.log (r + δ) + alloc j * Real.log (r - δ)
  have hderiv : HasDerivAt ψ ((alloc i - alloc j) / r) 0 := by
    have h1 : HasDerivAt (fun δ : ℝ ↦ r + δ) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add r
    have h2 : HasDerivAt (fun δ : ℝ ↦ r - δ) (-1) 0 := (hasDerivAt_id (0 : ℝ)).const_sub r
    have hlog1 : HasDerivAt (fun δ : ℝ ↦ Real.log (r + δ)) (1 / r) 0 := by
      simpa using h1.log (by simpa using hr0.ne')
    have hlog2 : HasDerivAt (fun δ : ℝ ↦ Real.log (r - δ)) (-1 / r) 0 := by
      simpa using h2.log (by simpa using hr0.ne')
    have hcomb := (hlog1.const_mul (alloc i)).add (hlog2.const_mul (alloc j))
    convert hcomb using 1
    ring
  have hdpos_slope : 0 < (alloc i - alloc j) / r := div_pos (sub_pos.mpr hij_lt) hr0
  have hid_mem : Tendsto (id : ℝ → ℝ) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within id
      (tendsto_id.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun δ (hδ : 0 < δ) ↦ Set.mem_compl_singleton_iff.mpr hδ.ne')
  have hslope := (hasDerivAt_iff_tendsto_slope.mp hderiv).comp hid_mem
  have hev_pos : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < (δ - 0)⁻¹ * (ψ δ - ψ 0) :=
    hslope.eventually (Ioi_mem_nhds hdpos_slope)
  have hev_small : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < min r (1 - r) :=
    eventually_nhdsWithin_of_eventually_nhds
      (Iio_mem_nhds (lt_min hr0 (sub_pos.mpr hr1)))
  have hev_gt0 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ, hδ_slope, hδ_small, hδ_pos⟩ := (hev_pos.and (hev_small.and hev_gt0)).exists
  have hψ_gt : ψ 0 < ψ δ := by
    have hpos_mul : 0 < δ⁻¹ * (ψ δ - ψ 0) := by simpa using hδ_slope
    have hdiff : 0 < ψ δ - ψ 0 := (mul_pos_iff_of_pos_left (inv_pos.mpr hδ_pos)).mp hpos_mul
    linarith
  have hδ_r : δ < r := lt_of_lt_of_le hδ_small (min_le_left _ _)
  have hδ_1r : δ < 1 - r := lt_of_lt_of_le hδ_small (min_le_right _ _)
  have hrp_pos : 0 < r + δ := by linarith
  have hrm_pos : 0 < r - δ := by linarith
  -- Step 3: Build the feasible perturbed vector `c'` and evaluate `recoveryProb c' alloc`.
  let c' : Fin d → ℝ := Function.update (Function.update (fun _ ↦ r) i (r + δ)) j (r - δ)
  have hc'_mem : c' ∈ feasibleCapacities d B := by
    refine ⟨fun k ↦ ?_, ?_⟩
    · dsimp only [c']
      by_cases hkj : k = j
      · subst hkj; simp only [Function.update_self]; exact ⟨hrm_pos.le, by linarith⟩
      · rw [Function.update_of_ne hkj]
        by_cases hki : k = i
        · subst hki; simp only [Function.update_self]; exact ⟨hrp_pos.le, by linarith⟩
        · rw [Function.update_of_ne hki]; exact ⟨hr0.le, hr1.le⟩
    · have hsum_c' : ∑ k : Fin d, c' k = B := by
        let rest : Finset (Fin d) := (Finset.univ.erase i).erase j
        have hj_mem : j ∈ Finset.univ.erase i :=
          Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
        have hsplit : ∀ f : Fin d → ℝ, ∑ k : Fin d, f k = f i + f j + ∑ k ∈ rest, f k := by
          intro f
          rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i),
            ← Finset.add_sum_erase (Finset.univ.erase i) f hj_mem, add_assoc]
        have hrest_sum : ∑ k ∈ rest, c' k = ∑ k ∈ rest, r := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
          have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          simp only [c', Function.update_of_ne hkj, Function.update_of_ne hki]
        have hbase : ∑ k : Fin d, r = B := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, r]
          exact mul_div_cancel₀ B hdpos.ne'
        have hbase_split := hsplit (fun _ ↦ r)
        have hc'i : c' i = r + δ := by
          simp only [c', Function.update_of_ne hij, Function.update_self]
        have hc'j : c' j = r - δ := by
          simp only [c', Function.update_self]
        rw [hsplit c', hc'i, hc'j, hrest_sum]
        linarith
      exact hsum_c'.le
  have hpair_gt : r ^ (alloc i) * r ^ (alloc j) <
      (r + δ) ^ (alloc i) * (r - δ) ^ (alloc j) := by
    have hexp_lt := Real.exp_lt_exp.mpr hψ_gt
    have h0 : Real.exp (ψ 0) = r ^ (alloc i) * r ^ (alloc j) := by
      dsimp only [ψ]
      rw [add_zero, sub_zero, Real.exp_add, Real.rpow_def_of_pos hr0, Real.rpow_def_of_pos hr0,
        mul_comm (alloc i), mul_comm (alloc j)]
    have h1 : Real.exp (ψ δ) = (r + δ) ^ (alloc i) * (r - δ) ^ (alloc j) := by
      dsimp only [ψ]
      rw [Real.exp_add, Real.rpow_def_of_pos hrp_pos, Real.rpow_def_of_pos hrm_pos,
        mul_comm (alloc i), mul_comm (alloc j)]
    rwa [h0, h1] at hexp_lt
  have hrec_gt : r ^ n < recoveryProb c' alloc := by
    let rest : Finset (Fin d) := (Finset.univ.erase i).erase j
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    have hi_mem : i ∈ (Finset.univ : Finset (Fin d)) := Finset.mem_univ i
    have hprod_split : ∀ f : Fin d → ℝ,
        ∏ k : Fin d, f k = f i * f j * ∏ k ∈ rest, f k := by
      intro f
      rw [← Finset.mul_prod_erase Finset.univ f hi_mem,
        ← Finset.mul_prod_erase (Finset.univ.erase i) f hj_mem, mul_assoc]
    have hrest_eq : ∏ k ∈ rest, (c' k) ^ (alloc k) = ∏ k ∈ rest, r ^ (alloc k) := by
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      simp only [c', Function.update_of_ne hkj, Function.update_of_ne hki]
    have hrest_pos : 0 < ∏ k ∈ rest, r ^ (alloc k) :=
      Finset.prod_pos fun k _ ↦ Real.rpow_pos_of_pos hr0 _
    have hc'i : c' i = r + δ := by
      simp only [c', Function.update_of_ne hij, Function.update_self]
    have hc'j : c' j = r - δ := by
      simp only [c', Function.update_self]
    calc r ^ n = recoveryProb (fun _ ↦ r) alloc := by
            rw [recoveryProb_const hr0.le ha, hsum]
      _ = r ^ (alloc i) * r ^ (alloc j) * ∏ k ∈ rest, r ^ (alloc k) :=
            hprod_split fun k ↦ r ^ (alloc k)
      _ < (r + δ) ^ (alloc i) * (r - δ) ^ (alloc j) * ∏ k ∈ rest, r ^ (alloc k) :=
            mul_lt_mul_of_pos_right hpair_gt hrest_pos
      _ = (c' i) ^ (alloc i) * (c' j) ^ (alloc j) * ∏ k ∈ rest, (c' k) ^ (alloc k) := by
            rw [hc'i, hc'j, hrest_eq]
      _ = recoveryProb c' alloc := (hprod_split fun k ↦ (c' k) ^ (alloc k)).symm
  rw [maxRecoveryProbUniform_eq hd hB0 hBd hn.le]
  exact lt_of_lt_of_le hrec_gt (recoveryProb_le_maxRecoveryProb hc'_mem ha)

/-! ### Corollary 1: Required diversity -/

/-- **Corollary 1** (`\label{cor:diversity}`, `main.tex:910-914`): for `0 < d`, `B ∈ (0, d)`,
`0 < n`, and `0 < ε`, the maximum recovery probability satisfies `P_rec^*(d) ≤ ε` whenever
`d ≥ B * ε ^ (-1 / n)`. -/
theorem required_diversity_le {d : ℕ} {B n ε : ℝ}
    (hd : 0 < d) (hB0 : 0 < B) (hBd : B < (d : ℝ)) (hn : 0 < n) (hε : 0 < ε)
    (hdiv : B * ε ^ (-(1 / n)) ≤ (d : ℝ)) :
    maxRecoveryProbUniform d B n ≤ ε := by
  have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  rw [maxRecoveryProbUniform_eq hd hB0 hBd hn.le]
  have h1 : B / (d : ℝ) ≤ ε ^ (1 / n) := by
    rw [div_le_iff₀ hdpos]
    have hmul := mul_le_mul_of_nonneg_right hdiv (Real.rpow_nonneg hε.le (1 / n))
    rw [mul_assoc, ← Real.rpow_add hε, neg_add_cancel, Real.rpow_zero, mul_one] at hmul
    linarith
  calc (B / (d : ℝ)) ^ n ≤ (ε ^ (1 / n)) ^ n :=
        Real.rpow_le_rpow (div_nonneg hB0.le hdpos.le) h1 hn.le
    _ = ε := by rw [← Real.rpow_mul hε.le, one_div_mul_cancel hn.ne', Real.rpow_one]

/-- Exact equivalence for **Corollary 1** (`\label{cor:diversity}`, `main.tex:910-914`):
`maxRecoveryProbUniform d B n ≤ ε ↔ B * ε ^ (-1 / n) ≤ d`. -/
theorem maxRecoveryProbUniform_le_iff_diversity {d : ℕ} {B n ε : ℝ}
    (hd : 0 < d) (hB0 : 0 < B) (hBd : B < (d : ℝ)) (hn : 0 < n) (hε : 0 < ε) :
    maxRecoveryProbUniform d B n ≤ ε ↔ B * ε ^ (-(1 / n)) ≤ (d : ℝ) := by
  have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  refine ⟨fun hle ↦ ?_, required_diversity_le hd hB0 hBd hn hε⟩
  rw [maxRecoveryProbUniform_eq hd hB0 hBd hn.le] at hle
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (div_nonneg hB0.le hdpos.le) n)
    hle (div_nonneg zero_le_one hn.le)
  rw [← Real.rpow_mul (div_nonneg hB0.le hdpos.le), mul_one_div_cancel hn.ne',
    Real.rpow_one] at hpow
  have hmul : B ≤ (d : ℝ) * ε ^ (1 / n) := by
    rw [mul_comm]
    exact (div_le_iff₀ hdpos).mp hpow
  have hmul' := mul_le_mul_of_nonneg_right hmul (Real.rpow_nonneg hε.le (-(1 / n)))
  rw [mul_assoc, ← Real.rpow_add hε, add_neg_cancel, Real.rpow_zero, mul_one] at hmul'
  exact hmul'

/-! ### Worked example (`main.tex:917-923`) -/

/-- Worked example (`main.tex:917-921`): with `n = 8` fragments, adversary budget `B = 2`,
and `d = 4` heterogeneous media (Wi-Fi, Bluetooth, NFC, cellular), `P_rec^*(4) = 2 ^ (-8)`. -/
theorem example_smartphone_d4 :
    maxRecoveryProbUniform 4 2 8 = (2 : ℝ) ^ (-8 : ℤ) := by
  rw [maxRecoveryProbUniform_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  have h8 : ((2 : ℝ) / (4 : ℕ)) ^ (8 : ℝ) = ((2 : ℝ) / 4) ^ (8 : ℕ) := by simp
  rw [h8]
  norm_num

/-- Worked example (`main.tex:922-923`): doubling diversity to `d = 8` tightens the worst-case
recovery probability to `P_rec^*(8) = 2 ^ (-16)`. -/
theorem example_smartphone_d8 :
    maxRecoveryProbUniform 8 2 8 = (2 : ℝ) ^ (-16 : ℤ) := by
  rw [maxRecoveryProbUniform_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  have h8 : ((2 : ℝ) / (8 : ℕ)) ^ (8 : ℝ) = ((2 : ℝ) / 8) ^ (8 : ℕ) := by simp
  rw [h8]
  norm_num

/-! ### Convex-cost generalization (`main.tex:926-929`) -/

/-- **Convex-cost generalization** (`main.tex:926-929`): replacing the linear budget `∑ c_i ≤ B`
by the convex per-type cost `∑ c_i ^ k ≤ B` (`k > 0`, in particular `k ≥ 1`) with `B ∈ (0, d)`
and uniform allocation `n_i = n / d` gives maximum recovery probability `(B / d) ^ (n / k)`. -/
theorem isGreatest_recoveryProb_convexCost {d : ℕ} {B k n : ℝ}
    (hd : 0 < d) (hB0 : 0 < B) (hBd : B < (d : ℝ)) (hk : 0 < k) (hn : 0 ≤ n) :
    IsGreatest ((fun c ↦ recoveryProb c (uniformAlloc d n)) '' convexCostCapacities d B k)
      ((B / (d : ℝ)) ^ (n / k)) := by
  have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hBd_pos : 0 < B / (d : ℝ) := div_pos hB0 hdpos
  have hBd_lt1 : B / (d : ℝ) < 1 := (div_lt_one hdpos).mpr hBd
  constructor
  · let c0 : Fin d → ℝ := fun _ ↦ (B / (d : ℝ)) ^ (1 / k)
    refine ⟨c0, ?_, ?_⟩
    · refine ⟨fun _ ↦ ⟨Real.rpow_nonneg hBd_pos.le _,
        Real.rpow_le_one hBd_pos.le hBd_lt1.le (div_nonneg zero_le_one hk.le)⟩, ?_⟩
      have hterm : ((B / (d : ℝ)) ^ (1 / k)) ^ k = B / (d : ℝ) := by
        rw [← Real.rpow_mul hBd_pos.le, one_div_mul_cancel hk.ne', Real.rpow_one]
      simp only [c0, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hterm]
      exact (mul_div_cancel₀ B hdpos.ne').le
    · dsimp only [c0]
      rw [recoveryProb_const (Real.rpow_nonneg hBd_pos.le _) (uniformAlloc_nonneg hn),
        sum_uniformAlloc hd, ← Real.rpow_mul hBd_pos.le, one_div_mul_eq_div]
  · rintro _ ⟨c, hc, rfl⟩
    let y : Fin d → ℝ := fun i ↦ (c i) ^ k
    have hy_mem : y ∈ feasibleCapacities d B := by
      refine ⟨fun i ↦ ⟨Real.rpow_nonneg (hc.1 i).1 _,
        Real.rpow_le_one (hc.1 i).1 (hc.1 i).2 hk.le⟩, hc.2⟩
    have hrec_eq : recoveryProb c (uniformAlloc d n) =
        recoveryProb y (uniformAlloc d (n / k)) := by
      unfold recoveryProb uniformAlloc
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      dsimp only [y]
      rw [← Real.rpow_mul (hc.1 i).1]
      congr 1
      field_simp
    dsimp only
    rw [hrec_eq]
    exact (isGreatest_recoveryProb_uniform hd hB0 hBd (div_nonneg hn hk.le)).2 ⟨y, hy_mem, rfl⟩

/-- **Convex-cost generalization (supremum form)** (`main.tex:926-929`):
`maxRecoveryProbConvexCost d B k n = (B / d) ^ (n / k)`. -/
theorem maxRecoveryProbConvexCost_eq {d : ℕ} {B k n : ℝ}
    (hd : 0 < d) (hB0 : 0 < B) (hBd : B < (d : ℝ)) (hk : 0 < k) (hn : 0 ≤ n) :
    maxRecoveryProbConvexCost d B k n = (B / (d : ℝ)) ^ (n / k) :=
  (isGreatest_recoveryProb_convexCost hd hB0 hBd hk hn).csSup_eq

/-- Under convex per-type cost `φ(c) = c ^ k` (`k > 0`, in particular `k ≥ 1`), worst-case
recovery probability remains strictly decreasing in the diversity dimension `d`
(`main.tex:928-929`). -/
theorem maxRecoveryProbConvexCost_strictAnti {d₁ d₂ : ℕ} {B k n : ℝ}
    (hB0 : 0 < B) (hBd₁ : B < (d₁ : ℝ)) (hd₁₂ : d₁ < d₂) (hk : 0 < k) (hn : 0 < n) :
    maxRecoveryProbConvexCost d₂ B k n < maxRecoveryProbConvexCost d₁ B k n := by
  have hd₁ : 0 < d₁ := Nat.cast_pos.mp (hB0.trans hBd₁)
  have hd₂ : 0 < d₂ := lt_trans hd₁ hd₁₂
  have hBd₂ : B < (d₂ : ℝ) := lt_trans hBd₁ (Nat.cast_lt.mpr hd₁₂)
  rw [maxRecoveryProbConvexCost_eq hd₂ hB0 hBd₂ hk hn.le,
    maxRecoveryProbConvexCost_eq hd₁ hB0 hBd₁ hk hn.le]
  refine Real.rpow_lt_rpow (div_nonneg hB0.le (Nat.cast_nonneg d₂)) ?_ (div_pos hn hk)
  exact div_lt_div_of_pos_left hB0 (Nat.cast_pos.mpr hd₁) (Nat.cast_lt.mpr hd₁₂)

/-- Decay of `maxRecoveryProbConvexCost d B k n` to `0` as `d → ∞` persists for every `k > 0`
(in particular every `k ≥ 1`) (`main.tex:928-929`). -/
theorem tendsto_maxRecoveryProbConvexCost_zero {B k n : ℝ}
    (hB0 : 0 < B) (hk : 0 < k) (hn : 0 < n) :
    Tendsto (fun d : ℕ ↦ maxRecoveryProbConvexCost d B k n) atTop (𝓝 0) := by
  have hnk : 0 < n / k := div_pos hn hk
  have hdiv : Tendsto (fun d : ℕ ↦ B / (d : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hpow : Tendsto (fun d : ℕ ↦ (B / (d : ℝ)) ^ (n / k)) atTop (𝓝 0) := by
    have hcomp := (Real.continuous_rpow_const hnk.le).continuousAt.tendsto.comp hdiv
    simpa [Function.comp_def, Real.zero_rpow hnk.ne'] using hcomp
  refine hpow.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop ⌈B⌉₊] with d hd
  have hBd : B < (d : ℝ) := lt_of_le_of_lt (Nat.le_ceil B) (Nat.cast_lt.mpr hd)
  have hdpos : 0 < d := Nat.cast_pos.mp (hB0.trans hBd)
  exact (maxRecoveryProbConvexCost_eq hdpos hB0 hBd hk hn.le).symm

/-! ### Non-vacuity witness -/

/-- Joint non-vacuity witness for the capacity model: on a non-degenerate `d = 4` heterogeneous
channel setup with `B = 2`, `n = 8`, `k = 2`, and `ε = 1 / 256`, all standing hypotheses of
Theorem 1, Corollary 1, the minimax theorem, and the convex-cost generalization hold
simultaneously, with a non-uniform feasible capacity vector `![1/4, 1/2, 3/4, 1/2]`. -/
theorem capacityModel_nonvacuity :
    ∃ (c : Fin 4 → ℝ),
      c ∈ feasibleCapacities 4 2 ∧
      c ∈ convexCostCapacities 4 2 2 ∧
      recoveryProb c (uniformAlloc 4 8) < maxRecoveryProbUniform 4 2 8 ∧
      maxRecoveryProbUniform 4 2 8 ≤ (1 / 256 : ℝ) ∧
      maxRecoveryProbConvexCost 4 2 2 8 = (1 / 16 : ℝ) := by
  refine ⟨![1 / 4, 1 / 2, 3 / 4, 1 / 2], ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> norm_num
    · norm_num [Fin.sum_univ_four]
  · refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> norm_num
    · rw [Fin.sum_univ_four]
      have hsq : ∀ x : ℝ, x ^ (2 : ℝ) = x ^ (2 : ℕ) := fun x ↦ by simp
      simp only [hsq]
      norm_num
  · rw [example_smartphone_d4]
    unfold recoveryProb uniformAlloc
    rw [Fin.prod_univ_four]
    have h2 : ∀ x : ℝ, x ^ ((8 : ℝ) / (4 : ℕ)) = x ^ (2 : ℕ) := fun x ↦ by
      have : (8 : ℝ) / (4 : ℕ) = (2 : ℕ) := by norm_num
      rw [this, Real.rpow_natCast]
    simp only [h2]
    norm_num
  · rw [example_smartphone_d4]
    norm_num
  · rw [maxRecoveryProbConvexCost_eq (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)]
    have h4 : ((2 : ℝ) / (4 : ℕ)) ^ ((8 : ℝ) / 2) = ((2 : ℝ) / 4) ^ (4 : ℕ) := by
      have : (8 : ℝ) / 2 = (4 : ℕ) := by norm_num
      rw [this, Real.rpow_natCast]
      norm_num
    rw [h4]
    norm_num

end Papers.arxiv_2605_06932
