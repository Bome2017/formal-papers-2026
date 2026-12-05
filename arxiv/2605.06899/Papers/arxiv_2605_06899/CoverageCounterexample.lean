module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Szyfelbein, Camille Richer,
   "Polylogarithmic Approximation for Covering and Connecting Multi-Interface Networks",
   arXiv:2605.06899, https://arxiv.org/abs/2605.06899. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_06899.Coverage
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Counterexample to Literal `6 ln m · OPT` in Lemma 3.4 (`arXiv:2605.06899`, Section 3.3)

Constructs an explicit family of preprocessed `Coverage` instances (`lemma34CounterInstance`) with
`OPT = 1/2` and unique optimal preprocessed LP value `M = 1 = 2 · OPT` on which Algorithm `alg:1`
(`logMRounding`) exceeds the literal `6 ln m · OPT` bound of Lemma 3.4 (`main.tex:318-320`, `329`)
with probability at least `1 - ε` for arbitrarily small `ε > 0`.

This accompanies the sharp repaired bound `6 ln m · M ≤ 12 ln m · OPT` proved in `Coverage.lean`
(`coverage_logM_cost_prob_lp`, `coverage_logM_cost_prob`), which preserves Theorem 3.2's
`O(log m)`-approximation guarantee.

## Main definitions

* `CounterIface`, `lemma34CounterInstance`.

## Main results

* `coverage_logM_six_log_opt_counterexample`: counterexample to literal `6 ln m · OPT` in
  Lemma 3.4 (`main.tex:319`).
-/

public section

namespace Papers.arxiv_2605_06899

open MeasureTheory ProbabilityTheory

/-- Star graph on `Fin (m + 1)` with center `0` and `m` leaves `1, …, m`. -/
def starGraph (m : ℕ) : SimpleGraph (Fin (m + 1)) where
  Adj u v := (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨rfl, hne⟩ | ⟨rfl, hne⟩ <;> exact hne rfl⟩

/-- `starGraph m` is connected. -/
theorem starGraph_connected (m : ℕ) : (starGraph m).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨0, fun v ↦ ?_⟩
  by_cases hv : v = 0
  · subst hv; exact SimpleGraph.Reachable.refl _
  · exact SimpleGraph.Adj.reachable (Or.inl ⟨rfl, hv⟩)

/-- `starGraph m` has exactly `m` edges (for any `DecidableRel` instance). -/
theorem starGraph_edgeFinset_card (m : ℕ) [DecidableRel (starGraph m).Adj] :
    (starGraph m).edgeFinset.card = m := by
  have hbij : (starGraph m).edgeFinset =
      Finset.univ.image (fun j : Fin m ↦ s((0 : Fin (m + 1)), j.succ)) := by
    ext e
    refine Sym2.ind (fun u v ↦ ?_) e
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq,
      Prod.swap_prod_mk]
    constructor
    · intro h
      rcases h with ⟨rfl, hv⟩ | ⟨rfl, hu⟩
      · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hv
        exact ⟨j, Or.inl ⟨rfl, rfl⟩⟩
      · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hu
        exact ⟨j, Or.inr ⟨rfl, rfl⟩⟩
    · rintro ⟨j, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact Or.inl ⟨rfl, Fin.succ_ne_zero j⟩
      · exact Or.inr ⟨rfl, Fin.succ_ne_zero j⟩
  rw [hbij, Finset.card_image_of_injective]
  · simp
  · intro j₁ j₂ h
    simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
    rcases h with ⟨_, h⟩ | ⟨h0, _⟩
    · exact Fin.succ_injective _ h
    · exact absurd h0.symm (Fin.succ_ne_zero j₂)

/-- Interface index type for the Lemma 3.4 counterexample: block `0` holds the shared interface
`⟨0, 0⟩`, and block `j.succ` holds `2r` private unit-cost dummy interfaces for leaf `j.succ`. -/
abbrev CounterIface (m r : ℕ) := Σ _ : Fin (m + 1), Fin (2 * r)

/-- Star-graph preprocessed `Coverage` instance with `m` edges, `OPT = 1/2`, and `2r` private
unit-cost dummy interfaces at each leaf. -/
noncomputable def lemma34CounterInstance (m r : ℕ) (hr : 1 ≤ r) :
    NetworkInstance (Fin (m + 1)) (CounterIface m r) where
  graph := starGraph m
  connected := starGraph_connected m
  avail v :=
    let shared : CounterIface m r := ⟨0, ⟨0, by omega⟩⟩
    if v = 0 then {shared}
    else insert shared (Finset.univ.image fun a : Fin (2 * r) ↦ (⟨v, a⟩ : CounterIface m r))
  edge_avail := by
    intro u v _
    refine ⟨⟨0, ⟨0, by omega⟩⟩, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
    · by_cases hu : u = 0 <;> simp [hu]
    · by_cases hv : v = 0 <;> simp [hv]
  cost i v :=
    if i = ⟨0, ⟨0, by omega⟩⟩ then (if v = 0 then (1 : ℝ) / 2 else 0) else 1
  cost_nonneg i v := by split_ifs <;> norm_num

/-- **Counterexample to literal `6 ln m · OPT` in Lemma 3.4 (`main.tex:319`, `329`)**: for every
`ε > 0` and minimum edge count `m₀`, there exists a preprocessed `Coverage` instance with `m ≥ m₀`
edges (`OPT = 1/2`) and a globally optimal preprocessed LP solution `(x, M = 1)` for which
`logMRounding` exceeds `6 ln m · OPT` with probability at least `1 - ε`. -/
theorem coverage_logM_six_log_opt_counterexample (ε : ℝ) (hε : 0 < ε) (m₀ : ℕ) :
    ∃ (m r : ℕ) (hr : 1 ≤ r) (x : CounterIface m r → Fin (m + 1) → ℝ) (M : ℝ),
      let inst := lemma34CounterInstance m r hr
      inst.IsPreprocessedCoverage ∧
      PreprocessedCoverageLPFeasible inst x M ∧
      (∀ x' M', PreprocessedCoverageLPFeasible inst x' M' → M ≤ M') ∧
      ∀ [DecidableRel inst.graph.Adj],
        m₀ ≤ inst.graph.edgeFinset.card ∧
        1 - ε ≤ (thresholdMeasure (CounterIface m r)).real
          {t | 6 * Real.log (inst.graph.edgeFinset.card : ℝ) * inst.coverageOpt <
            inst.maxCost (logMRounding inst x t)} := by
  have hM_exists : ∃ m : ℕ, max m₀ 250 ≤ m ∧
      Real.exp (-((m : ℝ) ^ ((2 : ℝ) / 5) / (150 : ℝ))) ≤ ε := by
    let B : ℝ := max 1 (150 * (max 0 (Real.log (1 / ε)) + 1))
    let M0 : ℕ := max m₀ 250
    obtain ⟨m, hm⟩ := exists_nat_gt (max (M0 : ℝ) (B ^ (3 : ℕ)))
    refine ⟨m, ?_, ?_⟩
    · have h1 : (M0 : ℝ) < (m : ℝ) := lt_of_le_of_lt (le_max_left _ _) hm
      exact_mod_cast h1.le
    · have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have hB1 : 1 ≤ B := le_max_left _ _
      have hm_gt : B ^ (3 : ℕ) < (m : ℝ) := lt_of_le_of_lt (le_max_right _ _) hm
      have hpow : B ≤ (m : ℝ) ^ ((2 : ℝ) / 5) := by
        have h1 : B ^ (3 : ℕ) ≤ (m : ℝ) := hm_gt.le
        have h2 : (B ^ (3 : ℕ)) ^ ((2 : ℝ) / 5) ≤ (m : ℝ) ^ ((2 : ℝ) / 5) :=
          Real.rpow_le_rpow (by positivity) h1 (by norm_num)
        have h3 : B ≤ (B ^ (3 : ℕ)) ^ ((2 : ℝ) / 5) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hB_pos.le]
          calc B = B ^ (1 : ℝ) := (Real.rpow_one B).symm
            _ ≤ B ^ ((3 : ℕ) * ((2 : ℝ) / 5)) :=
              Real.rpow_le_rpow_of_exponent_le hB1 (by norm_num)
        exact h3.trans h2
      have hlog : Real.log (1 / ε) < (m : ℝ) ^ ((2 : ℝ) / 5) / 150 := by
        have hB2 : 150 * (max 0 (Real.log (1 / ε)) + 1) ≤ B := le_max_right _ _
        have hmax : Real.log (1 / ε) ≤ max 0 (Real.log (1 / ε)) := le_max_right _ _
        linarith
      have hexp : Real.exp (-((m : ℝ) ^ ((2 : ℝ) / 5) / 150)) ≤ Real.exp (-Real.log (1 / ε)) :=
        Real.exp_le_exp.mpr (by linarith)
      have hrhs : Real.exp (-Real.log (1 / ε)) = ε := by
        rw [Real.exp_neg, Real.exp_log (one_div_pos.mpr hε), one_div, inv_inv]
      linarith
  obtain ⟨m, hm_ge, hm_exp⟩ := hM_exists
  have hm_ge250 : 250 ≤ m := (le_max_right m₀ 250).trans hm_ge
  have hm_ge_m0 : m₀ ≤ m := (le_max_left m₀ 250).trans hm_ge
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm_ge250R : (250 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge250
  have hlogm_gt5 : (5 : ℝ) < Real.log (m : ℝ) := by
    have he1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have he5 : Real.exp 5 < 250 := by
      have h5 : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h5]
      have h1 : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
      calc Real.exp 1 ^ 5 < (3 : ℝ) ^ 5 := by gcongr
        _ = 243 := by norm_num
        _ < 250 := by norm_num
    rw [Real.lt_log_iff_exp_lt hm_pos]
    linarith
  let r : ℕ := Nat.floor (3 * Real.log (m : ℝ)) + 1
  have hr_gt : 3 * Real.log (m : ℝ) < (r : ℝ) := by
    have := Nat.lt_floor_add_one (3 * Real.log (m : ℝ))
    exact_mod_cast this
  have hr_le : (r : ℝ) ≤ 3 * Real.log (m : ℝ) + 1 := by
    have hfl : (Nat.floor (3 * Real.log (m : ℝ)) : ℝ) ≤ 3 * Real.log (m : ℝ) :=
      Nat.floor_le (by linarith)
    simp only [r, Nat.cast_add, Nat.cast_one]
    linarith
  have hr1 : 1 ≤ r := Nat.succ_le_succ (Nat.zero_le _)
  let inst := lemma34CounterInstance m r hr1
  have hopt_eq : inst.coverageOpt = (1 : ℝ) / 2 := by
    apply le_antisymm
    · let act0 : Fin (m + 1) → Finset (CounterIface m r) := fun _ ↦ {⟨0, ⟨0, by omega⟩⟩}
      have hcov0 : inst.IsCoveringAssignment act0 := by
        rw [inst.isCoveringAssignment_iff, inst.isActiveAssignment_iff]
        refine ⟨fun v i hi ↦ ?_, fun u v _ ↦ ⟨⟨0, ⟨0, by omega⟩⟩, by simp [act0]⟩⟩
        simp only [act0, Finset.mem_singleton] at hi
        subst hi
        by_cases hv : v = 0 <;> simp [inst, lemma34CounterInstance, hv]
      calc inst.coverageOpt ≤ inst.maxCost act0 := inst.coverageOpt_le hcov0
        _ ≤ (1 : ℝ) / 2 := by
            rw [inst.maxCost_le_iff]
            intro v
            rw [inst.vertexCost_eq_sum]
            by_cases hv : v = 0 <;> simp [act0, inst, lemma34CounterInstance, hv]
    · obtain ⟨act, hcov, heq⟩ := inst.exists_optimal_coveringAssignment
      rw [← heq]
      have hcov_iff := (inst.isCoveringAssignment_iff act).mp hcov
      have hadj0 : inst.graph.Adj 0 ⟨1, by omega⟩ := Or.inl ⟨rfl, Fin.ne_of_val_ne (by simp)⟩
      obtain ⟨i, hi⟩ := hcov_iff.2 hadj0
      have hi0 : i ∈ act 0 := (Finset.mem_inter.mp hi).1
      have hi0_av : i ∈ inst.avail 0 := hcov_iff.1.subset 0 hi0
      have hieq : i = ⟨0, ⟨0, by omega⟩⟩ := by
        simpa [inst, lemma34CounterInstance] using hi0_av
      have hle1 : inst.cost i 0 ≤ inst.vertexCost act 0 := inst.cost_le_vertexCost act hi0
      have hle2 := inst.vertexCost_le_maxCost act 0
      have hcost0 : inst.cost i 0 = (1 : ℝ) / 2 := by
        simp [hieq, inst, lemma34CounterInstance]
      linarith
  have hpre : inst.IsPreprocessedCoverage := by
    rw [inst.isPreprocessedCoverage_iff]
    refine ⟨fun v i _ ↦ ?_, by linarith⟩
    change (if i = ⟨0, ⟨0, by omega⟩⟩ then (if v = 0 then (1 : ℝ) / 2 else 0) else 1) ≤ 1
    split_ifs <;> norm_num
  let x : CounterIface m r → Fin (m + 1) → ℝ := fun i v ↦
    if i = ⟨0, ⟨0, by omega⟩⟩ then 1 else 1 / ((2 * r : ℕ) : ℝ)
  have h2r_pos : (0 : ℝ) < ((2 * r : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * r)
  have hshared_not_leaf : ∀ (j : Fin m) (a : Fin (2 * r)),
      (⟨j.succ, a⟩ : CounterIface m r) ≠ ⟨0, ⟨0, by omega⟩⟩ := by
    intro j a h
    exact Fin.succ_ne_zero j (congrArg Sigma.fst h)
  have hleaf_avail_eq : ∀ j : Fin m,
      inst.avail j.succ = insert ⟨0, ⟨0, by omega⟩⟩
        (Finset.univ.image fun a : Fin (2 * r) ↦ (⟨j.succ, a⟩ : CounterIface m r)) := by
    intro j
    simp [inst, lemma34CounterInstance, Fin.succ_ne_zero j]
  have hleaf_avail_cost : ∀ j : Fin m, inst.vertexAvailCost j.succ = ((2 * r : ℕ) : ℝ) := by
    intro j
    rw [inst.vertexAvailCost_eq_sum]
    have hdisj : (⟨0, ⟨0, by omega⟩⟩ : CounterIface m r) ∉
        Finset.univ.image (fun a : Fin (2 * r) ↦ (⟨j.succ, a⟩ : CounterIface m r)) := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      intro a h; exact hshared_not_leaf j a h
    have hne : j.succ ≠ 0 := Fin.succ_ne_zero j
    rw [hleaf_avail_eq j, Finset.sum_insert hdisj]
    have h0 : inst.cost ⟨0, ⟨0, by omega⟩⟩ j.succ = 0 := by
      simp [inst, lemma34CounterInstance, hne]
    rw [h0, zero_add, Finset.sum_image]
    · calc ∑ a : Fin (2 * r), inst.cost ⟨j.succ, a⟩ j.succ
          = ∑ _a : Fin (2 * r), (1 : ℝ) :=
            Finset.sum_congr rfl fun a _ ↦ by
              simp [inst, lemma34CounterInstance]
        _ = ((2 * r : ℕ) : ℝ) := by simp
    · intro a _ b _ h; exact eq_of_heq (Sigma.ext_iff.mp h).2
  have hleaf_lp_cost : ∀ j : Fin m,
      ∑ i ∈ inst.avail j.succ, inst.cost i j.succ * x i j.succ = 1 := by
    intro j
    have hdisj : (⟨0, ⟨0, by omega⟩⟩ : CounterIface m r) ∉
        Finset.univ.image (fun a : Fin (2 * r) ↦ (⟨j.succ, a⟩ : CounterIface m r)) := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      intro a h; exact hshared_not_leaf j a h
    have hne : j.succ ≠ 0 := Fin.succ_ne_zero j
    rw [hleaf_avail_eq j, Finset.sum_insert hdisj]
    have h0 : inst.cost ⟨0, ⟨0, by omega⟩⟩ j.succ * x ⟨0, ⟨0, by omega⟩⟩ j.succ = 0 := by
      simp [inst, lemma34CounterInstance, hne]
    rw [h0, zero_add, Finset.sum_image]
    · calc ∑ a : Fin (2 * r), inst.cost ⟨j.succ, a⟩ j.succ * x ⟨j.succ, a⟩ j.succ
          = ∑ _a : Fin (2 * r), (1 / ((2 * r : ℕ) : ℝ)) :=
            Finset.sum_congr rfl fun a _ ↦ by
              simp [inst, lemma34CounterInstance, x]
        _ = ((2 * r : ℕ) : ℝ) * (1 / ((2 * r : ℕ) : ℝ)) := by simp
        _ = 1 := mul_one_div_cancel h2r_pos.ne'
    · intro a _ b _ h; exact eq_of_heq (Sigma.ext_iff.mp h).2
  have hLP : PreprocessedCoverageLPFeasible inst x 1 := by
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · intro v i _
      simp only [x]
      split_ifs
      · exact ⟨zero_le_one, le_rfl⟩
      · exact ⟨by positivity, (div_le_one h2r_pos).mpr (by exact_mod_cast (by omega : 1 ≤ 2 * r))⟩
    · intro v
      by_cases hv : v = 0
      · subst hv
        have : ∑ i ∈ inst.avail 0, inst.cost i 0 * x i 0 = (1 : ℝ) / 2 := by
          simp [inst, lemma34CounterInstance, x]
        linarith
      · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hv
        linarith [hleaf_lp_cost j]
    · intro u v _
      have hi_mem : (⟨0, ⟨0, by omega⟩⟩ : CounterIface m r) ∈ inst.avail u ∩ inst.avail v := by
        refine Finset.mem_inter.mpr ⟨?_, ?_⟩
        · by_cases hu : u = 0 <;> simp [inst, lemma34CounterInstance, hu]
        · by_cases hv : v = 0 <;> simp [inst, lemma34CounterInstance, hv]
      have hterm : (1 : ℝ) ≤ min (x ⟨0, ⟨0, by omega⟩⟩ u) (x ⟨0, ⟨0, by omega⟩⟩ v) := by
        simp [x]
      refine hterm.trans (Finset.single_le_sum (f := fun i ↦ min (x i u) (x i v))
        (fun i _ ↦ ?_) hi_mem)
      exact le_min (by simp only [x]; split_ifs <;> positivity)
        (by simp only [x]; split_ifs <;> positivity)
    · intro v hcheap i hi
      by_cases hv : v = 0
      · subst hv
        have hieq : i = ⟨0, ⟨0, by omega⟩⟩ := by
          simpa [inst, lemma34CounterInstance] using hi
        simp [x, hieq]
      · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hv
        have hvc := hleaf_avail_cost j
        have hlt : inst.vertexAvailCost j.succ < 1 := (inst.isCheap_iff j.succ).mp hcheap
        have h2r_ge : (1 : ℝ) ≤ ((2 * r : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * r)
        linarith
    · intro v hexp
      by_cases hv : v = 0
      · subst hv
        have hvc : inst.vertexAvailCost 0 = (1 : ℝ) / 2 := by
          rw [inst.vertexAvailCost_eq_sum]
          simp [inst, lemma34CounterInstance]
        have hge : 1 ≤ inst.vertexAvailCost 0 := (inst.isExpensive_iff 0).mp hexp
        linarith
      · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hv
        linarith [hleaf_lp_cost j]
  have hopt_LP : ∀ x' M', PreprocessedCoverageLPFeasible inst x' M' → (1 : ℝ) ≤ M' := by
    intro x' M' hLP'
    let j0 : Fin m := ⟨0, by omega⟩
    have hexp : inst.IsExpensive j0.succ := by
      rw [inst.isExpensive_iff, hleaf_avail_cost j0]
      exact_mod_cast (by omega : 1 ≤ 2 * r)
    exact (hLP'.expensive_ge_one j0.succ hexp).trans (hLP'.cost_le j0.succ)
  refine ⟨m, r, hr1, x, 1, hpre, hLP, hopt_LP, ?_⟩
  intro hdec
  have hedge_card : inst.graph.edgeFinset.card = m := @starGraph_edgeFinset_card m hdec
  refine ⟨by rw [hedge_card]; exact hm_ge_m0, ?_⟩
  classical
  set p : ℝ := Real.log (m : ℝ) / (r : ℝ)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hp_eq : 2 * Real.log (m : ℝ) * (1 / ((2 * r : ℕ) : ℝ)) = p := by
    simp only [p, Nat.cast_mul, Nat.cast_ofNat]
    field_simp [hr_pos.ne']
  have hp0 : 0 ≤ p := div_nonneg (by linarith) hr_pos.le
  have hp1 : p ≤ 1 := (div_le_one hr_pos).mpr (by linarith)
  have hp_lo : (5 : ℝ) / 16 < p := by
    rw [div_lt_div_iff₀ (by norm_num) hr_pos]
    linarith
  have hp_hi : p < (1 : ℝ) / 3 := by
    rw [div_lt_div_iff₀ hr_pos (by norm_num)]
    linarith
  have h4p_ge : Real.exp (-(1 : ℝ) / 6) ≤ 4 * p * (1 - p) := by
    have hquad : (55 : ℝ) / 64 ≤ 4 * p * (1 - p) := by nlinarith
    have hexp_inv : Real.exp (-(1 : ℝ) / 6) ≤ 6 / 7 := by
      have h1 : (7 : ℝ) / 6 ≤ Real.exp ((1 : ℝ) / 6) := by
        linarith [Real.add_one_le_exp ((1 : ℝ) / 6)]
      rw [show -(1 : ℝ) / 6 = -((1 : ℝ) / 6) by ring, Real.exp_neg]
      have h2 := inv_anti₀ (by norm_num : (0 : ℝ) < 7 / 6) h1
      linarith
    linarith
  have hleaf_prob_ge : (m : ℝ) ^ (-(3 : ℝ) / 5) / 150 ≤
      (thresholdMeasure (Fin (2 * r))).real
        {u : Fin (2 * r) → ℝ | r ≤ (Finset.univ.filter fun a ↦ u a ≤ p).card} := by
    have hbin := thresholdMeasure_card_le_ge_centralBinom (r := r) hp0 hp1
    have h4r := four_pow_le_mul_centralBinom r
    have h2r1_pos : (0 : ℝ) < ((2 * r + 1 : ℕ) : ℝ) := by positivity
    have hstep1 : (4 * p * (1 - p)) ^ r / ((2 * r + 1 : ℕ) : ℝ) ≤
        ((Nat.choose (2 * r) r : ℕ) : ℝ) * (p * (1 - p)) ^ r := by
      rw [div_le_iff₀ h2r1_pos]
      have hmul : (4 * p * (1 - p)) ^ r = (4 : ℝ) ^ r * (p * (1 - p)) ^ r := by
        rw [mul_assoc, mul_pow]
      rw [hmul]
      calc (4 : ℝ) ^ r * (p * (1 - p)) ^ r
          ≤ ((2 * r + 1 : ℕ) : ℝ) * ((Nat.choose (2 * r) r : ℕ) : ℝ) * (p * (1 - p)) ^ r :=
            mul_le_mul_of_nonneg_right h4r (by positivity)
        _ = ((Nat.choose (2 * r) r : ℕ) : ℝ) * (p * (1 - p)) ^ r * ((2 * r + 1 : ℕ) : ℝ) := by
            ring
    have hexp_r : Real.exp (-(8 : ℝ) / 15 * Real.log (m : ℝ)) ≤ (4 * p * (1 - p)) ^ r := by
      have h1 : Real.exp (-(1 : ℝ) / 6) ^ r ≤ (4 * p * (1 - p)) ^ r :=
        pow_le_pow_left₀ (Real.exp_pos _).le h4p_ge r
      rw [← Real.exp_nat_mul] at h1
      refine (Real.exp_le_exp.mpr ?_).trans h1
      have : (r : ℝ) ≤ (16 : ℝ) / 5 * Real.log (m : ℝ) := by linarith
      nlinarith
    have hpow_m : (m : ℝ) ^ (-(8 : ℝ) / 15) = Real.exp (-(8 : ℝ) / 15 * Real.log (m : ℝ)) := by
      rw [Real.rpow_def_of_pos hm_pos]
      congr 1
      ring
    have hden_le : ((2 * r + 1 : ℕ) : ℝ) ≤ 150 * (m : ℝ) ^ ((1 : ℝ) / 15) := by
      have hlog_le : Real.log (m : ℝ) ≤ 15 * (m : ℝ) ^ ((1 : ℝ) / 15) := by
        have h1 : Real.log ((m : ℝ) ^ ((1 : ℝ) / 15)) ≤ (m : ℝ) ^ ((1 : ℝ) / 15) - 1 :=
          Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hm_pos _)
        rw [Real.log_rpow hm_pos] at h1
        linarith
      have h2r1 : ((2 * r + 1 : ℕ) : ℝ) ≤ 7 * Real.log (m : ℝ) := by
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
        linarith
      nlinarith
    have hcomb : (m : ℝ) ^ (-(3 : ℝ) / 5) / 150 ≤
        (m : ℝ) ^ (-(8 : ℝ) / 15) / ((2 * r + 1 : ℕ) : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num) h2r1_pos]
      calc (m : ℝ) ^ (-(3 : ℝ) / 5) * ((2 * r + 1 : ℕ) : ℝ)
          ≤ (m : ℝ) ^ (-(3 : ℝ) / 5) * (150 * (m : ℝ) ^ ((1 : ℝ) / 15)) :=
            mul_le_mul_of_nonneg_left hden_le (Real.rpow_pos_of_pos hm_pos _).le
        _ = 150 * ((m : ℝ) ^ (-(3 : ℝ) / 5) * (m : ℝ) ^ ((1 : ℝ) / 15)) := by ring
        _ = 150 * (m : ℝ) ^ (-(8 : ℝ) / 15) := by
            rw [← Real.rpow_add hm_pos]
            norm_num
        _ = (m : ℝ) ^ (-(8 : ℝ) / 15) * 150 := by ring
    refine hcomb.trans ?_
    refine (div_le_div_of_nonneg_right (hpow_m ▸ hexp_r) h2r1_pos.le).trans ?_
    exact hstep1.trans hbin
  let leafGood : Set (Fin (2 * r) → ℝ) :=
    {u | (Finset.univ.filter fun a ↦ u a ≤ p).card < r}
  have hleafGood_meas : MeasurableSet leafGood := by
    have hmeas_card : Measurable fun u : Fin (2 * r) → ℝ ↦
        ∑ a : Fin (2 * r), if u a ≤ p then (1 : ℕ) else 0 := by
      refine Finset.measurable_sum Finset.univ fun a _ ↦ ?_
      exact measurable_const.ite (measurableSet_Iic.preimage (measurable_pi_apply a))
        measurable_const
    have hset : leafGood = (fun u : Fin (2 * r) → ℝ ↦
        ∑ a : Fin (2 * r), if u a ≤ p then (1 : ℕ) else 0) ⁻¹' {k : ℕ | k < r} := by
      ext u
      simp only [leafGood, Set.mem_ofPred_eq, Set.mem_preimage]
      rw [Finset.card_filter]
    rw [hset]
    exact (MeasurableSet.of_discrete).preimage hmeas_card
  have hleafGood_prob : (thresholdMeasure (Fin (2 * r))).real leafGood ≤
      1 - (m : ℝ) ^ (-(3 : ℝ) / 5) / 150 := by
    have hcompl : leafGood = {u | r ≤ (Finset.univ.filter fun a ↦ u a ≤ p).card}ᶜ := by
      ext u; simp [leafGood, not_le]
    have hmeas_ge : MeasurableSet {u : Fin (2 * r) → ℝ |
        r ≤ (Finset.univ.filter fun a ↦ u a ≤ p).card} := by
      rw [show {u : Fin (2 * r) → ℝ | r ≤ (Finset.univ.filter fun a ↦ u a ≤ p).card} =
          leafGoodᶜ by rw [hcompl, compl_compl]]
      exact hleafGood_meas.compl
    rw [hcompl, probReal_compl_eq_one_sub hmeas_ge]
    linarith
  let box : Set (Fin (m + 1) → Fin (2 * r) → ℝ) :=
    Set.pi Set.univ fun v ↦ if v = 0 then Set.univ else leafGood
  let eCurry := MeasurableEquiv.piCurry (fun (_ : Fin (m + 1)) (_ : Fin (2 * r)) ↦ ℝ)
  have hmp : MeasurePreserving eCurry (thresholdMeasure (CounterIface m r))
      (Measure.pi fun _ : Fin (m + 1) ↦ thresholdMeasure (Fin (2 * r))) := by
    rw [thresholdMeasure_eq_pi]
    have h := TauCeti.measurePreserving_piCurry
      (X := fun (_ : Fin (m + 1)) (_ : Fin (2 * r)) ↦ ℝ) (fun _ _ ↦ uniform01)
    simpa only [← thresholdMeasure_eq_pi] using h
  have hbox_meas : MeasurableSet box :=
    MeasurableSet.univ_pi fun v ↦ by
      split_ifs
      · exact MeasurableSet.univ
      · exact hleafGood_meas
  have hbox_prob : (thresholdMeasure (CounterIface m r)).real (eCurry ⁻¹' box) ≤ ε := by
    rw [measureReal_def, hmp.measure_preimage hbox_meas.nullMeasurableSet, Measure.pi_pi,
      ENNReal.toReal_prod]
    have hprod_eq : ∏ v : Fin (m + 1),
          (thresholdMeasure (Fin (2 * r)) (if v = 0 then Set.univ else leafGood)).toReal =
        ((thresholdMeasure (Fin (2 * r))).real leafGood) ^ m := by
      rw [Fin.prod_univ_succ]
      simp only [↓reduceIte, measure_univ, ENNReal.toReal_one, one_mul, Fin.succ_ne_zero,
        measureReal_def, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hprod_eq]
    have hq_nn : 0 ≤ (thresholdMeasure (Fin (2 * r))).real leafGood := measureReal_nonneg
    have hq_exp : (thresholdMeasure (Fin (2 * r))).real leafGood ≤
        Real.exp (-((m : ℝ) ^ (-(3 : ℝ) / 5) / 150)) := by
      refine hleafGood_prob.trans ?_
      linarith [Real.add_one_le_exp (-((m : ℝ) ^ (-(3 : ℝ) / 5) / 150))]
    calc ((thresholdMeasure (Fin (2 * r))).real leafGood) ^ m
        ≤ Real.exp (-((m : ℝ) ^ (-(3 : ℝ) / 5) / 150)) ^ m :=
          pow_le_pow_left₀ hq_nn hq_exp m
      _ = Real.exp (-((m : ℝ) ^ ((2 : ℝ) / 5) / 150)) := by
          rw [← Real.exp_nat_mul]
          congr 1
          have hm1 : (m : ℝ) * (m : ℝ) ^ (-(3 : ℝ) / 5) = (m : ℝ) ^ ((2 : ℝ) / 5) := by
            calc (m : ℝ) * (m : ℝ) ^ (-(3 : ℝ) / 5)
                = (m : ℝ) ^ (1 : ℝ) * (m : ℝ) ^ (-(3 : ℝ) / 5) := by rw [Real.rpow_one]
              _ = (m : ℝ) ^ ((1 : ℝ) + -(3 : ℝ) / 5) := (Real.rpow_add hm_pos _ _).symm
              _ = (m : ℝ) ^ ((2 : ℝ) / 5) := by norm_num
          linarith
      _ ≤ ε := hm_exp
  have hsub_compl : (eCurry ⁻¹' box)ᶜ ⊆
      {t | 6 * Real.log (inst.graph.edgeFinset.card : ℝ) * inst.coverageOpt <
        inst.maxCost (logMRounding inst x t)} := by
    intro t ht
    simp only [Set.mem_compl_iff, Set.mem_preimage, box, Set.mem_pi, Set.mem_univ, true_imp_iff,
      not_forall] at ht
    obtain ⟨v, hv⟩ := ht
    have hv0 : v ≠ 0 := by
      intro h0
      subst h0
      exact hv (Set.mem_univ _)
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hv0
    simp only [Fin.succ_ne_zero, ↓reduceIte, leafGood, Set.mem_ofPred_eq, not_lt] at hv
    have hleaf_cost : (r : ℝ) ≤ inst.vertexCost (logMRounding inst x t) j.succ := by
      rw [inst.vertexCost_eq_sum]
      let actA : Finset (Fin (2 * r)) := Finset.univ.filter fun a ↦ t ⟨j.succ, a⟩ ≤ p
      have hactA_card : r ≤ actA.card := by
        have hfilt : (Finset.univ.filter fun a : Fin (2 * r) ↦ eCurry t j.succ a ≤ p) = actA := by
          ext a
          simp only [actA, Finset.mem_filter, Finset.mem_univ, true_and]
          rfl
        rw [← hfilt]
        exact hv
      let imgA : Finset (CounterIface m r) := actA.image fun a ↦ ⟨j.succ, a⟩
      have himg_sub : imgA ⊆ logMRounding inst x t j.succ := by
        intro i hi
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hi
        have hap : t ⟨j.succ, a⟩ ≤ p := (Finset.mem_filter.mp ha).2
        rw [mem_logMRounding, hedge_card]
        refine ⟨?_, ?_⟩
        · rw [hleaf_avail_eq j]
          exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩)
        · simp only [x, hshared_not_leaf j a, ↓reduceIte, hp_eq]
          exact hap
      calc (r : ℝ) ≤ (actA.card : ℝ) := by exact_mod_cast hactA_card
        _ = (imgA.card : ℝ) := by
            congr 1
            exact (Finset.card_image_of_injective actA fun a b h ↦
              eq_of_heq (Sigma.ext_iff.mp h).2).symm
        _ = ∑ _i ∈ imgA, (1 : ℝ) := by simp
        _ = ∑ i ∈ imgA, inst.cost i j.succ := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hi
            simp [inst, lemma34CounterInstance]
        _ ≤ ∑ i ∈ logMRounding inst x t j.succ, inst.cost i j.succ :=
            Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun i _ _ ↦ inst.cost_nonneg i j.succ
    have hmax_ge : (r : ℝ) ≤ inst.maxCost (logMRounding inst x t) :=
      hleaf_cost.trans (inst.vertexCost_le_maxCost _ j.succ)
    simp only [Set.mem_ofPred_eq]
    rw [hedge_card, hopt_eq]
    linarith
  have hpre_meas : MeasurableSet (eCurry ⁻¹' box) := hbox_meas.preimage eCurry.measurable
  have hprob_compl : 1 - ε ≤ (thresholdMeasure (CounterIface m r)).real (eCurry ⁻¹' box)ᶜ := by
    rw [probReal_compl_eq_one_sub hpre_meas]
    linarith
  exact hprob_compl.trans (measureReal_mono hsub_compl)

end Papers.arxiv_2605_06899
