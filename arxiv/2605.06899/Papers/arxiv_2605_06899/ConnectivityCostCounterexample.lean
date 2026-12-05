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

public import Papers.arxiv_2605_06899.Connectivity
public import Papers.arxiv_2605_06899.CoverageCounterexample
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Counterexample to Literal `12 ln m · OPT` in Lemma 4.6 (`arXiv:2605.06899`, Section 4.2)

Constructs an explicit family of preprocessed spanning-connectivity (`p = 1`, `U₁ = V`) instances
`lemma46CounterInstance m r hr` with `OPT = 1/2` and unique optimal LP value `M = 1 = 2 · OPT` on
which a single iteration of Algorithm `alg:3` exceeds the literal `12 ln m · OPT` bound of
Lemma 4.6 (`main.tex:456-457`) with probability at least `1 - ε` for arbitrarily small `ε > 0`.

This accompanies the sharp repaired bound `12 ln m · M ≤ 24 ln m · OPT` proved in
`Connectivity.lean` (`connectivity_alg3_round_cost_prob_lp`, `connectivity_alg3_round_cost_prob`).

## Main definitions

* `lemma46CounterInstance`.

## Main results

* `connectivity_alg3_twelve_log_opt_counterexample`: counterexample to literal `12 ln m · OPT`
  in Lemma 4.6 (`main.tex:457`).
-/

public section

namespace Papers.arxiv_2605_06899

open MeasureTheory ProbabilityTheory

/-- Elementary logarithm growth bound: for every `x > 0` and `c > 0`, `Real.log x ≤ x ^ c / c`. -/
private theorem log_le_rpow_div'' {x c : ℝ} (hx : 0 < x) (hc : 0 < c) :
    Real.log x ≤ x ^ c / c := by
  have h1 : Real.log (x ^ c) ≤ x ^ c - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx c)
  rw [Real.log_rpow hx] at h1
  rw [le_div_iff₀ hc]
  linarith

/-- Star-graph spanning-connectivity (`p = 1`, `U₁ = V`) instance with `m` edges, `OPT = 1/2`,
and `2r` private unit-cost dummy interfaces at each leaf. -/
noncomputable def lemma46CounterInstance (m r : ℕ) (hr : 1 ≤ r) :
    ConnectivityInstance (Fin (m + 1)) (CounterIface m r) Unit where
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
  terminals _ := Finset.univ
  terminals_disjoint a b h := absurd (Subsingleton.elim a b) h

private theorem lemma46CounterInstance_edgeFinset_card (m r : ℕ) (hr : 1 ≤ r)
    [instDec : DecidableRel (lemma46CounterInstance m r hr).graph.Adj] :
    (lemma46CounterInstance m r hr).graph.edgeFinset.card = m :=
  @starGraph_edgeFinset_card m instDec

/-- Optimal value, preprocessing, and global LP optimality for `lemma46CounterInstance`. -/
private theorem lemma46CounterInstance_lp_spec {m r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) :
    let cinst := lemma46CounterInstance m r hr
    let x : CounterIface m r → Fin (m + 1) → ℝ := fun i _ ↦
      if i = ⟨0, ⟨0, by omega⟩⟩ then 1 else 1 / ((2 * r : ℕ) : ℝ)
    let y : Sym2 (Fin (m + 1)) → ℝ := fun _ ↦ 1
    cinst.connectivityOpt = (1 : ℝ) / 2 ∧
    cinst.IsPreprocessedConnectivity ∧
    ∀ [DecidableRel cinst.graph.Adj],
      ConnectivityLPFeasible cinst x y 1 ∧
      (∀ x' y' M', ConnectivityLPFeasible cinst x' y' M' → (1 : ℝ) ≤ M') := by
  let cinst := lemma46CounterInstance m r hr
  let x : CounterIface m r → Fin (m + 1) → ℝ := fun i _ ↦
    if i = ⟨0, ⟨0, by omega⟩⟩ then 1 else 1 / ((2 * r : ℕ) : ℝ)
  let y : Sym2 (Fin (m + 1)) → ℝ := fun _ ↦ 1
  have h2r_pos : (0 : ℝ) < ((2 * r : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * r)
  have hshared_not_leaf : ∀ (j : Fin m) (a : Fin (2 * r)),
      (⟨j.succ, a⟩ : CounterIface m r) ≠ ⟨0, ⟨0, by omega⟩⟩ := fun j _ h ↦
    Fin.succ_ne_zero j (congrArg Sigma.fst h)
  have hleaf_avail_eq : ∀ j : Fin m,
      cinst.avail j.succ = insert ⟨0, ⟨0, by omega⟩⟩
        (Finset.univ.image fun a : Fin (2 * r) ↦ (⟨j.succ, a⟩ : CounterIface m r)) := fun j ↦ by
    simp [cinst, lemma46CounterInstance, Fin.succ_ne_zero j]
  have hleaf_avail_cost : ∀ j : Fin m, cinst.vertexAvailCost j.succ = ((2 * r : ℕ) : ℝ) := by
    intro j
    rw [cinst.vertexAvailCost_eq_sum]
    have hdisj : (⟨0, ⟨0, by omega⟩⟩ : CounterIface m r) ∉
        Finset.univ.image (fun a : Fin (2 * r) ↦ (⟨j.succ, a⟩ : CounterIface m r)) := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      intro a h; exact hshared_not_leaf j a h
    rw [hleaf_avail_eq j, Finset.sum_insert hdisj]
    have h0 : cinst.cost ⟨0, ⟨0, by omega⟩⟩ j.succ = 0 := by
      simp [cinst, lemma46CounterInstance, Fin.succ_ne_zero j]
    rw [h0, zero_add, Finset.sum_image (fun a _ b _ h ↦ by cases h; rfl)]
    calc ∑ a : Fin (2 * r), cinst.cost ⟨j.succ, a⟩ j.succ
        = ∑ _a : Fin (2 * r), (1 : ℝ) :=
          Finset.sum_congr rfl fun a _ ↦ by simp [cinst, lemma46CounterInstance]
      _ = ((2 * r : ℕ) : ℝ) := by simp
  have hleaf_x_cost : ∀ j : Fin m,
      ∑ i ∈ cinst.avail j.succ, cinst.cost i j.succ * x i j.succ = 1 := by
    intro j
    have hdisj : (⟨0, ⟨0, by omega⟩⟩ : CounterIface m r) ∉
        Finset.univ.image (fun a : Fin (2 * r) ↦ (⟨j.succ, a⟩ : CounterIface m r)) := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      intro a h; exact hshared_not_leaf j a h
    rw [hleaf_avail_eq j, Finset.sum_insert hdisj]
    have h0 : cinst.cost ⟨0, ⟨0, by omega⟩⟩ j.succ * x ⟨0, ⟨0, by omega⟩⟩ j.succ = 0 := by
      simp [cinst, lemma46CounterInstance, Fin.succ_ne_zero j]
    rw [h0, zero_add, Finset.sum_image (fun a _ b _ h ↦ by cases h; rfl)]
    calc ∑ a : Fin (2 * r), cinst.cost ⟨j.succ, a⟩ j.succ * x ⟨j.succ, a⟩ j.succ
        = ∑ _a : Fin (2 * r), (1 / ((2 * r : ℕ) : ℝ)) :=
          Finset.sum_congr rfl fun a _ ↦ by simp [cinst, lemma46CounterInstance, x]
      _ = ((2 * r : ℕ) : ℝ) * (1 / ((2 * r : ℕ) : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = 1 := by field_simp [h2r_pos.ne']
  have hopt_eq : cinst.connectivityOpt = (1 : ℝ) / 2 := by
    apply le_antisymm
    · let act0 : Fin (m + 1) → Finset (CounterIface m r) := fun _ ↦ {⟨0, ⟨0, by omega⟩⟩}
      have hcov0 : cinst.IsCoveringAssignment act0 := by
        rw [cinst.isCoveringAssignment_iff, cinst.isActiveAssignment_iff]
        refine ⟨fun v i hi ↦ ?_, fun u v _ ↦ ⟨⟨0, ⟨0, by omega⟩⟩, by simp [act0]⟩⟩
        simp only [act0, Finset.mem_singleton] at hi
        subst hi
        by_cases hv : v = 0 <;> simp [cinst, lemma46CounterInstance, hv]
      calc cinst.connectivityOpt ≤ cinst.maxCost act0 :=
            cinst.connectivityOpt_le (cinst.isConnectingAssignment_of_covering hcov0)
        _ ≤ (1 : ℝ) / 2 := by
            rw [cinst.maxCost_le_iff]
            intro v
            rw [cinst.vertexCost_eq_sum]
            by_cases hv : v = 0 <;> simp [act0, cinst, lemma46CounterInstance, hv]
    · obtain ⟨act, hconn, heq⟩ := cinst.exists_optimal_connectingAssignment
      rw [← heq]
      have hconn_iff := (cinst.isConnectingAssignment_iff act).mp hconn
      have hreach : (cinst.activeGraph act).Reachable 0 ⟨1, by omega⟩ :=
        (connectsTerminals_iff _ _).mp hconn_iff.2 () 0 (Finset.mem_univ _)
          ⟨1, by omega⟩ (Finset.mem_univ _)
      obtain ⟨p⟩ := hreach
      cases p with
      | @cons _ b _ hab _ =>
          obtain ⟨i, hi⟩ := ((cinst.activeGraph_adj act _ _).mp hab).2
          have hi0 : i ∈ act 0 := (Finset.mem_inter.mp hi).1
          have hi0_av : i ∈ cinst.avail 0 := hconn_iff.1.subset 0 hi0
          have hieq : i = ⟨0, ⟨0, by omega⟩⟩ := by
            simpa [cinst, lemma46CounterInstance] using hi0_av
          have hle1 : cinst.cost i 0 ≤ cinst.vertexCost act 0 := cinst.cost_le_vertexCost act hi0
          have hle2 := cinst.vertexCost_le_maxCost act 0
          have hcost0 : cinst.cost i 0 = (1 : ℝ) / 2 := by
            simp [hieq, cinst, lemma46CounterInstance]
          linarith
  have hpre : cinst.IsPreprocessedConnectivity := by
    rw [cinst.isPreprocessedConnectivity_iff]
    refine ⟨fun v i _ ↦ ?_, by linarith⟩
    change (if i = ⟨0, ⟨0, by omega⟩⟩ then (if v = 0 then (1 : ℝ) / 2 else 0) else 1) ≤ 1
    split_ifs <;> norm_num
  refine ⟨hopt_eq, hpre, ?_⟩
  intro _
  refine ⟨?_, ?_⟩
  · refine ⟨?_, fun _ _ ↦ ⟨zero_le_one, le_rfl⟩, ?_, ?_, ?_, ?_, ?_⟩
    · intro v i _
      split_ifs
      · exact ⟨zero_le_one, le_rfl⟩
      · exact ⟨by positivity, (div_le_one h2r_pos).mpr (by exact_mod_cast (by omega : 1 ≤ 2 * r))⟩
    · intro v
      by_cases hv : v = 0
      · subst hv
        have : ∑ i ∈ cinst.avail 0, cinst.cost i 0 * x i 0 = (1 : ℝ) / 2 := by
          simp [cinst, lemma46CounterInstance, x]
        linarith
      · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hv
        rw [hleaf_x_cost j]
    · intro u v _
      have hsh : (⟨0, ⟨0, by omega⟩⟩ : CounterIface m r) ∈ cinst.avail u ∩ cinst.avail v :=
        Finset.mem_inter.mpr ⟨by by_cases hu : u = 0 <;> simp [cinst, lemma46CounterInstance, hu],
          by by_cases hv : v = 0 <;> simp [cinst, lemma46CounterInstance, hv]⟩
      have hx_nn : ∀ (i : CounterIface m r) (w : Fin (m + 1)), 0 ≤ x i w := fun i _ ↦ by
        dsimp only [x]; split_ifs <;> positivity
      calc y s(u, v) = min (x ⟨0, ⟨0, by omega⟩⟩ u) (x ⟨0, ⟨0, by omega⟩⟩ v) := by
            simp [y, x]
        _ ≤ ∑ i ∈ cinst.avail u ∩ cinst.avail v, min (x i u) (x i v) :=
            Finset.single_le_sum (fun i _ ↦ le_min (hx_nn i u) (hx_nn i v)) hsh
    · intro v hcheap i hi
      by_cases hv : v = 0
      · subst hv
        have hieq : i = ⟨0, ⟨0, by omega⟩⟩ := by
          simpa [cinst, lemma46CounterInstance] using hi
        simp [hieq]
      · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hv
        have hlt : cinst.vertexAvailCost j.succ < 1 := (cinst.isCheap_iff _).mp hcheap
        have hge2 : (2 : ℝ) ≤ ((2 * r : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ 2 * r)
        linarith [hleaf_avail_cost j]
    · intro v hexp
      by_cases hv : v = 0
      · subst hv
        have hge : 1 ≤ cinst.vertexAvailCost 0 := (cinst.isExpensive_iff _).mp hexp
        have h0 : cinst.vertexAvailCost 0 = (1 : ℝ) / 2 := by
          rw [cinst.vertexAvailCost_eq_sum]
          simp [cinst, lemma46CounterInstance]
        linarith
      · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hv
        rw [hleaf_x_cost j]
    · intro r' S hsep
      have hcut_ne : (cutEdges cinst.graph S).Nonempty :=
        (connectsTerminals_iff_forall_cutEdges_nonempty cinst.graph cinst.terminals).mp
          (ConnectsTerminals.of_connected cinst.connected cinst.terminals) r' S hsep
      obtain ⟨e, he⟩ := hcut_ne
      exact Finset.single_le_sum (fun _ _ ↦ zero_le_one) he
  · intro x' y' M' hLP'
    let j0 : Fin m := ⟨0, by omega⟩
    have hexp : cinst.IsExpensive j0.succ := by
      rw [cinst.isExpensive_iff, hleaf_avail_cost j0]
      exact_mod_cast (by omega : 1 ≤ 2 * r)
    exact (hLP'.expensive_ge_one j0.succ hexp).trans (hLP'.cost_le j0.succ)

/-- **Counterexample to literal `12 ln m · OPT` in Lemma 4.6 (`main.tex:457`)**: for every `ε > 0`
and minimum edge count `m₀`, there exists a preprocessed spanning-connectivity instance with
`m ≥ m₀` edges (`OPT = 1/2`) and a globally optimal LP solution `(x, y, M = 1)` for which a single
iteration of Algorithm `alg:3` exceeds literal `12 ln m · OPT` with probability at least `1 - ε`. -/
theorem connectivity_alg3_twelve_log_opt_counterexample (ε : ℝ) (hε : 0 < ε) (m₀ : ℕ) :
    ∃ (m r : ℕ) (hr : 1 ≤ r) (x : CounterIface m r → Fin (m + 1) → ℝ)
      (y : Sym2 (Fin (m + 1)) → ℝ) (M : ℝ),
      let cinst := lemma46CounterInstance m r hr
      cinst.IsPreprocessedConnectivity ∧
      ∀ [DecidableRel cinst.graph.Adj],
        m₀ ≤ cinst.graph.edgeFinset.card ∧
        ConnectivityLPFeasible cinst x y M ∧
        (∀ x' y' M', ConnectivityLPFeasible cinst x' y' M' → M ≤ M') ∧
        1 - ε ≤ (thresholdMeasure (CounterIface m r)).real
          {t | ∃ v : Fin (m + 1),
            12 * Real.log (cinst.graph.edgeFinset.card : ℝ) * cinst.connectivityOpt <
              cinst.vertexCost (alg3RoundAssignment cinst.toNetworkInstance x t) v} := by
  have hM_exists : ∃ m : ℕ, max m₀ 100 ≤ m ∧
      Real.exp (-((m : ℝ) ^ ((1 : ℝ) / 20) / (300 : ℝ))) ≤ ε := by
    let B : ℝ := max 1 (300 * (max 0 (Real.log (1 / ε)) + 1))
    let M0 : ℕ := max m₀ 100
    obtain ⟨m, hm⟩ := exists_nat_gt (max (M0 : ℝ) (B ^ (20 : ℕ)))
    refine ⟨m, ?_, ?_⟩
    · have h1 : (M0 : ℝ) < (m : ℝ) := lt_of_le_of_lt (le_max_left _ _) hm
      exact_mod_cast h1.le
    · have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have hm_gt : B ^ (20 : ℕ) < (m : ℝ) := lt_of_le_of_lt (le_max_right _ _) hm
      have hpow : B ≤ (m : ℝ) ^ ((1 : ℝ) / 20) := by
        have h1 : (B ^ (20 : ℕ)) ^ ((1 : ℝ) / 20) ≤ (m : ℝ) ^ ((1 : ℝ) / 20) :=
          Real.rpow_le_rpow (by positivity) hm_gt.le (by norm_num)
        rw [← Real.rpow_natCast, ← Real.rpow_mul hB_pos.le] at h1
        simpa using h1
      have hlog : Real.log (1 / ε) < (m : ℝ) ^ ((1 : ℝ) / 20) / 300 := by
        have hB2 : 300 * (max 0 (Real.log (1 / ε)) + 1) ≤ B := le_max_right _ _
        have hmax : Real.log (1 / ε) ≤ max 0 (Real.log (1 / ε)) := le_max_right _ _
        linarith
      have hexp : Real.exp (-((m : ℝ) ^ ((1 : ℝ) / 20) / 300)) ≤ Real.exp (-Real.log (1 / ε)) :=
        Real.exp_le_exp.mpr (by linarith)
      have hrhs : Real.exp (-Real.log (1 / ε)) = ε := by
        rw [Real.exp_neg, Real.exp_log (one_div_pos.mpr hε), one_div, inv_inv]
      linarith
  obtain ⟨m, hm_ge, hm_exp⟩ := hM_exists
  have hm_ge100 : 100 ≤ m := (le_max_right m₀ 100).trans hm_ge
  have hm_ge_m0 : m₀ ≤ m := (le_max_left m₀ 100).trans hm_ge
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm_ge100R : (100 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge100
  have hlogm_gt4 : (4 : ℝ) < Real.log (m : ℝ) := by
    have he1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have he4 : Real.exp 4 < 100 := by
      have h4 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h4]
      have h1 : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
      calc Real.exp 1 ^ 4 < (3 : ℝ) ^ 4 := by gcongr
        _ = 81 := by norm_num
        _ < 100 := by norm_num
    rw [Real.lt_log_iff_exp_lt hm_pos]
    linarith
  let r : ℕ := Nat.floor (6 * Real.log (m : ℝ)) + 1
  have hr_gt : 6 * Real.log (m : ℝ) < (r : ℝ) := by
    have := Nat.lt_floor_add_one (6 * Real.log (m : ℝ))
    exact_mod_cast this
  have hr_le : (r : ℝ) ≤ 6 * Real.log (m : ℝ) + 1 := by
    have hfl : (Nat.floor (6 * Real.log (m : ℝ)) : ℝ) ≤ 6 * Real.log (m : ℝ) :=
      Nat.floor_le (by linarith)
    simp only [r, Nat.cast_add, Nat.cast_one]
    linarith
  have hr1 : 1 ≤ r := Nat.succ_le_succ (Nat.zero_le _)
  let cinst := lemma46CounterInstance m r hr1
  have hspec := lemma46CounterInstance_lp_spec (by omega : 1 ≤ m) hr1
  have hopt_eq : cinst.connectivityOpt = (1 : ℝ) / 2 := hspec.1
  have hpre : cinst.IsPreprocessedConnectivity := hspec.2.1
  let x : CounterIface m r → Fin (m + 1) → ℝ := fun i _ ↦
    if i = ⟨0, ⟨0, by omega⟩⟩ then 1 else 1 / ((2 * r : ℕ) : ℝ)
  let y : Sym2 (Fin (m + 1)) → ℝ := fun _ ↦ 1
  have h2r_pos : (0 : ℝ) < ((2 * r : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * r)
  have hshared_not_leaf : ∀ (j : Fin m) (a : Fin (2 * r)),
      (⟨j.succ, a⟩ : CounterIface m r) ≠ ⟨0, ⟨0, by omega⟩⟩ := fun j _ h ↦
    Fin.succ_ne_zero j (congrArg Sigma.fst h)
  have hleaf_avail_eq : ∀ j : Fin m,
      cinst.avail j.succ = insert ⟨0, ⟨0, by omega⟩⟩
        (Finset.univ.image fun a : Fin (2 * r) ↦ (⟨j.succ, a⟩ : CounterIface m r)) := fun j ↦ by
    simp [cinst, lemma46CounterInstance, Fin.succ_ne_zero j]
  refine ⟨m, r, hr1, x, y, 1, hpre, ?_⟩
  intro _
  have hm_eq : cinst.graph.edgeFinset.card = m := lemma46CounterInstance_edgeFinset_card m r hr1
  have hLP : ConnectivityLPFeasible cinst x y 1 := (hspec.2.2).1
  have hopt_M : ∀ x' y' M', ConnectivityLPFeasible cinst x' y' M' → (1 : ℝ) ≤ M' := (hspec.2.2).2
  set p : ℝ := 4 * Real.log (m : ℝ) / ((2 * r : ℕ) : ℝ)
  have hp_pos : 0 < p := by positivity
  have hp_lt_half : p < 1 / 2 := by
    have : 4 * Real.log (m : ℝ) < (1 / 2) * ((2 * r : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat]
      linarith
    exact (div_lt_iff₀ h2r_pos).mpr this
  have hp_ge : (32 : ℝ) / 100 ≤ p := by
    rw [le_div_iff₀ h2r_pos]
    rw [Nat.cast_mul, Nat.cast_ofNat]
    linarith
  have h4pq_ge : (20 : ℝ) / 23 ≤ 4 * (p * (1 - p)) := by
    have h1 : (32 : ℝ) / 100 * (68 / 100) ≤ p * (1 - p) := by nlinarith
    linarith
  have hexp_320 : Real.exp (-((3 : ℝ) / 20)) ≤ (20 : ℝ) / 23 := by
    rw [Real.exp_neg]
    have h1 : (23 : ℝ) / 20 ≤ Real.exp (3 / 20) := by
      have := Real.add_one_le_exp ((3 : ℝ) / 20)
      linarith
    have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 23 / 20) h1
    norm_num at hinv
    exact hinv
  have h4pq_exp : Real.exp (-((3 : ℝ) / 20) * (r : ℝ)) ≤ (4 * (p * (1 - p))) ^ r := by
    have h1 : Real.exp (-((3 : ℝ) / 20)) ^ r ≤ (4 * (p * (1 - p))) ^ r :=
      pow_le_pow_left₀ (Real.exp_pos _).le (hexp_320.trans h4pq_ge) r
    have h2 : Real.exp (-((3 : ℝ) / 20)) ^ r = Real.exp (-((3 : ℝ) / 20) * (r : ℝ)) := by
      rw [← Real.exp_nat_mul]; ring_nf
    linarith
  set q : ℝ := (thresholdMeasure (Fin (2 * r))).real
      {u : Fin (2 * r) → ℝ | r ≤ (Finset.univ.filter fun a ↦ u a ≤ p).card}
  have hq_lb : Real.exp (-((3 : ℝ) / 20) * (r : ℝ)) / ((2 * r + 1 : ℕ) : ℝ) ≤ q := by
    have hbinom := thresholdMeasure_card_le_ge_centralBinom (r := r) hp_pos.le (by linarith)
    have hfour := four_pow_le_mul_centralBinom r
    have h2r1_pos : (0 : ℝ) < ((2 * r + 1 : ℕ) : ℝ) := by positivity
    rw [div_le_iff₀ h2r1_pos]
    calc Real.exp (-((3 : ℝ) / 20) * (r : ℝ))
        ≤ (4 * (p * (1 - p))) ^ r := h4pq_exp
      _ = (4 : ℝ) ^ r * (p * (1 - p)) ^ r := mul_pow _ _ _
      _ ≤ (((2 * r + 1 : ℕ) : ℝ) * ((Nat.choose (2 * r) r : ℕ) : ℝ)) * (p * (1 - p)) ^ r :=
          mul_le_mul_of_nonneg_right hfour (pow_nonneg (mul_nonneg hp_pos.le (by linarith)) r)
      _ = (((Nat.choose (2 * r) r : ℕ) : ℝ) * (p * (1 - p)) ^ r) * ((2 * r + 1 : ℕ) : ℝ) := by
          ring
      _ ≤ q * ((2 * r + 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_right hbinom h2r1_pos.le
  have hmq_ge : (m : ℝ) ^ ((1 : ℝ) / 20) / 300 ≤ (m : ℝ) * q := by
    have hlog_bound : Real.log (m : ℝ) ≤ 20 * (m : ℝ) ^ ((1 : ℝ) / 20) := by
      have := log_le_rpow_div'' hm_pos (by norm_num : (0 : ℝ) < 1 / 20)
      linarith
    have h2r1_le : ((2 * r + 1 : ℕ) : ℝ) ≤ 250 * (m : ℝ) ^ ((1 : ℝ) / 20) := by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / 20) :=
        Real.one_le_rpow (by linarith) (by norm_num)
      push_cast
      linarith
    have hexp_r : (5 : ℝ) / 6 * (m : ℝ) ^ (-(9 : ℝ) / 10) ≤
        Real.exp (-((3 : ℝ) / 20) * (r : ℝ)) := by
      have h1 : -((3 : ℝ) / 20) * (6 * Real.log (m : ℝ) + 1) ≤ -((3 : ℝ) / 20) * (r : ℝ) := by
        linarith
      have h2 : Real.exp (-((3 : ℝ) / 20) * (6 * Real.log (m : ℝ) + 1)) =
          Real.exp (-((3 : ℝ) / 20)) * (m : ℝ) ^ (-(9 : ℝ) / 10) := by
        have hsplit : -((3 : ℝ) / 20) * (6 * Real.log (m : ℝ) + 1) =
            -((3 : ℝ) / 20) + Real.log (m : ℝ) * (-(9 : ℝ) / 10) := by ring
        rw [hsplit, Real.exp_add, Real.rpow_def_of_pos hm_pos]
      have h56 : (5 : ℝ) / 6 ≤ Real.exp (-((3 : ℝ) / 20)) := by
        have := Real.add_one_le_exp (-((3 : ℝ) / 20))
        linarith
      calc (5 : ℝ) / 6 * (m : ℝ) ^ (-(9 : ℝ) / 10)
          ≤ Real.exp (-((3 : ℝ) / 20)) * (m : ℝ) ^ (-(9 : ℝ) / 10) :=
            mul_le_mul_of_nonneg_right h56 (Real.rpow_nonneg hm_pos.le _)
        _ = Real.exp (-((3 : ℝ) / 20) * (6 * Real.log (m : ℝ) + 1)) := h2.symm
        _ ≤ Real.exp (-((3 : ℝ) / 20) * (r : ℝ)) := Real.exp_le_exp.mpr h1
    have hpow_m : (m : ℝ) * (m : ℝ) ^ (-(9 : ℝ) / 10) = (m : ℝ) ^ ((1 : ℝ) / 10) := by
      conv_lhs => arg 1; rw [← Real.rpow_one (m : ℝ)]
      rw [← Real.rpow_add hm_pos]
      norm_num
    have hpow_split : (m : ℝ) ^ ((1 : ℝ) / 10) =
        (m : ℝ) ^ ((1 : ℝ) / 20) * (m : ℝ) ^ ((1 : ℝ) / 20) := by
      rw [← Real.rpow_add hm_pos]; norm_num
    have hm20_pos : 0 < (m : ℝ) ^ ((1 : ℝ) / 20) := Real.rpow_pos_of_pos hm_pos _
    calc (m : ℝ) ^ ((1 : ℝ) / 20) / 300
        = ((5 : ℝ) / 6 * ((m : ℝ) ^ ((1 : ℝ) / 20) * (m : ℝ) ^ ((1 : ℝ) / 20))) /
            (250 * (m : ℝ) ^ ((1 : ℝ) / 20)) := by field_simp [hm20_pos.ne']; ring
      _ = ((m : ℝ) * ((5 : ℝ) / 6 * (m : ℝ) ^ (-(9 : ℝ) / 10))) /
            (250 * (m : ℝ) ^ ((1 : ℝ) / 20)) := by rw [← hpow_split, ← hpow_m]; ring
      _ ≤ ((m : ℝ) * Real.exp (-((3 : ℝ) / 20) * (r : ℝ))) / ((2 * r + 1 : ℕ) : ℝ) :=
          div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_left hexp_r hm_pos.le) (by positivity) h2r1_le
      _ = (m : ℝ) * (Real.exp (-((3 : ℝ) / 20) * (r : ℝ)) / ((2 * r + 1 : ℕ) : ℝ)) := by ring
      _ ≤ (m : ℝ) * q := mul_le_mul_of_nonneg_left hq_lb hm_pos.le
  let eBlock : (Fin (m + 1) → Fin (2 * r) → ℝ) ≃ᵐ (CounterIface m r → ℝ) :=
    (MeasurableEquiv.piCurry (fun (_ : Fin (m + 1)) (_ : Fin (2 * r)) ↦ ℝ)).symm
  have hmp_curry : MeasurePreserving eBlock
      (Measure.pi fun _ : Fin (m + 1) ↦ thresholdMeasure (Fin (2 * r)))
      (thresholdMeasure (CounterIface m r)) := by
    have h := TauCeti.measurePreserving_piCurry
      (fun (_ : Fin (m + 1)) (_ : Fin (2 * r)) ↦ uniform01)
    simpa only [thresholdMeasure_eq_pi] using h.symm
  let BadLeaf (j : Fin m) : Set (Fin (2 * r) → ℝ) :=
    {u | (Finset.univ.filter fun a ↦ u a ≤ p).card < r}
  have hBadLeaf_meas : ∀ j : Fin m, MeasurableSet (BadLeaf j) := fun j ↦ by
    have hmeas_card : Measurable (fun u : Fin (2 * r) → ℝ ↦
        ∑ a : Fin (2 * r), if u a ≤ p then (1 : ℝ) else 0) :=
      Finset.measurable_sum Finset.univ fun a _ ↦
        measurable_const.ite (measurableSet_Iic.preimage (measurable_pi_apply a)) measurable_const
    have heq : BadLeaf j = (fun u : Fin (2 * r) → ℝ ↦
        ∑ a : Fin (2 * r), if u a ≤ p then (1 : ℝ) else 0) ⁻¹' Set.Iio (r : ℝ) := by
      ext u
      simp only [BadLeaf, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iio]
      have hcard : ((Finset.univ.filter fun a : Fin (2 * r) ↦ u a ≤ p).card : ℝ) =
          ∑ a : Fin (2 * r), if u a ≤ p then (1 : ℝ) else 0 := by
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> norm_num
      rw [← hcard]
      exact_mod_cast Iff.rfl
    rw [heq]
    exact measurableSet_Iio.preimage hmeas_card
  let AllSmallBlock : Set (Fin (m + 1) → Fin (2 * r) → ℝ) :=
    Set.pi Set.univ fun v ↦ if v = 0 then Set.univ else
      {u : Fin (2 * r) → ℝ | (Finset.univ.filter fun a ↦ u a ≤ p).card < r}
  have hAllSmall_meas : MeasurableSet AllSmallBlock :=
    MeasurableSet.univ_pi fun v ↦ by
      split_ifs
      · exact MeasurableSet.univ
      · exact hBadLeaf_meas ⟨0, by omega⟩
  have hAllSmall_prob : (Measure.pi fun _ : Fin (m + 1) ↦ thresholdMeasure (Fin (2 * r))).real
      AllSmallBlock ≤ ε := by
    have hcompl_q : (thresholdMeasure (Fin (2 * r))).real
        {u : Fin (2 * r) → ℝ | (Finset.univ.filter fun a ↦ u a ≤ p).card < r} = 1 - q := by
      have hset : {u : Fin (2 * r) → ℝ | (Finset.univ.filter fun a ↦ u a ≤ p).card < r} =
          {u | r ≤ (Finset.univ.filter fun a ↦ u a ≤ p).card}ᶜ := by ext u; simp [not_le]
      have hmeas_ge : MeasurableSet {u : Fin (2 * r) → ℝ |
          r ≤ (Finset.univ.filter fun a ↦ u a ≤ p).card} := by
        have : {u : Fin (2 * r) → ℝ | r ≤ (Finset.univ.filter fun a ↦ u a ≤ p).card} =
            (BadLeaf ⟨0, by omega⟩)ᶜ := by ext u; simp [BadLeaf]
        rw [this]
        exact (hBadLeaf_meas ⟨0, by omega⟩).compl
      rw [hset, probReal_compl_eq_one_sub hmeas_ge]
    have hpi : (Measure.pi fun _ : Fin (m + 1) ↦ thresholdMeasure (Fin (2 * r))).real
        AllSmallBlock = (1 - q) ^ m := by
      rw [measureReal_def, Measure.pi_pi, ENNReal.toReal_prod, Fin.prod_univ_succ]
      simp only [↓reduceIte, measure_univ, ENNReal.toReal_one, one_mul, Fin.succ_ne_zero]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← measureReal_def, hcompl_q]
    rw [hpi]
    have hq_le1 : q ≤ 1 := by
      rw [show q = ((thresholdMeasure (Fin (2 * r)))
        {u : Fin (2 * r) → ℝ | r ≤ (Finset.univ.filter fun a ↦ u a ≤ p).card}).toReal from rfl]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
    have h1q_exp : 1 - q ≤ Real.exp (-q) := by linarith [Real.add_one_le_exp (-q)]
    calc (1 - q) ^ m ≤ (Real.exp (-q)) ^ m := pow_le_pow_left₀ (by linarith) h1q_exp m
      _ = Real.exp (-((m : ℝ) * q)) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ Real.exp (-((m : ℝ) ^ ((1 : ℝ) / 20) / 300)) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ ε := hm_exp
  have hsub_compl : (eBlock '' AllSmallBlock)ᶜ ⊆
      {t : CounterIface m r → ℝ | ∃ v : Fin (m + 1),
        12 * Real.log (cinst.graph.edgeFinset.card : ℝ) * cinst.connectivityOpt <
          cinst.vertexCost (alg3RoundAssignment cinst.toNetworkInstance x t) v} := by
    intro t ht
    rw [Set.mem_compl_iff] at ht
    have hnot : eBlock.symm t ∉ AllSmallBlock := fun hmem ↦
      ht ⟨eBlock.symm t, hmem, eBlock.apply_symm_apply t⟩
    simp only [AllSmallBlock, Set.mem_univ_pi, not_forall] at hnot
    obtain ⟨v, hv⟩ := hnot
    by_cases hv0 : v = 0
    · simp [hv0] at hv
    · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hv0
      simp only [Fin.succ_ne_zero, ↓reduceIte, Set.mem_ofPred_eq, not_lt] at hv
      refine ⟨j.succ, ?_⟩
      have hcard_ge : (r : ℝ) ≤ cinst.vertexCost (alg3RoundAssignment cinst.toNetworkInstance x t)
          j.succ := by
        let S : Finset (Fin (2 * r)) := Finset.univ.filter fun a ↦ eBlock.symm t j.succ a ≤ p
        have hS_sub : S.image (fun a : Fin (2 * r) ↦ (⟨j.succ, a⟩ : CounterIface m r)) ⊆
            alg3RoundAssignment cinst.toNetworkInstance x t j.succ := by
          intro i hi
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hi
          have hau : t ⟨j.succ, a⟩ ≤ p := (Finset.mem_filter.mp ha).2
          rw [mem_alg3RoundAssignment]
          refine ⟨?_, ?_⟩
          · rw [hleaf_avail_eq j]
            exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩)
          · have hth : 4 * Real.log (cinst.graph.edgeFinset.card : ℝ) *
                x ⟨j.succ, a⟩ j.succ = p := by
              rw [hm_eq]
              simp only [x, hshared_not_leaf j a, ↓reduceIte, p]
              ring
            linarith
        rw [cinst.vertexCost_eq_sum]
        calc (r : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hv
          _ = ∑ _a ∈ S, (1 : ℝ) := by simp
          _ = ∑ a ∈ S, cinst.cost ⟨j.succ, a⟩ j.succ :=
              Finset.sum_congr rfl fun a _ ↦ by simp [cinst, lemma46CounterInstance]
          _ = ∑ i ∈ S.image (fun a : Fin (2 * r) ↦ (⟨j.succ, a⟩ : CounterIface m r)),
                cinst.cost i j.succ := by
              rw [Finset.sum_image (fun a _ b _ h ↦ by simpa using h)]
          _ ≤ ∑ i ∈ alg3RoundAssignment cinst.toNetworkInstance x t j.succ, cinst.cost i j.succ :=
              Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun i _ _ ↦ cinst.cost_nonneg i _
      rw [hm_eq, hopt_eq]
      linarith
  have himg_meas : MeasurableSet (eBlock '' AllSmallBlock) :=
    eBlock.measurableSet_image.mpr hAllSmall_meas
  have himg_prob : (thresholdMeasure (CounterIface m r)).real (eBlock '' AllSmallBlock) ≤ ε := by
    have hpre : eBlock '' AllSmallBlock = eBlock.symm ⁻¹' AllSmallBlock := by
      ext t
      constructor
      · rintro ⟨u, hu, rfl⟩; simpa using hu
      · intro ht; exact ⟨eBlock.symm t, ht, eBlock.apply_symm_apply t⟩
    rw [hpre, measureReal_def, hmp_curry.symm.measure_preimage hAllSmall_meas.nullMeasurableSet,
      ← measureReal_def]
    exact hAllSmall_prob
  refine ⟨by rw [hm_eq]; exact hm_ge_m0, hLP, hopt_M, ?_⟩
  calc 1 - ε ≤ 1 - (thresholdMeasure (CounterIface m r)).real (eBlock '' AllSmallBlock) := by
        linarith
    _ = (thresholdMeasure (CounterIface m r)).real (eBlock '' AllSmallBlock)ᶜ :=
        (probReal_compl_eq_one_sub himg_meas).symm
    _ ≤ (thresholdMeasure (CounterIface m r)).real
          {t | ∃ v : Fin (m + 1),
            12 * Real.log (cinst.graph.edgeFinset.card : ℝ) * cinst.connectivityOpt <
              cinst.vertexCost (alg3RoundAssignment cinst.toNetworkInstance x t) v} :=
        measureReal_mono hsub_compl (measure_ne_top _ _)

end Papers.arxiv_2605_06899
