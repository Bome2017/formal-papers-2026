module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Itai Benjamini, Eric Shellef, "The Pile
   Process on a Cycle", arXiv:2606.08581, https://arxiv.org/abs/2606.08581v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_08581/README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Papers.arxiv_2606_08581.Process
public import TauCeti.Probability.Process.PathLaw.Filtration

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Transportation Potential Lower Bound and Conditional Cubic Lower Bound

Formalizes Section 5 of *The Pile Process on a Cycle*:

* `transportPotential`: total graph-distance potential `∑ v, η(v) d(o, v)` on `C_n`, vanishing at
  `initialPile o = n δ_o`, increasing by at most `1` per valid single-particle step, and
  evaluating to `∑ v, d(o, v) = ⌊n^2 / 4⌋` at the absorbing configuration `uniformOne n`.
* `transport_lower_bound_ae` and `transport_lower_bound_lintegral`: almost
  every trajectory of the cycle pile Markov chain satisfies `τ_n ≥ ⌊n^2 / 4⌋`, and hence
  `𝔼_o[τ_n] ≥ ⌊n^2 / 4⌋`.
* `maxHeightTwoTime`, `holeCountAtMaxHeightTwo`, `holeCount_eq_levelCount_two_of_le_two`,
  `maxHeightTwoTime_le_stabilizationTime`, `isStoppingTime_maxHeightTwoTime`, and
  `conditional_cubic_lower_bound`: the stopping time `T_2` when all heights are at most `2`,
  satisfying `T_2 ≤ τ_n`, the hole count `K_{T_2} = M_0(T_2) = M_2(T_2)` measurable with respect to
  `ℱ_{T_2}`, and the conditional `Ω(n^3)` lower bound on `𝔼[τ_n]` under `ℙ(K_{T_2} ≥ a n) ≥ p`
  and `𝔼[τ_n - T_2 | ℱ_{T_2}] ≥ c K_{T_2}^3` a.s. on `{K_{T_2} ≥ a n}`.

## Main declarations

* `Papers.arxiv_2606_08581.transportPotential`: transportation potential `∑ v, η(v) d(o, v)`.
* `Papers.arxiv_2606_08581.sum_dist_cycleGraph_eq`: exact cycle distance sum
  `∑ v : Fin n, (SimpleGraph.cycleGraph n).dist o v = n ^ 2 / 4`.
* `Papers.arxiv_2606_08581.IsValidCycleStep`: single-step support predicate for `cyclePileKernel`.
* `Papers.arxiv_2606_08581.stabilizationTime_ge_sum_dist_of_isValidCyclePath`: pathwise lower
  bound `∑ v, d(o, v) ≤ τ_n` on valid trajectories.
* `Papers.arxiv_2606_08581.transport_lower_bound_ae`,
  `Papers.arxiv_2606_08581.transport_lower_bound_lintegral`: almost-sure and expected `⌊n^2 / 4⌋`
  lower bounds.
* `Papers.arxiv_2606_08581.maxHeightTwoTime`,
  `Papers.arxiv_2606_08581.isStoppingTime_maxHeightTwoTime`,
  `Papers.arxiv_2606_08581.maxHeightTwoTime_le_stabilizationTime`,
  `Papers.arxiv_2606_08581.holeCountAtMaxHeightTwo`,
  `Papers.arxiv_2606_08581.holeCount_eq_levelCount_two_of_le_two`,
  `Papers.arxiv_2606_08581.measurable_stopping_holeCountAtMaxHeightTwo`,
  `Papers.arxiv_2606_08581.conditional_cubic_lower_bound`: stopping-time properties and
  conditional cubic bottleneck bound.

## Source correspondence

* `\label{thm:lower}` and `\label{sec:lower}` in `Pile2.tex`
  (`arXiv:2606.08581v1`): transportation lower bound `τ_n ≥ ∑_{v ∈ C_n} d(o, v) = ⌊n^2 / 4⌋` and
  conditional `Ω(n^3)` lower bound via `T_2`, `ℱ_{T_2}`, and `K_{T_2} = M_0(T_2) = M_2(T_2)`.

## Formalization Notes

None.
-/

public section

open Finset MeasureTheory ProbabilityTheory SimpleGraph TauCeti.Probability
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2606_08581

section TransportPotential

/-- Total transportation distance `∑ v, η(v) d(o, v)` from origin `o` on `C_n`. -/
@[expose] noncomputable def transportPotential {n : ℕ} (o : Fin n) (η : Fin n → ℕ) : ℕ :=
  ∑ v : Fin n, η v * (SimpleGraph.cycleGraph n).dist o v

/-- Definitional unfolding of `transportPotential`. -/
theorem transportPotential_def {n : ℕ} (o : Fin n) (η : Fin n → ℕ) :
    transportPotential o η = ∑ v : Fin n, η v * (SimpleGraph.cycleGraph n).dist o v :=
  rfl

/-- The initial pile `n δ_o` has zero transportation potential from `o`. -/
@[simp]
theorem transportPotential_initialPile {n : ℕ} (o : Fin n) :
    transportPotential o (initialPile o) = 0 := by
  rw [transportPotential_def]
  refine Finset.sum_eq_zero fun v _ ↦ ?_
  by_cases hvo : v = o
  · subst hvo
    simp
  · simp [initialPile_def, Function.update_of_ne hvo]

/-- Moving one particle from `x` (`0 < η x`) to an adjacent vertex `y` on `C_n` increases
`transportPotential o` by at most `1`. -/
theorem transportPotential_stepConfig_le {n : ℕ} (o : Fin n) (η : Fin n → ℕ) {x y : Fin n}
    (hx : 0 < η x) (hadj : (SimpleGraph.cycleGraph n).Adj x y) :
    transportPotential o (stepConfig η x y) ≤ transportPotential o η + 1 := by
  have hxy : x ≠ y := (SimpleGraph.cycleGraph n).ne_of_adj hadj
  have hdist_xy : (SimpleGraph.cycleGraph n).dist x y = 1 :=
    SimpleGraph.dist_eq_one_iff_adj.mpr hadj
  have htri : (SimpleGraph.cycleGraph n).dist o y ≤
      (SimpleGraph.cycleGraph n).dist o x + 1 := by
    calc
      (SimpleGraph.cycleGraph n).dist o y
        ≤ (SimpleGraph.cycleGraph n).dist o x + (SimpleGraph.cycleGraph n).dist x y :=
          hadj.reachable.dist_triangle_right o
      _ = (SimpleGraph.cycleGraph n).dist o x + 1 := by rw [hdist_xy]
  let S := Finset.univ.erase x
  have hyS : y ∈ S := Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩
  have hrest :
      ∑ v ∈ S.erase y, stepConfig η x y v * (SimpleGraph.cycleGraph n).dist o v =
        ∑ v ∈ S.erase y, η v * (SimpleGraph.cycleGraph n).dist o v := by
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hvy : v ≠ y := (Finset.mem_erase.mp hv).1
    have hvx : v ≠ x := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hv)).1
    rw [stepConfig_apply_of_ne hvx hvy]
  rw [transportPotential_def, transportPotential_def,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ x),
    ← Finset.add_sum_erase _ (fun v ↦ η v * (SimpleGraph.cycleGraph n).dist o v)
      (Finset.mem_univ x)]
  change stepConfig η x y x * (SimpleGraph.cycleGraph n).dist o x +
      ∑ v ∈ S, stepConfig η x y v * (SimpleGraph.cycleGraph n).dist o v ≤
    η x * (SimpleGraph.cycleGraph n).dist o x +
      ∑ v ∈ S, η v * (SimpleGraph.cycleGraph n).dist o v + 1
  rw [← Finset.add_sum_erase _ _ hyS,
    ← Finset.add_sum_erase _ (fun v ↦ η v * (SimpleGraph.cycleGraph n).dist o v) hyS,
    stepConfig_apply_left hxy, stepConfig_apply_right_of_ne hxy, hrest]
  have hmul_x : (η x - 1) * (SimpleGraph.cycleGraph n).dist o x +
      (SimpleGraph.cycleGraph n).dist o x =
      η x * (SimpleGraph.cycleGraph n).dist o x := by
    cases hηx : η x with
    | zero => omega
    | succ k => simp [Nat.succ_mul]
  have hmul_y : (η y + 1) * (SimpleGraph.cycleGraph n).dist o y =
      η y * (SimpleGraph.cycleGraph n).dist o y + (SimpleGraph.cycleGraph n).dist o y :=
    Nat.succ_mul (η y) _
  linarith

/-- At `uniformOne n`, `transportPotential o` equals `∑ v, d(o, v)`. -/
@[simp]
theorem transportPotential_uniformOne {n : ℕ} (o : Fin n) :
    transportPotential o (uniformOne n) = ∑ v : Fin n, (SimpleGraph.cycleGraph n).dist o v := by
  rw [transportPotential_def]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  simp [uniformOne_def]

end TransportPotential

section CycleDistanceSum

/-- Cyclic shift `v ↦ v + o` as an automorphism of `SimpleGraph.cycleGraph (n + 1)`. -/
private def cycleRotIso {n : ℕ} (o : Fin (n + 1)) :
    SimpleGraph.cycleGraph (n + 1) ≃g SimpleGraph.cycleGraph (n + 1) where
  toEquiv := Equiv.addRight o
  map_rel_iff' {u v} := by
    change (SimpleGraph.cycleGraph (n + 1)).Adj (u + o) (v + o) ↔
      (SimpleGraph.cycleGraph (n + 1)).Adj u v
    simp only [SimpleGraph.cycleGraph_adj', add_sub_add_right_eq_sub]

/-- Forward vertex `k mod (m + 3)` in `Fin (m + 3)`. -/
private def cycleFwd (m k : ℕ) : Fin (m + 3) :=
  ⟨k % (m + 3), Nat.mod_lt _ (by omega)⟩

/-- Backward vertex `(-k) mod (m + 3)` in `Fin (m + 3)`. -/
private def cycleBwd (m k : ℕ) : Fin (m + 3) :=
  ⟨(m + 3 - k % (m + 3)) % (m + 3), Nat.mod_lt _ (by omega)⟩

/-- Upper bound `d(0, cycleFwd m k) ≤ k` along `C_{m + 3}`. -/
private theorem cycleGraph_dist_zero_le_fwd (m k : ℕ) :
    (SimpleGraph.cycleGraph (m + 3)).dist 0 (cycleFwd m k) ≤ k := by
  induction k with
  | zero =>
    have h0 : cycleFwd m 0 = 0 := Fin.ext (Nat.zero_mod _)
    rw [h0, SimpleGraph.dist_self]
  | succ k ih =>
    have hadj : (SimpleGraph.cycleGraph (m + 3)).Adj (cycleFwd m k) (cycleFwd m (k + 1)) := by
      rw [SimpleGraph.cycleGraph_adj']
      right
      rw [Fin.val_sub]
      dsimp only [cycleFwd]
      have hk := Nat.mod_lt k (by omega : 0 < m + 3)
      by_cases hwrap : k % (m + 3) + 1 = m + 3
      · have h1 : (k + 1) % (m + 3) = 0 := by
          rw [Nat.add_mod, Nat.one_mod_eq_one.mpr (by omega), hwrap, Nat.mod_self]
        rw [h1]
        have h2 : m + 3 - k % (m + 3) + 0 = 1 := by omega
        rw [h2, Nat.mod_eq_of_lt (by omega)]
      · have h1 : (k + 1) % (m + 3) = k % (m + 3) + 1 := by
          rw [Nat.add_mod, Nat.one_mod_eq_one.mpr (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [h1]
        have h2 : m + 3 - k % (m + 3) + (k % (m + 3) + 1) = (m + 3) + 1 := by omega
        rw [h2, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have h1 :
        (SimpleGraph.cycleGraph (m + 3)).dist (cycleFwd m k) (cycleFwd m (k + 1)) = 1 :=
      SimpleGraph.dist_eq_one_iff_adj.mpr hadj
    calc
      (SimpleGraph.cycleGraph (m + 3)).dist 0 (cycleFwd m (k + 1))
        ≤ (SimpleGraph.cycleGraph (m + 3)).dist 0 (cycleFwd m k) +
            (SimpleGraph.cycleGraph (m + 3)).dist (cycleFwd m k) (cycleFwd m (k + 1)) :=
          hadj.reachable.dist_triangle_right 0
      _ ≤ k + 1 := by rw [h1]; omega

/-- Upper bound `d(0, cycleBwd m k) ≤ k` along `C_{m + 3}`. -/
private theorem cycleGraph_dist_zero_le_bwd (m k : ℕ) :
    (SimpleGraph.cycleGraph (m + 3)).dist 0 (cycleBwd m k) ≤ k := by
  induction k with
  | zero =>
    have h0 : cycleBwd m 0 = 0 := by
      apply Fin.ext
      change (m + 3 - 0 % (m + 3)) % (m + 3) = 0
      simp
    rw [h0, SimpleGraph.dist_self]
  | succ k ih =>
    have hadj : (SimpleGraph.cycleGraph (m + 3)).Adj (cycleBwd m k) (cycleBwd m (k + 1)) := by
      rw [SimpleGraph.cycleGraph_adj']
      left
      rw [Fin.val_sub]
      dsimp only [cycleBwd]
      have hk := Nat.mod_lt k (by omega : 0 < m + 3)
      by_cases hk0 : k % (m + 3) = 0
      · have h1 : (k + 1) % (m + 3) = 1 := by
          rw [Nat.add_mod, hk0, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
        rw [hk0, h1]
        have ha : (m + 3 - 0) % (m + 3) = 0 := by simp
        have hb : (m + 3 - 1) % (m + 3) = m + 2 := Nat.mod_eq_of_lt (by omega)
        rw [ha, hb]
        have hc : m + 3 - (m + 2) + 0 = 1 := by omega
        rw [hc, Nat.mod_eq_of_lt (by omega)]
      · by_cases hwrap : k % (m + 3) + 1 = m + 3
        · have h1 : (k + 1) % (m + 3) = 0 := by
            rw [Nat.add_mod, Nat.one_mod_eq_one.mpr (by omega), hwrap, Nat.mod_self]
          rw [h1]
          have ha : (m + 3 - k % (m + 3)) % (m + 3) = 1 := by
            have : m + 3 - k % (m + 3) = 1 := by omega
            rw [this, Nat.mod_eq_of_lt (by omega)]
          have hb : (m + 3 - 0) % (m + 3) = 0 := by simp
          rw [ha, hb]
          have hc : m + 3 - 0 + 1 = (m + 3) + 1 := by omega
          rw [hc, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        · have h1 : (k + 1) % (m + 3) = k % (m + 3) + 1 := by
            rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < m + 3), Nat.mod_eq_of_lt (by omega)]
          rw [h1]
          have ha : (m + 3 - k % (m + 3)) % (m + 3) = m + 3 - k % (m + 3) :=
            Nat.mod_eq_of_lt (by omega)
          have hb : (m + 3 - (k % (m + 3) + 1)) % (m + 3) = m + 3 - (k % (m + 3) + 1) :=
            Nat.mod_eq_of_lt (by omega)
          rw [ha, hb]
          have hc : m + 3 - (m + 3 - (k % (m + 3) + 1)) + (m + 3 - k % (m + 3)) =
              (m + 3) + 1 := by omega
          rw [hc, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have h1 :
        (SimpleGraph.cycleGraph (m + 3)).dist (cycleBwd m k) (cycleBwd m (k + 1)) = 1 :=
      SimpleGraph.dist_eq_one_iff_adj.mpr hadj
    calc
      (SimpleGraph.cycleGraph (m + 3)).dist 0 (cycleBwd m (k + 1))
        ≤ (SimpleGraph.cycleGraph (m + 3)).dist 0 (cycleBwd m k) +
            (SimpleGraph.cycleGraph (m + 3)).dist (cycleBwd m k) (cycleBwd m (k + 1)) :=
          hadj.reachable.dist_triangle_right 0
      _ ≤ k + 1 := by rw [h1]; omega

/-- Exact formula `d(0, v) = min(v, m + 3 - v)` on `C_{m + 3}`. -/
private theorem cycleGraph_dist_zero_eq (m : ℕ) (v : Fin (m + 3)) :
    (SimpleGraph.cycleGraph (m + 3)).dist 0 v = min v.val (m + 3 - v.val) := by
  apply le_antisymm
  · apply le_min
    · have hvfwd : cycleFwd m v.val = v := Fin.ext (Nat.mod_eq_of_lt v.isLt)
      simpa [hvfwd] using cycleGraph_dist_zero_le_fwd m v.val
    · have hvbwd : cycleBwd m (m + 3 - v.val) = v := by
        apply Fin.ext
        change (m + 3 - (m + 3 - v.val) % (m + 3)) % (m + 3) = v.val
        by_cases hv0 : v.val = 0
        · simp [hv0]
        · have hmod : (m + 3 - v.val) % (m + 3) = m + 3 - v.val :=
            Nat.mod_eq_of_lt (by omega)
          rw [hmod]
          have hsub : m + 3 - (m + 3 - v.val) = v.val := by omega
          rw [hsub]
          exact Nat.mod_eq_of_lt v.isLt
      simpa [hvbwd] using cycleGraph_dist_zero_le_bwd m (m + 3 - v.val)
  · let f : Fin (m + 3) → ℕ := fun u ↦ min u.val (m + 3 - u.val)
    have hstep_one : ∀ {a b : Fin (m + 3)}, (a - b).val = 1 →
        f a ≤ f b + 1 ∧ f b ≤ f a + 1 := by
      intro a b hab
      rw [Fin.val_sub] at hab
      have hlt : m + 3 - b.val + a.val < 2 * (m + 3) := by omega
      dsimp only [f]
      by_cases hge : m + 3 ≤ m + 3 - b.val + a.val
      · rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)] at hab
        omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hab
        omega
    have hadj_lip : ∀ {u w : Fin (m + 3)}, (SimpleGraph.cycleGraph (m + 3)).Adj u w →
        f w ≤ f u + 1 := by
      intro u w hadj
      rw [SimpleGraph.cycleGraph_adj'] at hadj
      rcases hadj with h1 | h2
      · exact (hstep_one h1).2
      · exact (hstep_one h2).1
    have hwalk : ∀ {u w : Fin (m + 3)} (p : (SimpleGraph.cycleGraph (m + 3)).Walk u w),
        f w ≤ f u + p.length := by
      intro u w p
      induction p with
      | nil => simp
      | @cons a b c hadj p' ih =>
        have hstep := hadj_lip hadj
        simp only [SimpleGraph.Walk.length_cons]
        omega
    have hconn : (SimpleGraph.cycleGraph (m + 3)).Connected :=
      SimpleGraph.connected_cycleGraph_add_one (n := m + 2)
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist 0 v
    have h0 : f 0 = 0 := by simp [f]
    have hfv := hwalk p
    dsimp only [f] at hfv h0
    omega

/-- Two-step induction identity `∑_{k=0}^{n-1} min(k, n - k) = ⌊n^2 / 4⌋`. -/
private theorem sum_range_min_sub (n : ℕ) :
    ∑ k ∈ Finset.range n, min k (n - k) = n ^ 2 / 4 := by
  suffices h : ∑ k ∈ Finset.range n, min k (n - k) = n * n / 4 by
    simpa [sq] using h
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih ih2 =>
    clear ih2
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    have hshift :
        ∑ k ∈ Finset.range n, min (k + 1) (n + 2 - (k + 1)) =
          ∑ k ∈ Finset.range n, (min k (n - k) + 1) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk' := Finset.mem_range.mp hk
      omega
    rw [hshift, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
      mul_one, ih]
    simp only [Nat.min_eq_left (by omega : 0 ≤ n + 2 - 0),
      Nat.min_eq_right (by omega : n + 2 - (n + 1) ≤ n + 1)]
    have htop : n + 2 - (n + 1) = 1 := by omega
    have hsq : (n + 2) * (n + 2) = n * n + 4 * n + 4 := by ring
    rw [htop, hsq]
    generalize n * n = N
    omega

/-- Exact cycle distance sum `∑_{v ∈ C_n} d(o, v) = ⌊n^2 / 4⌋`. -/
theorem sum_dist_cycleGraph_eq {n : ℕ} (o : Fin n) :
    (∑ v : Fin n, (SimpleGraph.cycleGraph n).dist o v) = n ^ 2 / 4 := by
  rcases n with _ | m
  · exact Fin.elim0 o
  · have hrot :
        ∑ v : Fin (m + 1), (SimpleGraph.cycleGraph (m + 1)).dist o v =
          ∑ v : Fin (m + 1), (SimpleGraph.cycleGraph (m + 1)).dist 0 v := by
      symm
      refine Fintype.sum_bijective (fun v : Fin (m + 1) ↦ v + o)
        (Equiv.addRight o).bijective _ _ fun v ↦ ?_
      simpa [cycleRotIso] using ((cycleRotIso o).dist_eq 0 v).symm
    rw [hrot]
    rcases m with _ | _ | k
    · simp
    · rw [Fin.sum_univ_two]
      have hadj : (SimpleGraph.cycleGraph 2).Adj 0 1 := by
        rw [SimpleGraph.cycleGraph_two_eq_top]
        decide
      rw [SimpleGraph.dist_self, SimpleGraph.dist_eq_one_iff_adj.mpr hadj]
      norm_num
    · simp_rw [cycleGraph_dist_zero_eq k]
      rw [Fin.sum_univ_eq_sum_range (fun j ↦ min j (k + 3 - j))]
      exact sum_range_min_sub (k + 3)

/-- `transportPotential o (uniformOne n) = ⌊n^2 / 4⌋`. -/
theorem transportPotential_uniformOne_eq {n : ℕ} (o : Fin n) :
    transportPotential o (uniformOne n) = n ^ 2 / 4 := by
  rw [transportPotential_uniformOne, sum_dist_cycleGraph_eq]

end CycleDistanceSum

section ProbabilisticLowerBound

/-- `cyclePileKernel n` is a Markov kernel. -/
instance instIsMarkovKernelCyclePileKernel (n : ℕ) : IsMarkovKernel (cyclePileKernel n) :=
  instIsMarkovKernelPileKernel (SimpleGraph.cycleGraph n)

/-- Single-step support relation for `cyclePileKernel n`: either `η' = η` or `η' = stepConfig η x y`
for some `x ∈ freeVertices (cycleGraph n) η` and `y ∈ minNeighbors (cycleGraph n) η x`. -/
@[expose] def IsValidCycleStep (n : ℕ) (η η' : Fin n → ℕ) : Prop :=
  η' = η ∨ ∃ x ∈ freeVertices (SimpleGraph.cycleGraph n) η,
    ∃ y ∈ minNeighbors (SimpleGraph.cycleGraph n) η x, η' = stepConfig η x y

/-- Definitional characterization of `IsValidCycleStep`. -/
theorem isValidCycleStep_def (n : ℕ) (η η' : Fin n → ℕ) :
    IsValidCycleStep n η η' ↔
      η' = η ∨ ∃ x ∈ freeVertices (SimpleGraph.cycleGraph n) η,
        ∃ y ∈ minNeighbors (SimpleGraph.cycleGraph n) η x, η' = stepConfig η x y :=
  Iff.rfl

/-- Along any valid cycle path started at `initialPile o`, `transportPotential o (ω t) ≤ t`. -/
theorem transportPotential_le_of_isValidCyclePath {n : ℕ} {o : Fin n} {ω : ℕ → Fin n → ℕ}
    (h0 : ω 0 = initialPile o) (hstep : ∀ t, IsValidCycleStep n (ω t) (ω (t + 1)))
    (t : ℕ) :
    transportPotential o (ω t) ≤ t := by
  induction t with
  | zero =>
    rw [h0, transportPotential_initialPile]
  | succ t ih =>
    rcases hstep t with heq | ⟨x, hx, y, hy, heq⟩
    · rw [heq]
      exact Nat.le_succ_of_le ih
    · have hadj : (SimpleGraph.cycleGraph n).Adj x y := ((mem_minNeighbors _).mp hy).1
      have hxpos : 0 < ω t x := pos_of_mem_freeVertices _ hx
      rw [heq]
      exact (transportPotential_stepConfig_le o (ω t) hxpos hadj).trans
        (Nat.add_le_add_right ih 1)

/-- Deterministic transportation lower bound `∑_{v ∈ C_n} d(o, v) ≤ τ_n` on valid paths. -/
theorem stabilizationTime_ge_sum_dist_of_isValidCyclePath {n : ℕ} {o : Fin n}
    {ω : ℕ → Fin n → ℕ} (h0 : ω 0 = initialPile o)
    (hstep : ∀ t, IsValidCycleStep n (ω t) (ω (t + 1))) :
    ((∑ v : Fin n, (SimpleGraph.cycleGraph n).dist o v : ℕ) : WithTop ℕ) ≤
      stabilizationTime n ω := by
  cases htau : stabilizationTime n ω with
  | top => exact le_top
  | coe t =>
    have hne : MeasureTheory.hittingAfter (fun s ω ↦ ω s) {uniformOne n} 0 ω ≠ ⊤ := by
      rw [← stabilizationTime_def, htau]
      exact WithTop.coe_ne_top
    have hmem : ω (MeasureTheory.hittingAfter (fun s ω ↦ ω s) {uniformOne n} 0 ω).untopA ∈
        {uniformOne n} :=
      MeasureTheory.hittingAfter_mem_set_of_ne_top hne
    rw [← stabilizationTime_def, htau] at hmem
    change ω t ∈ {uniformOne n} at hmem
    rw [Set.mem_singleton_iff] at hmem
    have hpot : ∑ v : Fin n, (SimpleGraph.cycleGraph n).dist o v ≤ t := by
      calc
        ∑ v : Fin n, (SimpleGraph.cycleGraph n).dist o v
          = transportPotential o (uniformOne n) := (transportPotential_uniformOne o).symm
        _ = transportPotential o (ω t) := by rw [hmem]
        _ ≤ t := transportPotential_le_of_isValidCyclePath h0 hstep t
    exact WithTop.coe_le_coe.mpr hpot

/-- Deterministic quadratic lower bound `⌊n^2 / 4⌋ ≤ τ_n` on valid paths. -/
theorem stabilizationTime_ge_of_isValidCyclePath {n : ℕ} {o : Fin n}
    {ω : ℕ → Fin n → ℕ} (h0 : ω 0 = initialPile o)
    (hstep : ∀ t, IsValidCycleStep n (ω t) (ω (t + 1))) :
    ((n ^ 2 / 4 : ℕ) : WithTop ℕ) ≤ stabilizationTime n ω := by
  rw [← sum_dist_cycleGraph_eq o]
  exact stabilizationTime_ge_sum_dist_of_isValidCyclePath h0 hstep

/-- `cyclePileKernel n η` puts zero mass outside `{η' | IsValidCycleStep n η η'}`. -/
private theorem cyclePileKernel_compl_isValidCycleStep (n : ℕ) (η : Fin n → ℕ) :
    cyclePileKernel n η {η' | IsValidCycleStep n η η'}ᶜ = 0 := by
  have hs : MeasurableSet {η' | IsValidCycleStep n η η'}ᶜ := (Set.to_countable _).measurableSet
  rw [cyclePileKernel_def, pileKernel_def, Kernel.ofPMF_apply,
    PMF.toMeasure_apply_eq_zero_iff, Set.disjoint_left]
  · intro η' hsupp hη'
    change ¬ IsValidCycleStep n η η' at hη'
    rw [isValidCycleStep_def] at hη'
    push Not at hη'
    by_cases hne : (freeVertices (SimpleGraph.cycleGraph n) η).Nonempty
    · rw [PMF.mem_support_iff, pilePMF_apply] at hsupp
      apply hsupp
      suffices h0 : pileStepWeight (SimpleGraph.cycleGraph n) η η' = 0 by simp [h0]
      change (if (freeVertices (SimpleGraph.cycleGraph n) η).Nonempty then
        ∑ x ∈ freeVertices (SimpleGraph.cycleGraph n) η,
          ∑ y ∈ minNeighbors (SimpleGraph.cycleGraph n) η x,
            if stepConfig η x y = η' then
              (η x : ℝ≥0) / ((minNeighbors (SimpleGraph.cycleGraph n) η x).card : ℝ≥0)
            else 0
        else if η' = η then 1 else 0) = 0
      rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hne)]
      refine Finset.sum_eq_zero fun x hx ↦ Finset.sum_eq_zero fun y hy ↦ ?_
      exact ite_eq_right_iff.mpr fun hstep ↦ False.elim (hη'.2 x hx y hy hstep.symm)
    · rw [pilePMF_eq_pure_of_not_nonempty (SimpleGraph.cycleGraph n) hne, PMF.support_pure,
        Set.mem_singleton_iff] at hsupp
      exact hη'.1 hsupp
  · exact hs

/-- Almost every trajectory of the cycle pile Markov chain starts at `initialPile o` and takes
only valid steps. -/
theorem ae_isValidCyclePath_markovChainLaw {n : ℕ} (o : Fin n) :
    ∀ᵐ ω ∂markovChainLaw (Measure.dirac (initialPile o)) (cyclePileKernel n),
      ω 0 = initialPile o ∧ ∀ t, IsValidCycleStep n (ω t) (ω (t + 1)) := by
  let μ := markovChainLaw (Measure.dirac (initialPile o)) (cyclePileKernel n)
  have h0 : ∀ᵐ ω ∂μ, ω 0 = initialPile o :=
    TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero
      (κ := cyclePileKernel n) (initialPile o)
  refine h0.and (ae_all_iff.mpr fun t ↦ ?_)
  let S : Set ((Fin n → ℕ) × (Fin n → ℕ)) := {p | IsValidCycleStep n p.1 p.2}
  have hS : MeasurableSet S := (Set.to_countable S).measurableSet
  have hmeas_pair : Measurable (fun ω : ℕ → Fin n → ℕ ↦ (ω t, ω (t + 1))) :=
    (measurable_pi_apply t).prodMk (measurable_pi_apply (t + 1))
  rw [ae_iff]
  change μ ((fun ω ↦ (ω t, ω (t + 1))) ⁻¹' Sᶜ) = 0
  rw [← Measure.map_apply hmeas_pair hS.compl,
    TauCeti.Probability.markovChainLaw_map_pair_succ,
    Measure.compProd_apply hS.compl]
  have hzero : ∀ η : Fin n → ℕ, cyclePileKernel n η (Prod.mk η ⁻¹' S)ᶜ = 0 := fun η ↦
    cyclePileKernel_compl_isValidCycleStep n η
  simp [hzero]

/-- Almost-sure transportation lower bound: `τ_n ≥ ⌊n^2 / 4⌋` almost surely
under the cycle pile chain started from `n δ_o`. -/
theorem transport_lower_bound_ae {n : ℕ} (o : Fin n) :
    ∀ᵐ ω ∂markovChainLaw (Measure.dirac (initialPile o)) (cyclePileKernel n),
      ((n ^ 2 / 4 : ℕ) : WithTop ℕ) ≤ stabilizationTime n ω := by
  filter_upwards [ae_isValidCyclePath_markovChainLaw o] with ω ⟨h0, hstep⟩
  exact stabilizationTime_ge_of_isValidCyclePath h0 hstep

/-- Expected transportation lower bound: `𝔼_o[τ_n] ≥ ⌊n^2 / 4⌋`. -/
theorem transport_lower_bound_lintegral {n : ℕ} (o : Fin n) :
    ((n ^ 2 / 4 : ℕ) : ℝ≥0∞) ≤
      ∫⁻ ω, ENat.toENNReal (stabilizationTime n ω)
        ∂markovChainLaw (Measure.dirac (initialPile o)) (cyclePileKernel n) := by
  let μ := markovChainLaw (Measure.dirac (initialPile o)) (cyclePileKernel n)
  have hconst :
      ((n ^ 2 / 4 : ℕ) : ℝ≥0∞) =
        ∫⁻ _ : ℕ → Fin n → ℕ, ((n ^ 2 / 4 : ℕ) : ℝ≥0∞) ∂μ := by
    simp [lintegral_const]
  rw [hconst]
  refine lintegral_mono_ae ?_
  filter_upwards [transport_lower_bound_ae o] with ω hω
  exact ENat.toENNReal_mono hω

end ProbabilisticLowerBound

section ConditionalCubicBound

/-- Along any valid cycle path started at `initialPile o`, `totalParticles (ω t) = n`. -/
theorem totalParticles_of_isValidCyclePath {n : ℕ} {o : Fin n} {ω : ℕ → Fin n → ℕ}
    (h0 : ω 0 = initialPile o) (hstep : ∀ t, IsValidCycleStep n (ω t) (ω (t + 1)))
    (t : ℕ) :
    totalParticles (ω t) = n := by
  induction t with
  | zero => rw [h0, totalParticles_initialPile]
  | succ t ih =>
    rcases hstep t with heq | ⟨x, hx, _, _, heq⟩
    · rw [heq, ih]
    · rw [heq, totalParticles_stepConfig (pos_of_mem_freeVertices _ hx), ih]

/-- When `totalParticles η = n` and every vertex has height at most `2`, `M_0(η) = M_2(η)`
(`Pile2.tex`, line 539). -/
theorem holeCount_eq_levelCount_two_of_le_two {n : ℕ} {η : Fin n → ℕ}
    (hmass : totalParticles η = n) (hle : ∀ x, η x ≤ 2) :
    holeCount η = levelCount 2 η := by
  have hset : levelSet 2 η = Finset.univ.filter fun v ↦ 2 ≤ η v := by
    ext v
    simp
  rw [holeCount_eq_sum_sub_one hmass, levelCount_def, hset, Finset.card_filter]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hv := hle v
  split_ifs with h2 <;> omega

/-- First hitting time `T_2 = inf {t : max_x η_t(x) ≤ 2}` when the maximum height drops to `2`. -/
@[expose] noncomputable def maxHeightTwoTime (n : ℕ) : (ℕ → Fin n → ℕ) → WithTop ℕ :=
  MeasureTheory.hittingAfter (fun t ω ↦ ω t) {η | ∀ x, η x ≤ 2} 0

/-- Definitional unfolding of `maxHeightTwoTime`. -/
theorem maxHeightTwoTime_def (n : ℕ) :
    maxHeightTwoTime n = MeasureTheory.hittingAfter (fun t ω ↦ ω t) {η | ∀ x, η x ≤ 2} 0 :=
  rfl

/-- `T_2` is a stopping time with respect to the canonical coordinate filtration
`Filtration.piLE`. -/
theorem isStoppingTime_maxHeightTwoTime (n : ℕ) :
    IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ Fin n → ℕ)) (maxHeightTwoTime n) :=
  Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := 0)
    (Set.to_countable _).measurableSet

/-- `T_2 ≤ τ_n` for every trajectory `ω` (`uniformOne n` has all heights `1 ≤ 2`). -/
theorem maxHeightTwoTime_le_stabilizationTime (n : ℕ) (ω : ℕ → Fin n → ℕ) :
    maxHeightTwoTime n ω ≤ stabilizationTime n ω := by
  rw [maxHeightTwoTime_def, stabilizationTime_def]
  refine MeasureTheory.hittingAfter_apply_anti (fun t ω ↦ ω t) 0 ω ?_
  intro η hη x
  rw [Set.mem_singleton_iff.mp hη, uniformOne_def]
  dsimp only
  omega

/-- Number of holes `K_{T_2} = M_0(T_2)` at time `T_2` (`0` if `T_2 = ⊤`). -/
@[expose] noncomputable def holeCountAtMaxHeightTwo (n : ℕ) (ω : ℕ → Fin n → ℕ) : ℕ :=
  match maxHeightTwoTime n ω with
  | ⊤ => 0
  | (t : ℕ) => holeCount (ω t)

/-- Definitional unfolding of `holeCountAtMaxHeightTwo`. -/
theorem holeCountAtMaxHeightTwo_def (n : ℕ) (ω : ℕ → Fin n → ℕ) :
    holeCountAtMaxHeightTwo n ω =
      match maxHeightTwoTime n ω with
      | ⊤ => 0
      | (t : ℕ) => holeCount (ω t) :=
  rfl

/-- When `T_2(ω) = t` is finite and `totalParticles (ω t) = n`, `K_{T_2}(ω) = M_0(ω t) = M_2(ω t)`
(`Pile2.tex`, line 539). -/
theorem holeCountAtMaxHeightTwo_eq_levelCount_two {n : ℕ} {ω : ℕ → Fin n → ℕ} {t : ℕ}
    (ht : maxHeightTwoTime n ω = t) (hmass : totalParticles (ω t) = n) :
    holeCountAtMaxHeightTwo n ω = levelCount 2 (ω t) := by
  have hne : maxHeightTwoTime n ω ≠ ⊤ := by rw [ht]; exact WithTop.coe_ne_top
  have hmem : ω (maxHeightTwoTime n ω).untopA ∈ {η | ∀ x, η x ≤ 2} :=
    MeasureTheory.hittingAfter_mem_set_of_ne_top hne
  have huntop : (maxHeightTwoTime n ω).untopA = t := by
    rw [ht]
    rfl
  rw [huntop] at hmem
  rw [holeCountAtMaxHeightTwo_def, ht]
  exact holeCount_eq_levelCount_two_of_le_two hmass hmem

/-- Along any valid cycle path started at `initialPile o`, when `T_2(ω) = t` is finite,
`K_{T_2}(ω) = M_0(ω t) = M_2(ω t)`. -/
theorem holeCountAtMaxHeightTwo_eq_levelCount_two_of_isValidCyclePath {n : ℕ} {o : Fin n}
    {ω : ℕ → Fin n → ℕ} {t : ℕ} (h0 : ω 0 = initialPile o)
    (hstep : ∀ s, IsValidCycleStep n (ω s) (ω (s + 1)))
    (ht : maxHeightTwoTime n ω = t) :
    holeCountAtMaxHeightTwo n ω = levelCount 2 (ω t) :=
  holeCountAtMaxHeightTwo_eq_levelCount_two ht (totalParticles_of_isValidCyclePath h0 hstep t)

/-- `K_{T_2}` is measurable with respect to the stopping-time `σ`-algebra `ℱ_{T_2}`. -/
theorem measurable_stopping_holeCountAtMaxHeightTwo (n : ℕ) :
    Measurable[(isStoppingTime_maxHeightTwoTime n).measurableSpace]
      (holeCountAtMaxHeightTwo n) := by
  let hT2 := isStoppingTime_maxHeightTwoTime n
  intro s _
  have hs_eq :
      holeCountAtMaxHeightTwo n ⁻¹' s =
        ⋃ k ∈ s, holeCountAtMaxHeightTwo n ⁻¹' {k} := by
    ext ω
    simp
  rw [hs_eq]
  refine MeasurableSet.biUnion (m := hT2.measurableSpace) (Set.to_countable s) fun k _ ↦ ?_
  have hpre :
      holeCountAtMaxHeightTwo n ⁻¹' {k} =
        (if k = 0 then {ω | maxHeightTwoTime n ω = ⊤} else ∅) ∪
          ⋃ t : ℕ, ({ω | holeCount (ω t) = k} ∩ {ω | maxHeightTwoTime n ω = (t : WithTop ℕ)}) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_iUnion,
      Set.mem_inter_iff, Set.mem_ofPred_eq, holeCountAtMaxHeightTwo_def]
    cases hτ : maxHeightTwoTime n ω with
    | top =>
      split_ifs with hk0
      · simp [hτ, hk0]
      · simp [Ne.symm hk0]
    | coe s =>
      constructor
      · intro hks
        right
        exact ⟨s, hks, rfl⟩
      · rintro (hleft | ⟨t, hkt, hst⟩)
        · split_ifs at hleft with hk0
          · exfalso
            change maxHeightTwoTime n ω = ⊤ at hleft
            rw [hτ] at hleft
            exact WithTop.coe_ne_top hleft
          · simp at hleft
        · have hts : s = t := WithTop.coe_inj.mp hst
          rwa [hts]
  rw [hpre]
  have hpiece1 : MeasurableSet[hT2.measurableSpace]
      (if k = 0 then {ω | maxHeightTwoTime n ω = ⊤} else ∅) := by
    split_ifs
    · have hun :
          {ω | maxHeightTwoTime n ω = ⊤} =
            (⋃ t : ℕ, {ω | maxHeightTwoTime n ω = (t : WithTop ℕ)})ᶜ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion, not_exists]
        cases maxHeightTwoTime n ω with
        | top => simp
        | coe s =>
          simp only [WithTop.coe_ne_top, false_iff, not_forall, not_not]
          exact ⟨s, rfl⟩
      rw [hun]
      exact (MeasurableSet.iUnion (m := hT2.measurableSpace) fun t ↦
        hT2.measurableSet_eq_of_countable' t).compl
    · exact @MeasurableSet.empty _ hT2.measurableSpace
  have hpiece2 : ∀ t : ℕ, MeasurableSet[hT2.measurableSpace]
      ({ω | holeCount (ω t) = k} ∩ {ω | maxHeightTwoTime n ω = (t : WithTop ℕ)}) := by
    intro t
    refine (hT2.measurableSet_inter_eq_iff {ω | holeCount (ω t) = k} t).mpr ?_
    have hcoord : Measurable[Filtration.piLE (X := fun _ : ℕ ↦ Fin n → ℕ) t]
        (fun ω : ℕ → Fin n → ℕ ↦ ω t) :=
      Filtration.adapted_piLE t
    have hhc : Measurable (holeCount (n := n)) := measurable_of_countable _
    exact ((hhc.comp hcoord) (measurableSet_singleton k)).inter (hT2.measurableSet_eq t)
  exact hpiece1.union (MeasurableSet.iUnion (m := hT2.measurableSpace) hpiece2)

/-- `K_{T_2}` is measurable on the canonical path space `ℕ → Fin n → ℕ`. -/
theorem measurable_holeCountAtMaxHeightTwo (n : ℕ) :
    Measurable (holeCountAtMaxHeightTwo n) :=
  (measurable_stopping_holeCountAtMaxHeightTwo n).mono
    (isStoppingTime_maxHeightTwoTime n).measurableSpace_le le_rfl

/-- The event `{K_{T_2} ≥ a n}` belongs to `ℱ_{T_2}`. -/
theorem measurableSet_stopping_ge_holeCountAtMaxHeightTwo (n : ℕ) (a : ℝ) :
    MeasurableSet[(isStoppingTime_maxHeightTwoTime n).measurableSpace]
      {ω | a * (n : ℝ) ≤ (holeCountAtMaxHeightTwo n ω : ℝ)} := by
  have hreal : Measurable[(isStoppingTime_maxHeightTwoTime n).measurableSpace]
      (fun ω ↦ (holeCountAtMaxHeightTwo n ω : ℝ)) :=
    (measurable_from_top.comp (measurable_stopping_holeCountAtMaxHeightTwo n))
  exact hreal measurableSet_Ici

/-- Conditional cubic lower bound (`Pile2.tex`, lines 536–550): if `ℙ(K_{T_2} ≥ a n) ≥ p` and
`𝔼[τ_n - T_2 | ℱ_{T_2}] ≥ c K_{T_2}^3` almost surely on `{K_{T_2} ≥ a n}`, then
`𝔼[τ_n] ≥ c p a^3 n^3`. -/
theorem conditional_cubic_lower_bound {n : ℕ} (P : Measure (ℕ → Fin n → ℕ)) [IsFiniteMeasure P]
    {a p c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hprob : ENNReal.ofReal p ≤ P {ω | a * (n : ℝ) ≤ (holeCountAtMaxHeightTwo n ω : ℝ)})
    (hcond : ∀ᵐ ω ∂P,
      ω ∈ {ω | a * (n : ℝ) ≤ (holeCountAtMaxHeightTwo n ω : ℝ)} →
        c * (holeCountAtMaxHeightTwo n ω : ℝ) ^ 3 ≤
          (P[fun ω' ↦ (ENat.toENNReal (stabilizationTime n ω') -
              ENat.toENNReal (maxHeightTwoTime n ω')).toReal |
            (isStoppingTime_maxHeightTwoTime n).measurableSpace]) ω) :
    ENNReal.ofReal (c * p * a ^ 3 * (n : ℝ) ^ 3) ≤
      ∫⁻ ω, ENat.toENNReal (stabilizationTime n ω) ∂P := by
  let E : Set (ℕ → Fin n → ℕ) := {ω | a * (n : ℝ) ≤ (holeCountAtMaxHeightTwo n ω : ℝ)}
  let hT2 := isStoppingTime_maxHeightTwoTime n
  let remTime : (ℕ → Fin n → ℕ) → ℝ := fun ω' ↦
    (ENat.toENNReal (stabilizationTime n ω') - ENat.toENNReal (maxHeightTwoTime n ω')).toReal
  have hE_stop : MeasurableSet[hT2.measurableSpace] E :=
    measurableSet_stopping_ge_holeCountAtMaxHeightTwo n a
  have hE_pi : MeasurableSet E := hT2.measurableSpace_le E hE_stop
  have hnonneg : 0 ≤ c * a ^ 3 * (n : ℝ) ^ 3 := by positivity
  have hmul_eq : c * p * a ^ 3 * (n : ℝ) ^ 3 = (c * a ^ 3 * (n : ℝ) ^ 3) * p := by ring
  have hlb_pt : ∀ ω ∈ E, c * a ^ 3 * (n : ℝ) ^ 3 ≤ c * (holeCountAtMaxHeightTwo n ω : ℝ) ^ 3 := by
    intro ω hω
    have han : 0 ≤ a * (n : ℝ) := mul_nonneg ha (Nat.cast_nonneg n)
    have hpow : (a * (n : ℝ)) ^ 3 ≤ (holeCountAtMaxHeightTwo n ω : ℝ) ^ 3 :=
      pow_le_pow_left₀ han hω 3
    calc
      c * a ^ 3 * (n : ℝ) ^ 3 = c * (a * (n : ℝ)) ^ 3 := by ring
      _ ≤ c * (holeCountAtMaxHeightTwo n ω : ℝ) ^ 3 := mul_le_mul_of_nonneg_left hpow hc
  by_cases hint : Integrable remTime P
  · have hconst_int : IntegrableOn (fun _ ↦ c * a ^ 3 * (n : ℝ) ^ 3) E P :=
      integrableOn_const (hs := measure_ne_top P E)
    have hae_le : ∀ᵐ ω ∂P.restrict E,
        (fun _ ↦ c * a ^ 3 * (n : ℝ) ^ 3) ω ≤ (P[remTime | hT2.measurableSpace]) ω := by
      filter_upwards [ae_restrict_mem hE_pi, ae_restrict_of_ae hcond] with ω hωE hωc
      exact (hlb_pt ω hωE).trans (hωc hωE)
    have hint_le : ∫ ω in E, c * a ^ 3 * (n : ℝ) ^ 3 ∂P ≤
        ∫ ω in E, (P[remTime | hT2.measurableSpace]) ω ∂P :=
      integral_mono_ae hconst_int integrable_condExp.integrableOn hae_le
    rw [setIntegral_condExp hT2.measurableSpace_le hint hE_stop, setIntegral_const, smul_eq_mul]
      at hint_le
    have hrem_nn : 0 ≤ᵐ[P.restrict E] remTime :=
      Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg
    have hint_ofReal :
        ENNReal.ofReal (P.real E * (c * a ^ 3 * (n : ℝ) ^ 3)) ≤
          ∫⁻ ω in E, ENNReal.ofReal (remTime ω) ∂P := by
      rw [← ofReal_integral_eq_lintegral_ofReal hint.integrableOn hrem_nn]
      exact ENNReal.ofReal_le_ofReal hint_le
    have hPE_ne_top : P E ≠ ⊤ := measure_ne_top P E
    have hrem_le : ∀ ω, ENNReal.ofReal (remTime ω) ≤ ENat.toENNReal (stabilizationTime n ω) := by
      intro ω
      have hsub_le :
          ENat.toENNReal (stabilizationTime n ω) - ENat.toENNReal (maxHeightTwoTime n ω) ≤
            ENat.toENNReal (stabilizationTime n ω) :=
        tsub_le_self
      exact ENNReal.ofReal_toReal_le.trans hsub_le
    calc
      ENNReal.ofReal (c * p * a ^ 3 * (n : ℝ) ^ 3)
        = ENNReal.ofReal (c * a ^ 3 * (n : ℝ) ^ 3) * ENNReal.ofReal p := by
          rw [hmul_eq, ENNReal.ofReal_mul hnonneg]
      _ ≤ ENNReal.ofReal (c * a ^ 3 * (n : ℝ) ^ 3) * P E :=
          mul_le_mul_of_nonneg_left hprob bot_le
      _ = ENNReal.ofReal (P.real E * (c * a ^ 3 * (n : ℝ) ^ 3)) := by
          rw [mul_comm (P.real E), ENNReal.ofReal_mul hnonneg,
            Measure.real_def, ENNReal.ofReal_toReal hPE_ne_top]
      _ ≤ ∫⁻ ω in E, ENNReal.ofReal (remTime ω) ∂P := hint_ofReal
      _ ≤ ∫⁻ ω in E, ENat.toENNReal (stabilizationTime n ω) ∂P :=
          lintegral_mono hrem_le
      _ ≤ ∫⁻ ω, ENat.toENNReal (stabilizationTime n ω) ∂P :=
          setLIntegral_le_lintegral E _
  · have hce0 : P[remTime | hT2.measurableSpace] = 0 := condExp_of_not_integrable hint
    rw [hce0] at hcond
    by_cases hPE : P E = 0
    · have hp_nonpos : p ≤ 0 := by
        rw [hPE] at hprob
        exact ENNReal.ofReal_eq_zero.mp (le_antisymm hprob bot_le)
      have hprod_nonpos : c * p * a ^ 3 * (n : ℝ) ^ 3 ≤ 0 := by
        rw [hmul_eq]
        exact mul_nonpos_of_nonneg_of_nonpos hnonneg hp_nonpos
      rw [ENNReal.ofReal_eq_zero.mpr hprod_nonpos]
      exact bot_le
    · have hnot_ae : ¬ (∀ᵐ ω ∂P, ω ∉ E) := by
        intro h
        apply hPE
        have hzero := ae_iff.mp h
        have hset : {a : ℕ → Fin n → ℕ | ¬a ∉ E} = E := by
          ext x
          simp
        rwa [hset] at hzero
      have hae_le0 : ∀ᵐ ω ∂P, ω ∈ E → c * a ^ 3 * (n : ℝ) ^ 3 ≤ 0 := by
        filter_upwards [hcond] with ω hω hωE
        exact (hlb_pt ω hωE).trans (by simpa using hω hωE)
      have hzero_const : c * a ^ 3 * (n : ℝ) ^ 3 = 0 := by
        by_contra hne0
        have hpos : 0 < c * a ^ 3 * (n : ℝ) ^ 3 := lt_of_le_of_ne hnonneg (Ne.symm hne0)
        apply hnot_ae
        filter_upwards [hae_le0] with ω hω hωE
        exact (lt_of_lt_of_le hpos (hω hωE)).false
      have hprod0 : c * p * a ^ 3 * (n : ℝ) ^ 3 = 0 := by
        rw [hmul_eq, hzero_const, zero_mul]
      rw [hprod0, ENNReal.ofReal_zero]
      exact bot_le

end ConditionalCubicBound

end Papers.arxiv_2606_08581
