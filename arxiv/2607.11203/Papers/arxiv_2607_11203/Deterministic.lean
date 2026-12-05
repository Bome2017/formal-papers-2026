module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Júlia Baligács, Jan Hązła, Lena Volk,
   "Randomization Helps in Online Graph Exploration: Breaking the Deterministic Lower Bound on
   Cycles", arXiv:2607.11203, https://arxiv.org/abs/2607.11203. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_11203.BoundaryBridge

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Simplified Optimal Deterministic Algorithm `HeavyTest` (Section 5)

This module formalizes Section 5 and Theorem 1 (`thm:simpledet`) of `arXiv:2607.11203`:

* `lem:cstar-bound-gen` (`cstar_bound_gen`): the invariant `C - a ≤ (2 / (1 + α)) * d` for every
  boundary algorithm that moves directly whenever `b ≤ α * a + d` (`α > 1`).
* `thm:det-bound-comp-rat` (`det_bound_competitive_ratio_det` and `det_bound_competitive_ratio`):
  general competitive-ratio upper bound `max (1 + 1 / (1 + α)) ((1 + β) / 2)` for deterministic
  and randomized boundary algorithms with thresholds `1 < α ≤ β`.
* Corollary and `thm:simpledet` (`heavyTest_isCompetitive`, `heavyTest_competitiveRatio_eq`,
  `heavyTest_isLeast_competitive`): `HeavyTest` has exact competitive ratio `(√3 + 1) / 2`.

## Main results

* `Papers.arxiv_2607_11203.cstar_bound_gen`
* `Papers.arxiv_2607_11203.det_bound_competitive_ratio_det`
* `Papers.arxiv_2607_11203.det_bound_competitive_ratio`
* `Papers.arxiv_2607_11203.heavyTest_isCompetitive`
* `Papers.arxiv_2607_11203.heavyTest_competitiveRatio_eq`
* `Papers.arxiv_2607_11203.heavyTest_isLeast_competitive`
-/

public section

namespace Papers.arxiv_2607_11203

universe u

open scoped ENNReal

/-! ### Auxiliary lemmas on direct tails and heavy-edge discovery -/

/-- If a boundary algorithm moves directly at every step `s` with `t ≤ s < Γ.numVertices - 1`,
then `C - a` and `d` are preserved at the final exploration state `n - 1`. -/
theorem run_all_direct_tail (alg : BoundaryDetAlg) (Γ : WeightedCycle) {t : ℕ}
    (ht1 : 1 ≤ t) (htn : t ≤ Γ.numVertices - 1)
    (hdir : ∀ s : ℕ, t ≤ s → s < Γ.numVertices - 1 →
      alg.moveDirect ((PhaseState.run alg Γ s).toLocalView Γ)
        (PhaseState.run alg Γ s).pastMoves = true) :
    (PhaseState.run alg Γ (Γ.numVertices - 1)).costSoFar -
        (PhaseState.run alg Γ (Γ.numVertices - 1)).aVal Γ =
      (PhaseState.run alg Γ t).costSoFar - (PhaseState.run alg Γ t).aVal Γ ∧
    (PhaseState.run alg Γ (Γ.numVertices - 1)).dVal Γ = (PhaseState.run alg Γ t).dVal Γ := by
  obtain ⟨k, hk⟩ : ∃ k, Γ.numVertices - 1 = t + k := ⟨Γ.numVertices - 1 - t, by omega⟩
  have haux : ∀ m : ℕ, m ≤ k →
      (PhaseState.run alg Γ (t + m)).costSoFar -
          (PhaseState.run alg Γ (t + m)).aVal Γ =
        (PhaseState.run alg Γ t).costSoFar - (PhaseState.run alg Γ t).aVal Γ ∧
      (PhaseState.run alg Γ (t + m)).dVal Γ = (PhaseState.run alg Γ t).dVal Γ := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have hprev := ih (by omega)
      have hstep_sum := PhaseState.run_sum_eq alg Γ (t := t + m) (by omega) (by omega)
      have hlt : (PhaseState.run alg Γ (t + m)).plusExp +
          (PhaseState.run alg Γ (t + m)).minusExp + 1 < Γ.numVertices := by omega
      have hd := hdir (t + m) (by omega) (by omega)
      have htrans := PhaseState.step_direct alg Γ (PhaseState.run alg Γ (t + m)) hlt hd
      rw [← Nat.add_assoc, PhaseState.run_succ alg Γ (by omega)]
      constructor <;> linarith
  rw [hk]
  exact haux k le_rfl

/-- During exploration (`1 ≤ t ≤ n - 2`), the edge weight `b_t` of a non-heavy direct boundary
edge is strictly less than the weight of any heavy edge `e*`. -/
theorem bVal_lt_of_ne_heavyEdge (Γ : WeightedCycle) {eStar : Fin Γ.numVertices}
    (hheavy : Γ.IsHeavyEdge eStar) (st : PhaseState Γ)
    (hlt : st.plusExp + st.minusExp + 1 < Γ.numVertices)
    (hne : st.directEdgeIdx Γ ≠ eStar) :
    st.bVal Γ < Γ.edgeWeight eStar := by
  rw [st.bVal_eq_edgeWeight_directEdgeIdx Γ hlt]
  exact hheavy.edgeWeight_lt hne

/-- If an algorithm moves directly whenever `b ≤ α * a + d` (`α ≥ 1`) and at time `t` we have
`Γ.edgeWeight eStar ≤ a_t + d_t` with `eStar` already among the explored or backtracking-boundary
edges (so never appearing as `directEdgeIdx` for `s ≥ t`), then it moves directly at all
`s ∈ [t, n - 2]`. -/
theorem all_direct_of_heavy_covered (alg : BoundaryDetAlg) (Γ : WeightedCycle)
    {α : ℝ} (hα : 1 ≤ α) (hmd : alg.MovesDirectBelow α)
    {eStar : Fin Γ.numVertices} (hheavy : Γ.IsHeavyEdge eStar)
    {t : ℕ} (ht1 : 1 ≤ t) (htn : t ≤ Γ.numVertices - 1)
    (hcov : Γ.edgeWeight eStar ≤ (PhaseState.run alg Γ t).aVal Γ +
        (PhaseState.run alg Γ t).dVal Γ)
    (hnot_rem : ∀ m : ℕ, (PhaseState.run alg Γ t).plusExp ≤ m →
        m ≤ Γ.numVertices - 1 - (PhaseState.run alg Γ t).minusExp →
        (PhaseState.run alg Γ t).plusExp + (PhaseState.run alg Γ t).minusExp + 1 < Γ.numVertices →
        (if (PhaseState.run alg Γ t).side
          then m < Γ.numVertices - 1 - (PhaseState.run alg Γ t).minusExp
          else (PhaseState.run alg Γ t).plusExp < m) →
        Fin.ofNat Γ.numVertices m ≠ eStar) :
    ∀ s : ℕ, t ≤ s → s < Γ.numVertices - 1 →
      alg.moveDirect ((PhaseState.run alg Γ s).toLocalView Γ)
        (PhaseState.run alg Γ s).pastMoves = true := by
  rw [BoundaryDetAlg.movesDirectBelow_iff] at hmd
  have haux : ∀ k : ℕ, t + k < Γ.numVertices - 1 →
      let st := PhaseState.run alg Γ (t + k)
      st.side = (PhaseState.run alg Γ t).side ∧
      ((st.side = true → (PhaseState.run alg Γ t).plusExp ≤ st.plusExp ∧
          st.minusExp = (PhaseState.run alg Γ t).minusExp) ∧
       (st.side = false → st.plusExp = (PhaseState.run alg Γ t).plusExp ∧
          (PhaseState.run alg Γ t).minusExp ≤ st.minusExp)) ∧
      Γ.edgeWeight eStar ≤ st.aVal Γ + st.dVal Γ ∧
      alg.moveDirect (st.toLocalView Γ) st.pastMoves = true := by
    intro k
    induction k with
    | zero =>
      intro hk
      set st := PhaseState.run alg Γ t
      have hsum : st.plusExp + st.minusExp = t := PhaseState.run_sum_eq alg Γ ht1 htn
      have hlt : st.plusExp + st.minusExp + 1 < Γ.numVertices := by omega
      have hinv := (PhaseState.run_invariants alg Γ t).2
      have hne : st.directEdgeIdx Γ ≠ eStar := by
        cases hs : st.side
        · rw [st.directEdgeIdx_of_side_false Γ hs]
          apply hnot_rem (Γ.numVertices - 1 - st.minusExp) (by omega) le_rfl hlt
          simp [hs]; omega
        · rw [st.directEdgeIdx_of_side_true Γ hs]
          apply hnot_rem st.plusExp le_rfl (by omega) hlt
          simp [hs]; omega
      have hblt := bVal_lt_of_ne_heavyEdge Γ hheavy st hlt hne
      have hvals := st.toLocalView_vals Γ hlt hinv
      have ha0 := st.aVal_nonneg Γ
      have hb0 := st.bVal_nonneg Γ
      have hd0 := st.dVal_nonneg Γ
      have hdir : alg.moveDirect (st.toLocalView Γ) st.pastMoves = true := by
        apply hmd (st.toLocalView Γ) st.pastMoves (by rw [hvals.1]; exact ha0)
          (by rw [hvals.2.1]; exact hb0) (by rw [hvals.2.2.1]; exact hd0)
        rw [hvals.1, hvals.2.1, hvals.2.2.1]
        nlinarith
      exact ⟨rfl, ⟨fun _ ↦ ⟨le_rfl, rfl⟩, fun _ ↦ ⟨rfl, le_rfl⟩⟩, hcov, hdir⟩
    | succ k ih =>
      intro hk
      obtain ⟨hside_k, hmono_k, hcov_k, hdir_k⟩ := ih (by omega)
      set stk := PhaseState.run alg Γ (t + k)
      have hsum_k : stk.plusExp + stk.minusExp = t + k :=
        PhaseState.run_sum_eq alg Γ (t := t + k) (by omega) (by omega)
      have hlt_k : stk.plusExp + stk.minusExp + 1 < Γ.numVertices := by omega
      have hstep_trans := PhaseState.step_direct alg Γ stk hlt_k hdir_k
      set st := PhaseState.run alg Γ (t + (k + 1))
      have hst_eq : st = PhaseState.step alg Γ stk := by
        dsimp only [st]; rw [← Nat.add_assoc, PhaseState.run_succ alg Γ (by omega)]
      have hside_next : st.side = (PhaseState.run alg Γ t).side ∧
          ((st.side = true → (PhaseState.run alg Γ t).plusExp ≤ st.plusExp ∧
              st.minusExp = (PhaseState.run alg Γ t).minusExp) ∧
           (st.side = false → st.plusExp = (PhaseState.run alg Γ t).plusExp ∧
              (PhaseState.run alg Γ t).minusExp ≤ st.minusExp)) := by
        rw [hst_eq]
        cases hs : stk.side
        · rw [PhaseState.step_of_direct_minus alg Γ stk hlt_k hdir_k hs]
          have hmf := hmono_k.2 hs
          refine ⟨by dsimp only; exact hs.symm.trans hside_k,
            ⟨fun h ↦ by simp at h, fun _ ↦ by dsimp only; omega⟩⟩
        · rw [PhaseState.step_of_direct_plus alg Γ stk hlt_k hdir_k hs]
          have hmt := hmono_k.1 hs
          refine ⟨by dsimp only; exact hs.symm.trans hside_k,
            ⟨fun _ ↦ by dsimp only; omega, fun h ↦ by simp at h⟩⟩
      have hcov_next : Γ.edgeWeight eStar ≤ st.aVal Γ + st.dVal Γ := by
        rw [hst_eq, hstep_trans.1, hstep_trans.2.1]
        have hb0 := stk.bVal_nonneg Γ
        linarith
      have hsum_next : st.plusExp + st.minusExp = t + (k + 1) :=
        PhaseState.run_sum_eq alg Γ (t := t + (k + 1)) (by omega) (by omega)
      have hlt_next : st.plusExp + st.minusExp + 1 < Γ.numVertices := by omega
      have hinv_next := (PhaseState.run_invariants alg Γ (t + (k + 1))).2
      have hsum_t := PhaseState.run_sum_eq alg Γ ht1 htn
      have hlt_t : (PhaseState.run alg Γ t).plusExp +
          (PhaseState.run alg Γ t).minusExp + 1 < Γ.numVertices := by omega
      have hne : st.directEdgeIdx Γ ≠ eStar := by
        cases hs : st.side
        · rw [st.directEdgeIdx_of_side_false Γ hs]
          have hmf := hside_next.2.2 hs
          have hst_side : (PhaseState.run alg Γ t).side = false := by rw [← hside_next.1, hs]
          apply hnot_rem (Γ.numVertices - 1 - st.minusExp) (by omega) (by omega) hlt_t
          simp [hst_side]; omega
        · rw [st.directEdgeIdx_of_side_true Γ hs]
          have hmt := hside_next.2.1 hs
          have hst_side : (PhaseState.run alg Γ t).side = true := by rw [← hside_next.1, hs]
          apply hnot_rem st.plusExp (by omega) (by omega) hlt_t
          simp [hst_side]; omega
      have hblt := bVal_lt_of_ne_heavyEdge Γ hheavy st hlt_next hne
      have hvals := st.toLocalView_vals Γ hlt_next hinv_next
      have ha0 := st.aVal_nonneg Γ
      have hb0 := st.bVal_nonneg Γ
      have hd0 := st.dVal_nonneg Γ
      have hdir_next : alg.moveDirect (st.toLocalView Γ) st.pastMoves = true := by
        apply hmd (st.toLocalView Γ) st.pastMoves (by rw [hvals.1]; exact ha0)
          (by rw [hvals.2.1]; exact hb0) (by rw [hvals.2.2.1]; exact hd0)
        rw [hvals.1, hvals.2.1, hvals.2.2.1]
        nlinarith
      exact ⟨hside_next.1, hside_next.2, hcov_next, hdir_next⟩
  intro s hs1 hs2
  obtain ⟨k, rfl⟩ : ∃ k, s = t + k := ⟨s - t, by omega⟩
  exact (haux k hs2).2.2.2

/-- If a heavy edge `eStar` is incident to `Γ.start`, any boundary algorithm that starts with the
lighter edge and moves directly whenever `b ≤ α * a + d` (`α ≥ 1`) achieves exact optimal cost. -/
theorem phaseCost_eq_opt_of_heavy_incident (alg : BoundaryDetAlg) (Γ : WeightedCycle)
    {α : ℝ} (hα : 1 ≤ α) (hsl : alg.StartsWithLighter) (hmd : alg.MovesDirectBelow α)
    {eStar : Fin Γ.numVertices} (hheavy : Γ.IsHeavyEdge eStar)
    (hinc : eStar.val = 0 ∨ eStar.val = Γ.numVertices - 1) :
    PhaseState.phaseCost alg Γ = Γ.opt := by
  have hn := Γ.three_le
  rw [BoundaryDetAlg.startsWithLighter_iff] at hsl
  have hopt := Γ.opt_eq_of_isHeavyEdge hheavy
  have hheavy_def : Γ.totalWeight < 2 * Γ.edgeWeight eStar := by
    have h := (WeightedCycle.isHeavyEdge_iff Γ eStar).mp hheavy; linarith
  have h0_ne_n1 : Fin.ofNat Γ.numVertices 0 ≠ Fin.ofNat Γ.numVertices (Γ.numVertices - 1) := by
    intro h
    have hv := congrArg Fin.val h
    change 0 % Γ.numVertices = (Γ.numVertices - 1) % Γ.numVertices at hv
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
    omega
  have hd1 : (PhaseState.run alg Γ 1).dVal Γ = Γ.edgeWeight eStar ∧
      (∀ m : ℕ, (PhaseState.run alg Γ 1).plusExp ≤ m →
        m ≤ Γ.numVertices - 1 - (PhaseState.run alg Γ 1).minusExp →
        (PhaseState.run alg Γ 1).plusExp + (PhaseState.run alg Γ 1).minusExp + 1 < Γ.numVertices →
        (if (PhaseState.run alg Γ 1).side
          then m < Γ.numVertices - 1 - (PhaseState.run alg Γ 1).minusExp
          else (PhaseState.run alg Γ 1).plusExp < m) →
        Fin.ofNat Γ.numVertices m ≠ eStar) := by
    rcases hinc with h0 | hn1
    · have heq0 : eStar = Fin.ofNat Γ.numVertices 0 := by
        apply Fin.ext
        change eStar.val = 0 % Γ.numVertices
        rw [Nat.zero_mod]; exact h0
      have hlt_w : Γ.edgeWeight (Fin.ofNat Γ.numVertices (Γ.numVertices - 1)) <
          Γ.edgeWeight (Fin.ofNat Γ.numVertices 0) := by
        rw [← heq0]; exact hheavy.edgeWeight_lt (by rw [heq0]; exact h0_ne_n1.symm)
      have hfd : alg.firstDir (Γ.edgeWeight (Fin.ofNat Γ.numVertices 0))
          (Γ.edgeWeight (Fin.ofNat Γ.numVertices (Γ.numVertices - 1))) = false :=
        (hsl _ _).2 hlt_w
      rw [PhaseState.run_one, PhaseState.init_of_firstDir_false alg Γ hfd]
      constructor
      · rw [PhaseState.dVal_of_side_false Γ _ rfl]
        simp [heq0]
      · intro m hm1 hm2 _ hcond heq
        simp only [Bool.false_eq_true, ↓reduceIte] at hcond
        have hv := congrArg Fin.val heq
        change m % Γ.numVertices = eStar.val at hv
        rw [Nat.mod_eq_of_lt (by omega)] at hv
        omega
    · have heqn : eStar = Fin.ofNat Γ.numVertices (Γ.numVertices - 1) := by
        apply Fin.ext
        change eStar.val = (Γ.numVertices - 1) % Γ.numVertices
        rw [Nat.mod_eq_of_lt (by omega)]; exact hn1
      have hlt_w : Γ.edgeWeight (Fin.ofNat Γ.numVertices 0) <
          Γ.edgeWeight (Fin.ofNat Γ.numVertices (Γ.numVertices - 1)) := by
        rw [← heqn]; exact hheavy.edgeWeight_lt (by rw [heqn]; exact h0_ne_n1)
      have hfd : alg.firstDir (Γ.edgeWeight (Fin.ofNat Γ.numVertices 0))
          (Γ.edgeWeight (Fin.ofNat Γ.numVertices (Γ.numVertices - 1))) = true :=
        (hsl _ _).1 hlt_w
      rw [PhaseState.run_one, PhaseState.init_of_firstDir_true alg Γ hfd]
      constructor
      · rw [PhaseState.dVal_of_side_true Γ _ rfl]
        simp [heqn]
      · intro m hm1 hm2 _ hcond heq
        simp only [↓reduceIte] at hcond
        have hv := congrArg Fin.val heq
        change m % Γ.numVertices = eStar.val at hv
        rw [Nat.mod_eq_of_lt (by omega)] at hv
        omega
  have hcov1 : Γ.edgeWeight eStar ≤ (PhaseState.run alg Γ 1).aVal Γ +
      (PhaseState.run alg Γ 1).dVal Γ := by
    have ha0 := (PhaseState.run alg Γ 1).aVal_nonneg Γ
    linarith [hd1.1]
  have hall_dir := all_direct_of_heavy_covered alg Γ hα hmd hheavy (t := 1) le_rfl (by omega)
    hcov1 hd1.2
  have htail := run_all_direct_tail alg Γ (t := 1) le_rfl (by omega) hall_dir
  have hinit_cost : (PhaseState.run alg Γ 1).costSoFar = (PhaseState.run alg Γ 1).aVal Γ := by
    rw [PhaseState.run_one]; exact PhaseState.costSoFar_eq_aVal_init alg Γ
  have hfin_sum := PhaseState.run_sum_eq alg Γ (t := Γ.numVertices - 1) (by omega) le_rfl
  have hfin_ad :=
    (PhaseState.run alg Γ (Γ.numVertices - 1)).aVal_add_dVal_of_allVisited Γ (by omega)
  have hfin_d : (PhaseState.run alg Γ (Γ.numVertices - 1)).dVal Γ = Γ.edgeWeight eStar := by
    rw [htail.2, hd1.1]
  have hfin_a : (PhaseState.run alg Γ (Γ.numVertices - 1)).aVal Γ =
      Γ.totalWeight - Γ.edgeWeight eStar := by linarith
  have hfin_cost : (PhaseState.run alg Γ (Γ.numVertices - 1)).costSoFar =
      Γ.totalWeight - Γ.edgeWeight eStar := by linarith
  have hmin : min ((PhaseState.run alg Γ (Γ.numVertices - 1)).aVal Γ)
      ((PhaseState.run alg Γ (Γ.numVertices - 1)).dVal Γ) =
      Γ.totalWeight - Γ.edgeWeight eStar := by
    rw [hfin_a, hfin_d, min_eq_left (by linarith)]
  rw [PhaseState.phaseCost_eq, hfin_cost, hmin, hopt]
  ring

/-- Every boundary algorithm discovers any non-incident edge `eStar` as `directEdgeIdx` at the
earliest time `t ∈ [1, n - 2]` when `eStar` leaves the strictly unexplored interior
`(plusExp, n - 1 - minusExp)`. -/
theorem exists_first_heavyEdge_discovery (alg : BoundaryDetAlg) (Γ : WeightedCycle)
    {eStar : Fin Γ.numVertices} (h0 : eStar.val ≠ 0) (hn1 : eStar.val ≠ Γ.numVertices - 1) :
    ∃ t : ℕ, 1 ≤ t ∧ t ≤ Γ.numVertices - 2 ∧
      (PhaseState.run alg Γ t).directEdgeIdx Γ = eStar ∧
      ∀ s : ℕ, 1 ≤ s → s < t →
        (PhaseState.run alg Γ s).plusExp < eStar.val ∧
        eStar.val < Γ.numVertices - 1 - (PhaseState.run alg Γ s).minusExp := by
  have hn := Γ.three_le
  have hlt_e : eStar.val < Γ.numVertices := eStar.isLt
  have hnot_at_end : ¬ ((PhaseState.run alg Γ (Γ.numVertices - 2)).plusExp < eStar.val ∧
      eStar.val < Γ.numVertices - 1 - (PhaseState.run alg Γ (Γ.numVertices - 2)).minusExp) := by
    have hsum := PhaseState.run_sum_eq alg Γ (t := Γ.numVertices - 2) (by omega) (by omega)
    omega
  have hex : ∃ s : ℕ, 1 ≤ s ∧ s ≤ Γ.numVertices - 2 ∧
      ¬ ((PhaseState.run alg Γ s).plusExp < eStar.val ∧
        eStar.val < Γ.numVertices - 1 - (PhaseState.run alg Γ s).minusExp) :=
    ⟨Γ.numVertices - 2, by omega, le_rfl, hnot_at_end⟩
  classical
  let t := Nat.find hex
  have ht_spec : 1 ≤ t ∧ t ≤ Γ.numVertices - 2 ∧
      ¬ ((PhaseState.run alg Γ t).plusExp < eStar.val ∧
        eStar.val < Γ.numVertices - 1 - (PhaseState.run alg Γ t).minusExp) :=
    Nat.find_spec hex
  have hprev : ∀ s : ℕ, 1 ≤ s → s < t →
      (PhaseState.run alg Γ s).plusExp < eStar.val ∧
      eStar.val < Γ.numVertices - 1 - (PhaseState.run alg Γ s).minusExp := by
    intro s hs1 hslt
    by_contra hnot
    exact Nat.find_min hex hslt ⟨hs1, by omega, hnot⟩
  have hdir_eq : (PhaseState.run alg Γ t).directEdgeIdx Γ = eStar := by
    by_cases ht1 : t = 1
    · rw [ht1, PhaseState.run_one]
      have hspec1 := ht_spec.2.2
      rw [ht1, PhaseState.run_one] at hspec1
      cases hfd : alg.firstDir (Γ.edgeWeight (Fin.ofNat Γ.numVertices 0))
          (Γ.edgeWeight (Fin.ofNat Γ.numVertices (Γ.numVertices - 1)))
      · rw [PhaseState.init_of_firstDir_false alg Γ hfd] at hspec1 ⊢
        rw [PhaseState.directEdgeIdx_of_side_false Γ _ rfl]
        apply Fin.ext
        change (Γ.numVertices - 1 - 1) % Γ.numVertices = eStar.val
        rw [Nat.mod_eq_of_lt (by omega)]
        dsimp only at hspec1; omega
      · rw [PhaseState.init_of_firstDir_true alg Γ hfd] at hspec1 ⊢
        rw [PhaseState.directEdgeIdx_of_side_true Γ _ rfl]
        apply Fin.ext
        change 1 % Γ.numVertices = eStar.val
        rw [Nat.mod_eq_of_lt (by omega)]
        dsimp only at hspec1; omega
    · have htm1 : 1 ≤ t - 1 := by omega
      have hin := hprev (t - 1) htm1 (by omega)
      have hsum_prev := PhaseState.run_sum_eq alg Γ htm1 (by omega)
      have hlt_prev : (PhaseState.run alg Γ (t - 1)).plusExp +
          (PhaseState.run alg Γ (t - 1)).minusExp + 1 < Γ.numVertices := by omega
      have hteq : PhaseState.run alg Γ t =
          PhaseState.step alg Γ (PhaseState.run alg Γ (t - 1)) := by
        have hsucc : t = (t - 1) + 1 := by omega
        conv_lhs => rw [hsucc]
        exact PhaseState.run_succ alg Γ htm1
      have hspec' := ht_spec.2.2
      rw [hteq] at hspec' ⊢
      set st := PhaseState.run alg Γ (t - 1)
      cases hmv : alg.moveDirect (st.toLocalView Γ) st.pastMoves <;> cases hs : st.side
      · rw [PhaseState.step_of_backtrack_minus alg Γ st hlt_prev hmv hs] at hspec' ⊢
        rw [PhaseState.directEdgeIdx_of_side_true Γ _ rfl]
        apply Fin.ext
        change (st.plusExp + 1) % Γ.numVertices = eStar.val
        rw [Nat.mod_eq_of_lt (by omega)]
        dsimp only at hspec'; omega
      · rw [PhaseState.step_of_backtrack_plus alg Γ st hlt_prev hmv hs] at hspec' ⊢
        rw [PhaseState.directEdgeIdx_of_side_false Γ _ rfl]
        apply Fin.ext
        change (Γ.numVertices - 1 - (st.minusExp + 1)) % Γ.numVertices = eStar.val
        rw [Nat.mod_eq_of_lt (by omega)]
        dsimp only at hspec'; omega
      · rw [PhaseState.step_of_direct_minus alg Γ st hlt_prev hmv hs] at hspec' ⊢
        rw [PhaseState.directEdgeIdx_of_side_false Γ _ rfl]
        apply Fin.ext
        change (Γ.numVertices - 1 - (st.minusExp + 1)) % Γ.numVertices = eStar.val
        rw [Nat.mod_eq_of_lt (by omega)]
        dsimp only at hspec'; omega
      · rw [PhaseState.step_of_direct_plus alg Γ st hlt_prev hmv hs] at hspec' ⊢
        rw [PhaseState.directEdgeIdx_of_side_true Γ _ rfl]
        apply Fin.ext
        change (st.plusExp + 1) % Γ.numVertices = eStar.val
        rw [Nat.mod_eq_of_lt (by omega)]
        dsimp only at hspec'; omega
  exact ⟨t, ht_spec.1, ht_spec.2.1, hdir_eq, hprev⟩

/-- Exact post-discovery phase cost when `alg` (`MovesDirectBelow α`, `α ≥ 1`) encounters a heavy
edge `eStar` at time `t ∈ [1, n - 2]` (`directEdgeIdx = eStar`):
* if `alg` moves directly at `t`, `phaseCost = C_t + b_t + l_t + d_t`;
* if `alg` backtracks at `t`, `phaseCost = C_t + a_t + 2 * d_t + 2 * l_t`. -/
theorem phaseCost_after_heavyEdge_encounter (alg : BoundaryDetAlg) (Γ : WeightedCycle)
    {α : ℝ} (hα : 1 ≤ α) (hmd : alg.MovesDirectBelow α)
    {eStar : Fin Γ.numVertices} (hheavy : Γ.IsHeavyEdge eStar)
    {t : ℕ} (ht1 : 1 ≤ t) (htn : t ≤ Γ.numVertices - 2)
    (hdisc : (PhaseState.run alg Γ t).directEdgeIdx Γ = eStar) :
    let st := PhaseState.run alg Γ t
    Γ.opt = 2 * (st.aVal Γ + st.dVal Γ + st.remWeight Γ) ∧
    (alg.moveDirect (st.toLocalView Γ) st.pastMoves = true →
      PhaseState.phaseCost alg Γ = st.costSoFar + st.bVal Γ + st.remWeight Γ + st.dVal Γ) ∧
    (alg.moveDirect (st.toLocalView Γ) st.pastMoves = false →
      PhaseState.phaseCost alg Γ =
        st.costSoFar + st.aVal Γ + 2 * st.dVal Γ + 2 * st.remWeight Γ) := by
  have hn := Γ.three_le
  set st := PhaseState.run alg Γ t
  have hsum_t : st.plusExp + st.minusExp = t := PhaseState.run_sum_eq alg Γ ht1 (by omega)
  have hlt_t : st.plusExp + st.minusExp + 1 < Γ.numVertices := by omega
  have hpart := st.aVal_add_bVal_add_remWeight_add_dVal Γ hlt_t
  have hb_eq : st.bVal Γ = Γ.edgeWeight eStar := by
    rw [st.bVal_eq_edgeWeight_directEdgeIdx Γ hlt_t, hdisc]
  have hheavy_def : Γ.totalWeight < 2 * Γ.edgeWeight eStar := by
    have h := (WeightedCycle.isHeavyEdge_iff Γ eStar).mp hheavy; linarith
  have hopt_eq : Γ.opt = 2 * (st.aVal Γ + st.dVal Γ + st.remWeight Γ) := by
    rw [Γ.opt_eq_of_isHeavyEdge hheavy]
    linarith
  have hfin_sum := PhaseState.run_sum_eq alg Γ (t := Γ.numVertices - 1) (by omega) le_rfl
  have hfin_ad :=
    (PhaseState.run alg Γ (Γ.numVertices - 1)).aVal_add_dVal_of_allVisited Γ (by omega)
  have heVal : (st.side = true → eStar.val = st.plusExp) ∧
      (st.side = false → eStar.val = Γ.numVertices - 1 - st.minusExp) := by
    constructor
    · intro hs
      have h1 := congrArg Fin.val (hdisc.symm.trans (st.directEdgeIdx_of_side_true Γ hs))
      change eStar.val = st.plusExp % Γ.numVertices at h1
      rw [Nat.mod_eq_of_lt (by omega)] at h1; exact h1
    · intro hs
      have h1 := congrArg Fin.val (hdisc.symm.trans (st.directEdgeIdx_of_side_false Γ hs))
      change eStar.val = (Γ.numVertices - 1 - st.minusExp) % Γ.numVertices at h1
      rw [Nat.mod_eq_of_lt (by omega)] at h1; exact h1
  refine ⟨hopt_eq, ?_, ?_⟩
  · intro hdir
    have hnext_eq : PhaseState.run alg Γ (t + 1) = PhaseState.step alg Γ st :=
      PhaseState.run_succ alg Γ ht1
    have htrans := PhaseState.step_direct alg Γ st hlt_t hdir
    have hcov : Γ.edgeWeight eStar ≤ (PhaseState.run alg Γ (t + 1)).aVal Γ +
        (PhaseState.run alg Γ (t + 1)).dVal Γ := by
      rw [hnext_eq, htrans.1, htrans.2.1]
      have ha0 := st.aVal_nonneg Γ
      have hd0 := st.dVal_nonneg Γ
      linarith
    have hnot_rem : ∀ m : ℕ, (PhaseState.run alg Γ (t + 1)).plusExp ≤ m →
        m ≤ Γ.numVertices - 1 - (PhaseState.run alg Γ (t + 1)).minusExp →
        (PhaseState.run alg Γ (t + 1)).plusExp +
          (PhaseState.run alg Γ (t + 1)).minusExp + 1 < Γ.numVertices →
        (if (PhaseState.run alg Γ (t + 1)).side
          then m < Γ.numVertices - 1 - (PhaseState.run alg Γ (t + 1)).minusExp
          else (PhaseState.run alg Γ (t + 1)).plusExp < m) →
        Fin.ofNat Γ.numVertices m ≠ eStar := by
      intro m hm1 hm2 _ hcond heq
      have hv := congrArg Fin.val heq
      change m % Γ.numVertices = eStar.val at hv
      rw [hnext_eq] at hm1 hm2 hcond
      cases hs : st.side
      · rw [PhaseState.step_of_direct_minus alg Γ st hlt_t hdir hs] at hm1 hm2 hcond
        dsimp only at hm1 hm2 hcond
        rw [Nat.mod_eq_of_lt (by omega)] at hv
        have he := heVal.2 hs
        omega
      · rw [PhaseState.step_of_direct_plus alg Γ st hlt_t hdir hs] at hm1 hm2 hcond
        dsimp only at hm1 hm2 hcond
        rw [Nat.mod_eq_of_lt (by omega)] at hv
        have he := heVal.1 hs
        omega
    have hall := all_direct_of_heavy_covered alg Γ hα hmd hheavy (t := t + 1) (by omega)
      (by omega) hcov hnot_rem
    have htail := run_all_direct_tail alg Γ (t := t + 1) (by omega) (by omega) hall
    rw [hnext_eq, htrans.1, htrans.2.1, htrans.2.2] at htail
    have hfin_a : (PhaseState.run alg Γ (Γ.numVertices - 1)).aVal Γ =
        st.aVal Γ + st.bVal Γ + st.remWeight Γ := by linarith
    have hfin_cost : (PhaseState.run alg Γ (Γ.numVertices - 1)).costSoFar =
        st.costSoFar + st.bVal Γ + st.remWeight Γ := by linarith
    have ha0 := st.aVal_nonneg Γ
    have hl0 := st.remWeight_nonneg Γ
    have hmin : min ((PhaseState.run alg Γ (Γ.numVertices - 1)).aVal Γ)
        ((PhaseState.run alg Γ (Γ.numVertices - 1)).dVal Γ) = st.dVal Γ := by
      rw [hfin_a, htail.2, min_eq_right (by linarith)]
    rw [PhaseState.phaseCost_eq, hfin_cost, hmin]
  · intro hback
    have hnext_eq : PhaseState.run alg Γ (t + 1) = PhaseState.step alg Γ st :=
      PhaseState.run_succ alg Γ ht1
    have htrans := PhaseState.step_backtrack alg Γ st hlt_t hback
    have hcov : Γ.edgeWeight eStar ≤ (PhaseState.run alg Γ (t + 1)).aVal Γ +
        (PhaseState.run alg Γ (t + 1)).dVal Γ := by
      rw [hnext_eq, htrans.1, htrans.2.1]
      have ha0 := st.aVal_nonneg Γ
      have hd0 := st.dVal_nonneg Γ
      linarith
    have hnot_rem : ∀ m : ℕ, (PhaseState.run alg Γ (t + 1)).plusExp ≤ m →
        m ≤ Γ.numVertices - 1 - (PhaseState.run alg Γ (t + 1)).minusExp →
        (PhaseState.run alg Γ (t + 1)).plusExp +
          (PhaseState.run alg Γ (t + 1)).minusExp + 1 < Γ.numVertices →
        (if (PhaseState.run alg Γ (t + 1)).side
          then m < Γ.numVertices - 1 - (PhaseState.run alg Γ (t + 1)).minusExp
          else (PhaseState.run alg Γ (t + 1)).plusExp < m) →
        Fin.ofNat Γ.numVertices m ≠ eStar := by
      intro m hm1 hm2 _ hcond heq
      have hv := congrArg Fin.val heq
      change m % Γ.numVertices = eStar.val at hv
      rw [hnext_eq] at hm1 hm2 hcond
      cases hs : st.side
      · rw [PhaseState.step_of_backtrack_minus alg Γ st hlt_t hback hs] at hm1 hm2 hcond
        dsimp only at hm1 hm2 hcond
        simp only [↓reduceIte] at hcond
        rw [Nat.mod_eq_of_lt (by omega)] at hv
        have he := heVal.2 hs
        omega
      · rw [PhaseState.step_of_backtrack_plus alg Γ st hlt_t hback hs] at hm1 hm2 hcond
        dsimp only at hm1 hm2 hcond
        simp only [Bool.false_eq_true, ↓reduceIte] at hcond
        rw [Nat.mod_eq_of_lt (by omega)] at hv
        have he := heVal.1 hs
        omega
    have hall := all_direct_of_heavy_covered alg Γ hα hmd hheavy (t := t + 1) (by omega)
      (by omega) hcov hnot_rem
    have htail := run_all_direct_tail alg Γ (t := t + 1) (by omega) (by omega) hall
    rw [hnext_eq, htrans.1, htrans.2.1, htrans.2.2] at htail
    have hfin_a : (PhaseState.run alg Γ (Γ.numVertices - 1)).aVal Γ =
        st.dVal Γ + st.remWeight Γ := by linarith
    have hfin_cost : (PhaseState.run alg Γ (Γ.numVertices - 1)).costSoFar =
        st.costSoFar + st.aVal Γ + st.dVal Γ + st.remWeight Γ := by linarith
    have ha0 := st.aVal_nonneg Γ
    have hmin : min ((PhaseState.run alg Γ (Γ.numVertices - 1)).aVal Γ)
        ((PhaseState.run alg Γ (Γ.numVertices - 1)).dVal Γ) = st.dVal Γ + st.remWeight Γ := by
      rw [hfin_a, htail.2, min_eq_left (by linarith)]
    rw [PhaseState.phaseCost_eq, hfin_cost, hmin]
    ring

/-! ### Lemma `lem:cstar-bound-gen` and Theorem `thm:det-bound-comp-rat` -/

/-- **Lemma `lem:cstar-bound-gen`** (Section 5 of `arXiv:2607.11203`): if a boundary algorithm
moves directly whenever `b ≤ α * a + d` (`α > 1`), then `C - a ≤ (2 / (1 + α)) * d` holds at
every step `t` (`1 ≤ t ≤ n - 1`) up to and including the discovery of the last vertex. -/
theorem cstar_bound_gen (alg : BoundaryDetAlg) {α : ℝ} (hα : 1 < α)
    (hmd : alg.MovesDirectBelow α) (Γ : WeightedCycle) :
    ∀ t : ℕ, 1 ≤ t → t ≤ Γ.numVertices - 1 →
      (PhaseState.run alg Γ t).costSoFar - (PhaseState.run alg Γ t).aVal Γ ≤
        (2 / (1 + α)) * (PhaseState.run alg Γ t).dVal Γ := by
  rw [BoundaryDetAlg.movesDirectBelow_iff] at hmd
  intro t ht1 htn
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases ht0 : t = 0
    · subst ht0
      rw [PhaseState.run_one, PhaseState.costSoFar_eq_aVal_init, sub_self]
      have hd0 := (PhaseState.init alg Γ).dVal_nonneg Γ
      have hpos : 0 < 1 + α := by linarith
      positivity
    · have ht1' : 1 ≤ t := by omega
      have hih := ih ht1' (by omega)
      set st := PhaseState.run alg Γ t
      have hsum : st.plusExp + st.minusExp = t := PhaseState.run_sum_eq alg Γ ht1' (by omega)
      have hlt : st.plusExp + st.minusExp + 1 < Γ.numVertices := by omega
      have hinv := (PhaseState.run_invariants alg Γ t).2
      rw [PhaseState.run_succ alg Γ ht1']
      cases hdir : alg.moveDirect (st.toLocalView Γ) st.pastMoves
      · have htrans := PhaseState.step_backtrack alg Γ st hlt hdir
        rw [htrans.1, htrans.2.1, htrans.2.2]
        have hgt : α * st.aVal Γ + st.dVal Γ < st.bVal Γ := by
          by_contra hle
          push Not at hle
          have hvals := st.toLocalView_vals Γ hlt hinv
          have ht_eq := hmd (st.toLocalView Γ) st.pastMoves
            (by rw [hvals.1]; exact st.aVal_nonneg Γ)
            (by rw [hvals.2.1]; exact st.bVal_nonneg Γ)
            (by rw [hvals.2.2.1]; exact st.dVal_nonneg Γ)
            (by rw [hvals.1, hvals.2.1, hvals.2.2.1]; exact hle)
          simp [hdir] at ht_eq
        have hpos : 0 < 1 + α := by linarith
        have hstep : 2 * st.aVal Γ ≤ (2 / (1 + α)) * (st.aVal Γ + st.bVal Γ - st.dVal Γ) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
          linarith
        linarith
      · have htrans := PhaseState.step_direct alg Γ st hlt hdir
        rw [htrans.1, htrans.2.1, htrans.2.2]
        linarith

/-- **Theorem `thm:det-bound-comp-rat`** (deterministic case, Section 5 of `arXiv:2607.11203`):
any deterministic boundary algorithm starting with the lighter edge and satisfying
`MovesDirectBelow α` and `BacktracksAbove β` (`1 < α ≤ β`) is
`max (1 + 1 / (1 + α)) ((1 + β) / 2)`-competitive. -/
theorem det_bound_competitive_ratio_det (alg : BoundaryDetAlg) {α β : ℝ}
    (hα : 1 < α) (hαβ : α ≤ β)
    (hsl : alg.StartsWithLighter) (hmd : alg.MovesDirectBelow α)
    (hbt : alg.BacktracksAbove β) :
    alg.toDetCycleAlg.IsCompetitive (max (1 + 1 / (1 + α)) ((1 + β) / 2)) := by
  rw [DetCycleAlg.isCompetitive_iff]
  intro Γ
  rw [BoundaryDetAlg.cost_toDetCycleAlg]
  set ρ := max (1 + 1 / (1 + α)) ((1 + β) / 2)
  have hρ1 : 1 + 1 / (1 + α) ≤ ρ := le_max_left _ _
  have hρ2 : (1 + β) / 2 ≤ ρ := le_max_right _ _
  have hpos : 0 < 1 + α := by linarith
  have hρ_ge_1 : 1 ≤ ρ := by
    have : (0 : ℝ) < 1 / (1 + α) := by positivity
    linarith
  have hn := Γ.three_le
  by_cases hheavy : Γ.HasHeavyEdge
  · obtain ⟨eStar, heStar⟩ := (WeightedCycle.hasHeavyEdge_iff_exists Γ).mp hheavy
    by_cases hinc : eStar.val = 0 ∨ eStar.val = Γ.numVertices - 1
    · rw [phaseCost_eq_opt_of_heavy_incident alg Γ (le_of_lt hα) hsl hmd heStar hinc]
      have hopt0 := Γ.opt_nonneg
      nlinarith
    · push Not at hinc
      obtain ⟨t, ht1, htn, hdisc, _⟩ := exists_first_heavyEdge_discovery alg Γ hinc.1 hinc.2
      obtain ⟨hopt_eq, hdir_cost, hback_cost⟩ :=
        phaseCost_after_heavyEdge_encounter alg Γ (le_of_lt hα) hmd heStar ht1 htn hdisc
      set st := PhaseState.run alg Γ t
      have hcstar := cstar_bound_gen alg hα hmd Γ t ht1 (by omega)
      have ha0 := st.aVal_nonneg Γ
      have hd0 := st.dVal_nonneg Γ
      have hl0 := st.remWeight_nonneg Γ
      have hsum_t : st.plusExp + st.minusExp = t := PhaseState.run_sum_eq alg Γ ht1 (by omega)
      have hlt_t : st.plusExp + st.minusExp + 1 < Γ.numVertices := by omega
      have hinv_t := (PhaseState.run_invariants alg Γ t).2
      cases hmv : alg.moveDirect (st.toLocalView Γ) st.pastMoves
      · rw [hback_cost hmv, hopt_eq]
        have hstep1 : 2 * (st.aVal Γ + st.dVal Γ + st.remWeight Γ) +
            (2 / (1 + α)) * st.dVal Γ ≤
            (1 + 1 / (1 + α)) * (2 * (st.aVal Γ + st.dVal Γ + st.remWeight Γ)) := by
          have h1 : (2 / (1 + α)) * st.dVal Γ ≤
              (2 / (1 + α)) * (st.aVal Γ + st.dVal Γ + st.remWeight Γ) := by
            have h2 : 0 ≤ 2 / (1 + α) := by positivity
            nlinarith
          have hdiv : 2 / (1 + α) = 2 * (1 / (1 + α)) := by ring
          rw [hdiv] at h1 ⊢
          linarith
        have hstep2 : (1 + 1 / (1 + α)) * (2 * (st.aVal Γ + st.dVal Γ + st.remWeight Γ)) ≤
            ρ * (2 * (st.aVal Γ + st.dVal Γ + st.remWeight Γ)) := by
          nlinarith
        linarith
      · rw [hdir_cost hmv, hopt_eq]
        have hb_le : st.bVal Γ ≤ β * st.aVal Γ + st.dVal Γ := by
          by_contra hgt
          push Not at hgt
          rw [BoundaryDetAlg.backtracksAbove_iff] at hbt
          have hvals := st.toLocalView_vals Γ hlt_t hinv_t
          have hf := hbt (st.toLocalView Γ) st.pastMoves
            (by rw [hvals.1]; exact ha0) (by rw [hvals.2.1]; exact st.bVal_nonneg Γ)
            (by rw [hvals.2.2.1]; exact hd0)
            (by rw [hvals.1, hvals.2.1, hvals.2.2.1]; exact hgt)
          simp [hmv] at hf
        have hd_term : (2 / (1 + α)) * st.dVal Γ ≤ (ρ - 1) * (2 * st.dVal Γ) := by
          have h1 : 1 / (1 + α) ≤ ρ - 1 := by linarith
          have hdiv : 2 / (1 + α) = 2 * (1 / (1 + α)) := by ring
          rw [hdiv]
          nlinarith
        have ha_term : (β - 1) * st.aVal Γ ≤ (ρ - 1) * (2 * st.aVal Γ) := by
          have : (β - 1) / 2 ≤ ρ - 1 := by linarith
          nlinarith
        have hl_term : -st.remWeight Γ ≤ (ρ - 1) * (2 * st.remWeight Γ) := by nlinarith
        linarith
  · have hopt_eq := Γ.opt_eq_of_not_hasHeavyEdge hheavy
    set fin := PhaseState.run alg Γ (Γ.numVertices - 1)
    have hsum_fin : fin.plusExp + fin.minusExp = Γ.numVertices - 1 :=
      PhaseState.run_sum_eq alg Γ (t := Γ.numVertices - 1) (by omega) le_rfl
    have hpart := fin.aVal_add_dVal_of_allVisited Γ (by omega)
    have hcstar := cstar_bound_gen alg hα hmd Γ (Γ.numVertices - 1) (by omega) le_rfl
    have ha0 := fin.aVal_nonneg Γ
    have hd0 := fin.dVal_nonneg Γ
    have hbound : fin.aVal Γ + (2 / (1 + α)) * fin.dVal Γ + min (fin.aVal Γ) (fin.dVal Γ) ≤
        (1 + 1 / (1 + α)) * (fin.aVal Γ + fin.dVal Γ) := by
      have hmul : (fin.aVal Γ + (2 / (1 + α)) * fin.dVal Γ + min (fin.aVal Γ) (fin.dVal Γ)) *
          (1 + α) ≤ ((1 + 1 / (1 + α)) * (fin.aVal Γ + fin.dVal Γ)) * (1 + α) := by
        have hne : 1 + α ≠ 0 := ne_of_gt hpos
        have hlhs : (fin.aVal Γ + (2 / (1 + α)) * fin.dVal Γ + min (fin.aVal Γ) (fin.dVal Γ)) *
            (1 + α) = (1 + α) * fin.aVal Γ + 2 * fin.dVal Γ +
              (1 + α) * min (fin.aVal Γ) (fin.dVal Γ) := by field_simp [hne]
        have hrhs : ((1 + 1 / (1 + α)) * (fin.aVal Γ + fin.dVal Γ)) * (1 + α) =
            (2 + α) * (fin.aVal Γ + fin.dVal Γ) := by field_simp [hne]; ring
        rw [hlhs, hrhs]
        rcases le_total (fin.aVal Γ) (fin.dVal Γ) with hle | hle
        · rw [min_eq_left hle]; nlinarith
        · rw [min_eq_right hle]; nlinarith
      exact le_of_mul_le_mul_right hmul hpos
    rw [PhaseState.phaseCost_eq, hopt_eq, ← hpart]
    nlinarith

/-- **Theorem `thm:det-bound-comp-rat`** (general randomized statement, Section 5 of
`arXiv:2607.11203`): any randomized boundary algorithm whose realizations satisfy
`StartsWithLighter`, `MovesDirectBelow α`, and `BacktracksAbove β` (`1 < α ≤ β`) is
`max (1 + 1 / (1 + α)) ((1 + β) / 2)`-competitive. -/
theorem det_bound_competitive_ratio (alg : BoundaryRandAlg.{u}) {α β : ℝ}
    (hα : 1 < α) (hαβ : α ≤ β)
    (hsl : alg.StartsWithLighter)
    (hmd : ∀ ω : alg.Ω, (alg.det ω).MovesDirectBelow α)
    (hbt : ∀ ω : alg.Ω, (alg.det ω).BacktracksAbove β) :
    alg.toRandCycleAlg.IsCompetitive (max (1 + 1 / (1 + α)) ((1 + β) / 2)) := by
  rw [RandCycleAlg.isCompetitive_iff]
  rw [BoundaryRandAlg.startsWithLighter_iff] at hsl
  intro Γ
  rw [BoundaryRandAlg.expectedCost_toRandCycleAlg]
  set ρ := max (1 + 1 / (1 + α)) ((1 + β) / 2)
  calc ∫⁻ ω, ENNReal.ofReal (PhaseState.phaseCost (alg.det ω) Γ) ∂alg.measure
      ≤ ∫⁻ _ : alg.Ω, ENNReal.ofReal (ρ * Γ.opt) ∂alg.measure := by
        refine MeasureTheory.lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal ?_
        have hdet := det_bound_competitive_ratio_det (alg.det ω) hα hαβ (hsl ω) (hmd ω) (hbt ω)
        rw [DetCycleAlg.isCompetitive_iff] at hdet
        have hcost := hdet Γ
        rw [BoundaryDetAlg.cost_toDetCycleAlg] at hcost
        exact hcost
    _ = ENNReal.ofReal (ρ * Γ.opt) := by
        rw [MeasureTheory.lintegral_const, MeasureTheory.measure_univ, mul_one]

/-! ### Corollary and Theorem 1 (`thm:simpledet`): exact competitive ratio of `HeavyTest` -/

private theorem sqrt3_ratio_eq :
    max (1 + 1 / (1 + Real.sqrt 3)) ((1 + Real.sqrt 3) / 2) = (Real.sqrt 3 + 1) / 2 := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < 1 + Real.sqrt 3 := by positivity
  have heq : 1 + 1 / (1 + Real.sqrt 3) = (Real.sqrt 3 + 1) / 2 := by
    have hne : 1 + Real.sqrt 3 ≠ 0 := ne_of_gt hpos
    field_simp [hne]
    nlinarith [hsq]
  rw [heq]
  have hcomm : (1 + Real.sqrt 3) / 2 = (Real.sqrt 3 + 1) / 2 := by ring
  rw [hcomm, max_self]

/-- **Corollary** (Section 5 of `arXiv:2607.11203`): `HeavyTest` is `(√3 + 1) / 2`-competitive. -/
theorem heavyTest_isCompetitive :
    heavyTestAlg.IsCompetitive ((Real.sqrt 3 + 1) / 2) := by
  have h1lt : (1 : ℝ) < Real.sqrt 3 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hcomp := det_bound_competitive_ratio_det heavyTest h1lt le_rfl
    heavyTest_startsWithLighter heavyTest_movesDirectBelow heavyTest_backtracksAbove
  rw [sqrt3_ratio_eq] at hcomp
  rw [heavyTestAlg_eq]
  exact hcomp

/-- Upper bound `heavyTestAlg.competitiveRatio ≤ ENNReal.ofReal ((√3 + 1) / 2)`. -/
theorem heavyTest_competitiveRatio_le :
    heavyTestAlg.competitiveRatio ≤ ENNReal.ofReal ((Real.sqrt 3 + 1) / 2) :=
  DetCycleAlg.competitiveRatio_le_of_isCompetitive (by positivity) heavyTest_isCompetitive

/-- Tightness family `Γ_N` on `N + 3` vertices (`N ≥ 2`) with edge weights
`(1/N, …, 1/N, √3 + 2/N, 0, 2/N)`, showing that the competitive ratio of `HeavyTest` is at least
`(√3 + 1) / 2`. -/
private noncomputable def heavyTestTightCycle (N : ℕ) (hN : 2 ≤ N) : WeightedCycle :=
  WeightedCycle.ofEdgeWeights (n := N + 3) (by omega)
    (fun i : Fin (N + 3) ↦
      if i.val < N then (1 : ℝ) / (N : ℝ)
      else if i.val = N then Real.sqrt 3 + 2 / (N : ℝ)
      else if i.val = N + 1 then 0
      else 2 / (N : ℝ))
    (fun i ↦ by
      split_ifs <;> positivity)

private theorem heavyTestTightCycle_opt (N : ℕ) (hN : 2 ≤ N) :
    (heavyTestTightCycle N hN).opt = 2 * (1 + 2 / (N : ℝ)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  have hw : ∀ m : ℕ, m < N + 3 →
      (heavyTestTightCycle N hN).edgeWeight (Fin.ofNat (N + 3) m) =
        if m < N then (1 : ℝ) / (N : ℝ)
        else if m = N then Real.sqrt 3 + 2 / (N : ℝ)
        else if m = N + 1 then 0
        else 2 / (N : ℝ) := by
    intro m hm
    unfold heavyTestTightCycle
    rw [WeightedCycle.edgeWeight_ofEdgeWeights]
    have hval : (Fin.ofNat (N + 3) m).val = m := by
      change m % (N + 3) = m; exact Nat.mod_eq_of_lt hm
    simp only [hval]
  have htot : (heavyTestTightCycle N hN).totalWeight = 1 + Real.sqrt 3 + 4 / (N : ℝ) := by
    rw [PhaseState.totalWeight_eq_sum_range_edgeWeight]
    change ∑ m ∈ Finset.range (N + 3),
      (heavyTestTightCycle N hN).edgeWeight (Fin.ofNat (N + 3) m) = _
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    have h0 : ∑ m ∈ Finset.range N,
        (heavyTestTightCycle N hN).edgeWeight (Fin.ofNat (N + 3) m) = 1 := by
      have hcongr : ∑ m ∈ Finset.range N,
          (heavyTestTightCycle N hN).edgeWeight (Fin.ofNat (N + 3) m) =
          ∑ _m ∈ Finset.range N, ((1 : ℝ) / (N : ℝ)) := by
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        rw [Finset.mem_range] at hm
        rw [hw m (by omega)]
        simp [hm]
      rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp [hNne]
    rw [h0, hw N (by omega), hw (N + 1) (by omega), hw (N + 2) (by omega)]
    simp only [lt_irrefl, ↓reduceIte, show ¬ N + 1 < N by omega, show N + 1 ≠ N by omega,
      show ¬ N + 2 < N by omega, show N + 2 ≠ N by omega, show N + 2 ≠ N + 1 by omega]
    ring
  have heStar : (heavyTestTightCycle N hN).IsHeavyEdge
      (Fin.ofNat (heavyTestTightCycle N hN).numVertices N) := by
    rw [WeightedCycle.isHeavyEdge_iff, htot]
    have hwN : (heavyTestTightCycle N hN).edgeWeight
        (Fin.ofNat (heavyTestTightCycle N hN).numVertices N) =
        Real.sqrt 3 + 2 / (N : ℝ) := by
      have h := hw N (by omega)
      simp only [lt_irrefl, ↓reduceIte] at h
      exact h
    rw [hwN]
    have h1lt : (1 : ℝ) < Real.sqrt 3 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have h4 : (4 : ℝ) / (N : ℝ) = 2 * (2 / (N : ℝ)) := by ring
    linarith
  rw [(heavyTestTightCycle N hN).opt_eq_of_isHeavyEdge heStar, htot]
  have hwN : (heavyTestTightCycle N hN).edgeWeight
      (Fin.ofNat (heavyTestTightCycle N hN).numVertices N) =
      Real.sqrt 3 + 2 / (N : ℝ) := by
    have h := hw N (by omega)
    simp only [lt_irrefl, ↓reduceIte] at h
    exact h
  rw [hwN]
  ring

private theorem heavyTestTightCycle_cost (N : ℕ) (hN : 2 ≤ N) :
    heavyTestAlg.cost (heavyTestTightCycle N hN) = 1 + Real.sqrt 3 + 4 / (N : ℝ) := by
  rw [heavyTestAlg_eq, BoundaryDetAlg.cost_toDetCycleAlg]
  set Γ := heavyTestTightCycle N hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  have hw : ∀ m : ℕ, m < N + 3 →
      Γ.edgeWeight (Fin.ofNat (N + 3) m) =
        if m < N then (1 : ℝ) / (N : ℝ)
        else if m = N then Real.sqrt 3 + 2 / (N : ℝ)
        else if m = N + 1 then 0
        else 2 / (N : ℝ) := by
    intro m hm
    dsimp only [Γ, heavyTestTightCycle]
    rw [WeightedCycle.edgeWeight_ofEdgeWeights]
    have hval : (Fin.ofNat (N + 3) m).val = m := by
      change m % (N + 3) = m; exact Nat.mod_eq_of_lt hm
    simp only [hval]
  have hnum : Γ.numVertices = N + 3 := rfl
  have hfd : heavyTest.firstDir (Γ.edgeWeight (Fin.ofNat Γ.numVertices 0))
      (Γ.edgeWeight (Fin.ofNat Γ.numVertices (Γ.numVertices - 1))) = true := by
    rw [heavyTest_firstDir_eq_true_iff]
    have h0 := hw 0 (by omega)
    have h2 := hw (N + 2) (by omega)
    simp only [show 0 < N by omega, ↓reduceIte] at h0
    simp only [show ¬ N + 2 < N by omega, show N + 2 ≠ N by omega,
      show N + 2 ≠ N + 1 by omega, ↓reduceIte] at h2
    have h0' : Γ.edgeWeight (Fin.ofNat Γ.numVertices 0) = 1 / (N : ℝ) := h0
    have h2' : Γ.edgeWeight (Fin.ofNat Γ.numVertices (Γ.numVertices - 1)) = 2 / (N : ℝ) := h2
    rw [h0', h2']
    have : (1 : ℝ) / (N : ℝ) ≤ 2 / (N : ℝ) := by
      apply div_le_div_of_nonneg_right (by norm_num) (le_of_lt hNpos)
    exact this
  have hrun_le : ∀ t : ℕ, 1 ≤ t → t ≤ N →
      (PhaseState.run heavyTest Γ t).plusExp = t ∧
      (PhaseState.run heavyTest Γ t).minusExp = 0 ∧
      (PhaseState.run heavyTest Γ t).side = true ∧
      (PhaseState.run heavyTest Γ t).costSoFar = (t : ℝ) / (N : ℝ) := by
    intro t ht1 htN
    induction t with
    | zero => omega
    | succ t ih =>
      by_cases ht0 : t = 0
      · subst ht0
        rw [PhaseState.run_one, PhaseState.init_of_firstDir_true heavyTest Γ hfd]
        have h0 := hw 0 (by omega)
        simp only [show 0 < N by omega, ↓reduceIte] at h0
        have h0' : Γ.edgeWeight (Fin.ofNat Γ.numVertices 0) = 1 / (N : ℝ) := h0
        refine ⟨rfl, rfl, rfl, ?_⟩
        dsimp only
        rw [h0']; simp
      · obtain ⟨hr, hl, hs, hcost⟩ := ih (by omega) (by omega)
        set st := PhaseState.run heavyTest Γ t
        have hlt : st.plusExp + st.minusExp + 1 < Γ.numVertices := by omega
        have hinv := (PhaseState.run_invariants heavyTest Γ t).2
        have hvals := st.toLocalView_vals Γ hlt hinv
        have ha : st.aVal Γ = (t : ℝ) / (N : ℝ) := by
          rw [st.aVal_of_side_true Γ hs, hr]
          have hcongr : ∑ m ∈ Finset.range t, Γ.edgeWeight (Fin.ofNat Γ.numVertices m) =
              ∑ _m ∈ Finset.range t, ((1 : ℝ) / (N : ℝ)) := by
            refine Finset.sum_congr rfl fun m hm ↦ ?_
            rw [Finset.mem_range] at hm
            have hwm := hw m (by omega)
            simp only [show m < N by omega, ↓reduceIte] at hwm
            exact hwm
          rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring
        have hb : st.bVal Γ = 1 / (N : ℝ) := by
          rw [st.bVal_eq_edgeWeight_directEdgeIdx Γ hlt, st.directEdgeIdx_of_side_true Γ hs, hr]
          have hwt := hw t (by omega)
          simp only [show t < N by omega, ↓reduceIte] at hwt
          exact hwt
        have hd : st.dVal Γ = 2 / (N : ℝ) := by
          rw [st.dVal_of_side_true Γ hs, hl]
          simp only [Finset.range_zero, Finset.sum_empty, zero_add, Nat.sub_zero]
          have hw2 := hw (N + 2) (by omega)
          simp only [show ¬ N + 2 < N by omega, show N + 2 ≠ N by omega,
            show N + 2 ≠ N + 1 by omega, ↓reduceIte] at hw2
          exact hw2
        have hdir : heavyTest.moveDirect (st.toLocalView Γ) st.pastMoves = true := by
          rw [heavyTest_moveDirect_eq_true_iff, hvals.1, hvals.2.1, hvals.2.2.1, ha, hb, hd]
          have h1 : (1 : ℝ) / (N : ℝ) ≤ 2 / (N : ℝ) :=
            div_le_div_of_nonneg_right (by norm_num) (le_of_lt hNpos)
          have h2 : 0 ≤ Real.sqrt 3 * ((t : ℝ) / (N : ℝ)) := by positivity
          linarith
        rw [PhaseState.run_succ heavyTest Γ (by omega),
          PhaseState.step_of_direct_plus heavyTest Γ st hlt hdir hs]
        refine ⟨by dsimp only; omega, by dsimp only; exact hl, rfl, ?_⟩
        dsimp only
        rw [hcost, hb, Nat.cast_add, Nat.cast_one]
        ring
  obtain ⟨hrN, hlN, hsN, hcostN⟩ := hrun_le N (by omega) le_rfl
  have hN_div : (N : ℝ) / (N : ℝ) = 1 := div_self hNne
  rw [hN_div] at hcostN
  -- Step t = N: direct move across the heavy edge √3 + 2/N (equality b = √3 * a + d!)
  set stN := PhaseState.run heavyTest Γ N
  have hltN : stN.plusExp + stN.minusExp + 1 < Γ.numVertices := by omega
  have hinvN := (PhaseState.run_invariants heavyTest Γ N).2
  have hvalsN := stN.toLocalView_vals Γ hltN hinvN
  have haN : stN.aVal Γ = 1 := by
    rw [stN.aVal_of_side_true Γ hsN, hrN]
    have hcongr : ∑ m ∈ Finset.range N, Γ.edgeWeight (Fin.ofNat Γ.numVertices m) =
        ∑ _m ∈ Finset.range N, ((1 : ℝ) / (N : ℝ)) := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [Finset.mem_range] at hm
      have hwm := hw m (by omega)
      simp only [show m < N by omega, ↓reduceIte] at hwm
      exact hwm
    rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp [hNne]
  have hbN : stN.bVal Γ = Real.sqrt 3 + 2 / (N : ℝ) := by
    rw [stN.bVal_eq_edgeWeight_directEdgeIdx Γ hltN, stN.directEdgeIdx_of_side_true Γ hsN, hrN]
    have hwN := hw N (by omega)
    simp only [lt_irrefl, ↓reduceIte] at hwN
    exact hwN
  have hdN : stN.dVal Γ = 2 / (N : ℝ) := by
    rw [stN.dVal_of_side_true Γ hsN, hlN]
    simp only [Finset.range_zero, Finset.sum_empty, zero_add, Nat.sub_zero]
    have hw2 := hw (N + 2) (by omega)
    simp only [show ¬ N + 2 < N by omega, show N + 2 ≠ N by omega,
      show N + 2 ≠ N + 1 by omega, ↓reduceIte] at hw2
    exact hw2
  have hdirN : heavyTest.moveDirect (stN.toLocalView Γ) stN.pastMoves = true := by
    rw [heavyTest_moveDirect_eq_true_iff, hvalsN.1, hvalsN.2.1, hvalsN.2.2.1, haN, hbN, hdN]
    linarith
  have hstN1_eq : PhaseState.run heavyTest Γ (N + 1) =
      PhaseState.step heavyTest Γ stN := PhaseState.run_succ heavyTest Γ (by omega)
  have hstN1_trans := PhaseState.step_direct heavyTest Γ stN hltN hdirN
  have hstN1_fields : (PhaseState.run heavyTest Γ (N + 1)).plusExp = N + 1 ∧
      (PhaseState.run heavyTest Γ (N + 1)).minusExp = 0 ∧
      (PhaseState.run heavyTest Γ (N + 1)).side = true := by
    rw [hstN1_eq, PhaseState.step_of_direct_plus heavyTest Γ stN hltN hdirN hsN]
    exact ⟨by dsimp only; omega, by dsimp only; exact hlN, rfl⟩
  -- Step t = N + 1: direct move across the 0-weight edge
  set stN1 := PhaseState.run heavyTest Γ (N + 1)
  have hltN1 : stN1.plusExp + stN1.minusExp + 1 < Γ.numVertices := by omega
  have hinvN1 := (PhaseState.run_invariants heavyTest Γ (N + 1)).2
  have hvalsN1 := stN1.toLocalView_vals Γ hltN1 hinvN1
  have hbN1 : stN1.bVal Γ = 0 := by
    rw [stN1.bVal_eq_edgeWeight_directEdgeIdx Γ hltN1,
      stN1.directEdgeIdx_of_side_true Γ hstN1_fields.2.2, hstN1_fields.1]
    have hw1 := hw (N + 1) (by omega)
    simp only [show ¬ N + 1 < N by omega, show N + 1 ≠ N by omega, ↓reduceIte] at hw1
    exact hw1
  have hdirN1 : heavyTest.moveDirect (stN1.toLocalView Γ) stN1.pastMoves = true := by
    rw [heavyTest_moveDirect_eq_true_iff, hvalsN1.1, hvalsN1.2.1, hvalsN1.2.2.1, hbN1]
    have ha0 := stN1.aVal_nonneg Γ
    have hd0 := stN1.dVal_nonneg Γ
    positivity
  have hfin_eq : PhaseState.run heavyTest Γ (Γ.numVertices - 1) =
      PhaseState.step heavyTest Γ stN1 := by
    have hidx : Γ.numVertices - 1 = (N + 1) + 1 := by omega
    rw [hidx]
    exact PhaseState.run_succ heavyTest Γ (by omega)
  have hfin_trans := PhaseState.step_direct heavyTest Γ stN1 hltN1 hdirN1
  rw [PhaseState.phaseCost_eq, hfin_eq, hfin_trans.1, hfin_trans.2.1, hfin_trans.2.2]
  have haN1 : stN1.aVal Γ = 1 + Real.sqrt 3 + 2 / (N : ℝ) := by
    rw [hstN1_eq, hstN1_trans.1, haN, hbN]; ring
  have hdN1 : stN1.dVal Γ = 2 / (N : ℝ) := by
    rw [hstN1_eq, hstN1_trans.2.1, hdN]
  have hcostN1 : stN1.costSoFar = 1 + Real.sqrt 3 + 2 / (N : ℝ) := by
    rw [hstN1_eq, hstN1_trans.2.2, hcostN, hbN]; ring
  rw [haN1, hbN1, hdN1, hcostN1]
  have hmin : min (1 + Real.sqrt 3 + 2 / (N : ℝ) + 0) (2 / (N : ℝ)) = 2 / (N : ℝ) :=
    min_eq_right (by linarith [Real.sqrt_nonneg 3])
  rw [hmin]
  ring

/-- Every competitive ratio `ρ` of `HeavyTest` satisfies `(√3 + 1) / 2 ≤ ρ`. -/
theorem heavyTest_le_of_isCompetitive {ρ : ℝ} (hcomp : heavyTestAlg.IsCompetitive ρ) :
    (Real.sqrt 3 + 1) / 2 ≤ ρ := by
  rw [DetCycleAlg.isCompetitive_iff] at hcomp
  by_contra hlt
  push Not at hlt
  set δ := (Real.sqrt 3 + 1) - 2 * ρ
  have hδ : 0 < δ := by linarith
  obtain ⟨K, hK⟩ := exists_nat_gt ((4 * ρ - 4) / δ)
  set N := max K 2
  have hN2 : 2 ≤ N := le_max_right K 2
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hNK : (K : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (le_max_left K 2)
  have hbig : 4 * ρ - 4 < δ * (N : ℝ) := by
    have h1 : (4 * ρ - 4) / δ < (N : ℝ) := lt_of_lt_of_le hK hNK
    have h2 := (div_lt_iff₀ hδ).mp h1
    linarith
  have hineq := hcomp (heavyTestTightCycle N hN2)
  rw [heavyTestTightCycle_cost N hN2, heavyTestTightCycle_opt N hN2] at hineq
  have hmul : (1 + Real.sqrt 3 + 4 / (N : ℝ)) * (N : ℝ) ≤
      (ρ * (2 * (1 + 2 / (N : ℝ)))) * (N : ℝ) :=
    mul_le_mul_of_nonneg_right hineq (le_of_lt hNpos)
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  have hlhs : (1 + Real.sqrt 3 + 4 / (N : ℝ)) * (N : ℝ) = (1 + Real.sqrt 3) * (N : ℝ) + 4 := by
    field_simp [hNne]
  have hrhs : (ρ * (2 * (1 + 2 / (N : ℝ)))) * (N : ℝ) = 2 * ρ * (N : ℝ) + 4 * ρ := by
    field_simp [hNne]; ring
  rw [hlhs, hrhs] at hmul
  linarith

/-- **Theorem 1 (`thm:simpledet`)** (exact real characterization, Section 1 & Section 5 of
`arXiv:2607.11203`): `(√3 + 1) / 2` is the least real competitive ratio of `HeavyTest`. -/
theorem heavyTest_isLeast_competitive :
    IsLeast { ρ : ℝ | heavyTestAlg.IsCompetitive ρ } ((Real.sqrt 3 + 1) / 2) :=
  ⟨heavyTest_isCompetitive, fun _ hρ ↦ heavyTest_le_of_isCompetitive hρ⟩

/-- **Theorem 1 (`thm:simpledet`)** (extended-real competitive ratio, Section 1 & Section 5 of
`arXiv:2607.11203`): `heavyTestAlg.competitiveRatio = ENNReal.ofReal ((√3 + 1) / 2)`. -/
theorem heavyTest_competitiveRatio_eq :
    heavyTestAlg.competitiveRatio = ENNReal.ofReal ((Real.sqrt 3 + 1) / 2) := by
  apply le_antisymm heavyTest_competitiveRatio_le
  rw [DetCycleAlg.competitiveRatio_eq_sInf]
  apply le_sInf
  intro ρ hρ
  by_cases htop : ρ = ⊤
  · subst htop; exact le_top
  · have hcomp : heavyTestAlg.IsCompetitive ρ.toReal := by
      rw [DetCycleAlg.isCompetitive_iff]
      intro Γ
      have hΓ := hρ Γ
      rw [← ENNReal.ofReal_toReal htop, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg] at hΓ
      have hrhs0 : 0 ≤ ρ.toReal * Γ.opt := mul_nonneg ENNReal.toReal_nonneg Γ.opt_nonneg
      exact (ENNReal.ofReal_le_ofReal_iff hrhs0).mp hΓ
    have hle := heavyTest_le_of_isCompetitive hcomp
    rw [← ENNReal.ofReal_toReal htop]
    exact ENNReal.ofReal_le_ofReal hle

end Papers.arxiv_2607_11203
