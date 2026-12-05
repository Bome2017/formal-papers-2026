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

public import Papers.arxiv_2607_11203.Boundary

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Equivalence of Boundary-Edge and Vertex-by-Vertex Cycle Exploration

This module embeds deterministic and randomized boundary-edge cycle exploration algorithms
(`BoundaryDetAlg`, `BoundaryRandAlg`) into the general vertex-by-vertex online cycle exploration
model (`DetCycleAlg`, `RandCycleAlg`), proving exact cost and expected-cost equality as well as
preservation of the forward-greedy property.

## Main definitions

* `Papers.arxiv_2607_11203.BoundaryDetAlg.toDetCycleAlg`: canonical embedding of a deterministic
  boundary-edge algorithm into `DetCycleAlg`.
* `Papers.arxiv_2607_11203.BoundaryRandAlg.toRandCycleAlg`: canonical embedding of a randomized
  boundary-edge algorithm into `RandCycleAlg`.
* `Papers.arxiv_2607_11203.heavyTestAlg`: `HeavyTest` (`def:simpledet`) as a `DetCycleAlg`.
* `Papers.arxiv_2607_11203.randHeavyTestAlg`: `RandHeavyTest_α` (`def:distrand`) as a
  `RandCycleAlg`.

## Main results

* `Papers.arxiv_2607_11203.BoundaryDetAlg.cost_toDetCycleAlg`: the genuine `SimpleGraph.Walk`
  cost of `alg.toDetCycleAlg` equals `PhaseState.phaseCost alg Γ`.
* `Papers.arxiv_2607_11203.BoundaryRandAlg.expectedCost_toRandCycleAlg`: exact expected cost
  equivalence for randomized boundary-edge algorithms.
* `Papers.arxiv_2607_11203.randHeavyTestAlg_isForwardGreedy`: `RandHeavyTest_α` is
  forward-greedy in the general `RandCycleAlg` model.
-/

public section

namespace Papers.arxiv_2607_11203

universe u

open scoped ENNReal

namespace BoundaryDetAlg

/-- Vertex-by-vertex decision rule implementing a boundary-edge algorithm `alg` in `DetCycleAlg`. -/
noncomputable def toDecide (alg : BoundaryDetAlg) (view : LocalView) (pastMoves : List Dir) :
    Action :=
  match view with
  | .explored allW curIdx =>
    if curIdx = 0 then .stop
    else if (allW.take curIdx).sum ≤ (allW.drop curIdx).sum then .stepMinus else .stepPlus
  | .exploring plusW minusW plusB minusB _ relPos =>
    if plusW.isEmpty && minusW.isEmpty then
      if alg.firstDir plusB minusB then .stepPlus else .stepMinus
    else if isFreshDiscovery pastMoves then
      let direct := alg.moveDirect view pastMoves
      if 0 ≤ relPos then
        if direct then .stepPlus else .stepMinus
      else
        if direct then .stepMinus else .stepPlus
    else
      match pastMoves with
      | .plus :: _ => .stepPlus
      | .minus :: _ => .stepMinus
      | [] => .stepPlus

private theorem fin_ofNat_succ {n : ℕ} [NeZero n] (a : ℕ) :
    Fin.ofNat n (a + 1) = Fin.ofNat n a + 1 := by
  apply Fin.ext
  change (a + 1) % n = (a % n + 1 % n) % n
  rw [Nat.add_mod]

private theorem fin_ofNat_add {n : ℕ} [NeZero n] (a b : ℕ) :
    Fin.ofNat n (a + b) = Fin.ofNat n a + Fin.ofNat n b := by
  apply Fin.ext
  change (a + b) % n = (a % n + b % n) % n
  rw [Nat.add_mod]

private theorem traceRelMoves_replicate_minus (rest : List Dir) {R L : ℕ}
    (htr : (traceRelMoves rest).1 = (R : ℤ) ∧ (traceRelMoves rest).2.1 = R ∧
      (traceRelMoves rest).2.2.1 = L) :
    ∀ m : ℕ, m ≤ R + L + 1 →
      traceRelMoves (List.replicate m Dir.minus ++ rest) =
        if m = 0 then traceRelMoves rest
        else if m ≤ R + L then ((R : ℤ) - m, R, L, false)
        else (-((L + 1 : ℕ) : ℤ), R, L + 1, true) := by
  intro m hm
  induction m with
  | zero => simp
  | succ m ih =>
    have ih' := ih (by omega)
    rw [List.replicate_succ, List.cons_append, traceRelMoves_cons_minus, ih']
    by_cases hm0 : m = 0
    · subst hm0
      simp only [↓reduceIte, htr.1, htr.2.1, htr.2.2]
      by_cases h1 : 1 ≤ R + L
      · simp only [h1, ↓reduceIte]
        have hnot : ¬ ((R : ℤ) - 1 < -(L : ℤ)) := by omega
        simp [hnot]
      · have hRL : R = 0 ∧ L = 0 := by omega
        simp only [hRL.1, hRL.2]
        norm_num
    · have hmle : m ≤ R + L := by omega
      simp only [hm0, hmle, ↓reduceIte]
      by_cases hm1 : m + 1 ≤ R + L
      · simp only [hm1, ↓reduceIte]
        have hnot : ¬ ((R : ℤ) - m - 1 < -(L : ℤ)) := by omega
        simp only [hnot, ↓reduceIte, Nat.cast_add, Nat.cast_one]
        congr 1; omega
      · simp only [hm1, ↓reduceIte]
        have hlt : (R : ℤ) - m - 1 < -(L : ℤ) := by omega
        simp only [hlt, ↓reduceIte]
        congr 1; omega

private theorem traceRelMoves_replicate_plus (rest : List Dir) {R L : ℕ}
    (htr : (traceRelMoves rest).1 = -(L : ℤ) ∧ (traceRelMoves rest).2.1 = R ∧
      (traceRelMoves rest).2.2.1 = L) :
    ∀ m : ℕ, m ≤ R + L + 1 →
      traceRelMoves (List.replicate m Dir.plus ++ rest) =
        if m = 0 then traceRelMoves rest
        else if m ≤ R + L then (-(L : ℤ) + m, R, L, false)
        else (((R + 1 : ℕ) : ℤ), R + 1, L, true) := by
  intro m hm
  induction m with
  | zero => simp
  | succ m ih =>
    have ih' := ih (by omega)
    rw [List.replicate_succ, List.cons_append, traceRelMoves_cons_plus, ih']
    by_cases hm0 : m = 0
    · subst hm0
      simp only [↓reduceIte, htr.1, htr.2.1, htr.2.2]
      by_cases h1 : 1 ≤ R + L
      · simp only [h1, ↓reduceIte]
        have hnot : ¬ ((R : ℤ) < -(L : ℤ) + 1) := by omega
        simp [hnot]
      · have hRL : R = 0 ∧ L = 0 := by omega
        simp only [hRL.1, hRL.2]
        norm_num
    · have hmle : m ≤ R + L := by omega
      simp only [hm0, hmle, ↓reduceIte]
      by_cases hm1 : m + 1 ≤ R + L
      · simp only [hm1, ↓reduceIte]
        have hnot : ¬ ((R : ℤ) < -(L : ℤ) + m + 1) := by omega
        simp only [hnot, ↓reduceIte, Nat.cast_add, Nat.cast_one]
        congr 1; omega
      · simp only [hm1, ↓reduceIte]
        have hlt : (R : ℤ) < -(L : ℤ) + m + 1 := by omega
        simp only [hlt, ↓reduceIte]
        congr 1; omega

private theorem list_map_range_nonempty {α : Type*} (f : ℕ → α) {k : ℕ} (hk : 1 ≤ k) :
    ((List.range k).map f).isEmpty = false := by
  rw [List.isEmpty_eq_false_iff_exists_mem]
  exact ⟨f 0, List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), rfl⟩⟩

private theorem toDecide_at_frontier (alg : BoundaryDetAlg) (Γ : WeightedCycle)
    (st : PhaseState Γ) (hlt : st.plusExp + st.minusExp + 1 < Γ.numVertices)
    (hside : (st.side = true → 1 ≤ st.plusExp) ∧ (st.side = false → 1 ≤ st.minusExp))
    (hfresh : isFreshDiscovery st.pastMoves = true) :
    alg.toDecide (st.toLocalView Γ) st.pastMoves =
      if st.side then
        if alg.moveDirect (st.toLocalView Γ) st.pastMoves then .stepPlus else .stepMinus
      else
        if alg.moveDirect (st.toLocalView Γ) st.pastMoves then .stepMinus else .stepPlus := by
  rw [PhaseState.toLocalView_eq]
  have hf := st.toExecState_fields Γ
  have hlv := ExecState.localView_of_lt Γ (st.toExecState Γ) (by rw [hf.2.1, hf.2.2.1]; exact hlt)
  rw [hlv]
  simp only [hf.1, hf.2.1, hf.2.2.1]
  cases hs : st.side
  · have hlpos : 1 ≤ st.minusExp := hside.2 hs
    have hcur : (st.curVert Γ - Γ.start).val = Γ.numVertices - st.minusExp := by
      rw [st.curVert_of_side_false Γ hs, sub_sub_cancel_left]
      exact PhaseState.fin_val_neg_ofNat (by omega) (by omega)
    have hnotle : ¬ Γ.numVertices - st.minusExp ≤ st.plusExp := by omega
    have hneg : ¬ (0 : ℤ) ≤ -((Γ.numVertices - (Γ.numVertices - st.minusExp) : ℕ) : ℤ) := by omega
    have hne := list_map_range_nonempty
      (fun m ↦ Γ.edgeWeight (Fin.ofNat Γ.numVertices (Γ.numVertices - 1 - m))) hlpos
    simp only [hcur, hnotle, ↓reduceIte, toDecide, hne, Bool.and_false, Bool.false_eq_true,
      hfresh, hneg]
  · have hrpos : 1 ≤ st.plusExp := hside.1 hs
    have hcur : (st.curVert Γ - Γ.start).val = st.plusExp := by
      rw [st.curVert_of_side_true Γ hs, add_sub_cancel_left]
      change st.plusExp % Γ.numVertices = st.plusExp
      exact Nat.mod_eq_of_lt (by omega)
    have hne := list_map_range_nonempty
      (fun m ↦ Γ.edgeWeight (Fin.ofNat Γ.numVertices m)) hrpos
    simp only [hcur, le_refl, ↓reduceIte, toDecide, hne, Bool.false_and, Bool.false_eq_true,
      hfresh, Int.natCast_nonneg]

private theorem exec_backtrack_minus (alg : BoundaryDetAlg) (Γ : WeightedCycle)
    (st : PhaseState Γ) (k0 : ℕ)
    (hlt : st.plusExp + st.minusExp + 1 < Γ.numVertices)
    (hside : st.side = true) (hrpos : 1 ≤ st.plusExp)
    (hrun0 : ExecState.run alg.toDecide Γ k0 = st.toExecState Γ)
    (htr : traceRelMoves st.pastMoves = ((st.plusExp : ℤ), st.plusExp, st.minusExp, true))
    (hback : alg.moveDirect (st.toLocalView Γ) st.pastMoves = false) :
    ∀ m : ℕ, m ≤ st.plusExp + st.minusExp + 1 →
      ExecState.run alg.toDecide Γ (k0 + m) =
        if m ≤ st.plusExp + st.minusExp then
          ExecState.mk
            (Γ.start + Fin.ofNat Γ.numVertices st.plusExp - Fin.ofNat Γ.numVertices m)
            st.plusExp st.minusExp (List.replicate m Dir.minus ++ st.pastMoves) false
        else
          ExecState.mk
            (Γ.start - Fin.ofNat Γ.numVertices (st.minusExp + 1))
            st.plusExp (st.minusExp + 1)
            (List.replicate (st.plusExp + st.minusExp + 1) Dir.minus ++ st.pastMoves) false := by
  have htr_proj : (traceRelMoves st.pastMoves).1 = (st.plusExp : ℤ) ∧
      (traceRelMoves st.pastMoves).2.1 = st.plusExp ∧
      (traceRelMoves st.pastMoves).2.2.1 = st.minusExp := by
    rw [htr]; exact ⟨rfl, rfl, rfl⟩
  intro m hm
  induction m with
  | zero =>
    simp only [Nat.add_zero, Nat.zero_le, ↓reduceIte, List.replicate_zero, List.nil_append, hrun0]
    have hf := st.toExecState_fields Γ
    refine ExecState.ext ?_ hf.2.1 hf.2.2.1 hf.2.2.2.1 hf.2.2.2.2
    rw [hf.1, st.curVert_of_side_true Γ hside]; simp
  | succ m ih =>
    have hmle : m ≤ st.plusExp + st.minusExp := by omega
    have ih' := ih (by omega)
    simp only [hmle, ↓reduceIte] at ih'
    rw [← Nat.add_assoc, ExecState.run_succ, ih']
    set cur_m : ExecState Γ := ExecState.mk
      (Γ.start + Fin.ofNat Γ.numVertices st.plusExp - Fin.ofNat Γ.numVertices m)
      st.plusExp st.minusExp (List.replicate m Dir.minus ++ st.pastMoves) false
    have hact : alg.toDecide (ExecState.localView Γ cur_m) cur_m.pastMoves = .stepMinus := by
      by_cases hm0 : m = 0
      · subst hm0
        have heq : cur_m = st.toExecState Γ := by
          have hf := st.toExecState_fields Γ
          refine ExecState.ext ?_ hf.2.1.symm hf.2.2.1.symm ?_ hf.2.2.2.2.symm
          · dsimp only [cur_m]; rw [hf.1, st.curVert_of_side_true Γ hside]; simp
          · dsimp only [cur_m]; simp [hf.2.2.2.1]
        rw [heq, (st.toExecState_fields Γ).2.2.2.1, ← PhaseState.toLocalView_eq]
        have hfresh : isFreshDiscovery st.pastMoves = true := by
          rw [isFreshDiscovery_eq, htr]
        have hfr := toDecide_at_frontier alg Γ st hlt
          ⟨fun _ ↦ hrpos, fun h ↦ by simp [hside] at h⟩ hfresh
        rw [hfr, hside, hback]; rfl
      · have htrm := traceRelMoves_replicate_minus st.pastMoves htr_proj m (by omega)
        simp only [hm0, hmle, ↓reduceIte] at htrm
        have hnf : isFreshDiscovery cur_m.pastMoves = false := by
          rw [isFreshDiscovery_eq]; dsimp only [cur_m]; rw [htrm]
        have hne := list_map_range_nonempty
          (fun x ↦ Γ.edgeWeight (Fin.ofNat Γ.numVertices x)) hrpos
        rw [ExecState.localView_of_lt Γ cur_m hlt]
        simp only [cur_m, toDecide, hne, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        have hnf' : isFreshDiscovery (List.replicate m Dir.minus ++ st.pastMoves) = false := hnf
        rw [hnf']
        simp only [Bool.false_eq_true, ↓reduceIte]
        obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        simp only [List.replicate_succ, List.cons_append]
    rw [ExecState.step_of_stepMinus alg.toDecide Γ rfl hact]
    dsimp only [cur_m]
    have hfront_iff : (Γ.start + Fin.ofNat Γ.numVertices st.plusExp - Fin.ofNat Γ.numVertices m =
        Γ.start - Fin.ofNat Γ.numVertices st.minusExp) ↔ m = st.plusExp + st.minusExp := by
      constructor
      · intro heq
        have h1 : Fin.ofNat Γ.numVertices (st.plusExp + st.minusExp) =
            Fin.ofNat Γ.numVertices m := by
          rw [fin_ofNat_add]
          have : Γ.start + (Fin.ofNat Γ.numVertices st.plusExp +
              Fin.ofNat Γ.numVertices st.minusExp) = Γ.start + Fin.ofNat Γ.numVertices m := by
            calc Γ.start + (Fin.ofNat Γ.numVertices st.plusExp +
                    Fin.ofNat Γ.numVertices st.minusExp)
                = (Γ.start + Fin.ofNat Γ.numVertices st.plusExp -
                    Fin.ofNat Γ.numVertices m) + Fin.ofNat Γ.numVertices st.minusExp +
                    Fin.ofNat Γ.numVertices m := by abel
              _ = (Γ.start - Fin.ofNat Γ.numVertices st.minusExp) +
                    Fin.ofNat Γ.numVertices st.minusExp + Fin.ofNat Γ.numVertices m := by rw [heq]
              _ = Γ.start + Fin.ofNat Γ.numVertices m := by abel
          exact add_left_cancel this
        have hv := congrArg Fin.val h1
        change (st.plusExp + st.minusExp) % Γ.numVertices = m % Γ.numVertices at hv
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
        omega
      · rintro rfl; rw [fin_ofNat_add]; abel
    by_cases hm1 : m + 1 ≤ st.plusExp + st.minusExp
    · have hne : ¬ (st.plusExp + st.minusExp + 1 < Γ.numVertices ∧
          Γ.start + Fin.ofNat Γ.numVertices st.plusExp - Fin.ofNat Γ.numVertices m =
          Γ.start - Fin.ofNat Γ.numVertices st.minusExp) := by rw [hfront_iff]; omega
      simp only [hne, hm1, ↓reduceIte, List.replicate_succ, List.cons_append]
      congr 1; rw [fin_ofNat_succ]; abel
    · have hmeq : m = st.plusExp + st.minusExp := by omega
      have hcond : st.plusExp + st.minusExp + 1 < Γ.numVertices ∧
          Γ.start + Fin.ofNat Γ.numVertices st.plusExp - Fin.ofNat Γ.numVertices m =
          Γ.start - Fin.ofNat Γ.numVertices st.minusExp := ⟨hlt, hfront_iff.mpr hmeq⟩
      simp only [hcond, hm1, ↓reduceIte]
      subst hmeq
      simp only [List.replicate_succ, List.cons_append]
      congr 1; rw [fin_ofNat_succ]; abel

private theorem exec_backtrack_plus (alg : BoundaryDetAlg) (Γ : WeightedCycle)
    (st : PhaseState Γ) (k0 : ℕ)
    (hlt : st.plusExp + st.minusExp + 1 < Γ.numVertices)
    (hside : st.side = false) (hlpos : 1 ≤ st.minusExp)
    (hrun0 : ExecState.run alg.toDecide Γ k0 = st.toExecState Γ)
    (htr : traceRelMoves st.pastMoves = (-(st.minusExp : ℤ), st.plusExp, st.minusExp, true))
    (hback : alg.moveDirect (st.toLocalView Γ) st.pastMoves = false) :
    ∀ m : ℕ, m ≤ st.plusExp + st.minusExp + 1 →
      ExecState.run alg.toDecide Γ (k0 + m) =
        if m ≤ st.plusExp + st.minusExp then
          ExecState.mk
            (Γ.start - Fin.ofNat Γ.numVertices st.minusExp + Fin.ofNat Γ.numVertices m)
            st.plusExp st.minusExp (List.replicate m Dir.plus ++ st.pastMoves) false
        else
          ExecState.mk
            (Γ.start + Fin.ofNat Γ.numVertices (st.plusExp + 1))
            (st.plusExp + 1) st.minusExp
            (List.replicate (st.plusExp + st.minusExp + 1) Dir.plus ++ st.pastMoves) false := by
  have htr_proj : (traceRelMoves st.pastMoves).1 = -(st.minusExp : ℤ) ∧
      (traceRelMoves st.pastMoves).2.1 = st.plusExp ∧
      (traceRelMoves st.pastMoves).2.2.1 = st.minusExp := by
    rw [htr]; exact ⟨rfl, rfl, rfl⟩
  intro m hm
  induction m with
  | zero =>
    simp only [Nat.add_zero, Nat.zero_le, ↓reduceIte, List.replicate_zero, List.nil_append, hrun0]
    have hf := st.toExecState_fields Γ
    refine ExecState.ext ?_ hf.2.1 hf.2.2.1 hf.2.2.2.1 hf.2.2.2.2
    rw [hf.1, st.curVert_of_side_false Γ hside]; simp
  | succ m ih =>
    have hmle : m ≤ st.plusExp + st.minusExp := by omega
    have ih' := ih (by omega)
    simp only [hmle, ↓reduceIte] at ih'
    rw [← Nat.add_assoc, ExecState.run_succ, ih']
    set cur_m : ExecState Γ := ExecState.mk
      (Γ.start - Fin.ofNat Γ.numVertices st.minusExp + Fin.ofNat Γ.numVertices m)
      st.plusExp st.minusExp (List.replicate m Dir.plus ++ st.pastMoves) false
    have hact : alg.toDecide (ExecState.localView Γ cur_m) cur_m.pastMoves = .stepPlus := by
      by_cases hm0 : m = 0
      · subst hm0
        have heq : cur_m = st.toExecState Γ := by
          have hf := st.toExecState_fields Γ
          refine ExecState.ext ?_ hf.2.1.symm hf.2.2.1.symm ?_ hf.2.2.2.2.symm
          · dsimp only [cur_m]; rw [hf.1, st.curVert_of_side_false Γ hside]; simp
          · dsimp only [cur_m]; simp [hf.2.2.2.1]
        rw [heq, (st.toExecState_fields Γ).2.2.2.1, ← PhaseState.toLocalView_eq]
        have hfresh : isFreshDiscovery st.pastMoves = true := by
          rw [isFreshDiscovery_eq, htr]
        have hfr := toDecide_at_frontier alg Γ st hlt
          ⟨fun h ↦ by simp [hside] at h, fun _ ↦ hlpos⟩ hfresh
        rw [hfr, hside, hback]; rfl
      · have htrm := traceRelMoves_replicate_plus st.pastMoves htr_proj m (by omega)
        simp only [hm0, hmle, ↓reduceIte] at htrm
        have hnf : isFreshDiscovery cur_m.pastMoves = false := by
          rw [isFreshDiscovery_eq]; dsimp only [cur_m]; rw [htrm]
        have hne := list_map_range_nonempty
          (fun x ↦ Γ.edgeWeight (Fin.ofNat Γ.numVertices (Γ.numVertices - 1 - x))) hlpos
        rw [ExecState.localView_of_lt Γ cur_m hlt]
        simp only [cur_m, toDecide, hne, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        have hnf' : isFreshDiscovery (List.replicate m Dir.plus ++ st.pastMoves) = false := hnf
        rw [hnf']
        simp only [Bool.false_eq_true, ↓reduceIte]
        obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        simp only [List.replicate_succ, List.cons_append]
    rw [ExecState.step_of_stepPlus alg.toDecide Γ rfl hact]
    dsimp only [cur_m]
    have hfront_iff : (Γ.start - Fin.ofNat Γ.numVertices st.minusExp + Fin.ofNat Γ.numVertices m =
        Γ.start + Fin.ofNat Γ.numVertices st.plusExp) ↔ m = st.plusExp + st.minusExp := by
      constructor
      · intro heq
        have h1 : Fin.ofNat Γ.numVertices (st.plusExp + st.minusExp) =
            Fin.ofNat Γ.numVertices m := by
          rw [fin_ofNat_add]
          have : Γ.start + (Fin.ofNat Γ.numVertices st.plusExp +
              Fin.ofNat Γ.numVertices st.minusExp) = Γ.start + Fin.ofNat Γ.numVertices m := by
            calc Γ.start + (Fin.ofNat Γ.numVertices st.plusExp +
                    Fin.ofNat Γ.numVertices st.minusExp)
                = (Γ.start + Fin.ofNat Γ.numVertices st.plusExp) +
                    Fin.ofNat Γ.numVertices st.minusExp := by abel
              _ = (Γ.start - Fin.ofNat Γ.numVertices st.minusExp + Fin.ofNat Γ.numVertices m) +
                    Fin.ofNat Γ.numVertices st.minusExp := by rw [← heq]
              _ = Γ.start + Fin.ofNat Γ.numVertices m := by abel
          exact add_left_cancel this
        have hv := congrArg Fin.val h1
        change (st.plusExp + st.minusExp) % Γ.numVertices = m % Γ.numVertices at hv
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
        omega
      · rintro rfl; rw [fin_ofNat_add]; abel
    by_cases hm1 : m + 1 ≤ st.plusExp + st.minusExp
    · have hne : ¬ (st.plusExp + st.minusExp + 1 < Γ.numVertices ∧
          Γ.start - Fin.ofNat Γ.numVertices st.minusExp + Fin.ofNat Γ.numVertices m =
          Γ.start + Fin.ofNat Γ.numVertices st.plusExp) := by rw [hfront_iff]; omega
      simp only [hne, hm1, ↓reduceIte, List.replicate_succ, List.cons_append]
      congr 1; rw [fin_ofNat_succ]; abel
    · have hmeq : m = st.plusExp + st.minusExp := by omega
      have hcond : st.plusExp + st.minusExp + 1 < Γ.numVertices ∧
          Γ.start - Fin.ofNat Γ.numVertices st.minusExp + Fin.ofNat Γ.numVertices m =
          Γ.start + Fin.ofNat Γ.numVertices st.plusExp := ⟨hlt, hfront_iff.mpr hmeq⟩
      simp only [hcond, hm1, ↓reduceIte]
      subst hmeq
      simp only [List.replicate_succ, List.cons_append]
      congr 1; rw [fin_ofNat_succ]; abel

private theorem costOfMoves_replicate_minus (Γ : WeightedCycle) (rest : List Dir)
    (u : Fin Γ.numVertices) (hu : ExecState.endVert Γ rest = u) (m : ℕ) :
    ExecState.costOfMoves Γ (List.replicate m Dir.minus ++ rest) =
      ExecState.costOfMoves Γ rest +
        ∑ j ∈ Finset.range m,
          Γ.edgeWeight (u - Γ.start - Fin.ofNat Γ.numVertices (j + 1)) := by
  have hend : ∀ j : ℕ, ExecState.endVert Γ (List.replicate j Dir.minus ++ rest) =
      u - Fin.ofNat Γ.numVertices j := by
    intro j
    induction j with
    | zero => simp [hu]
    | succ j ih =>
      rw [List.replicate_succ, List.cons_append, ExecState.endVert_cons_minus, ih, fin_ofNat_succ]
      abel
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ, List.cons_append, ExecState.costOfMoves_cons_minus, ih, hend m,
      Finset.sum_range_succ]
    have hedge : Γ.weight s(u - Fin.ofNat Γ.numVertices m, u - Fin.ofNat Γ.numVertices m - 1) =
        Γ.edgeWeight (u - Γ.start - Fin.ofNat Γ.numVertices (m + 1)) := by
      have h1 : Γ.start + (u - Γ.start - Fin.ofNat Γ.numVertices (m + 1)) =
          u - Fin.ofNat Γ.numVertices m - 1 := by rw [fin_ofNat_succ]; abel
      have heq : Γ.cycleEdge (u - Γ.start - Fin.ofNat Γ.numVertices (m + 1)) =
          s(u - Fin.ofNat Γ.numVertices m, u - Fin.ofNat Γ.numVertices m - 1) := by
        rw [Γ.cycleEdge_eq, h1, sub_add_cancel, Sym2.eq_swap]
      rw [Γ.edgeWeight_eq, heq]
    rw [hedge]; ring

private theorem costOfMoves_replicate_plus (Γ : WeightedCycle) (rest : List Dir)
    (u : Fin Γ.numVertices) (hu : ExecState.endVert Γ rest = u) (m : ℕ) :
    ExecState.costOfMoves Γ (List.replicate m Dir.plus ++ rest) =
      ExecState.costOfMoves Γ rest +
        ∑ j ∈ Finset.range m,
          Γ.edgeWeight (u - Γ.start + Fin.ofNat Γ.numVertices j) := by
  have hend : ∀ j : ℕ, ExecState.endVert Γ (List.replicate j Dir.plus ++ rest) =
      u + Fin.ofNat Γ.numVertices j := by
    intro j
    induction j with
    | zero => simp [hu]
    | succ j ih =>
      rw [List.replicate_succ, List.cons_append, ExecState.endVert_cons_plus, ih, fin_ofNat_succ]
      abel
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ, List.cons_append, ExecState.costOfMoves_cons_plus, ih, hend m,
      Finset.sum_range_succ]
    have hedge : Γ.weight s(u + Fin.ofNat Γ.numVertices m, u + Fin.ofNat Γ.numVertices m + 1) =
        Γ.edgeWeight (u - Γ.start + Fin.ofNat Γ.numVertices m) := by
      have h1 : Γ.start + (u - Γ.start + Fin.ofNat Γ.numVertices m) =
          u + Fin.ofNat Γ.numVertices m := by abel
      have heq : Γ.cycleEdge (u - Γ.start + Fin.ofNat Γ.numVertices m) =
          s(u + Fin.ofNat Γ.numVertices m, u + Fin.ofNat Γ.numVertices m + 1) := by
        rw [Γ.cycleEdge_eq, h1]
      rw [Γ.edgeWeight_eq, heq]
    rw [hedge]; ring

private theorem phase_bridge (alg : BoundaryDetAlg) (Γ : WeightedCycle) :
    ∀ t : ℕ, 1 ≤ t → t ≤ Γ.numVertices - 1 →
      let st := PhaseState.run alg Γ t
      ExecState.run alg.toDecide Γ st.pastMoves.length = st.toExecState Γ ∧
      (∀ j ≤ st.pastMoves.length, (ExecState.run alg.toDecide Γ j).halted = false) ∧
      ExecState.costOfMoves Γ st.pastMoves = st.costSoFar ∧
      traceRelMoves st.pastMoves =
        (if st.side then (st.plusExp : ℤ) else -(st.minusExp : ℤ),
          st.plusExp, st.minusExp, true) := by
  have hn := Γ.three_le
  intro t ht1 htn
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases ht0 : t = 0
    · subst ht0
      rw [PhaseState.run_one]
      have h0_lt : 0 + 0 + 1 < Γ.numVertices := by omega
      have hlv0 := ExecState.localView_of_lt Γ (ExecState.init Γ) (by simp [h0_lt])
      have hact0 : alg.toDecide (ExecState.localView Γ (ExecState.init Γ)) [] =
          if alg.firstDir (Γ.edgeWeight (Fin.ofNat Γ.numVertices 0))
            (Γ.edgeWeight (Fin.ofNat Γ.numVertices (Γ.numVertices - 1)))
          then .stepPlus else .stepMinus := by
        rw [hlv0]
        simp [toDecide]
      cases hfd : alg.firstDir (Γ.edgeWeight (Fin.ofNat Γ.numVertices 0))
          (Γ.edgeWeight (Fin.ofNat Γ.numVertices (Γ.numVertices - 1)))
      · rw [PhaseState.init_of_firstDir_false alg Γ hfd]
        have hact' : alg.toDecide (ExecState.localView Γ (ExecState.init Γ))
            (ExecState.init Γ).pastMoves = .stepMinus := by
          rw [ExecState.init_pastMoves, hact0, hfd]; rfl
        have hrun1 : ExecState.run alg.toDecide Γ 1 =
            (PhaseState.mk 0 1 false
              (Γ.edgeWeight (Fin.ofNat Γ.numVertices (Γ.numVertices - 1)))
              [.minus]).toExecState Γ := by
          rw [ExecState.run_succ, ExecState.run_zero,
            ExecState.step_of_stepMinus alg.toDecide Γ (ExecState.init_halted Γ) hact']
          have hf := (PhaseState.mk 0 1 false
            (Γ.edgeWeight (Fin.ofNat Γ.numVertices (Γ.numVertices - 1)))
            [.minus]).toExecState_fields Γ
          have h1eq : (1 : Fin Γ.numVertices) = Fin.ofNat Γ.numVertices 1 := rfl
          refine ExecState.ext ?_ ?_ ?_ ?_ ?_
          · rw [hf.1, PhaseState.curVert_of_side_false _ _ rfl, ExecState.init_cur, h1eq]
          · rw [hf.2.1]; simp
          · rw [hf.2.2.1]; simp [h0_lt]
          · rw [hf.2.2.2.1]; simp
          · rw [hf.2.2.2.2]; simp
        refine ⟨hrun1, ?_, ?_, ?_⟩
        · intro j hj
          dsimp only [List.length_cons, List.length_nil] at hj
          have hj1 : j = 0 ∨ j = 1 := by omega
          rcases hj1 with rfl | rfl
          · simp
          · rw [hrun1]; exact (PhaseState.toExecState_fields Γ _).2.2.2.2
        · simp only [ExecState.costOfMoves_cons_minus, ExecState.costOfMoves_nil, zero_add,
            ExecState.endVert_nil]
          have hm1 : Fin.ofNat Γ.numVertices (Γ.numVertices - 1) = -1 := by
            apply Fin.ext
            rw [Fin.val_neg' 1]
            have h1v : (1 : Fin Γ.numVertices).val = 1 := by
              change 1 % Γ.numVertices = 1; exact Nat.mod_eq_of_lt (by omega)
            rw [h1v]
            rfl
          have hce : Γ.cycleEdge (Fin.ofNat Γ.numVertices (Γ.numVertices - 1)) =
              s(Γ.start, Γ.start - 1) := by
            rw [Γ.cycleEdge_eq, hm1, Sym2.eq_swap]
            congr 1 <;> abel
          rw [Γ.edgeWeight_eq, hce]
        · simp
      · rw [PhaseState.init_of_firstDir_true alg Γ hfd]
        have hact' : alg.toDecide (ExecState.localView Γ (ExecState.init Γ))
            (ExecState.init Γ).pastMoves = .stepPlus := by
          rw [ExecState.init_pastMoves, hact0, hfd]; rfl
        have hrun1 : ExecState.run alg.toDecide Γ 1 =
            (PhaseState.mk 1 0 true
              (Γ.edgeWeight (Fin.ofNat Γ.numVertices 0)) [.plus]).toExecState Γ := by
          rw [ExecState.run_succ, ExecState.run_zero,
            ExecState.step_of_stepPlus alg.toDecide Γ (ExecState.init_halted Γ) hact']
          have hf := (PhaseState.mk 1 0 true
            (Γ.edgeWeight (Fin.ofNat Γ.numVertices 0)) [.plus]).toExecState_fields Γ
          have h1eq : (1 : Fin Γ.numVertices) = Fin.ofNat Γ.numVertices 1 := rfl
          refine ExecState.ext ?_ ?_ ?_ ?_ ?_
          · rw [hf.1, PhaseState.curVert_of_side_true _ _ rfl, ExecState.init_cur, h1eq]
          · rw [hf.2.1]; simp [h0_lt]
          · rw [hf.2.2.1]; simp
          · rw [hf.2.2.2.1]; simp
          · rw [hf.2.2.2.2]; simp
        refine ⟨hrun1, ?_, ?_, ?_⟩
        · intro j hj
          dsimp only [List.length_cons, List.length_nil] at hj
          have hj1 : j = 0 ∨ j = 1 := by omega
          rcases hj1 with rfl | rfl
          · simp
          · rw [hrun1]; exact (PhaseState.toExecState_fields Γ _).2.2.2.2
        · simp only [ExecState.costOfMoves_cons_plus, ExecState.costOfMoves_nil, zero_add,
            ExecState.endVert_nil]
          have hce : Γ.cycleEdge (Fin.ofNat Γ.numVertices 0) = s(Γ.start, Γ.start + 1) := by
            rw [Γ.cycleEdge_eq]
            have h0 : Fin.ofNat Γ.numVertices 0 = 0 := rfl
            rw [h0, add_zero]
          rw [Γ.edgeWeight_eq, hce]
        · simp
    · have ht1' : 1 ≤ t := by omega
      obtain ⟨hrun_t, hnhalt_t, hcost_t, htr_t⟩ := ih ht1' (by omega)
      set st := PhaseState.run alg Γ t
      have hsum_t : st.plusExp + st.minusExp = t := PhaseState.run_sum_eq alg Γ ht1' (by omega)
      have hlt_t : st.plusExp + st.minusExp + 1 < Γ.numVertices := by omega
      have hside_inv := (PhaseState.run_invariants alg Γ t).2
      rw [PhaseState.run_succ alg Γ ht1']
      have hend_t : ExecState.endVert Γ st.pastMoves = st.curVert Γ := by
        have h := ExecState.cur_eq_endVert_run alg.toDecide Γ st.pastMoves.length
        rw [hrun_t, (st.toExecState_fields Γ).1, (st.toExecState_fields Γ).2.2.2.1] at h
        exact h.symm
      have hfresh_t : isFreshDiscovery st.pastMoves = true := by
        rw [isFreshDiscovery_eq, htr_t]
      have hfr_t := toDecide_at_frontier alg Γ st hlt_t hside_inv hfresh_t
      cases hdir : alg.moveDirect (st.toLocalView Γ) st.pastMoves
      · -- Backtrack move
        cases hs : st.side
        · -- Backtrack from `-` side
          have hlpos : 1 ≤ st.minusExp := hside_inv.2 hs
          rw [PhaseState.step_of_backtrack_minus alg Γ st hlt_t hdir hs]
          have htr_f : traceRelMoves st.pastMoves =
              (-(st.minusExp : ℤ), st.plusExp, st.minusExp, true) := by simpa [hs] using htr_t
          have hbt := exec_backtrack_plus alg Γ st st.pastMoves.length hlt_t hs hlpos hrun_t
            htr_f hdir
          have hlen : (List.replicate (st.plusExp + st.minusExp + 1) Dir.plus ++
              st.pastMoves).length = st.pastMoves.length + (st.plusExp + st.minusExp + 1) := by
            simp [Nat.add_comm]
          refine ⟨?_, ?_, ?_, ?_⟩
          · dsimp only
            rw [hlen, hbt (st.plusExp + st.minusExp + 1) le_rfl]
            have hnotle : ¬ st.plusExp + st.minusExp + 1 ≤ st.plusExp + st.minusExp := by omega
            simp only [hnotle, ↓reduceIte]
            have hf := (PhaseState.mk (st.plusExp + 1) st.minusExp true
              (st.costSoFar + st.aVal Γ + st.dVal Γ)
              (List.replicate (st.plusExp + st.minusExp + 1) Dir.plus ++
                st.pastMoves)).toExecState_fields Γ
            refine ExecState.ext ?_ hf.2.1.symm hf.2.2.1.symm hf.2.2.2.1.symm hf.2.2.2.2.symm
            rw [hf.1, PhaseState.curVert_of_side_true _ _ rfl]
          · intro j hj
            dsimp only at hj
            rw [hlen] at hj
            by_cases hltj : j ≤ st.pastMoves.length
            · exact hnhalt_t j hltj
            · set m := j - st.pastMoves.length
              have hj_eq : j = st.pastMoves.length + m := by omega
              rw [hj_eq, hbt m (by omega)]
              split_ifs <;> rfl
          · dsimp only
            rw [costOfMoves_replicate_plus Γ st.pastMoves (st.curVert Γ) hend_t
              (st.plusExp + st.minusExp + 1), hcost_t]
            rw [st.curVert_of_side_false Γ hs, sub_sub_cancel_left,
              st.aVal_of_side_false Γ hs, st.dVal_of_side_false Γ hs]
            have hsplit : st.plusExp + st.minusExp + 1 = st.minusExp + (st.plusExp + 1) := by omega
            rw [hsplit, Finset.sum_range_add, Finset.sum_range_succ]
            have h1 :
                ∑ j ∈ Finset.range st.minusExp,
                  Γ.edgeWeight (-Fin.ofNat Γ.numVertices st.minusExp +
                    Fin.ofNat Γ.numVertices j) =
                ∑ m ∈ Finset.range st.minusExp,
                  Γ.edgeWeight (Fin.ofNat Γ.numVertices (Γ.numVertices - 1 - m)) := by
              refine Finset.sum_bij (fun j _ ↦ st.minusExp - 1 - j) ?_ ?_ ?_ ?_
              · intro j hj; rw [Finset.mem_range] at hj ⊢; omega
              · intro j1 hj1 j2 hj2 heq; rw [Finset.mem_range] at hj1 hj2; omega
              · intro m hm; rw [Finset.mem_range] at hm
                exact ⟨st.minusExp - 1 - m, Finset.mem_range.mpr (by omega), by omega⟩
              · intro j hj
                rw [Finset.mem_range] at hj
                congr 1
                have hnum : (Γ.numVertices - 1 - (st.minusExp - 1 - j)) + st.minusExp =
                    Γ.numVertices + j := by omega
                have heq : Fin.ofNat Γ.numVertices (Γ.numVertices - 1 - (st.minusExp - 1 - j)) +
                    Fin.ofNat Γ.numVertices st.minusExp = Fin.ofNat Γ.numVertices j := by
                  apply Fin.ext
                  change ((Γ.numVertices - 1 - (st.minusExp - 1 - j)) % Γ.numVertices +
                    st.minusExp % Γ.numVertices) % Γ.numVertices = j % Γ.numVertices
                  rw [← Nat.add_mod, hnum, Nat.add_mod_left]
                have hsub := eq_sub_of_add_eq heq
                rw [hsub]; abel
            have h2 : ∀ x : ℕ,
                -Fin.ofNat Γ.numVertices st.minusExp +
                  Fin.ofNat Γ.numVertices (st.minusExp + x) = Fin.ofNat Γ.numVertices x := by
              intro x; rw [fin_ofNat_add]; abel
            rw [h1]; simp only [h2]; ring
          · dsimp only
            have htr_proj : (traceRelMoves st.pastMoves).1 = -(st.minusExp : ℤ) ∧
                (traceRelMoves st.pastMoves).2.1 = st.plusExp ∧
                (traceRelMoves st.pastMoves).2.2.1 = st.minusExp := by
              rw [htr_f]; exact ⟨rfl, rfl, rfl⟩
            rw [traceRelMoves_replicate_plus st.pastMoves htr_proj
              (st.plusExp + st.minusExp + 1) le_rfl]
            have hnotle : ¬ st.plusExp + st.minusExp + 1 ≤ st.plusExp + st.minusExp := by omega
            simp [hnotle]
        · -- Backtrack from `+` side
          have hrpos : 1 ≤ st.plusExp := hside_inv.1 hs
          rw [PhaseState.step_of_backtrack_plus alg Γ st hlt_t hdir hs]
          have htr_t' : traceRelMoves st.pastMoves =
              ((st.plusExp : ℤ), st.plusExp, st.minusExp, true) := by simpa [hs] using htr_t
          have hbt := exec_backtrack_minus alg Γ st st.pastMoves.length hlt_t hs hrpos hrun_t
            htr_t' hdir
          have hlen : (List.replicate (st.plusExp + st.minusExp + 1) Dir.minus ++
              st.pastMoves).length = st.pastMoves.length + (st.plusExp + st.minusExp + 1) := by
            simp [Nat.add_comm]
          refine ⟨?_, ?_, ?_, ?_⟩
          · dsimp only
            rw [hlen, hbt (st.plusExp + st.minusExp + 1) le_rfl]
            have hnotle : ¬ st.plusExp + st.minusExp + 1 ≤ st.plusExp + st.minusExp := by omega
            simp only [hnotle, ↓reduceIte]
            have hf := (PhaseState.mk st.plusExp (st.minusExp + 1) false
              (st.costSoFar + st.aVal Γ + st.dVal Γ)
              (List.replicate (st.plusExp + st.minusExp + 1) Dir.minus ++
                st.pastMoves)).toExecState_fields Γ
            refine ExecState.ext ?_ hf.2.1.symm hf.2.2.1.symm hf.2.2.2.1.symm hf.2.2.2.2.symm
            rw [hf.1, PhaseState.curVert_of_side_false _ _ rfl]
          · intro j hj
            dsimp only at hj
            rw [hlen] at hj
            by_cases hltj : j ≤ st.pastMoves.length
            · exact hnhalt_t j hltj
            · set m := j - st.pastMoves.length
              have hj_eq : j = st.pastMoves.length + m := by omega
              rw [hj_eq, hbt m (by omega)]
              split_ifs <;> rfl
          · dsimp only
            rw [costOfMoves_replicate_minus Γ st.pastMoves (st.curVert Γ) hend_t
              (st.plusExp + st.minusExp + 1), hcost_t]
            rw [st.curVert_of_side_true Γ hs, add_sub_cancel_left,
              st.aVal_of_side_true Γ hs, st.dVal_of_side_true Γ hs]
            have hsplit : st.plusExp + st.minusExp + 1 = st.plusExp + (st.minusExp + 1) := by omega
            rw [hsplit, Finset.sum_range_add, Finset.sum_range_succ]
            have h1 :
                ∑ j ∈ Finset.range st.plusExp,
                  Γ.edgeWeight (Fin.ofNat Γ.numVertices st.plusExp -
                    Fin.ofNat Γ.numVertices (j + 1)) =
                ∑ m ∈ Finset.range st.plusExp,
                  Γ.edgeWeight (Fin.ofNat Γ.numVertices m) := by
              refine Finset.sum_bij (fun j _ ↦ st.plusExp - 1 - j) ?_ ?_ ?_ ?_
              · intro j hj; rw [Finset.mem_range] at hj ⊢; omega
              · intro j1 hj1 j2 hj2 heq; rw [Finset.mem_range] at hj1 hj2; omega
              · intro m hm; rw [Finset.mem_range] at hm
                exact ⟨st.plusExp - 1 - m, Finset.mem_range.mpr (by omega), by omega⟩
              · intro j hj
                rw [Finset.mem_range] at hj
                congr 1
                have hnum : (st.plusExp - 1 - j) + (j + 1) = st.plusExp := by omega
                have heq : Fin.ofNat Γ.numVertices (st.plusExp - 1 - j) +
                    Fin.ofNat Γ.numVertices (j + 1) = Fin.ofNat Γ.numVertices st.plusExp := by
                  rw [← fin_ofNat_add, hnum]
                exact (eq_sub_of_add_eq heq).symm
            have h2 : ∀ x : ℕ, x ≤ st.minusExp →
                Fin.ofNat Γ.numVertices st.plusExp -
                  Fin.ofNat Γ.numVertices (st.plusExp + x + 1) =
                Fin.ofNat Γ.numVertices (Γ.numVertices - 1 - x) := by
              intro x hx
              have hnum : (Γ.numVertices - 1 - x) + (st.plusExp + x + 1) =
                  Γ.numVertices + st.plusExp := by omega
              have heq : Fin.ofNat Γ.numVertices (Γ.numVertices - 1 - x) +
                  Fin.ofNat Γ.numVertices (st.plusExp + x + 1) =
                  Fin.ofNat Γ.numVertices st.plusExp := by
                apply Fin.ext
                change ((Γ.numVertices - 1 - x) % Γ.numVertices +
                  (st.plusExp + x + 1) % Γ.numVertices) % Γ.numVertices =
                  st.plusExp % Γ.numVertices
                rw [← Nat.add_mod, hnum, Nat.add_mod_left]
              exact (eq_sub_of_add_eq heq).symm
            rw [h1]
            have h2sum :
                ∑ x ∈ Finset.range st.minusExp,
                  Γ.edgeWeight (Fin.ofNat Γ.numVertices st.plusExp -
                    Fin.ofNat Γ.numVertices (st.plusExp + x + 1)) =
                ∑ m ∈ Finset.range st.minusExp,
                  Γ.edgeWeight (Fin.ofNat Γ.numVertices (Γ.numVertices - 1 - m)) :=
              Finset.sum_congr rfl fun x hx ↦ by
                rw [h2 x (by rw [Finset.mem_range] at hx; omega)]
            rw [h2sum, h2 st.minusExp le_rfl]; ring
          · dsimp only
            have htr_proj : (traceRelMoves st.pastMoves).1 = (st.plusExp : ℤ) ∧
                (traceRelMoves st.pastMoves).2.1 = st.plusExp ∧
                (traceRelMoves st.pastMoves).2.2.1 = st.minusExp := by
              rw [htr_t']; exact ⟨rfl, rfl, rfl⟩
            rw [traceRelMoves_replicate_minus st.pastMoves htr_proj
              (st.plusExp + st.minusExp + 1) le_rfl]
            have hnotle : ¬ st.plusExp + st.minusExp + 1 ≤ st.plusExp + st.minusExp := by omega
            simp [hnotle]
      · -- Direct move
        cases hs : st.side
        · -- Direct move on `-` side
          rw [PhaseState.step_of_direct_minus alg Γ st hlt_t hdir hs]
          have hact : alg.toDecide (ExecState.localView Γ (st.toExecState Γ))
              (st.toExecState Γ).pastMoves = .stepMinus := by
            rw [(st.toExecState_fields Γ).2.2.2.1, ← PhaseState.toLocalView_eq, hfr_t, hs, hdir]
            rfl
          have hrun_next : ExecState.run alg.toDecide Γ (st.pastMoves.length + 1) =
              (PhaseState.mk st.plusExp (st.minusExp + 1) false
                (st.costSoFar + st.bVal Γ) (.minus :: st.pastMoves)).toExecState Γ := by
            rw [ExecState.run_succ, hrun_t,
              ExecState.step_of_stepMinus alg.toDecide Γ (st.toExecState_fields Γ).2.2.2.2 hact]
            have hf := st.toExecState_fields Γ
            have hf' := (PhaseState.mk st.plusExp (st.minusExp + 1) false
              (st.costSoFar + st.bVal Γ) (.minus :: st.pastMoves)).toExecState_fields Γ
            refine ExecState.ext ?_ ?_ ?_ ?_ ?_
            · rw [hf'.1, PhaseState.curVert_of_side_false _ _ rfl, hf.1,
                st.curVert_of_side_false Γ hs]; dsimp only; rw [fin_ofNat_succ]; abel
            · rw [hf'.2.1, hf.2.1]
            · rw [hf'.2.2.1, hf.2.1, hf.2.2.1, hf.1, st.curVert_of_side_false Γ hs]
              simp [hlt_t]
            · rw [hf'.2.2.2.1, hf.2.2.2.1]
            · rw [hf'.2.2.2.2, hf.2.2.2.2]
          refine ⟨by simpa using hrun_next, ?_, ?_, ?_⟩
          · intro j hj
            simp only [List.length_cons] at hj
            by_cases hltj : j ≤ st.pastMoves.length
            · exact hnhalt_t j hltj
            · have hjeq : j = st.pastMoves.length + 1 := by omega
              rw [hjeq, hrun_next]; exact (PhaseState.toExecState_fields Γ _).2.2.2.2
          · rw [ExecState.costOfMoves_cons_minus, hcost_t, hend_t,
              st.curVert_of_side_false Γ hs, st.bVal_eq_edgeWeight_directEdgeIdx Γ hlt_t,
              st.directEdgeIdx_of_side_false Γ hs]
            congr 1
            have heq_neg : Fin.ofNat Γ.numVertices (Γ.numVertices - 1 - st.minusExp) =
                -(Fin.ofNat Γ.numVertices st.minusExp + 1) := by
              have hsum' : (Γ.numVertices - 1 - st.minusExp) + (st.minusExp + 1) =
                  Γ.numVertices := by omega
              have hadd : Fin.ofNat Γ.numVertices (Γ.numVertices - 1 - st.minusExp) +
                  Fin.ofNat Γ.numVertices (st.minusExp + 1) = 0 := by
                apply Fin.ext
                change ((Γ.numVertices - 1 - st.minusExp) % Γ.numVertices +
                  (st.minusExp + 1) % Γ.numVertices) % Γ.numVertices = 0
                rw [← Nat.add_mod, hsum', Nat.mod_self]
              rw [fin_ofNat_succ] at hadd
              exact eq_neg_of_add_eq_zero_left hadd
            have hce : Γ.cycleEdge (Fin.ofNat Γ.numVertices (Γ.numVertices - 1 - st.minusExp)) =
                s(Γ.start - Fin.ofNat Γ.numVertices st.minusExp,
                  Γ.start - Fin.ofNat Γ.numVertices st.minusExp - 1) := by
              rw [Γ.cycleEdge_eq, heq_neg, Sym2.eq_swap]
              congr 1 <;> abel
            rw [Γ.edgeWeight_eq, hce]
          · dsimp only
            rw [traceRelMoves_cons_minus, htr_t]
            simp only [hs, Bool.false_eq_true, ↓reduceIte]
            have hltz : -(st.minusExp : ℤ) - 1 < -(st.minusExp : ℤ) := by omega
            simp only [hltz, ↓reduceIte, Nat.cast_add, Nat.cast_one]
            congr 1; omega
        · -- Direct move on `+` side
          rw [PhaseState.step_of_direct_plus alg Γ st hlt_t hdir hs]
          have hact : alg.toDecide (ExecState.localView Γ (st.toExecState Γ))
              (st.toExecState Γ).pastMoves = .stepPlus := by
            rw [(st.toExecState_fields Γ).2.2.2.1, ← PhaseState.toLocalView_eq, hfr_t, hs, hdir]
            rfl
          have hrun_next : ExecState.run alg.toDecide Γ (st.pastMoves.length + 1) =
              (PhaseState.mk (st.plusExp + 1) st.minusExp true
                (st.costSoFar + st.bVal Γ) (.plus :: st.pastMoves)).toExecState Γ := by
            rw [ExecState.run_succ, hrun_t,
              ExecState.step_of_stepPlus alg.toDecide Γ (st.toExecState_fields Γ).2.2.2.2 hact]
            have hf := st.toExecState_fields Γ
            have hf' := (PhaseState.mk (st.plusExp + 1) st.minusExp true
              (st.costSoFar + st.bVal Γ) (.plus :: st.pastMoves)).toExecState_fields Γ
            refine ExecState.ext ?_ ?_ ?_ ?_ ?_
            · rw [hf'.1, PhaseState.curVert_of_side_true _ _ rfl, hf.1,
                st.curVert_of_side_true Γ hs]; dsimp only; rw [fin_ofNat_succ]; abel
            · rw [hf'.2.1, hf.2.1, hf.2.2.1, hf.1, st.curVert_of_side_true Γ hs]
              simp [hlt_t]
            · rw [hf'.2.2.1, hf.2.2.1]
            · rw [hf'.2.2.2.1, hf.2.2.2.1]
            · rw [hf'.2.2.2.2, hf.2.2.2.2]
          refine ⟨by simpa using hrun_next, ?_, ?_, ?_⟩
          · intro j hj
            simp only [List.length_cons] at hj
            by_cases hltj : j ≤ st.pastMoves.length
            · exact hnhalt_t j hltj
            · have hjeq : j = st.pastMoves.length + 1 := by omega
              rw [hjeq, hrun_next]; exact (PhaseState.toExecState_fields Γ _).2.2.2.2
          · rw [ExecState.costOfMoves_cons_plus, hcost_t, hend_t,
              st.curVert_of_side_true Γ hs, st.bVal_eq_edgeWeight_directEdgeIdx Γ hlt_t,
              st.directEdgeIdx_of_side_true Γ hs, Γ.edgeWeight_eq, Γ.cycleEdge_eq]
          · dsimp only
            rw [traceRelMoves_cons_plus, htr_t]
            simp only [hs, ↓reduceIte]
            have hltz : (st.plusExp : ℤ) < (st.plusExp : ℤ) + 1 := by omega
            simp only [hltz, ↓reduceIte, Nat.cast_add, Nat.cast_one]

private theorem sum_take_allWeights (Γ : WeightedCycle) (k : ℕ) (hk : k ≤ Γ.numVertices) :
    (((List.range Γ.numVertices).map
      (fun m ↦ Γ.edgeWeight (Fin.ofNat Γ.numVertices m))).take k).sum =
      ∑ m ∈ Finset.range k, Γ.edgeWeight (Fin.ofNat Γ.numVertices m) := by
  rw [← List.map_take, List.take_range, Nat.min_eq_left hk]
  exact PhaseState.list_sum_map_range _ k

private theorem sum_drop_allWeights (Γ : WeightedCycle) (k : ℕ) (hk : k ≤ Γ.numVertices) :
    (((List.range Γ.numVertices).map
      (fun m ↦ Γ.edgeWeight (Fin.ofNat Γ.numVertices m))).drop k).sum =
      ∑ m ∈ Finset.Ico k Γ.numVertices, Γ.edgeWeight (Fin.ofNat Γ.numVertices m) := by
  set f : ℕ → ℝ := fun m ↦ Γ.edgeWeight (Fin.ofNat Γ.numVertices m)
  have h1 : (((List.range Γ.numVertices).map f).take k).sum +
      (((List.range Γ.numVertices).map f).drop k).sum =
      ((List.range Γ.numVertices).map f).sum := by
    rw [← List.sum_append, List.take_append_drop]
  rw [sum_take_allWeights Γ k hk, PhaseState.list_sum_map_range] at h1
  have h2 := Finset.sum_Ico_consecutive f (Nat.zero_le k) hk
  rw [Nat.Ico_zero_eq_range, Nat.Ico_zero_eq_range] at h2
  linarith

private theorem exec_return_phase (alg : BoundaryDetAlg) (Γ : WeightedCycle)
    (k0 : ℕ) (st : PhaseState Γ)
    (hall : st.plusExp + st.minusExp + 1 = Γ.numVertices)
    (hside : (st.side = true → 1 ≤ st.plusExp) ∧ (st.side = false → 1 ≤ st.minusExp))
    (hrun0 : ExecState.run alg.toDecide Γ k0 = st.toExecState Γ)
    (hcost0 : ExecState.costOfMoves Γ st.pastMoves = st.costSoFar) :
    ∃ (m : ℕ),
      (ExecState.run alg.toDecide Γ (k0 + m + 1)).halted = true ∧
      (∀ j ≤ m, (ExecState.run alg.toDecide Γ (k0 + j)).halted = false) ∧
      (ExecState.run alg.toDecide Γ (k0 + m + 1)).cur = Γ.start ∧
      Γ.numVertices ≤ (ExecState.run alg.toDecide Γ (k0 + m + 1)).plusExp +
        (ExecState.run alg.toDecide Γ (k0 + m + 1)).minusExp + 1 ∧
      ExecState.costOfMoves Γ (ExecState.run alg.toDecide Γ (k0 + m + 1)).pastMoves =
        st.costSoFar + min (st.aVal Γ) (st.dVal Γ) := by
  have hn := Γ.three_le
  set n := Γ.numVertices
  set c0 : ℕ := (st.curVert Γ - Γ.start).val
  have hc0_lt : c0 < n := (st.curVert Γ - Γ.start).isLt
  have hcur_eq : st.curVert Γ = Γ.start + Fin.ofNat n c0 := by
    dsimp only [c0]
    have hfv : Fin.ofNat n (st.curVert Γ - Γ.start).val = st.curVert Γ - Γ.start := by
      apply Fin.ext
      change (st.curVert Γ - Γ.start).val % n = (st.curVert Γ - Γ.start).val
      exact Nat.mod_eq_of_lt (st.curVert Γ - Γ.start).isLt
    rw [hfv]; abel
  set f : ℕ → ℝ := fun m ↦ Γ.edgeWeight (Fin.ofNat n m)
  set allW := (List.range n).map f
  have htake_drop :
      min (allW.take c0).sum (allW.drop c0).sum = min (st.aVal Γ) (st.dVal Γ) := by
    rw [sum_take_allWeights Γ c0 (le_of_lt hc0_lt), sum_drop_allWeights Γ c0 (le_of_lt hc0_lt)]
    have hsum_ad := st.aVal_add_dVal_of_allVisited Γ hall
    have htot := PhaseState.totalWeight_eq_sum_range_edgeWeight Γ
    have hpart := Finset.sum_Ico_consecutive f (Nat.zero_le c0) (le_of_lt hc0_lt)
    rw [Nat.Ico_zero_eq_range, Nat.Ico_zero_eq_range] at hpart
    cases hs : st.side
    · have hlpos : 1 ≤ st.minusExp := hside.2 hs
      have hc0_eq : c0 = n - st.minusExp := by
        dsimp only [c0]
        rw [st.curVert_of_side_false Γ hs, sub_sub_cancel_left]
        exact PhaseState.fin_val_neg_ofNat (by omega) (by omega)
      have ha_eq : st.aVal Γ = ∑ m ∈ Finset.Ico c0 n, f m := by
        rw [st.aVal_of_side_false Γ hs, hc0_eq]
        exact PhaseState.sum_range_reverse_edgeWeight Γ (by omega)
      have hd_eq : st.dVal Γ = ∑ m ∈ Finset.range c0, f m := by linarith
      rw [ha_eq, hd_eq, min_comm]
    · have hc0_eq : c0 = st.plusExp := by
        dsimp only [c0]
        rw [st.curVert_of_side_true Γ hs, add_sub_cancel_left]
        change st.plusExp % n = st.plusExp
        exact Nat.mod_eq_of_lt (by omega)
      have ha_eq : st.aVal Γ = ∑ m ∈ Finset.range c0, f m := by
        rw [st.aVal_of_side_true Γ hs, hc0_eq]
      have hd_eq : st.dVal Γ = ∑ m ∈ Finset.Ico c0 n, f m := by linarith
      rw [ha_eq, hd_eq]
  have hend0 : ExecState.endVert Γ st.pastMoves = st.curVert Γ := by
    have h := ExecState.cur_eq_endVert_run alg.toDecide Γ k0
    rw [hrun0, (st.toExecState_fields Γ).1, (st.toExecState_fields Γ).2.2.2.1] at h
    exact h.symm
  have hnotlt : ¬ st.plusExp + st.minusExp + 1 < n := by omega
  by_cases hle : (allW.take c0).sum ≤ (allW.drop c0).sum
  · have hwalk : ∀ j : ℕ, j ≤ c0 →
        ExecState.run alg.toDecide Γ (k0 + j) =
          ExecState.mk (Γ.start + Fin.ofNat n (c0 - j)) st.plusExp st.minusExp
            (List.replicate j Dir.minus ++ st.pastMoves) false := by
      intro j hj
      induction j with
      | zero =>
        simp only [Nat.add_zero, Nat.sub_zero, List.replicate_zero, List.nil_append, hrun0]
        have hf := st.toExecState_fields Γ
        refine ExecState.ext ?_ hf.2.1 hf.2.2.1 hf.2.2.2.1 hf.2.2.2.2
        rw [hf.1, hcur_eq]
      | succ j ih =>
        have ih' := ih (by omega)
        rw [← Nat.add_assoc, ExecState.run_succ, ih']
        have hidx_pos : c0 - j ≠ 0 := by omega
        have hsub_val : (Γ.start + Fin.ofNat n (c0 - j) - Γ.start).val = c0 - j := by
          rw [add_sub_cancel_left]
          change (c0 - j) % n = c0 - j
          exact Nat.mod_eq_of_lt (by omega)
        have hle_j : (allW.take (c0 - j)).sum ≤ (allW.drop (c0 - j)).sum := by
          rw [sum_take_allWeights Γ (c0 - j) (by omega), sum_drop_allWeights Γ (c0 - j) (by omega)]
          rw [sum_take_allWeights Γ c0 (le_of_lt hc0_lt),
            sum_drop_allWeights Γ c0 (le_of_lt hc0_lt)] at hle
          have htake_mono : ∑ m ∈ Finset.range (c0 - j), f m ≤ ∑ m ∈ Finset.range c0, f m :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
              (fun _ _ _ ↦ Γ.edgeWeight_nonneg _)
          have hdrop_mono : ∑ m ∈ Finset.Ico c0 n, f m ≤ ∑ m ∈ Finset.Ico (c0 - j) n, f m :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_left (by omega))
              (fun _ _ _ ↦ Γ.edgeWeight_nonneg _)
          linarith
        set cur_j : ExecState Γ := ExecState.mk (Γ.start + Fin.ofNat n (c0 - j)) st.plusExp
          st.minusExp (List.replicate j Dir.minus ++ st.pastMoves) false
        have hact : alg.toDecide (ExecState.localView Γ cur_j) cur_j.pastMoves = .stepMinus := by
          rw [ExecState.localView_of_not_lt Γ cur_j hnotlt]
          dsimp only [cur_j]
          rw [hsub_val]
          unfold toDecide
          simp only [hidx_pos, ↓reduceIte]
          change (if (allW.take (c0 - j)).sum ≤ (allW.drop (c0 - j)).sum
            then Action.stepMinus else Action.stepPlus) = Action.stepMinus
          simp only [hle_j, ↓reduceIte]
        rw [ExecState.step_of_stepMinus alg.toDecide Γ rfl hact]
        dsimp only [cur_j]
        have hcond : ¬ (st.plusExp + st.minusExp + 1 < Γ.numVertices ∧
            Γ.start + Fin.ofNat n (c0 - j) = Γ.start - Fin.ofNat Γ.numVertices st.minusExp) := by
          intro h; exact hnotlt h.1
        simp only [hcond, ↓reduceIte, List.replicate_succ, List.cons_append]
        congr 1
        have hcm : c0 - j = (c0 - (j + 1)) + 1 := by omega
        rw [hcm, fin_ofNat_succ]; abel
    have hstop_step : ExecState.run alg.toDecide Γ (k0 + c0 + 1) =
        ExecState.mk Γ.start st.plusExp st.minusExp
          (List.replicate c0 Dir.minus ++ st.pastMoves) true := by
      rw [ExecState.run_succ, hwalk c0 le_rfl]
      set cur_end : ExecState Γ := ExecState.mk (Γ.start + Fin.ofNat n (c0 - c0)) st.plusExp
        st.minusExp (List.replicate c0 Dir.minus ++ st.pastMoves) false
      have hcur0 : cur_end.cur = Γ.start := by dsimp only [cur_end]; simp
      have hact : alg.toDecide (ExecState.localView Γ cur_end) cur_end.pastMoves = .stop := by
        rw [ExecState.localView_of_not_lt Γ cur_end hnotlt, hcur0, sub_self, Fin.val_zero]
        rfl
      rw [ExecState.step_of_stop alg.toDecide Γ rfl hact]
      ext <;> simp [cur_end]
    refine ⟨c0, by rw [hstop_step], fun j hj ↦ by rw [hwalk j hj],
      by rw [hstop_step], by rw [hstop_step]; dsimp only; omega, ?_⟩
    rw [hstop_step]
    dsimp only
    rw [costOfMoves_replicate_minus Γ st.pastMoves (st.curVert Γ) hend0 c0, hcost0,
      ← htake_drop, min_eq_left hle, sum_take_allWeights Γ c0 (le_of_lt hc0_lt)]
    congr 1
    refine Finset.sum_bij (fun j _ ↦ c0 - 1 - j) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_range] at hj ⊢; omega
    · intro j1 hj1 j2 hj2 heq; rw [Finset.mem_range] at hj1 hj2; omega
    · intro m hm; rw [Finset.mem_range] at hm
      exact ⟨c0 - 1 - m, Finset.mem_range.mpr (by omega), by omega⟩
    · intro j hj
      rw [Finset.mem_range] at hj
      congr 1
      rw [hcur_eq, add_sub_cancel_left]
      have hnum : (c0 - 1 - j) + (j + 1) = c0 := by omega
      have heq : Fin.ofNat n (c0 - 1 - j) + Fin.ofNat n (j + 1) = Fin.ofNat n c0 := by
        rw [← fin_ofNat_add, hnum]
      exact (eq_sub_of_add_eq heq).symm
  · have hgt : (allW.drop c0).sum < (allW.take c0).sum := lt_of_not_ge hle
    have hc0_pos : 0 < c0 := by
      by_contra h0
      have hc00 : c0 = 0 := by omega
      rw [hc00] at hgt
      have hnonneg : 0 ≤ (allW.drop 0).sum := by
        rw [sum_drop_allWeights Γ 0 (Nat.zero_le _)]
        exact Finset.sum_nonneg fun _ _ ↦ Γ.edgeWeight_nonneg _
      simp only [List.drop_zero] at hnonneg
      simp at hgt
      linarith
    have hwalk : ∀ j : ℕ, j ≤ n - c0 →
        ExecState.run alg.toDecide Γ (k0 + j) =
          ExecState.mk (Γ.start + Fin.ofNat n (c0 + j)) st.plusExp st.minusExp
            (List.replicate j Dir.plus ++ st.pastMoves) false := by
      intro j hj
      induction j with
      | zero =>
        simp only [Nat.add_zero, List.replicate_zero, List.nil_append, hrun0]
        have hf := st.toExecState_fields Γ
        refine ExecState.ext ?_ hf.2.1 hf.2.2.1 hf.2.2.2.1 hf.2.2.2.2
        rw [hf.1, hcur_eq]
      | succ j ih =>
        have ih' := ih (by omega)
        rw [← Nat.add_assoc, ExecState.run_succ, ih']
        have hidx_pos : c0 + j ≠ 0 := by omega
        have hsub_val : (Γ.start + Fin.ofNat n (c0 + j) - Γ.start).val = c0 + j := by
          rw [add_sub_cancel_left]
          change (c0 + j) % n = c0 + j
          exact Nat.mod_eq_of_lt (by omega)
        have hgt_j : ¬ (allW.take (c0 + j)).sum ≤ (allW.drop (c0 + j)).sum := by
          rw [sum_take_allWeights Γ (c0 + j) (by omega), sum_drop_allWeights Γ (c0 + j) (by omega)]
          rw [sum_take_allWeights Γ c0 (le_of_lt hc0_lt),
            sum_drop_allWeights Γ c0 (le_of_lt hc0_lt)] at hgt
          have htake_mono : ∑ m ∈ Finset.range c0, f m ≤ ∑ m ∈ Finset.range (c0 + j), f m :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
              (fun _ _ _ ↦ Γ.edgeWeight_nonneg _)
          have hdrop_mono : ∑ m ∈ Finset.Ico (c0 + j) n, f m ≤ ∑ m ∈ Finset.Ico c0 n, f m :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_left (by omega))
              (fun _ _ _ ↦ Γ.edgeWeight_nonneg _)
          linarith
        set cur_j : ExecState Γ := ExecState.mk (Γ.start + Fin.ofNat n (c0 + j)) st.plusExp
          st.minusExp (List.replicate j Dir.plus ++ st.pastMoves) false
        have hact : alg.toDecide (ExecState.localView Γ cur_j) cur_j.pastMoves = .stepPlus := by
          rw [ExecState.localView_of_not_lt Γ cur_j hnotlt]
          dsimp only [cur_j]
          rw [hsub_val]
          unfold toDecide
          simp only [hidx_pos, ↓reduceIte]
          change (if (allW.take (c0 + j)).sum ≤ (allW.drop (c0 + j)).sum
            then Action.stepMinus else Action.stepPlus) = Action.stepPlus
          simp only [hgt_j, ↓reduceIte]
        rw [ExecState.step_of_stepPlus alg.toDecide Γ rfl hact]
        dsimp only [cur_j]
        have hcond : ¬ (st.plusExp + st.minusExp + 1 < Γ.numVertices ∧
            Γ.start + Fin.ofNat n (c0 + j) = Γ.start + Fin.ofNat Γ.numVertices st.plusExp) := by
          intro h; exact hnotlt h.1
        simp only [hcond, ↓reduceIte, List.replicate_succ, List.cons_append]
        congr 1
        rw [← Nat.add_assoc, fin_ofNat_succ]; abel
    have hwrap : Fin.ofNat n (c0 + (n - c0)) = 0 := by
      have : c0 + (n - c0) = n := by omega
      rw [this]; apply Fin.ext; change n % n = 0 % n; simp
    have hstop_step : ExecState.run alg.toDecide Γ (k0 + (n - c0) + 1) =
        ExecState.mk Γ.start st.plusExp st.minusExp
          (List.replicate (n - c0) Dir.plus ++ st.pastMoves) true := by
      rw [ExecState.run_succ, hwalk (n - c0) le_rfl]
      set cur_end : ExecState Γ := ExecState.mk (Γ.start + Fin.ofNat n (c0 + (n - c0))) st.plusExp
        st.minusExp (List.replicate (n - c0) Dir.plus ++ st.pastMoves) false
      have hcur0 : cur_end.cur = Γ.start := by dsimp only [cur_end]; rw [hwrap, add_zero]
      have hact : alg.toDecide (ExecState.localView Γ cur_end) cur_end.pastMoves = .stop := by
        rw [ExecState.localView_of_not_lt Γ cur_end hnotlt, hcur0, sub_self, Fin.val_zero]
        rfl
      rw [ExecState.step_of_stop alg.toDecide Γ rfl hact]
      refine ExecState.ext hcur0 rfl rfl rfl rfl
    refine ⟨n - c0, by rw [hstop_step], fun j hj ↦ by rw [hwalk j hj],
      by rw [hstop_step], by rw [hstop_step]; dsimp only; omega, ?_⟩
    rw [hstop_step]
    dsimp only
    rw [costOfMoves_replicate_plus Γ st.pastMoves (st.curVert Γ) hend0 (n - c0), hcost0,
      ← htake_drop, min_eq_right (le_of_lt hgt), sum_drop_allWeights Γ c0 (le_of_lt hc0_lt)]
    congr 1
    refine Finset.sum_bij (fun j _ ↦ c0 + j) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Ico]; omega
    · intro j1 _ j2 _ heq; omega
    · intro m hm; rw [Finset.mem_Ico] at hm
      exact ⟨m - c0, Finset.mem_range.mpr (by omega), by omega⟩
    · intro j _
      congr 1
      rw [hcur_eq, add_sub_cancel_left, ← fin_ofNat_add]

/-- Canonical embedding of a boundary-edge algorithm into the general vertex-by-vertex online
exploration model `DetCycleAlg`. -/
noncomputable def toDetCycleAlg (alg : BoundaryDetAlg) : DetCycleAlg where
  decide := alg.toDecide
  terminates := by
    intro Γ
    have hn := Γ.three_le
    obtain ⟨hrun, _, hcost, _⟩ := phase_bridge alg Γ (Γ.numVertices - 1) (by omega) le_rfl
    have hsum := PhaseState.run_sum_eq alg Γ (t := Γ.numVertices - 1) (by omega) le_rfl
    have hside := (PhaseState.run_invariants alg Γ (Γ.numVertices - 1)).2
    obtain ⟨m, hhalt, _, _, _, _⟩ := exec_return_phase alg Γ _
      (PhaseState.run alg Γ (Γ.numVertices - 1)) (by omega) hside hrun hcost
    exact ⟨_, hhalt⟩
  valid_halt := by
    intro Γ k hk
    have hn := Γ.three_le
    obtain ⟨hrun, hnhalt, hcost, _⟩ := phase_bridge alg Γ (Γ.numVertices - 1) (by omega) le_rfl
    have hsum := PhaseState.run_sum_eq alg Γ (t := Γ.numVertices - 1) (by omega) le_rfl
    have hside := (PhaseState.run_invariants alg Γ (Γ.numVertices - 1)).2
    obtain ⟨m, hhalt, hnhalt_ret, hcur, hall, _⟩ := exec_return_phase alg Γ _
      (PhaseState.run alg Γ (Γ.numVertices - 1)) (by omega) hside hrun hcost
    set k0 := (PhaseState.run alg Γ (Γ.numVertices - 1)).pastMoves.length
    have hk_ge : k0 + m + 1 ≤ k := by
      by_contra hlt
      by_cases hle0 : k ≤ k0
      · have := hnhalt k hle0; simp [hk] at this
      · have := hnhalt_ret (k - k0) (by omega)
        have hadd : k0 + (k - k0) = k := by omega
        rw [hadd] at this
        simp [hk] at this
    have heq := ExecState.run_eq_of_halted alg.toDecide Γ hhalt (k - (k0 + m + 1))
    have hadd : k0 + m + 1 + (k - (k0 + m + 1)) = k := by omega
    rw [hadd] at heq
    rw [heq]
    exact ⟨hall, hcur⟩

/-- Exact cost equivalence: the `SimpleGraph.Walk` cost of `alg.toDetCycleAlg` equals its
phase-by-phase cost `PhaseState.phaseCost alg Γ`. -/
theorem cost_toDetCycleAlg (alg : BoundaryDetAlg) (Γ : WeightedCycle) :
    alg.toDetCycleAlg.cost Γ = PhaseState.phaseCost alg Γ := by
  have hn := Γ.three_le
  obtain ⟨hrun, hnhalt, hcost, _⟩ := phase_bridge alg Γ (Γ.numVertices - 1) (by omega) le_rfl
  have hsum := PhaseState.run_sum_eq alg Γ (t := Γ.numVertices - 1) (by omega) le_rfl
  have hside := (PhaseState.run_invariants alg Γ (Γ.numVertices - 1)).2
  obtain ⟨m, hhalt, hnhalt_ret, _, _, hfinal_cost⟩ := exec_return_phase alg Γ _
    (PhaseState.run alg Γ (Γ.numVertices - 1)) (by omega) hside hrun hcost
  set k0 := (PhaseState.run alg Γ (Γ.numVertices - 1)).pastMoves.length
  have hstop : alg.toDetCycleAlg.stopTime Γ = k0 + m + 1 := by
    rw [DetCycleAlg.stopTime_eq_iff]
    refine ⟨hhalt, fun j hj ↦ ?_⟩
    by_cases hle0 : j ≤ k0
    · exact hnhalt j hle0
    · have := hnhalt_ret (j - k0) (by omega)
      have hadd : k0 + (j - k0) = j := by omega
      rw [hadd] at this
      exact this
  rw [DetCycleAlg.cost_eq_costOfMoves, DetCycleAlg.finalState_eq, hstop, PhaseState.phaseCost_eq]
  exact hfinal_cost

/-- A forward-greedy `BoundaryDetAlg` embeds as a forward-greedy `DetCycleAlg`. -/
theorem isForwardGreedy_toDetCycleAlg {alg : BoundaryDetAlg} (hfg : alg.IsForwardGreedy) :
    alg.toDetCycleAlg.IsForwardGreedy := by
  rw [DetCycleAlg.isForwardGreedy_iff]
  rw [BoundaryDetAlg.isForwardGreedy_iff, BoundaryDetAlg.movesDirectBelow_iff] at hfg
  intro plusW minusW plusB minusB sameEnd relPos pastMoves hfresh hpW hmW hpB hmB
  constructor
  · intro hrel hlen hle
    have hne : plusW.isEmpty = false := by
      cases plusW with
      | nil => simp at hlen
      | cons _ _ => rfl
    have hnonneg : (0 : ℤ) ≤ relPos := by omega
    have hmv : alg.moveDirect
        (LocalView.exploring plusW minusW plusB minusB sameEnd relPos) pastMoves = true := by
      apply hfg
      · simp only [LocalView.aVal_exploring, hnonneg, ↓reduceIte]; exact hpW
      · simp only [LocalView.bVal_exploring, hnonneg, ↓reduceIte]; exact hpB
      · simp only [LocalView.dVal_exploring, hnonneg, ↓reduceIte]; exact add_nonneg hmW hmB
      · simp only [LocalView.aVal_exploring, LocalView.bVal_exploring, LocalView.dVal_exploring,
          hnonneg, ↓reduceIte, one_mul]
        exact hle
    change alg.toDecide (LocalView.exploring plusW minusW plusB minusB sameEnd relPos) pastMoves =
      .stepPlus
    unfold toDecide
    simp [hne, hfresh, hnonneg, hmv]
  · intro hrel hlen hle
    have hne : minusW.isEmpty = false := by
      cases minusW with
      | nil => simp at hlen
      | cons _ _ => rfl
    have hneg : ¬ (0 : ℤ) ≤ relPos := by omega
    have hmv : alg.moveDirect
        (LocalView.exploring plusW minusW plusB minusB sameEnd relPos) pastMoves = true := by
      apply hfg
      · simp only [LocalView.aVal_exploring, hneg, ↓reduceIte]; exact hmW
      · simp only [LocalView.bVal_exploring, hneg, ↓reduceIte]; exact hmB
      · simp only [LocalView.dVal_exploring, hneg, ↓reduceIte]; exact add_nonneg hpW hpB
      · simp only [LocalView.aVal_exploring, LocalView.bVal_exploring, LocalView.dVal_exploring,
          hneg, ↓reduceIte, one_mul]
        exact hle
    change alg.toDecide (LocalView.exploring plusW minusW plusB minusB sameEnd relPos) pastMoves =
      .stepMinus
    unfold toDecide
    simp [hne, hfresh, hneg, hmv]

end BoundaryDetAlg

namespace BoundaryRandAlg

private local instance instMeasurableSpaceExecState (Γ : WeightedCycle) :
    MeasurableSpace (ExecState Γ) := ⊤

private theorem finite_range_and_measurable_run (alg : BoundaryRandAlg.{u}) (Γ : WeightedCycle)
    (k : ℕ) :
    (Set.range (fun ω ↦ ExecState.run (alg.det ω).toDecide Γ k)).Finite ∧
    @Measurable alg.Ω (ExecState Γ) alg.instMeasurableSpace (instMeasurableSpaceExecState Γ)
      (fun ω ↦ ExecState.run (alg.det ω).toDecide Γ k) ∧
    @Measurable alg.Ω Action alg.instMeasurableSpace _
      (fun ω ↦ ((alg.det ω).toDetCycleAlg).actionAt Γ k) := by
  let _ := alg.instMeasurableSpace
  have hact_of_st : ∀ st : ExecState Γ,
      Measurable (fun ω ↦ if st.halted then Action.stop
        else (alg.det ω).toDecide (ExecState.localView Γ st) st.pastMoves) := by
    intro st
    cases hh : st.halted
    · simp only [Bool.false_eq_true, ↓reduceIte]
      unfold BoundaryDetAlg.toDecide
      cases hview : ExecState.localView Γ st with
      | explored allW curIdx => exact measurable_const
      | exploring plusW minusW plusB minusB sameEnd relPos =>
        dsimp only
        split_ifs
        · exact Measurable.comp
            (g := fun b : Bool ↦ if b then Action.stepPlus else Action.stepMinus)
            (fun _ _ ↦ trivial) (alg.measurable_firstDir plusB minusB)
        · exact Measurable.comp
            (g := fun b : Bool ↦ if b then Action.stepPlus else Action.stepMinus)
            (fun _ _ ↦ trivial) (alg.measurable_moveDirect
              (LocalView.exploring plusW minusW plusB minusB sameEnd relPos) st.pastMoves)
        · exact Measurable.comp
            (g := fun b : Bool ↦ if b then Action.stepMinus else Action.stepPlus)
            (fun _ _ ↦ trivial) (alg.measurable_moveDirect
              (LocalView.exploring plusW minusW plusB minusB sameEnd relPos) st.pastMoves)
        · exact measurable_const
    · simp only [↓reduceIte]; exact measurable_const
  have hstep_meas : ∀ (r : alg.Ω → ExecState Γ),
      (Set.range r).Finite →
      @Measurable alg.Ω (ExecState Γ) alg.instMeasurableSpace (instMeasurableSpaceExecState Γ) r →
      Measurable (fun ω ↦ if (r ω).halted then Action.stop
        else (alg.det ω).toDecide (ExecState.localView Γ (r ω)) (r ω).pastMoves) := by
    intro r hfin hm s _
    have hdecomp :
        (fun ω ↦ if (r ω).halted then Action.stop
          else (alg.det ω).toDecide (ExecState.localView Γ (r ω)) (r ω).pastMoves) ⁻¹' s =
        ⋃ st ∈ Set.range r, ({ ω | r ω = st } ∩
          { ω | (if st.halted then Action.stop
            else (alg.det ω).toDecide (ExecState.localView Γ st) st.pastMoves) ∈ s }) := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq,
        Set.mem_range]
      constructor
      · intro h; exact ⟨r ω, ⟨ω, rfl⟩, rfl, h⟩
      · rintro ⟨st, _, rfl, h⟩; exact h
    rw [hdecomp]
    refine MeasurableSet.biUnion hfin.countable fun st _ ↦ MeasurableSet.inter ?_ ?_
    · exact hm (t := { st }) trivial
    · exact (hact_of_st st) trivial
  have hact_eq : ∀ j : ℕ,
      (fun ω ↦ ((alg.det ω).toDetCycleAlg).actionAt Γ j) =
        fun ω ↦ if (ExecState.run (alg.det ω).toDecide Γ j).halted then Action.stop
          else (alg.det ω).toDecide
            (ExecState.localView Γ (ExecState.run (alg.det ω).toDecide Γ j))
            (ExecState.run (alg.det ω).toDecide Γ j).pastMoves := by
    intro j; funext ω
    exact DetCycleAlg.actionAt_eq (alg.det ω).toDetCycleAlg Γ j
  induction k with
  | zero =>
    have hrun0 : (fun ω : alg.Ω ↦ ExecState.run (alg.det ω).toDecide Γ 0) =
        fun _ ↦ ExecState.init Γ := by funext ω; exact ExecState.run_zero _ Γ
    have hfin : (Set.range (fun ω : alg.Ω ↦ ExecState.run (alg.det ω).toDecide Γ 0)).Finite := by
      rw [hrun0]
      exact (Set.finite_singleton (ExecState.init Γ)).subset (by rintro _ ⟨_, rfl⟩; rfl)
    have hm : @Measurable alg.Ω (ExecState Γ) alg.instMeasurableSpace
        (instMeasurableSpaceExecState Γ)
        (fun ω ↦ ExecState.run (alg.det ω).toDecide Γ 0) := by
      rw [hrun0]; exact measurable_const
    rw [hact_eq 0]
    exact ⟨hfin, hm, hstep_meas _ hfin hm⟩
  | succ k ih =>
    obtain ⟨hfin_k, hm_k, hact_k⟩ := ih
    let stepOfAct : ExecState Γ → Action → ExecState Γ := fun st act ↦
      if st.halted then st
      else
        let n := Γ.numVertices
        match act with
        | .stop => { st with halted := true }
        | .stepPlus =>
          let cur' := st.cur + 1
          let r' :=
            if st.plusExp + st.minusExp + 1 < n ∧ st.cur = Γ.start + Fin.ofNat n st.plusExp
            then st.plusExp + 1 else st.plusExp
          { st with cur := cur', plusExp := r', pastMoves := Dir.plus :: st.pastMoves }
        | .stepMinus =>
          let cur' := st.cur - 1
          let l' :=
            if st.plusExp + st.minusExp + 1 < n ∧ st.cur = Γ.start - Fin.ofNat n st.minusExp
            then st.minusExp + 1 else st.minusExp
          { st with cur := cur', minusExp := l', pastMoves := Dir.minus :: st.pastMoves }
    have hfun : (fun ω ↦ ExecState.run (alg.det ω).toDecide Γ (k + 1)) =
        fun ω ↦ stepOfAct (ExecState.run (alg.det ω).toDecide Γ k)
          (((alg.det ω).toDetCycleAlg).actionAt Γ k) := by
      funext ω
      rw [ExecState.run_succ, DetCycleAlg.actionAt_eq]
      change ExecState.step (alg.det ω).toDecide Γ (ExecState.run (alg.det ω).toDecide Γ k) =
        stepOfAct (ExecState.run (alg.det ω).toDecide Γ k)
          (if (ExecState.run (alg.det ω).toDecide Γ k).halted then Action.stop
            else (alg.det ω).toDecide
              (ExecState.localView Γ (ExecState.run (alg.det ω).toDecide Γ k))
              (ExecState.run (alg.det ω).toDecide Γ k).pastMoves)
      set st := ExecState.run (alg.det ω).toDecide Γ k
      cases hh : st.halted
      · simp only [hh, Bool.false_eq_true, ↓reduceIte, stepOfAct]
        cases hdec : (alg.det ω).toDecide (ExecState.localView Γ st) st.pastMoves
        · simpa [hh] using ExecState.step_of_stepPlus (alg.det ω).toDecide Γ hh hdec
        · simpa [hh] using ExecState.step_of_stepMinus (alg.det ω).toDecide Γ hh hdec
        · exact ExecState.step_of_stop (alg.det ω).toDecide Γ hh hdec
      · rw [ExecState.step_of_halted (alg.det ω).toDecide Γ hh]
        simp [stepOfAct, hh]
    have hfin_next : (Set.range (fun ω ↦ ExecState.run (alg.det ω).toDecide Γ (k + 1))).Finite := by
      rw [hfun]
      have hsub : Set.range (fun ω ↦ stepOfAct (ExecState.run (alg.det ω).toDecide Γ k)
          (((alg.det ω).toDetCycleAlg).actionAt Γ k)) ⊆
          (fun p : ExecState Γ × Action ↦ stepOfAct p.1 p.2) ''
            (Set.range (fun ω ↦ ExecState.run (alg.det ω).toDecide Γ k) ×ˢ
              ({Action.stepPlus, Action.stepMinus, Action.stop} : Set Action)) := by
        rintro _ ⟨ω, rfl⟩
        refine ⟨(ExecState.run (alg.det ω).toDecide Γ k,
          ((alg.det ω).toDetCycleAlg).actionAt Γ k), ⟨⟨ω, rfl⟩, ?_⟩, rfl⟩
        cases ((alg.det ω).toDetCycleAlg).actionAt Γ k <;> simp
      refine ((hfin_k.prod ?_).image _).subset hsub
      exact (Set.finite_singleton _).union ((Set.finite_singleton _).union (Set.finite_singleton _))
    have hm_next : @Measurable alg.Ω (ExecState Γ) alg.instMeasurableSpace
        (instMeasurableSpaceExecState Γ)
        (fun ω ↦ ExecState.run (alg.det ω).toDecide Γ (k + 1)) := by
      rw [hfun]
      have hpair : @Measurable alg.Ω (ExecState Γ × Action) alg.instMeasurableSpace
          (@Prod.instMeasurableSpace _ _ (instMeasurableSpaceExecState Γ) _)
          (fun ω ↦ (ExecState.run (alg.det ω).toDecide Γ k,
            ((alg.det ω).toDetCycleAlg).actionAt Γ k)) :=
        hm_k.prodMk hact_k
      have hdisc : @Measurable (ExecState Γ × Action) (ExecState Γ)
          (@Prod.instMeasurableSpace _ _ (instMeasurableSpaceExecState Γ) _)
          (instMeasurableSpaceExecState Γ)
          (fun p ↦ stepOfAct p.1 p.2) := by
        intro s _
        have hdecomp : (fun p : ExecState Γ × Action ↦ stepOfAct p.1 p.2) ⁻¹' s =
            ({ st : ExecState Γ | stepOfAct st .stepPlus ∈ s } ×ˢ
              ({Action.stepPlus} : Set Action)) ∪
            ({ st : ExecState Γ | stepOfAct st .stepMinus ∈ s } ×ˢ
              ({Action.stepMinus} : Set Action)) ∪
            ({ st : ExecState Γ | stepOfAct st .stop ∈ s } ×ˢ
              ({Action.stop} : Set Action)) := by
          ext ⟨st, a⟩
          cases a <;> simp
        rw [hdecomp]
        refine MeasurableSet.union (MeasurableSet.union ?_ ?_) ?_
        · exact @MeasurableSet.prod _ _ (instMeasurableSpaceExecState Γ) _ _ _ trivial trivial
        · exact @MeasurableSet.prod _ _ (instMeasurableSpaceExecState Γ) _ _ _ trivial trivial
        · exact @MeasurableSet.prod _ _ (instMeasurableSpaceExecState Γ) _ _ _ trivial trivial
      exact hdisc.comp hpair
    rw [hact_eq (k + 1)]
    exact ⟨hfin_next, hm_next, hstep_meas _ hfin_next hm_next⟩

/-- Canonical embedding of a `BoundaryRandAlg` into `RandCycleAlg`. -/
noncomputable def toRandCycleAlg (alg : BoundaryRandAlg.{u}) : RandCycleAlg.{u} where
  Ω := alg.Ω
  instMeasurableSpace := alg.instMeasurableSpace
  measure := alg.measure
  instIsProbabilityMeasure := alg.instIsProbabilityMeasure
  det := fun ω ↦ (alg.det ω).toDetCycleAlg
  measurable_step := fun Γ k ↦ (alg.finite_range_and_measurable_run Γ k).2.2

/-- Exact expected cost equivalence between `toRandCycleAlg` and `PhaseState.phaseCost`. -/
theorem expectedCost_toRandCycleAlg (alg : BoundaryRandAlg.{u}) (Γ : WeightedCycle) :
    alg.toRandCycleAlg.expectedCost Γ =
      ∫⁻ ω, ENNReal.ofReal (PhaseState.phaseCost (alg.det ω) Γ) ∂alg.measure := by
  rw [RandCycleAlg.expectedCost_eq_lintegral]
  dsimp only [toRandCycleAlg]
  congr 1
  funext ω
  rw [(alg.det ω).cost_toDetCycleAlg Γ]

/-- Forward-greedy `BoundaryRandAlg` embeds as a forward-greedy `RandCycleAlg`. -/
theorem isForwardGreedy_toRandCycleAlg {alg : BoundaryRandAlg.{u}} (hfg : alg.IsForwardGreedy) :
    alg.toRandCycleAlg.IsForwardGreedy := by
  rw [RandCycleAlg.isForwardGreedy_iff]
  rw [BoundaryRandAlg.isForwardGreedy_iff] at hfg
  exact fun ω ↦ (alg.det ω).isForwardGreedy_toDetCycleAlg (hfg ω)

end BoundaryRandAlg

/-- `HeavyTest` viewed as a general deterministic cycle exploration algorithm `DetCycleAlg`. -/
noncomputable def heavyTestAlg : DetCycleAlg :=
  heavyTest.toDetCycleAlg

/-- Characterization of `heavyTestAlg` as `heavyTest.toDetCycleAlg`. -/
theorem heavyTestAlg_eq : heavyTestAlg = heavyTest.toDetCycleAlg := by rfl

/-- `RandHeavyTest_α` viewed as a general randomized cycle exploration algorithm `RandCycleAlg`. -/
noncomputable def randHeavyTestAlg (α : ℝ) : RandCycleAlg.{0} :=
  (randHeavyTest α).toRandCycleAlg

/-- Characterization of `randHeavyTestAlg` as `(randHeavyTest α).toRandCycleAlg`. -/
theorem randHeavyTestAlg_eq (α : ℝ) :
    randHeavyTestAlg α = (randHeavyTest α).toRandCycleAlg := by rfl

/-- `RandHeavyTest_α` viewed as a `RandCycleAlg` is forward-greedy for every `α > 0`. -/
theorem randHeavyTestAlg_isForwardGreedy (α : ℝ) (hα : 0 < α) :
    (randHeavyTestAlg α).IsForwardGreedy :=
  BoundaryRandAlg.isForwardGreedy_toRandCycleAlg (randHeavyTest_isForwardGreedy α hα)

end Papers.arxiv_2607_11203
