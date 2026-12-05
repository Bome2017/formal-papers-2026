module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peyman Afshani, Rezaul Chowdhury, Inge Li
   Gørtz, Mayank Goswami, Francesco Silvestri, Mariafiore Tognon, "How many users have been here
   for a long time? Efficient solutions for counting long aggregated visits", arXiv:2601.09489,
   https://arxiv.org/abs/2601.09489. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2601_09489.CellProbePrimitives
public import Papers.arxiv_2601_09489.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4.4.1: Tabulation Upper Bound for Geometric-CLAV (`thm:tabulation`)

This module formalizes Section 4.4.1 (`sec:geomtabulation`, `main.tex:862-876`) of
`arXiv:2601.09489` using genuine, instance-independent `StaticCellProbeScheme` constructions on
`Cslib.CellProbe` unconditionally under standard Lean axioms:

## Main definitions
- `intHyperrect`, `rankHyperrect`: closed axis-aligned hyperrectangles specified by `w`-bit integer
  coordinates or rank-space coordinates `Fin m × Fin m`.
- `rectIdxEquiv`: canonical bijection `(Fin d → Fin m × Fin m) ≃ Fin (m ^ (2 * d))`.

## Main results
- `thm_tabulation_rank`, `thm_tabulation` (`\label{thm:tabulation}`, `main.tex:866-876`):
  tabulation solutions for `d`-dimensional Geometric-CLAV using `m ^ (2 * d)` words / `1` probe in
  rank space and `d * m + m ^ (2 * d)` (`≤ 2 * m ^ (2 * d)` for `d ≥ 1, m ≥ 2`) words /
  `2 * d * (Nat.log 2 m + 1) + 1` probes via binary search on `w`-bit integer coordinates.

All proofs use standard Lean axioms only.
-/

public section

namespace Papers.arxiv_2601_09489

open Finset Cslib.CellProbe
open scoped BigOperators

/-! ### 1. Hyperrectangle Encodings & Monotone Cell-Probe Binary Search -/

/-- Closed axis-aligned hyperrectangle specified by `w`-bit integer coordinate pairs. -/
def intHyperrect {d w : ℕ} (q : Fin d → Fin (2 ^ w) × Fin (2 ^ w)) : Hyperrectangle d where
  lo c := ((q c).1.val : ℝ)
  hi c := ((q c).2.val : ℝ)

/-- Lower coordinate bound of `intHyperrect`. -/
@[simp] theorem intHyperrect_lo {d w : ℕ} (q : Fin d → Fin (2 ^ w) × Fin (2 ^ w)) (c : Fin d) :
    (intHyperrect q).lo c = ((q c).1.val : ℝ) := by rfl

/-- Upper coordinate bound of `intHyperrect`. -/
@[simp] theorem intHyperrect_hi {d w : ℕ} (q : Fin d → Fin (2 ^ w) × Fin (2 ^ w)) (c : Fin d) :
    (intHyperrect q).hi c = ((q c).2.val : ℝ) := by rfl

/-- Closed axis-aligned hyperrectangle specified by rank-space coordinate pairs in `Fin m`. -/
def rankHyperrect {d m : ℕ} (q : Fin d → Fin m × Fin m) : Hyperrectangle d where
  lo c := ((q c).1.val : ℝ)
  hi c := ((q c).2.val : ℝ)

/-- Lower coordinate bound of `rankHyperrect`. -/
@[simp] theorem rankHyperrect_lo {d m : ℕ} (q : Fin d → Fin m × Fin m) (c : Fin d) :
    (rankHyperrect q).lo c = ((q c).1.val : ℝ) := by rfl

/-- Upper coordinate bound of `rankHyperrect`. -/
@[simp] theorem rankHyperrect_hi {d m : ℕ} (q : Fin d → Fin m × Fin m) (c : Fin d) :
    (rankHyperrect q).hi c = ((q c).2.val : ℝ) := by rfl

/-- When a CLAV query region set is empty and `0 < k`, `clavCount` is `0`. -/
theorem clavCount_empty_of_pos {n m : ℕ} (inst : CLAVInstance n m) {k : ℝ} (hk : 0 < k) :
    inst.clavCount ∅ k = 0 := by
  classical
  rw [inst.clavCount_eq_card_qualifyingUsers, card_eq_zero, eq_empty_iff_forall_notMem]
  intro u hu
  rw [inst.mem_qualifyingUsers_iff, inst.aggTime_empty] at hu
  linarith

/-- Canonical bijection `(Fin d → Fin m × Fin m) ≃ Fin (m ^ (2 * d))`. -/
noncomputable def rectIdxEquiv (d m : ℕ) :
    (Fin d → Fin m × Fin m) ≃ Fin (m ^ (2 * d)) :=
  Fintype.equivFinOfCardEq (by
    rw [Fintype.card_pi]
    simp only [Fintype.card_prod, Fintype.card_fin, Finset.prod_const, Finset.card_univ,
      pow_mul, sq])

/-- Adaptive binary search over a sorted slice `mem[base .. base + len)` finding the exact count
of elements `< target` (when `strict = true`) or `≤ target` (when `strict = false`). -/
private def monotoneRankSearch {S w : ℕ} (base len : ℕ) (hlen : base + len ≤ S)
    (target : ℕ) (strict : Bool) : (lo d : ℕ) → lo + d ≤ len → ProbeTree S w ℕ
  | lo, 0, _ => pure lo
  | lo, d + 1, hld =>
      let span := d + 1
      let half := span / 2
      let mid := lo + half
      (ProbeTree.read ⟨base + mid, by omega⟩) >>= fun v =>
      if (if strict then v.val < target else v.val ≤ target) then
        monotoneRankSearch base len hlen target strict (mid + 1) (span - half - 1) (by omega)
      else
        monotoneRankSearch base len hlen target strict lo half (by omega)
termination_by _ d _ => d

private theorem isReadOnly_monotoneRankSearch {S w : ℕ} (base len : ℕ) (hlen : base + len ≤ S)
    (target : ℕ) (strict : Bool) :
    ∀ (d lo : ℕ) (hld : lo + d ≤ len),
      IsReadOnly (monotoneRankSearch (S := S) (w := w) base len hlen target strict lo d hld) := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro lo hld
    cases d with
    | zero =>
      unfold monotoneRankSearch
      exact isReadOnly_pure lo
    | succ d' =>
      unfold monotoneRankSearch
      refine isReadOnly_bind (isReadOnly_read _) fun v => ?_
      by_cases hcond : (if strict then v.val < target else v.val ≤ target)
      · simp only [hcond, ↓reduceIte]
        exact ih (d' + 1 - (d' + 1) / 2 - 1) (by omega) _ _
      · simp only [hcond, ↓reduceIte]
        exact ih ((d' + 1) / 2) (by omega) _ _

private theorem monotoneRankSearch_probes_le {S w : ℕ} (base len : ℕ) (hlen : base + len ≤ S)
    (target : ℕ) (strict : Bool) (mem : Mem S w) :
    ∀ (d lo : ℕ) (hld : lo + d ≤ len),
      (monotoneRankSearch base len hlen target strict lo d hld).probes mem ≤
        if d = 0 then 0 else Nat.log 2 d + 1 := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro lo hld
    cases d with
    | zero =>
      unfold monotoneRankSearch
      simp
    | succ d' =>
      unfold monotoneRankSearch
      rw [probes_bind_of_readOnly (isReadOnly_read _), ProbeTree.probes_read, ProbeTree.eval_read]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      have hsub : ∀ d₁ : ℕ, d₁ ≤ (d' + 1) / 2 →
          (if d₁ = 0 then 0 else Nat.log 2 d₁ + 1) ≤ Nat.log 2 (d' + 1) := by
        intro d₁ hd₁
        split_ifs with h0
        · exact Nat.zero_le _
        · have hge2 : 2 ≤ d' + 1 := by omega
          have hlog : Nat.log 2 (d' + 1) = Nat.log 2 ((d' + 1) / 2) + 1 :=
            Nat.log_of_one_lt_of_le (by decide) hge2
          have hmono : Nat.log 2 d₁ ≤ Nat.log 2 ((d' + 1) / 2) := Nat.log_mono_right hd₁
          omega
      by_cases hcond : (if strict then (mem ⟨base + (lo + (d' + 1) / 2), by omega⟩).val < target
          else (mem ⟨base + (lo + (d' + 1) / 2), by omega⟩).val ≤ target)
      · simp only [hcond, ↓reduceIte]
        have hr := ih (d' + 1 - (d' + 1) / 2 - 1) (by omega) (lo + (d' + 1) / 2 + 1) (by omega)
        have hs := hsub (d' + 1 - (d' + 1) / 2 - 1) (by omega)
        omega
      · simp only [hcond, ↓reduceIte]
        have hr := ih ((d' + 1) / 2) (by omega) lo (by omega)
        have hs := hsub ((d' + 1) / 2) le_rfl
        omega

private theorem monotoneRankSearch_eval {S w : ℕ} (base len : ℕ) (hlen : base + len ≤ S)
    (target : ℕ) (strict : Bool) (mem : Mem S w) (a : Fin len → ℕ) (ha : Monotone a)
    (hagree : ∀ i : Fin len, (mem ⟨base + i.val, by omega⟩).val = a i) :
    let P (x : ℕ) : Prop := if strict then x < target else x ≤ target
    ∀ (d lo : ℕ) (hld : lo + d ≤ len),
      (∀ i : Fin len, i.val < lo → P (a i)) →
      (∀ i : Fin len, lo + d ≤ i.val → ¬ P (a i)) →
      (monotoneRankSearch base len hlen target strict lo d hld).eval mem =
        (univ.filter fun i : Fin len => P (a i)).card := by
  classical
  intro P d
  have hP_anti : ∀ {x y : ℕ}, x ≤ y → P y → P x := fun {x y} hxy hy => by
    dsimp only [P] at hy ⊢; split_ifs at hy ⊢ <;> omega
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro lo hld hlo hhi
    cases d with
    | zero =>
      unfold monotoneRankSearch
      rw [ProbeTree.eval_pure]
      have hfilt : (univ.filter fun i : Fin len => P (a i)) =
          univ.filter fun i : Fin len => i.val < lo := by
        ext i; simp only [mem_filter, mem_univ, true_and]
        constructor
        · intro hp
          by_contra hge
          exact hhi i (by omega) hp
        · exact hlo i
      rw [hfilt]
      have hcard : (univ.filter fun i : Fin len => i.val < lo).card =
          ((univ.filter fun i : Fin len => i.val < lo).image Fin.val).card :=
        (Finset.card_image_of_injective _ Fin.val_injective).symm
      rw [hcard]
      have himg : (univ.filter fun i : Fin len => i.val < lo).image Fin.val = Finset.range lo := by
        ext x; simp only [mem_image, mem_filter, mem_univ, true_and, mem_range]
        constructor
        · rintro ⟨i, hi, rfl⟩; exact hi
        · intro hx; exact ⟨⟨x, by omega⟩, hx, rfl⟩
      rw [himg, Finset.card_range]
    | succ d' =>
      unfold monotoneRankSearch
      rw [ProbeTree.eval_bind, ProbeTree.eval_read, ProbeTree.nextMem_read]
      let mid : Fin len := ⟨lo + (d' + 1) / 2, by omega⟩
      have hv : (mem ⟨base + (lo + (d' + 1) / 2), by omega⟩).val = a mid := hagree mid
      simp only [hv]
      by_cases hmid : P (a mid)
      · have hcond : (if strict then a mid < target else a mid ≤ target) := hmid
        simp only [hcond, ↓reduceIte]
        refine ih (d' + 1 - (d' + 1) / 2 - 1) (by omega) (lo + (d' + 1) / 2 + 1) (by omega)
          (fun i hi => hP_anti (ha (Fin.le_def.mpr (by dsimp only [mid]; omega))) hmid)
          (fun i hi => hhi i (by omega))
      · have hcond : ¬ (if strict then a mid < target else a mid ≤ target) := hmid
        simp only [hcond, ↓reduceIte]
        refine ih ((d' + 1) / 2) (by omega) lo (by omega) hlo
          (fun i hi hp => hmid (hP_anti (ha (Fin.le_def.mpr (by dsimp only [mid]; omega))) hp))

/-- Iterated binary search across axes `0, …, k - 1`, returning `none` if any axis interval is
empty, or `some ab` giving the exact rank interval `[a_c, b_c]` (`a_c ≤ b_c < m`) on every axis.
-/
private def axisSearchLoop {S d m w : ℕ} (hdm : d * m ≤ S)
    (q : Fin d → Fin (2 ^ w) × Fin (2 ^ w)) :
    (k : ℕ) → k ≤ d → ProbeTree S w (Option (Fin k → Fin m × Fin m))
  | 0, _ => pure (some fun c => Fin.elim0 c)
  | k + 1, hk =>
      (axisSearchLoop hdm q k (by omega)) >>= fun optPrev =>
      match optPrev with
      | none => pure none
      | some prev =>
          have hkm : k * m + m ≤ S := by
            have : (k + 1) * m ≤ d * m := Nat.mul_le_mul_right m hk
            rw [Nat.add_mul, one_mul] at this
            omega
          (monotoneRankSearch (k * m) m hkm (q ⟨k, hk⟩).1.val true 0 m (by omega)) >>= fun a =>
          (monotoneRankSearch (k * m) m hkm (q ⟨k, hk⟩).2.val false 0 m (by omega)) >>=
            fun b1 =>
          if hab : a < b1 ∧ b1 ≤ m then
            pure (some fun c : Fin (k + 1) =>
              if hc : c.val < k then prev ⟨c.val, hc⟩
              else (⟨a, by omega⟩, ⟨b1 - 1, by omega⟩))
          else
            pure none

private theorem isReadOnly_axisSearchLoop {S d m w : ℕ} (hdm : d * m ≤ S)
    (q : Fin d → Fin (2 ^ w) × Fin (2 ^ w)) :
    ∀ (k : ℕ) (hk : k ≤ d), IsReadOnly (axisSearchLoop (S := S) hdm q k hk) := by
  intro k
  induction k with
  | zero => intro _; exact isReadOnly_pure _
  | succ k ih =>
    intro hk
    unfold axisSearchLoop
    refine isReadOnly_bind (ih (by omega)) fun optPrev => ?_
    cases optPrev with
    | none => exact isReadOnly_pure none
    | some prev =>
      refine isReadOnly_bind (isReadOnly_monotoneRankSearch _ _ _ _ _ _ _ _) fun a =>
        isReadOnly_bind (isReadOnly_monotoneRankSearch _ _ _ _ _ _ _ _) fun b1 => ?_
      split_ifs <;> exact isReadOnly_pure _

private theorem axisSearchLoop_probes_le {S d m w : ℕ} (hdm : d * m ≤ S)
    (q : Fin d → Fin (2 ^ w) × Fin (2 ^ w)) (mem : Mem S w) :
    ∀ (k : ℕ) (hk : k ≤ d),
      (axisSearchLoop hdm q k hk).probes mem ≤ 2 * k * (Nat.log 2 m + 1) := by
  intro k
  induction k with
  | zero =>
    intro _; unfold axisSearchLoop; simp
  | succ k ih =>
    intro hk
    unfold axisSearchLoop
    rw [probes_bind_of_readOnly (isReadOnly_axisSearchLoop hdm q k (by omega))]
    have hprev := ih (by omega)
    cases (axisSearchLoop hdm q k (by omega)).eval mem with
    | none =>
      rw [ProbeTree.probes_pure]
      have : 2 * k * (Nat.log 2 m + 1) ≤ 2 * (k + 1) * (Nat.log 2 m + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    | some prev =>
      rw [probes_bind_of_readOnly (isReadOnly_monotoneRankSearch _ _ _ _ _ _ _ _),
        probes_bind_of_readOnly (isReadOnly_monotoneRankSearch _ _ _ _ _ _ _ _)]
      have hp1 := monotoneRankSearch_probes_le (k * m) m (by
        have : (k + 1) * m ≤ d * m := Nat.mul_le_mul_right m hk
        rw [Nat.add_mul, one_mul] at this; omega) (q ⟨k, hk⟩).1.val true mem m 0 (by omega)
      have hp2 := monotoneRankSearch_probes_le (k * m) m (by
        have : (k + 1) * m ≤ d * m := Nat.mul_le_mul_right m hk
        rw [Nat.add_mul, one_mul] at this; omega) (q ⟨k, hk⟩).2.val false mem m 0 (by omega)
      have hb1 : (if m = 0 then 0 else Nat.log 2 m + 1) ≤ Nat.log 2 m + 1 := by
        split_ifs <;> omega
      have hmul : 2 * (k + 1) * (Nat.log 2 m + 1) =
          2 * k * (Nat.log 2 m + 1) + 2 * (Nat.log 2 m + 1) := by ring
      split_ifs <;> simp only [ProbeTree.probes_pure] <;> omega

private theorem axisSearchLoop_eval {S d m w : ℕ} (hdm : d * m ≤ S)
    (q : Fin d → Fin (2 ^ w) × Fin (2 ^ w)) (mem : Mem S w)
    (sorted : Fin d → Fin m → ℕ) (hmono : ∀ c, Monotone (sorted c))
    (hagree : ∀ (c : Fin d) (i : Fin m),
      (mem ⟨c.val * m + i.val, by
        have h1 : (c.val + 1) * m ≤ d * m := Nat.mul_le_mul_right m c.isLt
        rw [Nat.add_mul, one_mul] at h1; have := i.isLt; omega⟩).val = sorted c i) :
    let loCnt (c : Fin d) : ℕ :=
      (univ.filter fun i : Fin m => sorted c i < (q c).1.val).card
    let hiCnt (c : Fin d) : ℕ :=
      (univ.filter fun i : Fin m => sorted c i ≤ (q c).2.val).card
    ∀ (k : ℕ) (hk : k ≤ d),
      match (axisSearchLoop hdm q k hk).eval mem with
      | none => ∃ c : Fin k, hiCnt ⟨c.val, by omega⟩ ≤ loCnt ⟨c.val, by omega⟩
      | some ab => ∀ c : Fin k,
          (ab c).1.val = loCnt ⟨c.val, by omega⟩ ∧
          (ab c).2.val + 1 = hiCnt ⟨c.val, by omega⟩ ∧
          (ab c).1 ≤ (ab c).2 := by
  intro loCnt hiCnt k
  induction k with
  | zero =>
    intro _; unfold axisSearchLoop; rw [ProbeTree.eval_pure]; intro c; exact Fin.elim0 c
  | succ k ih =>
    intro hk
    unfold axisSearchLoop
    rw [eval_bind_of_readOnly (isReadOnly_axisSearchLoop hdm q k (by omega))]
    have hprev := ih (by omega)
    cases hres : (axisSearchLoop hdm q k (by omega)).eval mem with
    | none =>
      rw [hres] at hprev
      rw [ProbeTree.eval_pure]
      rcases hprev with ⟨c, hc⟩
      exact ⟨⟨c.val, by omega⟩, hc⟩
    | some prev =>
      rw [hres] at hprev
      have hkm : k * m + m ≤ S := by
        have : (k + 1) * m ≤ d * m := Nat.mul_le_mul_right m hk
        rw [Nat.add_mul, one_mul] at this; omega
      rw [eval_bind_of_readOnly (isReadOnly_monotoneRankSearch _ _ _ _ _ _ _ _),
        eval_bind_of_readOnly (isReadOnly_monotoneRankSearch _ _ _ _ _ _ _ _)]
      have hev1 :
          (monotoneRankSearch (k * m) m hkm (q ⟨k, hk⟩).1.val true 0 m (by omega)).eval mem =
          loCnt ⟨k, hk⟩ := by
        have h := monotoneRankSearch_eval (k * m) m hkm (q ⟨k, hk⟩).1.val true mem
          (sorted ⟨k, hk⟩) (hmono ⟨k, hk⟩) (fun i => hagree ⟨k, hk⟩ i) m 0 (by omega)
          (fun _ hi => by omega) (fun i hi => by have := i.isLt; omega)
        simpa only [↓reduceIte, loCnt] using h
      have hev2 : (monotoneRankSearch (k * m) m hkm (q ⟨k, hk⟩).2.val false 0 m
          (by omega)).eval mem = hiCnt ⟨k, hk⟩ := by
        have h := monotoneRankSearch_eval (k * m) m hkm (q ⟨k, hk⟩).2.val false mem
          (sorted ⟨k, hk⟩) (hmono ⟨k, hk⟩) (fun i => hagree ⟨k, hk⟩ i) m 0 (by omega)
          (fun _ hi => by omega) (fun i hi => by have := i.isLt; omega)
        simpa only [Bool.false_eq_true, ↓reduceIte, hiCnt] using h
      rw [hev1, hev2]
      have hhi_le : hiCnt ⟨k, hk⟩ ≤ m := (card_filter_le _ _).trans_eq (Fintype.card_fin m)
      by_cases hlt : loCnt ⟨k, hk⟩ < hiCnt ⟨k, hk⟩
      · have hab : loCnt ⟨k, hk⟩ < hiCnt ⟨k, hk⟩ ∧ hiCnt ⟨k, hk⟩ ≤ m :=
          ⟨hlt, hhi_le⟩
        rw [dite_eq_left_of_eq_true (eq_true hab), ProbeTree.eval_pure]
        intro c
        by_cases hc : c.val < k
        · simp only [hc, ↓reduceDIte]
          exact hprev ⟨c.val, hc⟩
        · have hck : c.val = k := by have := c.isLt; omega
          simp only [hc, ↓reduceDIte]
          have hfin : (⟨c.val, by omega⟩ : Fin d) = ⟨k, hk⟩ := Fin.ext hck
          rw [hfin]
          exact ⟨rfl, by omega, Fin.le_def.mpr (by dsimp only; omega)⟩
      · have hab : ¬ (loCnt ⟨k, hk⟩ < hiCnt ⟨k, hk⟩ ∧ hiCnt ⟨k, hk⟩ ≤ m) :=
          fun h => hlt h.1
        simp only [hab, ↓reduceDIte, ProbeTree.eval_pure]
        exact ⟨⟨k, Nat.lt_succ_self k⟩, not_lt.mp hlt⟩

/-! ### 2. Section 4.4.1: The Tabulation Solution (`thm:tabulation`) -/

/-- Rank-space tabulation for `d`-dimensional Geometric-CLAV (`m ^ (2 * d)` words, `1` probe). -/
theorem thm_tabulation_rank {d n m w : ℕ} {k : ℝ} (hnw : n < 2 ^ w) :
    ∃ sch : StaticCellProbeScheme
        {inst : GeoCLAVInstance d n m // ∀ j c, ∃ r : Fin m, inst.pts j c = (r.val : ℝ)}
        (Fin d → Fin m × Fin m) ℕ,
      sch.wordBits = w ∧
      sch.space = m ^ (2 * d) ∧
      (∀ q, IsReadOnly (sch.queryTree q)) ∧
      (∀ inst q, sch.answer inst q = inst.val.geoClavCount (rankHyperrect q) k) ∧
      (∀ inst q, sch.queryProbes inst q ≤ 1) := by
  classical
  let e := rectIdxEquiv d m
  let preprocess :
      {inst : GeoCLAVInstance d n m // ∀ j c, ∃ r : Fin m, inst.pts j c = (r.val : ℝ)} →
      Mem (m ^ (2 * d)) w := fun inst cell =>
    let q := e.symm cell
    ⟨inst.val.geoClavCount (rankHyperrect q) k, by
      rw [inst.val.geoClavCount_eq, inst.val.clavCount_eq_card_qualifyingUsers]
      exact lt_of_le_of_lt ((card_le_univ _).trans_eq (Fintype.card_fin n)) hnw⟩
  let queryTree : (Fin d → Fin m × Fin m) → ProbeTree (m ^ (2 * d)) w ℕ := fun q =>
    (ProbeTree.read (e q)) >>= fun wd => pure wd.val
  let sch : StaticCellProbeScheme
      {inst : GeoCLAVInstance d n m // ∀ j c, ∃ r : Fin m, inst.pts j c = (r.val : ℝ)}
      (Fin d → Fin m × Fin m) ℕ :=
    ⟨m ^ (2 * d), w, preprocess, queryTree⟩
  refine ⟨sch, rfl, rfl, fun q => isReadOnly_bind (isReadOnly_read _) fun _ => isReadOnly_pure _,
    fun inst q => ?_, fun inst q => ?_⟩
  · rw [sch.answer_eq]; dsimp only [sch, queryTree, preprocess]
    rw [ProbeTree.eval_bind, ProbeTree.eval_read, ProbeTree.nextMem_read, ProbeTree.eval_pure]
    simp only [Equiv.symm_apply_apply]
  · rw [sch.queryProbes_eq]; dsimp only [sch, queryTree]
    rw [probes_bind_of_readOnly (isReadOnly_read _), ProbeTree.probes_read, ProbeTree.probes_pure]

/-- Auxiliary bound: `d * m ≤ m ^ (2 * d)` whenever `1 ≤ d` and `2 ≤ m`. -/
theorem mul_le_pow_two_mul {d m : ℕ} (hd : 1 ≤ d) (hm : 2 ≤ m) :
    d * m ≤ m ^ (2 * d) := by
  induction d, hd using Nat.le_induction with
  | base =>
    simp only [one_mul, mul_one, sq]
    exact Nat.le_mul_of_pos_right m (by omega)
  | succ k hk ih =>
    have hpow_ge_m : m ≤ m ^ (2 * k) :=
      (Nat.le_mul_of_pos_left m hk).trans ih
    have hm2 : 2 ≤ m ^ 2 := by nlinarith
    calc (k + 1) * m = k * m + m := by ring
      _ ≤ m ^ (2 * k) + m ^ (2 * k) := Nat.add_le_add ih hpow_ge_m
      _ = 2 * m ^ (2 * k) := by ring
      _ ≤ m ^ 2 * m ^ (2 * k) := Nat.mul_le_mul_right _ hm2
      _ = m ^ (2 * (k + 1)) := by rw [← pow_add]; congr 1; ring

/-- **Theorem (`\label{thm:tabulation}`, `main.tex:866-876`)**:
`d`-dimensional Geometric-CLAV on `w`-bit integer coordinates can be solved with
`d * m + m ^ (2 * d)` words of space (`≤ 2 * m ^ (2 * d)` whenever `d ≥ 1` and `m ≥ 2`) and at
most `2 * d * (Nat.log 2 m + 1) + 1` cell probes (`O(d log m)` query time) via rank-space binary
search and `m ^ (2 * d)`-word tabulation. -/
theorem thm_tabulation {d n m w : ℕ} {k : ℝ} (hk : 0 < k) (hnw : n < 2 ^ w) :
    ∃ sch : StaticCellProbeScheme
        {inst : GeoCLAVInstance d n m // ∀ j c, ∃ x : Fin (2 ^ w), inst.pts j c = (x.val : ℝ)}
        (Fin d → Fin (2 ^ w) × Fin (2 ^ w)) ℕ,
      sch.wordBits = w ∧
      sch.space = d * m + m ^ (2 * d) ∧
      (1 ≤ d → 2 ≤ m → sch.space ≤ 2 * m ^ (2 * d)) ∧
      (∀ q, IsReadOnly (sch.queryTree q)) ∧
      (∀ inst q, sch.answer inst q = inst.val.geoClavCount (intHyperrect q) k) ∧
      (∀ inst q, sch.queryProbes inst q ≤ 2 * d * (Nat.log 2 m + 1) + 1) := by
  classical
  let S := d * m + m ^ (2 * d)
  let e := rectIdxEquiv d m
  let hdm : d * m ≤ S := Nat.le_add_right _ _
  let queryTree : (Fin d → Fin (2 ^ w) × Fin (2 ^ w)) → ProbeTree S w ℕ := fun q =>
    (axisSearchLoop (S := S) hdm q d le_rfl) >>= fun optAB =>
    match optAB with
    | none => pure 0
    | some ab =>
        (ProbeTree.read ⟨d * m + (e ab).val, by have := (e ab).isLt; dsimp only [S]; omega⟩) >>=
          fun wd => pure wd.val
  have henc : ∀ inst : {inst : GeoCLAVInstance d n m //
        ∀ j c, ∃ x : Fin (2 ^ w), inst.pts j c = (x.val : ℝ)},
      ∃ mem : Mem S w,
        ∀ q, (queryTree q).eval mem = inst.val.geoClavCount (intHyperrect q) k := by
    intro inst
    choose coord hcoord using inst.property
    -- Sort coordinates along each axis `c : Fin d`
    let leP : (Fin m × ℕ) → (Fin m × ℕ) → Prop :=
      fun a b => a.2 < b.2 ∨ (a.2 = b.2 ∧ a.1.val ≤ b.1.val)
    have : DecidableRel leP := fun a b => inferInstanceAs (Decidable (_ ∨ _))
    have : Std.Total leP := ⟨fun a b => by
      dsimp only [leP]
      rcases lt_trichotomy a.2 b.2 with h | h | h
      · exact Or.inl (Or.inl h)
      · rcases le_total a.1.val b.1.val with h2 | h2
        · exact Or.inl (Or.inr ⟨h, h2⟩)
        · exact Or.inr (Or.inr ⟨h.symm, h2⟩)
      · exact Or.inr (Or.inl h)⟩
    have : IsTrans (Fin m × ℕ) leP :=
      ⟨fun a b c hab hbc => by dsimp only [leP] at hab hbc ⊢; omega⟩
    have : Std.Antisymm leP := ⟨fun a b hab hba => by
      dsimp only [leP] at hab hba
      exact Prod.ext (Fin.ext (by omega)) (by omega)⟩
    let sList (c : Fin d) : List (Fin m × ℕ) :=
      (univ.image fun j : Fin m => (j, (coord j c).val)).sort leP
    have hsLen : ∀ c, (sList c).length = m := fun c => by
      dsimp only [sList]
      rw [Finset.length_sort,
        Finset.card_image_of_injective _ (fun j₁ j₂ h => (Prod.mk.inj h).1),
        Finset.card_univ, Fintype.card_fin]
    let sorted (c : Fin d) (i : Fin m) : ℕ := ((sList c)[i.val]'(by rw [hsLen]; exact i.isLt)).2
    have hsorted_lt : ∀ c i, sorted c i < 2 ^ w := fun c i => by
      have hmem := (mem_sort leP).mp (List.getElem_mem (l := sList c) (n := i.val)
        (by rw [hsLen]; exact i.isLt))
      obtain ⟨j, _, hj⟩ := mem_image.mp hmem
      dsimp only [sorted]; rw [← hj]; exact (coord j c).isLt
    have hsorted_mono : ∀ c, Monotone (sorted c) := fun c i₁ i₂ hle => by
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact le_rfl
      · have hpw : (sList c).Pairwise leP := Finset.pairwise_sort _ _
        have hrel := List.pairwise_iff_getElem.mp hpw i₁.val i₂.val
          (by rw [hsLen]; exact i₁.isLt) (by rw [hsLen]; exact i₂.isLt) (Fin.lt_def.mp hlt)
        dsimp only [sorted, leP] at hrel ⊢; omega
    have hcoord_in_sorted : ∀ c (j : Fin m), ∃ i : Fin m, sorted c i = (coord j c).val := by
      intro c j
      have hmem : (j, (coord j c).val) ∈ sList c :=
        (mem_sort leP).mpr (mem_image.mpr ⟨j, mem_univ j, rfl⟩)
      obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hmem
      exact ⟨⟨idx, by rw [hsLen] at hidx; exact hidx⟩, congrArg Prod.snd hget⟩
    -- Build memory: `d * m` sorted axis words followed by `m ^ (2 * d)` tabulated answers
    let mem : Mem S w := fun cell =>
      if h1 : cell.val < d * m then
        if hm0 : m = 0 then Fin.elim0 ⟨cell.val, by rw [hm0, mul_zero] at h1; omega⟩
        else
          have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
          let c : Fin d := ⟨cell.val / m, Nat.div_lt_of_lt_mul (by linarith [mul_comm d m])⟩
          let i : Fin m := ⟨cell.val % m, Nat.mod_lt _ hmpos⟩
          ⟨sorted c i, hsorted_lt c i⟩
      else
        let ab := e.symm ⟨cell.val - d * m, by have := cell.isLt; dsimp only [S] at this; omega⟩
        let Qab : Hyperrectangle d :=
          ⟨fun c => (sorted c (ab c).1 : ℝ), fun c => (sorted c (ab c).2 : ℝ)⟩
        ⟨inst.val.geoClavCount Qab k, by
          rw [inst.val.geoClavCount_eq, inst.val.clavCount_eq_card_qualifyingUsers]
          exact lt_of_le_of_lt ((card_le_univ _).trans_eq (Fintype.card_fin n)) hnw⟩
    have hmem_axis : ∀ (c : Fin d) (i : Fin m),
        (mem ⟨c.val * m + i.val, by
          have h1 : (c.val + 1) * m ≤ d * m := Nat.mul_le_mul_right m c.isLt
          rw [Nat.add_mul, one_mul] at h1; have := i.isLt; omega⟩).val = sorted c i := by
      intro c i
      have hmpos : 0 < m := (Nat.zero_le i.val).trans_lt i.isLt
      have hlt : c.val * m + i.val < d * m := by
        have h1 : (c.val + 1) * m ≤ d * m := Nat.mul_le_mul_right m c.isLt
        rw [Nat.add_mul, one_mul] at h1; have := i.isLt; omega
      have hdiv : (c.val * m + i.val) / m = c.val := by
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hmpos,
          Nat.div_eq_of_lt i.isLt, Nat.zero_add]
      have hmod : (c.val * m + i.val) % m = i.val := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
      dsimp only [mem]
      simp only [hlt, Nat.ne_of_gt hmpos, ↓reduceDIte]
      have hcEq : (⟨(c.val * m + i.val) / m, by rw [hdiv]; exact c.isLt⟩ : Fin d) = c :=
        Fin.ext hdiv
      have hiEq : (⟨(c.val * m + i.val) % m, Nat.mod_lt _ hmpos⟩ : Fin m) = i :=
        Fin.ext hmod
      rw [hcEq, hiEq]
    have hmem_tab : ∀ ab : Fin d → Fin m × Fin m,
        (mem ⟨d * m + (e ab).val, by have := (e ab).isLt; dsimp only [S]; omega⟩).val =
        inst.val.geoClavCount
          ⟨fun c => (sorted c (ab c).1 : ℝ), fun c => (sorted c (ab c).2 : ℝ)⟩ k := by
      intro ab
      dsimp only [mem]
      have hnot : ¬ d * m + (e ab).val < d * m := by omega
      simp only [hnot, ↓reduceDIte]
      have hidx : (⟨d * m + (e ab).val - d * m, by
          have := (e ab).isLt; omega⟩ : Fin (m ^ (2 * d))) = e ab :=
        Fin.ext (by dsimp only; omega)
      rw [hidx, Equiv.symm_apply_apply]
    -- Helper: prefix characterization of `loCnt` and `hiCnt`
    have hrank_lt_iff : ∀ (c : Fin d) (t : ℕ) (i : Fin m),
        i.val < (univ.filter fun r : Fin m => sorted c r < t).card ↔ sorted c i < t := by
      intro c t i
      constructor
      · intro hlt
        by_contra hnot
        have hsub : (univ.filter fun r : Fin m => sorted c r < t) ⊆ Finset.Iio i := by
          intro r hr
          refine mem_Iio.mpr ?_
          by_contra hge
          have := hsorted_mono c (not_lt.mp hge)
          have hr' := (mem_filter.mp hr).2
          omega
        have := (card_le_card hsub).trans_eq (Fin.card_Iio i)
        omega
      · intro hlt
        have hsub : Finset.Iic i ⊆ univ.filter fun r : Fin m => sorted c r < t := fun r hr =>
          mem_filter.mpr ⟨mem_univ r, lt_of_le_of_lt (hsorted_mono c (mem_Iic.mp hr)) hlt⟩
        have := (Fin.card_Iic i).symm.trans_le (card_le_card hsub)
        omega
    have hrank_le_iff : ∀ (c : Fin d) (t : ℕ) (i : Fin m),
        i.val < (univ.filter fun r : Fin m => sorted c r ≤ t).card ↔ sorted c i ≤ t := by
      intro c t i
      constructor
      · intro hlt
        by_contra hnot
        have hsub : (univ.filter fun r : Fin m => sorted c r ≤ t) ⊆ Finset.Iio i := by
          intro r hr
          refine mem_Iio.mpr ?_
          by_contra hge
          have := hsorted_mono c (not_lt.mp hge)
          have hr' := (mem_filter.mp hr).2
          omega
        have := (card_le_card hsub).trans_eq (Fin.card_Iio i)
        omega
      · intro hle
        have hsub : Finset.Iic i ⊆ univ.filter fun r : Fin m => sorted c r ≤ t := fun r hr =>
          mem_filter.mpr ⟨mem_univ r, (hsorted_mono c (mem_Iic.mp hr)).trans hle⟩
        have := (Fin.card_Iic i).symm.trans_le (card_le_card hsub)
        omega
    refine ⟨mem, fun q => ?_⟩
    dsimp only [queryTree]
    rw [eval_bind_of_readOnly (isReadOnly_axisSearchLoop hdm q d le_rfl)]
    have hev := axisSearchLoop_eval hdm q mem sorted hsorted_mono hmem_axis d le_rfl
    cases hres : (axisSearchLoop hdm q d le_rfl).eval mem with
    | none =>
      rw [hres] at hev
      rw [ProbeTree.eval_pure]
      rcases hev with ⟨c, hc⟩
      have hemp : inst.val.queryRegions (intHyperrect q) = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro j hj
        rw [inst.val.mem_queryRegions_iff, Hyperrectangle.mem_iff] at hj
        have hcj := hj c
        dsimp only [intHyperrect] at hcj
        rw [hcoord j c] at hcj
        have hlo : (q c).1.val ≤ (coord j c).val := Nat.cast_le.mp hcj.1
        have hhi : (coord j c).val ≤ (q c).2.val := Nat.cast_le.mp hcj.2
        obtain ⟨i, hi⟩ := hcoord_in_sorted c j
        have hge : (univ.filter fun r : Fin m => sorted c r < (q c).1.val).card ≤ i.val := by
          by_contra hlt
          have := (hrank_lt_iff c (q c).1.val i).mp (not_le.mp hlt)
          omega
        have hlt : i.val < (univ.filter fun r : Fin m => sorted c r ≤ (q c).2.val).card :=
          (hrank_le_iff c (q c).2.val i).mpr (by omega)
        have hfc : (⟨c.val, c.isLt⟩ : Fin d) = c := Fin.eta c _
        rw [hfc] at hc
        dsimp only at hc
        omega
      rw [inst.val.geoClavCount_eq, hemp, clavCount_empty_of_pos _ hk]
    | some ab =>
      rw [hres] at hev
      rw [ProbeTree.eval_bind, ProbeTree.eval_read, ProbeTree.nextMem_read, ProbeTree.eval_pure,
        hmem_tab ab]
      rw [inst.val.geoClavCount_eq, inst.val.geoClavCount_eq]
      congr 1
      ext j
      simp only [inst.val.mem_queryRegions_iff, Hyperrectangle.mem_iff]
      refine forall_congr' fun c => ?_
      have hfc : (⟨c.val, c.isLt⟩ : Fin d) = c := Fin.eta c _
      have habc := hev c
      rw [hfc] at habc
      dsimp only at habc
      dsimp only [intHyperrect]
      rw [hcoord j c]
      simp only [Nat.cast_le]
      obtain ⟨i, hi⟩ := hcoord_in_sorted c j
      rw [← hi]
      constructor
      · rintro ⟨h1, h2⟩
        have hlo : (q c).1.val ≤ sorted c (ab c).1 := by
          by_contra hlt
          have := (hrank_lt_iff c (q c).1.val (ab c).1).mpr (not_le.mp hlt)
          omega
        have hhi : sorted c (ab c).2 ≤ (q c).2.val :=
          (hrank_le_iff c (q c).2.val (ab c).2).mp (by omega)
        omega
      · rintro ⟨h1, h2⟩
        have hge : (ab c).1.val ≤ i.val := by
          rw [habc.1]
          by_contra hlt
          have := (hrank_lt_iff c (q c).1.val i).mp (not_le.mp hlt)
          omega
        have hle : i.val ≤ (ab c).2.val := by
          have := (hrank_le_iff c (q c).2.val i).mpr h2
          omega
        exact ⟨hsorted_mono c (Fin.le_def.mpr hge), hsorted_mono c (Fin.le_def.mpr hle)⟩
  choose preprocess hpre using henc
  let sch : StaticCellProbeScheme
      {inst : GeoCLAVInstance d n m // ∀ j c, ∃ x : Fin (2 ^ w), inst.pts j c = (x.val : ℝ)}
      (Fin d → Fin (2 ^ w) × Fin (2 ^ w)) ℕ :=
    ⟨S, w, preprocess, queryTree⟩
  refine ⟨sch, rfl, rfl, fun hd hm => ?_, fun q => ?_, fun inst q => ?_, fun inst q => ?_⟩
  · dsimp only [sch, S]; have := mul_le_pow_two_mul hd hm; omega
  · dsimp only [sch, queryTree]
    refine isReadOnly_bind (isReadOnly_axisSearchLoop hdm q d le_rfl) fun optAB => ?_
    cases optAB with
    | none => exact isReadOnly_pure 0
    | some ab => exact isReadOnly_bind (isReadOnly_read _) fun _ => isReadOnly_pure _
  · exact (sch.answer_eq inst q).trans (hpre inst q)
  · rw [sch.queryProbes_eq]; dsimp only [sch, queryTree]
    rw [probes_bind_of_readOnly (isReadOnly_axisSearchLoop hdm q d le_rfl)]
    have hp := axisSearchLoop_probes_le hdm q (preprocess inst) d le_rfl
    cases (axisSearchLoop hdm q d le_rfl).eval (preprocess inst) with
    | none => rw [ProbeTree.probes_pure]; omega
    | some ab =>
      rw [probes_bind_of_readOnly (isReadOnly_read _), ProbeTree.probes_read, ProbeTree.probes_pure]
      omega

end Papers.arxiv_2601_09489
