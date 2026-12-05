module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grittin Nuntasombat, Nattawut Phetmak,
   Jittat Fakcharoenphol, "Robust Bichromatic Classification in 3D Using Planes and Slices",
   arXiv:2607.19754, https://arxiv.org/abs/2607.19754, DOI:
   https://doi.org/10.1109/ECTI-CON64996.2025.11100624. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_19754.Defs


/-!
# 1D Closed-Interval Coalescing and Maximum-Overlap Sweep

This module provides the algorithmic primitives used in Section 5.1 (Theorem 5.1, `O(n³ log n)`
slice classifier minimizing `k_R` with `k_B = 0`):

* **`ClosedInterval`, `coalesceIntervalsT`, `maxOverlapSweepT`**: extended closed real intervals
  `[lo, hi]` (`lo, hi : Option ℝ`), linear-time coalescing of sorted intervals into strictly
  pairwise-disjoint intervals (preventing double-counting at shared breakpoints), and an
  `O(m log m)` Real-RAM sweep computing a point maximizing interval overlap depth.
-/

namespace Papers.arxiv_2607_19754

open Cslib.Algorithms.Lean

/-! ## 1D Closed Intervals and Linear Coalescing -/

/-- A closed extended real interval `[lo, hi]`, where `none` represents `-∞` (for `lo`) or `+∞`
(for `hi`). -/
@[ext]
public structure ClosedInterval where
  /-- Lower endpoint (`none` means `-∞`). -/
  lo : Option ℝ
  /-- Upper endpoint (`none` means `+∞`). -/
  hi : Option ℝ

/-- Membership `x ∈ [I.lo, I.hi]`. -/
@[expose] public def ClosedInterval.mem (I : ClosedInterval) (x : ℝ) : Prop :=
  (∀ a, I.lo = some a → a ≤ x) ∧ (∀ b, I.hi = some b → x ≤ b)

public theorem ClosedInterval.mem_iff {I : ClosedInterval} {x : ℝ} :
    I.mem x ↔ (∀ a, I.lo = some a → a ≤ x) ∧ (∀ b, I.hi = some b → x ≤ b) := by rfl

/-- Boolean test for whether `[I.lo, I.hi]` is nonempty. -/
public noncomputable def ClosedInterval.nonemptyBool (I : ClosedInterval) : Bool := by
  classical
  exact match I.lo, I.hi with
  | some a, some b => decide (a ≤ b)
  | _, _ => true

public theorem ClosedInterval.nonemptyBool_eq_true_iff (I : ClosedInterval) :
    I.nonemptyBool = true ↔ ∃ x : ℝ, I.mem x := by
  classical
  unfold ClosedInterval.nonemptyBool ClosedInterval.mem
  cases hlo : I.lo with
  | none =>
    cases hhi : I.hi with
    | none => simp only [true_iff]; exact ⟨0, by simp, by simp⟩
    | some b => simp only [true_iff]; exact ⟨b, by simp, fun _ h ↦ by cases h; exact le_rfl⟩
  | some a =>
    cases hhi : I.hi with
    | none => simp only [true_iff]; exact ⟨a, fun _ h ↦ by cases h; exact le_rfl, by simp⟩
    | some b =>
      simp only [decide_eq_true_eq]
      constructor
      · intro hab
        exact ⟨a, fun _ h ↦ by cases h; exact le_rfl, fun _ h ↦ by cases h; exact hab⟩
      · rintro ⟨x, ha, hb⟩
        exact (ha a rfl).trans (hb b rfl)

/-- Solution set `{ x : ℝ | a * x + c ≤ 0 }` as an optional nonempty `ClosedInterval`. -/
public noncomputable def solveLinIneq1D (a c : ℝ) : Option ClosedInterval := by
  classical
  exact if 0 < a then some ⟨none, some (-c / a)⟩
  else if a < 0 then some ⟨some (-c / a), none⟩
  else if c ≤ 0 then some ⟨none, none⟩
  else none

public theorem solveLinIneq1D_spec (a c x : ℝ) :
    (∃ I, solveLinIneq1D a c = some I ∧ I.mem x) ↔ a * x + c ≤ 0 := by
  classical
  unfold solveLinIneq1D ClosedInterval.mem
  split_ifs with h1 h2 h3
  · simp only [Option.some.injEq, exists_eq_left', reduceCtorEq, false_imp_iff, implies_true,
      forall_eq', true_and]
    rw [le_div_iff₀ h1]; constructor <;> intro h <;> linarith
  · simp only [Option.some.injEq, exists_eq_left', forall_eq', reduceCtorEq, false_imp_iff,
      implies_true, and_true]
    rw [div_le_iff_of_neg h2]; constructor <;> intro h <;> linarith
  · have ha0 : a = 0 := le_antisymm (not_lt.mp h1) (not_lt.mp h2)
    simp [ha0, h3]
  · have ha0 : a = 0 := le_antisymm (not_lt.mp h1) (not_lt.mp h2)
    simp [ha0, h3]

public theorem solveLinIneq1D_nonempty {a c : ℝ} {I : ClosedInterval}
    (h : solveLinIneq1D a c = some I) : I.nonemptyBool = true := by
  classical
  unfold solveLinIneq1D at h
  split_ifs at h with h1 h2 h3
  · cases h; simp [ClosedInterval.nonemptyBool]
  · cases h; simp [ClosedInterval.nonemptyBool]
  · cases h; simp [ClosedInterval.nonemptyBool]

/-- Maximum of two lower endpoints (`none = -∞`). -/
public noncomputable def maxLo (a b : Option ℝ) : Option ℝ := by
  classical
  exact match a, b with
  | none, x => x
  | x, none => x
  | some x, some y => some (max x y)

/-- Minimum of two upper endpoints (`none = +∞`). -/
public noncomputable def minHi (a b : Option ℝ) : Option ℝ := by
  classical
  exact match a, b with
  | none, x => x
  | x, none => x
  | some x, some y => some (min x y)

/-- Maximum of two upper endpoints (`none = +∞`). -/
public noncomputable def maxHi (a b : Option ℝ) : Option ℝ := by
  classical
  exact match a, b with
  | none, _ => none
  | _, none => none
  | some x, some y => some (max x y)

/-- Intersection of two closed intervals, returning `none` if empty. -/
public noncomputable def interClosedOpt (I₁ I₂ : ClosedInterval) : Option ClosedInterval :=
  let cand : ClosedInterval := ⟨maxLo I₁.lo I₂.lo, minHi I₁.hi I₂.hi⟩
  if cand.nonemptyBool then some cand else none

public theorem interClosedOpt_spec (I₁ I₂ : ClosedInterval) (x : ℝ) :
    (∃ I, interClosedOpt I₁ I₂ = some I ∧ I.mem x) ↔ I₁.mem x ∧ I₂.mem x := by
  classical
  have hmem : (ClosedInterval.mk (maxLo I₁.lo I₂.lo) (minHi I₁.hi I₂.hi)).mem x ↔
      I₁.mem x ∧ I₂.mem x := by
    unfold ClosedInterval.mem maxLo minHi
    cases I₁.lo <;> cases I₂.lo <;> cases I₁.hi <;> cases I₂.hi <;>
      simp [max_le_iff, le_min_iff] <;> tauto
  unfold interClosedOpt
  dsimp only
  split_ifs with hne
  · simp only [Option.some.injEq, exists_eq_left']
    exact hmem
  · simp only [false_and, exists_false, false_iff]
    intro h
    have hex : ∃ y, (ClosedInterval.mk (maxLo I₁.lo I₂.lo) (minHi I₁.hi I₂.hi)).mem y :=
      ⟨x, hmem.mpr h⟩
    exact hne ((ClosedInterval.nonemptyBool_eq_true_iff _).mpr hex)

public theorem interClosedOpt_nonempty {I₁ I₂ I : ClosedInterval}
    (h : interClosedOpt I₁ I₂ = some I) : I.nonemptyBool = true := by
  unfold interClosedOpt at h
  dsimp only at h
  split_ifs at h with hne
  cases h; exact hne

/-- Order `≤` on lower endpoints (`none = -∞` is smallest). -/
@[expose] public def LeLo (a b : Option ℝ) : Prop :=
  match a, b with
  | none, _ => True
  | some _, none => False
  | some x, some y => x ≤ y

public theorem leLo_none_left (b : Option ℝ) : LeLo none b := trivial

public theorem not_leLo_some_none (a : ℝ) : ¬ LeLo (some a) none := fun h ↦ h

public theorem leLo_some_some {a b : ℝ} : LeLo (some a) (some b) ↔ a ≤ b := Iff.rfl

public theorem leLo_refl (a : Option ℝ) : LeLo a a := by
  cases a <;> simp [LeLo]

public theorem leLo_trans {a b c : Option ℝ} (h1 : LeLo a b) (h2 : LeLo b c) : LeLo a c := by
  cases a with
  | none => trivial
  | some x =>
    cases b with
    | none => exact False.elim h1
    | some y =>
      cases c with
      | none => exact False.elim h2
      | some z => exact h1.trans h2

public theorem leLo_total (a b : Option ℝ) : LeLo a b ∨ LeLo b a := by
  cases a with
  | none => exact Or.inl trivial
  | some x =>
    cases b with
    | none => exact Or.inr trivial
    | some y => exact le_total x y

/-- Strict separation `I.hi < J.lo` (meaning `I` lies strictly to the left of `J`). -/
public def StrictLeftOf (I J : ClosedInterval) : Prop :=
  ∃ b a : ℝ, I.hi = some b ∧ J.lo = some a ∧ b < a

public theorem strictLeftOf_disjoint {I J : ClosedInterval} (h : StrictLeftOf I J) (x : ℝ) :
    ¬ (I.mem x ∧ J.mem x) := by
  rcases h with ⟨b, a, hhi, hlo, hlt⟩
  rintro ⟨hI, hJ⟩
  have h1 := hI.2 b hhi
  have h2 := hJ.1 a hlo
  linarith

private noncomputable def touchBool (hi lo : Option ℝ) : Bool := by
  classical
  exact match hi, lo with
  | some b, some a => decide (a ≤ b)
  | _, _ => true

/-- Coalesce a `LeLo`-sorted list of nonempty closed intervals into a strictly left-to-right
pairwise-disjoint list with the exact same union, in `O(m)` ticks. -/
public noncomputable def coalesceIntervalsT (xs : List ClosedInterval) :
    TimeM ℕ (List ClosedInterval) := by
  classical
  exact do
    let rev ← foldlT (fun (acc : List ClosedInterval) (nxt : ClosedInterval) ↦
      match acc with
      | [] => stepT 1 [nxt]
      | cur :: rest =>
        if touchBool cur.hi nxt.lo then
          stepT 1 (⟨cur.lo, maxHi cur.hi nxt.hi⟩ :: rest)
        else
          stepT 1 (nxt :: cur :: rest)) [] xs
    TimeM.tick 1
    pure rev.reverse

public theorem coalesceIntervalsT_spec (xs : List ClosedInterval)
    (hne : ∀ I ∈ xs, I.nonemptyBool = true)
    (hsorted : xs.Pairwise (fun I J ↦ LeLo I.lo J.lo)) :
    let res := (coalesceIntervalsT xs).ret
    res.length ≤ xs.length ∧
    (∀ I ∈ res, I.nonemptyBool = true) ∧
    res.Pairwise StrictLeftOf ∧
    (∀ x : ℝ, (∃ I ∈ res, I.mem x) ↔ (∃ I ∈ xs, I.mem x)) ∧
    (coalesceIntervalsT xs).time ≤ 2 * xs.length + 2 := by
  classical
  -- Step function on the reversed accumulator.
  let step : List ClosedInterval → ClosedInterval → List ClosedInterval := fun acc nxt ↦
    match acc with
    | [] => [nxt]
    | cur :: rest =>
      if touchBool cur.hi nxt.lo then ⟨cur.lo, maxHi cur.hi nxt.hi⟩ :: rest
      else nxt :: cur :: rest
  -- Helper invariant on reversed accumulator `acc` (where `acc` is strictly right-to-left!).
  have hfold : ∀ (ys : List ClosedInterval) (acc : List ClosedInterval),
      (∀ I ∈ ys, I.nonemptyBool = true) →
      ys.Pairwise (fun I J ↦ LeLo I.lo J.lo) →
      (∀ I ∈ acc, I.nonemptyBool = true) →
      acc.Pairwise (fun J I ↦ StrictLeftOf I J) →
      (∀ c rest, acc = c :: rest → ∀ nxt ∈ ys, LeLo c.lo nxt.lo) →
      let res := ys.foldl step acc
      res.length ≤ acc.length + ys.length ∧
      (∀ I ∈ res, I.nonemptyBool = true) ∧
      res.Pairwise (fun J I ↦ StrictLeftOf I J) ∧
      (∀ x : ℝ, (∃ I ∈ res, I.mem x) ↔ (∃ I ∈ acc, I.mem x) ∨ (∃ I ∈ ys, I.mem x)) := by
    intro ys
    induction ys with
    | nil =>
      intro acc _ _ hneA hpwA _
      simp only [List.foldl_nil, List.length_nil, add_zero, List.not_mem_nil, false_and,
        exists_false, or_false]
      exact ⟨le_rfl, hneA, hpwA, fun _ ↦ trivial⟩
    | cons nxt ys ih =>
      intro acc hneY hpwY hneA hpwA hle_acc
      simp only [List.foldl_cons]
      have hnxt_ne : nxt.nonemptyBool = true := hneY nxt List.mem_cons_self
      have hys_ne : ∀ I ∈ ys, I.nonemptyBool = true :=
        fun I hI ↦ hneY I (List.mem_cons_of_mem nxt hI)
      rcases List.pairwise_cons.mp hpwY with ⟨hnxt_le, hys_pw⟩
      -- Analyze `step acc nxt`.
      cases acc with
      | nil =>
        have hrec := ih [nxt] hys_ne hys_pw
          (fun I hI ↦ by simp only [List.mem_singleton] at hI; rw [hI]; exact hnxt_ne)
          (List.pairwise_singleton _ _)
          (fun c rest hcr y hy ↦ by
            cases hcr; exact hnxt_le y hy)
        refine ⟨by simp only [step, List.length_cons, List.length_nil] at hrec ⊢; omega,
          hrec.2.1, hrec.2.2.1, fun x ↦ ?_⟩
        rw [show step [] nxt = [nxt] from rfl, hrec.2.2.2 x]; simp
      | cons cur rest =>
        have hcur_ne : cur.nonemptyBool = true := hneA cur List.mem_cons_self
        have hcur_le_nxt : LeLo cur.lo nxt.lo := hle_acc cur rest rfl nxt List.mem_cons_self
        rcases List.pairwise_cons.mp hpwA with ⟨hcur_gt_rest, hrest_pw⟩
        by_cases htouch : touchBool cur.hi nxt.lo = true
        · have hstep_eq : step (cur :: rest) nxt = ⟨cur.lo, maxHi cur.hi nxt.hi⟩ :: rest := by
            simp [step, htouch]
          rw [hstep_eq]
          let merged : ClosedInterval := ⟨cur.lo, maxHi cur.hi nxt.hi⟩
          have hmerged_ne : merged.nonemptyBool = true := by
            rw [ClosedInterval.nonemptyBool_eq_true_iff]
            rcases (ClosedInterval.nonemptyBool_eq_true_iff cur).mp hcur_ne with ⟨x0, hx0⟩
            refine ⟨x0, hx0.1, fun b hb ↦ ?_⟩
            dsimp only [merged, maxHi] at hb
            cases hch : cur.hi <;> cases hnh : nxt.hi <;>
              simp only [hch, hnh, reduceCtorEq, Option.some.injEq] at hb
            subst hb; exact (hx0.2 _ hch).trans (le_max_left _ _)
          have hmerged_mem : ∀ x : ℝ, merged.mem x ↔ cur.mem x ∨ nxt.mem x := by
            intro x
            rcases (ClosedInterval.nonemptyBool_eq_true_iff cur).mp hcur_ne with ⟨xc, hxc⟩
            rcases (ClosedInterval.nonemptyBool_eq_true_iff nxt).mp hnxt_ne with ⟨xn, hxn⟩
            have htouch_le : ∀ b a, cur.hi = some b → nxt.lo = some a → a ≤ b := by
              intro b a h1 h2; unfold touchBool at htouch; rw [h1, h2] at htouch
              exact decide_eq_true_eq.mp htouch
            constructor
            · rintro ⟨hloM, hhiM⟩
              -- Compare `x` against `cur.hi`.
              cases hch : cur.hi with
              | none => exact Or.inl ⟨hloM, by simp [hch]⟩
              | some b =>
                by_cases hxb : x ≤ b
                · exact Or.inl ⟨hloM, fun b' hb' ↦ by rw [hch] at hb'; cases hb'; exact hxb⟩
                · right
                  refine ⟨fun a ha ↦ ?_, fun b' hb' ↦ ?_⟩
                  · have hab := htouch_le b a hch ha; linarith
                  · have hmh : merged.hi = some (max b b') := by
                      dsimp only [merged, maxHi]; rw [hch, hb']
                    have hx_le := hhiM _ hmh
                    rcases max_cases b b' with ⟨hmax, _⟩ | ⟨hmax, _⟩ <;> linarith
            · rintro (hcur | hnxt)
              · refine ⟨hcur.1, fun b hb ↦ ?_⟩
                dsimp only [merged, maxHi] at hb
                cases hch : cur.hi <;> cases hnh : nxt.hi <;>
                  simp only [hch, hnh, reduceCtorEq, Option.some.injEq] at hb
                subst hb; exact (hcur.2 _ hch).trans (le_max_left _ _)
              · refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
                · cases hnl : nxt.lo with
                  | none =>
                    rw [ha, hnl] at hcur_le_nxt; exact absurd hcur_le_nxt id
                  | some a2 =>
                    rw [ha, hnl] at hcur_le_nxt
                    exact hcur_le_nxt.trans (hnxt.1 a2 hnl)
                · dsimp only [merged, maxHi] at hb
                  cases hch : cur.hi <;> cases hnh : nxt.hi <;>
                    simp only [hch, hnh, reduceCtorEq, Option.some.injEq] at hb
                  subst hb; exact (hnxt.2 _ hnh).trans (le_max_right _ _)
          have hmerged_pw : (merged :: rest).Pairwise (fun J I ↦ StrictLeftOf I J) := by
            rw [List.pairwise_cons]
            refine ⟨fun I hI ↦ ?_, hrest_pw⟩
            rcases hcur_gt_rest I hI with ⟨b, a, h1, h2, hlt⟩
            exact ⟨b, a, h1, h2, hlt⟩
          have hrec := ih (merged :: rest) hys_ne hys_pw
            (fun I hI ↦ by
              rcases List.mem_cons.mp hI with rfl | hI'
              · exact hmerged_ne
              · exact hneA I (List.mem_cons_of_mem cur hI'))
            hmerged_pw
            (fun c rs hcr y hy ↦ by
              cases hcr
              exact leLo_trans hcur_le_nxt (hnxt_le y hy))
          refine ⟨by simp only [merged, List.length_cons] at hrec ⊢; omega,
            hrec.2.1, hrec.2.2.1, fun x ↦ ?_⟩
          rw [hrec.2.2.2 x]
          simp only [List.mem_cons, exists_eq_or_imp, hmerged_mem x]
          constructor
          · rintro (((h1 | h2) | h3) | h4)
            · exact Or.inl (Or.inl h1)
            · exact Or.inr (Or.inl h2)
            · exact Or.inl (Or.inr h3)
            · exact Or.inr (Or.inr h4)
          · rintro ((h1 | h2) | (h3 | h4))
            · exact Or.inl (Or.inl (Or.inl h1))
            · exact Or.inl (Or.inr h2)
            · exact Or.inl (Or.inl (Or.inr h3))
            · exact Or.inr h4
        · have hstep_eq : step (cur :: rest) nxt = nxt :: cur :: rest := by
            simp [step, htouch]
          rw [hstep_eq]
          have hstrict_cn : StrictLeftOf cur nxt := by
            unfold touchBool at htouch
            cases hch : cur.hi with
            | none => simp [hch] at htouch
            | some b =>
              cases hnl : nxt.lo with
              | none => simp [hch, hnl] at htouch
              | some a =>
                simp only [hch, hnl, decide_eq_true_eq, not_le] at htouch
                exact ⟨b, a, hch, hnl, htouch⟩
          have hstrict_trans : ∀ I ∈ rest, StrictLeftOf I nxt := by
            intro I hI
            rcases hcur_gt_rest I hI with ⟨b1, a1, h1, h2, hlt1⟩
            rcases hstrict_cn with ⟨b2, a2, h3, h4, hlt2⟩
            rcases (ClosedInterval.nonemptyBool_eq_true_iff cur).mp hcur_ne with ⟨xc, hxc⟩
            have hle_c : a1 ≤ b2 := (hxc.1 a1 h2).trans (hxc.2 b2 h3)
            exact ⟨b1, a2, h1, h4, lt_trans hlt1 (hle_c.trans_lt hlt2)⟩
          have hpw' : (nxt :: cur :: rest).Pairwise (fun J I ↦ StrictLeftOf I J) := by
            rw [List.pairwise_cons]
            refine ⟨fun I hI ↦ ?_, hpwA⟩
            rcases List.mem_cons.mp hI with rfl | hI'
            · exact hstrict_cn
            · exact hstrict_trans I hI'
          have hrec := ih (nxt :: cur :: rest) hys_ne hys_pw
            (fun I hI ↦ by
              rcases List.mem_cons.mp hI with rfl | hI'
              · exact hnxt_ne
              · exact hneA I hI')
            hpw'
            (fun c rs hcr y hy ↦ by cases hcr; exact hnxt_le y hy)
          refine ⟨by simp only [List.length_cons] at hrec ⊢; omega,
            hrec.2.1, hrec.2.2.1, fun x ↦ ?_⟩
          rw [hrec.2.2.2 x]
          simp only [List.mem_cons, exists_eq_or_imp]
          constructor
          · rintro ((h1 | h2 | h3) | h4)
            · exact Or.inr (Or.inl h1)
            · exact Or.inl (Or.inl h2)
            · exact Or.inl (Or.inr h3)
            · exact Or.inr (Or.inr h4)
          · rintro ((h1 | h2) | (h3 | h4))
            · exact Or.inl (Or.inr (Or.inl h1))
            · exact Or.inl (Or.inr (Or.inr h2))
            · exact Or.inl (Or.inl h3)
            · exact Or.inr h4
  have hmain := hfold xs [] hne hsorted (by simp) List.Pairwise.nil (by simp)
  unfold coalesceIntervalsT
  have hret_eq : (foldlT (fun (acc : List ClosedInterval) (nxt : ClosedInterval) ↦
      match acc with
      | [] => stepT 1 [nxt]
      | cur :: rest =>
        if touchBool cur.hi nxt.lo then stepT 1 (⟨cur.lo, maxHi cur.hi nxt.hi⟩ :: rest)
        else stepT 1 (nxt :: cur :: rest)) [] xs).ret = xs.foldl step [] := by
    rw [ret_foldlT]; congr 1; funext acc nxt
    cases acc with
    | nil => simp [step]
    | cons cur rest => dsimp only [step]; split_ifs <;> simp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [TimeM.ret_bind, TimeM.ret_pure, hret_eq, List.length_reverse]
    simpa using hmain.1
  · simp only [TimeM.ret_bind, TimeM.ret_pure, hret_eq, List.mem_reverse]
    exact hmain.2.1
  · simp only [TimeM.ret_bind, TimeM.ret_pure, hret_eq]
    rw [List.pairwise_reverse]
    exact hmain.2.2.1
  · intro x
    simp only [TimeM.ret_bind, TimeM.ret_pure, hret_eq, List.mem_reverse]
    simpa using hmain.2.2.2 x
  · simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
    have ht := time_foldlT_le (fun (acc : List ClosedInterval) (nxt : ClosedInterval) ↦
      match acc with
      | [] => stepT 1 [nxt]
      | cur :: rest =>
        if touchBool cur.hi nxt.lo then stepT 1 (⟨cur.lo, maxHi cur.hi nxt.hi⟩ :: rest)
        else stepT 1 (nxt :: cur :: rest)) 1
      (fun acc nxt ↦ by cases acc with | nil => simp | cons _ _ => dsimp only; split_ifs <;> simp)
      [] xs
    omega

/-! ## `O(m log m)` 1D Maximum-Overlap Sweep -/

/-- Exact number of intervals in `Is` containing `x`. -/
public noncomputable def intervalDepth (Is : List ClosedInterval) (x : ℝ) : ℕ := by
  classical exact Is.countP (fun I ↦ decide (I.mem x))

public theorem intervalDepth_nil (x : ℝ) : intervalDepth [] x = 0 := by
  unfold intervalDepth; rfl

public theorem intervalDepth_append (xs ys : List ClosedInterval) (x : ℝ) :
    intervalDepth (xs ++ ys) x = intervalDepth xs x + intervalDepth ys x := by
  classical
  unfold intervalDepth
  exact List.countP_append

/-- Strictly left-to-right pairwise-disjoint intervals contain any `x` at most once. -/
public theorem intervalDepth_eq_one_of_pairwise_strictLeftOf {Is : List ClosedInterval}
    (hpw : Is.Pairwise StrictLeftOf) {x : ℝ} (hmem : ∃ I ∈ Is, I.mem x) :
    intervalDepth Is x = 1 := by
  classical
  unfold intervalDepth
  induction Is with
  | nil => rcases hmem with ⟨_, h, _⟩; simp at h
  | cons I Is ih =>
    rcases List.pairwise_cons.mp hpw with ⟨hI_lt, hIs_pw⟩
    simp only [List.countP_cons]
    by_cases hxI : I.mem x
    · have hzero : Is.countP (fun J ↦ decide (J.mem x)) = 0 := by
        rw [List.countP_eq_zero]
        intro J hJ hJmem
        exact strictLeftOf_disjoint (hI_lt J hJ) x ⟨hxI, decide_eq_true_eq.mp hJmem⟩
      simp [hxI, hzero]
    · rcases hmem with ⟨J, hJ, hxJ⟩
      rcases List.mem_cons.mp hJ with rfl | hJ'
      · exact absurd hxJ hxI
      · simp [hxI, ih hIs_pw ⟨J, hJ', hxJ⟩]

/-- If no interval in `Is` contains `x`, then `intervalDepth Is x = 0`. -/
public theorem intervalDepth_eq_zero_of_not_mem {Is : List ClosedInterval}
    {x : ℝ} (hnot : ¬ ∃ I ∈ Is, I.mem x) :
    intervalDepth Is x = 0 := by
  classical
  unfold intervalDepth
  rw [List.countP_eq_zero]
  intro I hI hmem
  exact hnot ⟨I, hI, decide_eq_true_eq.mp hmem⟩

private theorem length_flatMap_le_aux {α β : Type} (xs : List α) (f : α → List β) (B : ℕ)
    (hB : ∀ x, (f x).length ≤ B) : (xs.flatMap f).length ≤ xs.length * B := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have hx := hB x
    nlinarith

/-- `O(m log m)` sweep over a list of nonempty closed intervals `Is`, returning `(x*, maxDepth)`
with `maxDepth = max_{x ∈ ℝ} intervalDepth Is x` achieved at `x*`. -/
public noncomputable def maxOverlapSweepT (Is : List ClosedInterval) : TimeM ℕ (ℝ × ℕ) := by
  classical
  exact do
    let baseCount ← foldlT (fun (acc : ℕ) (I : ClosedInterval) ↦
      stepT 1 (if I.lo.isNone then acc + 1 else acc)) 0 Is
    let evs ← flatMapT (fun (I : ClosedInterval) ↦
      let eLo : List (ℝ ×ₗ ℕ) := match I.lo with | some a => [toLex (a, 0)] | none => []
      let eHi : List (ℝ ×ₗ ℕ) := match I.hi with | some b => [toLex (b, 1)] | none => []
      stepT 1 (eLo ++ eHi)) Is
    let sorted ← mergeSortLexT evs
    let initX : ℝ := match sorted with
      | [] => 0
      | e :: _ => (ofLex e).1 - 1
    let final ← foldlT (fun (st : ℤ × ℝ × ℕ) (e : ℝ ×ₗ ℕ) ↦
      let x := (ofLex e).1
      let tag := (ofLex e).2
      if tag = 0 then
        let cur' := st.1 + 1
        let best' := if st.2.2 < cur'.toNat then (x, cur'.toNat) else st.2
        stepT 1 (cur', best')
      else
        let best' := if st.2.2 < st.1.toNat then (x, st.1.toNat) else st.2
        stepT 1 (st.1 - 1, best')) ((baseCount : ℤ), (initX, baseCount)) sorted
    TimeM.tick 1
    pure final.2

public theorem maxOverlapSweepT_spec (Is : List ClosedInterval)
    (hne : ∀ I ∈ Is, I.nonemptyBool = true) :
    let res := (maxOverlapSweepT Is).ret
    res.2 ≤ intervalDepth Is res.1 ∧
    (∀ x : ℝ, intervalDepth Is x ≤ res.2) ∧
    (maxOverlapSweepT Is).time ≤
      2 * Is.length * Nat.clog 2 (2 * Is.length) + 14 * Is.length + 10 := by
  classical
  -- Step 1: exact formula for `baseCount`.
  have hbase_eq : Is.foldl (fun acc (I : ClosedInterval) ↦ if I.lo.isNone then acc + 1 else acc) 0 =
      Is.countP (fun I ↦ I.lo.isNone) := by
    suffices h : ∀ (xs : List ClosedInterval) (init : ℕ),
        xs.foldl (fun acc I ↦ if I.lo.isNone then acc + 1 else acc) init =
          init + xs.countP (fun I ↦ I.lo.isNone) by
      simpa using h Is 0
    intro xs; induction xs with
    | nil => intro _; simp
    | cons x xs ih =>
      intro init; simp only [List.foldl_cons, List.countP_cons, ih]
      cases x.lo
      · simp; omega
      · simp
  -- Step 2: event list counts match endpoint counts of `Is`.
  let evsOf : ClosedInterval → List (ℝ ×ₗ ℕ) := fun I ↦
    (match I.lo with | some a => [toLex (a, 0)] | none => []) ++
    (match I.hi with | some b => [toLex (b, 1)] | none => [])
  let evs := Is.flatMap evsOf
  have hevs_len : evs.length ≤ 2 * Is.length := by
    have h := length_flatMap_le_aux Is evsOf 2 (fun I ↦ by
      dsimp only [evsOf]; cases I.lo <;> cases I.hi <;> simp)
    linarith
  have hevs_tags : ∀ e ∈ evs, (ofLex e).2 = 0 ∨ (ofLex e).2 = 1 := by
    intro e he
    rcases List.mem_flatMap.mp he with ⟨I, _, hI⟩
    dsimp only [evsOf] at hI
    rcases List.mem_append.mp hI with hL | hR
    · cases hlo : I.lo with
      | none => simp [hlo] at hL
      | some a => simp only [hlo, List.mem_singleton] at hL; left; subst hL; simp
    · cases hhi : I.hi with
      | none => simp [hhi] at hR
      | some b => simp only [hhi, List.mem_singleton] at hR; right; subst hR; simp
  have hevs_count0 : ∀ (P : ℝ → Bool),
      evs.countP (fun e ↦ P (ofLex e).1 && decide ((ofLex e).2 = 0)) =
        Is.countP (fun I ↦ match I.lo with | some a => P a | none => false) := by
    intro P
    suffices h : ∀ xs : List ClosedInterval,
        (xs.flatMap evsOf).countP (fun e ↦ P (ofLex e).1 && decide ((ofLex e).2 = 0)) =
          xs.countP (fun I ↦ match I.lo with | some a => P a | none => false) from h Is
    intro xs
    induction xs with
    | nil => simp
    | cons I xs ih =>
      simp only [List.flatMap_cons, List.countP_append, List.countP_cons, ih]
      have h1 : (evsOf I).countP (fun e ↦ P (ofLex e).1 && decide ((ofLex e).2 = 0)) =
          if (match I.lo with | some a => P a | none => false) then 1 else 0 := by
        dsimp only [evsOf]
        cases I.lo <;> cases I.hi <;> simp [List.countP_cons]
      omega
  have hevs_count1 : ∀ (P : ℝ → Bool),
      evs.countP (fun e ↦ P (ofLex e).1 && decide ((ofLex e).2 = 1)) =
        Is.countP (fun I ↦ match I.hi with | some b => P b | none => false) := by
    intro P
    suffices h : ∀ xs : List ClosedInterval,
        (xs.flatMap evsOf).countP (fun e ↦ P (ofLex e).1 && decide ((ofLex e).2 = 1)) =
          xs.countP (fun I ↦ match I.hi with | some b => P b | none => false) from h Is
    intro xs
    induction xs with
    | nil => simp
    | cons I xs ih =>
      simp only [List.flatMap_cons, List.countP_append, List.countP_cons, ih]
      have h1 : (evsOf I).countP (fun e ↦ P (ofLex e).1 && decide ((ofLex e).2 = 1)) =
          if (match I.hi with | some b => P b | none => false) then 1 else 0 := by
        dsimp only [evsOf]
        cases I.lo <;> cases I.hi <;> simp [List.countP_cons]
      omega
  -- Step 3: exact signed depth identity for ANY `x : ℝ`.
  have hdepth_formula : ∀ x : ℝ,
      (intervalDepth Is x : ℤ) =
        (Is.countP (fun I ↦ I.lo.isNone) : ℤ) +
        (Is.countP (fun I ↦ match I.lo with | some a => decide (a ≤ x) | none => false) : ℤ) -
        (Is.countP (fun I ↦ match I.hi with | some b => decide (b < x) | none => false) : ℤ) := by
    intro x
    unfold intervalDepth
    suffices h : ∀ xs : List ClosedInterval, (∀ I ∈ xs, I.nonemptyBool = true) →
        (xs.countP (fun I ↦ decide (I.mem x)) : ℤ) =
          (xs.countP (fun I ↦ I.lo.isNone) : ℤ) +
          (xs.countP (fun I ↦ match I.lo with | some a => decide (a ≤ x) | none => false) : ℤ) -
          (xs.countP (fun I ↦ match I.hi with | some b => decide (b < x) | none => false) : ℤ) from
      h Is hne
    intro xs hneX
    induction xs with
    | nil => simp
    | cons I xs ih =>
      have hI := hneX I List.mem_cons_self
      have hrec := ih (fun J hJ ↦ hneX J (List.mem_cons_of_mem I hJ))
      simp only [List.countP_cons, Nat.cast_add]
      let pLo : Bool := match I.lo with | some a => decide (a ≤ x) | none => false
      let pHi : Bool := match I.hi with | some b => decide (b < x) | none => false
      have h1 : ((if decide (I.mem x) then 1 else 0 : ℕ) : ℤ) =
          ((if I.lo.isNone then 1 else 0 : ℕ) : ℤ) +
          ((if pLo then 1 else 0 : ℕ) : ℤ) - ((if pHi then 1 else 0 : ℕ) : ℤ) := by
        unfold ClosedInterval.mem; dsimp only [pLo, pHi]
        rcases I with ⟨lo, hi⟩
        cases lo with
        | none =>
          cases hi with
          | none => simp
          | some b =>
            by_cases hbx : b < x
            · have hnot : ¬ x ≤ b := not_le.mpr hbx
              simp [hbx, hnot]
            · have hle : x ≤ b := not_lt.mp hbx
              simp [hbx, hle]
        | some a =>
          cases hi with
          | none =>
            by_cases hax : a ≤ x <;> simp [hax]
          | some b =>
            have hab : a ≤ b := by
              unfold ClosedInterval.nonemptyBool at hI
              exact decide_eq_true_eq.mp hI
            by_cases hax : a ≤ x
            · by_cases hbx : b < x
              · have hnot : ¬ x ≤ b := not_le.mpr hbx
                simp [hax, hbx, hnot]
              · have hle : x ≤ b := not_lt.mp hbx
                simp [hax, hbx, hle]
            · have hnbx : ¬ b < x := by linarith
              simp [hax, hnbx]
      linarith
  -- Step 4: properties of `sorted = (mergeSortLexT evs).ret`.
  set sorted := (mergeSortLexT evs).ret
  let initX : ℝ := match sorted with | [] => 0 | e :: _ => (ofLex e).1 - 1
  have hperm : sorted.Perm evs := mergeSortLexT_perm evs
  have hpw : sorted.Pairwise (· ≤ ·) := mergeSortLexT_sorted evs
  have hcount_perm : ∀ p : (ℝ ×ₗ ℕ) → Bool, sorted.countP p = evs.countP p :=
    fun p ↦ hperm.countP_eq p
  -- Init point `initX` has `intervalDepth Is initX = baseCount`!
  have hinit_depth : intervalDepth Is initX = Is.countP (fun I ↦ I.lo.isNone) := by
    have hnone_le : ∀ e ∈ sorted, initX < (ofLex e).1 := by
      have haux : ∀ (s : List (ℝ ×ₗ ℕ)), s.Pairwise (· ≤ ·) → ∀ e ∈ s,
          (match s with | [] => (0 : ℝ) | e0 :: _ => (ofLex e0).1 - 1) < (ofLex e).1 := by
        intro s hspw e he
        cases s with
        | nil => simp at he
        | cons e0 rest =>
          rcases List.mem_cons.mp he with rfl | he'
          · linarith
          · have hle : e0 ≤ e := (List.pairwise_cons.mp hspw).1 e he'
            rcases Prod.Lex.le_iff.mp hle with hlt | ⟨heq, _⟩ <;> linarith
      exact haux sorted hpw
    have h0 : Is.countP (fun I ↦ match I.lo with | some a => decide (a ≤ initX) | none => false) =
      0 := by
      rw [← hevs_count0 (fun a ↦ decide (a ≤ initX)), ← hcount_perm, List.countP_eq_zero]
      intro e he
      simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
      intro hle _; linarith [hnone_le e he]
    have h1 : Is.countP (fun I ↦ match I.hi with | some b => decide (b < initX) | none => false) =
      0 := by
      rw [← hevs_count1 (fun b ↦ decide (b < initX)), ← hcount_perm, List.countP_eq_zero]
      intro e he
      simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
      intro hlt _; linarith [hnone_le e he]
    have hd := hdepth_formula initX
    rw [h0, h1] at hd
    omega
  -- Step 5: fold invariant along `sorted = done ++ rem`.
  let stepEv : (ℤ × ℝ × ℕ) → (ℝ ×ₗ ℕ) → (ℤ × ℝ × ℕ) := fun st e ↦
    let x := (ofLex e).1
    let tag := (ofLex e).2
    if tag = 0 then
      let cur' := st.1 + 1
      let best' := if st.2.2 < cur'.toNat then (x, cur'.toNat) else st.2
      (cur', best')
    else
      let best' := if st.2.2 < st.1.toNat then (x, st.1.toNat) else st.2
      (st.1 - 1, best')
  have hscan : ∀ (rem done : List (ℝ ×ₗ ℕ)) (st : ℤ × ℝ × ℕ),
      done ++ rem = sorted →
      st.1 = (Is.countP (fun I ↦ I.lo.isNone) : ℤ) +
        (done.countP (fun e ↦ decide ((ofLex e).2 = 0)) : ℤ) -
        (done.countP (fun e ↦ decide ((ofLex e).2 = 1)) : ℤ) →
      st.2.2 ≤ intervalDepth Is st.2.1 →
      let fin := rem.foldl stepEv st
      st.2.2 ≤ fin.2.2 ∧
      fin.2.2 ≤ intervalDepth Is fin.2.1 ∧
      ∀ u ∈ rem, (∀ d ∈ done, (ofLex d).1 = (ofLex u).1 → (ofLex d).2 = 0) →
        intervalDepth Is (ofLex u).1 ≤ fin.2.2 := by
    intro rem
    induction rem with
    | nil =>
      intro done st _ _ hok
      simp only [List.foldl_nil]
      exact ⟨le_rfl, hok, fun _ h _ ↦ by simp at h⟩
    | cons e rem ih =>
      intro done st hsplit hcur hok
      simp only [List.foldl_cons]
      have he_mem : e ∈ sorted := by rw [← hsplit]; simp
      have he_tag : (ofLex e).2 = 0 ∨ (ofLex e).2 = 1 := hevs_tags e (hperm.mem_iff.mp he_mem)
      have hpw_split : ∀ d ∈ done, d ≤ e := by
        intro d hd
        have h1 := List.pairwise_append.mp (hsplit ▸ hpw)
        exact h1.2.2 d hd e List.mem_cons_self
      have hpw_rem : ∀ r ∈ rem, e ≤ r := by
        intro r hr
        have h1 := List.pairwise_append.mp (hsplit ▸ hpw)
        exact (List.pairwise_cons.mp h1.2.1).1 r hr
      set x := (ofLex e).1
      have hdepth_x : (intervalDepth Is x : ℤ) =
          (Is.countP (fun I ↦ I.lo.isNone) : ℤ) +
          (sorted.countP (fun u ↦ decide ((ofLex u).1 ≤ x) && decide ((ofLex u).2 = 0)) : ℤ) -
          (sorted.countP (fun u ↦ decide ((ofLex u).1 < x) && decide ((ofLex u).2 = 1)) : ℤ) := by
        rw [hdepth_formula x, ← hevs_count0, ← hevs_count1, ← hcount_perm, ← hcount_perm]
      have hsplit_c : ∀ p : (ℝ ×ₗ ℕ) → Bool,
          sorted.countP p = done.countP p + (if p e then 1 else 0) + rem.countP p := by
        intro p; rw [← hsplit, List.countP_append, List.countP_cons]; omega
      have hdone_le0 : done.countP (fun u ↦ decide ((ofLex u).2 = 0)) =
          done.countP (fun u ↦ decide ((ofLex u).1 ≤ x) && decide ((ofLex u).2 = 0)) := by
        refine List.countP_congr (fun u hu ↦ ?_)
        have hle : (ofLex u).1 ≤ x := by
          rcases Prod.Lex.le_iff.mp (hpw_split u hu) with hlt | ⟨heq, _⟩
          · exact hlt.le
          · exact heq.le
        simp [hle]
      have hdone_ge1 : done.countP (fun u ↦ decide ((ofLex u).1 < x) && decide ((ofLex u).2 = 1)) ≤
          done.countP (fun u ↦ decide ((ofLex u).2 = 1)) := by
        suffices h : ∀ ds : List (ℝ ×ₗ ℕ),
            ds.countP (fun u ↦ decide ((ofLex u).1 < x) && decide ((ofLex u).2 = 1)) ≤
            ds.countP (fun u ↦ decide ((ofLex u).2 = 1)) from h done
        intro ds
        induction ds with
        | nil => simp
        | cons u us ihu =>
          simp only [List.countP_cons]
          by_cases h1 : (ofLex u).2 = 1 <;> by_cases h2 : (ofLex u).1 < x <;>
            simp [h1, h2] <;> omega
      have hrem_no_lt1 : rem.countP (fun u ↦ decide ((ofLex u).1 < x) && decide ((ofLex u).2 = 1)) =
        0 := by
        rw [List.countP_eq_zero]
        intro u hu; simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
        intro hlt _
        rcases Prod.Lex.le_iff.mp (hpw_rem u hu) with h1 | ⟨h1, _⟩ <;> linarith
      have hnext_cur : (stepEv st e).1 = (Is.countP (fun I ↦ I.lo.isNone) : ℤ) +
          ((done ++ [e]).countP (fun u ↦ decide ((ofLex u).2 = 0)) : ℤ) -
          ((done ++ [e]).countP (fun u ↦ decide ((ofLex u).2 = 1)) : ℤ) := by
        simp only [List.countP_append, List.countP_singleton, Nat.cast_add]
        dsimp only [stepEv]
        rcases he_tag with h0 | h1
        · simp [h0, hcur]; ring
        · simp [h1, hcur]; ring
      have hnext_ok : (stepEv st e).2.2 ≤ intervalDepth Is (stepEv st e).2.1 ∧
          st.2.2 ≤ (stepEv st e).2.2 := by
        dsimp only [stepEv]
        rcases he_tag with h0 | h1
        · simp only [h0, ↓reduceIte]
          have hle_dep : st.1 + 1 ≤ (intervalDepth Is x : ℤ) := by
            rw [hdepth_x, hsplit_c, hsplit_c, hcur, hdone_le0, hrem_no_lt1]
            have he1 : (ofLex e).1 = x := rfl
            simp only [he1, h0, decide_true, Bool.and_true, le_refl, lt_self_iff_false,
              decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
              Nat.cast_add, Nat.cast_one, Nat.cast_zero]
            omega
          split_ifs with hlt
          · exact ⟨by change (st.1 + 1).toNat ≤ intervalDepth Is x; omega, hlt.le⟩
          · exact ⟨hok, le_rfl⟩
        · simp only [h1, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
          have hle_dep : st.1 ≤ (intervalDepth Is x : ℤ) := by
            rw [hdepth_x, hsplit_c, hsplit_c, hcur, hdone_le0, hrem_no_lt1]
            have he1 : (ofLex e).1 = x := rfl
            simp only [he1, h1, show (1 : ℕ) ≠ 0 by decide, decide_false, Bool.and_false,
              lt_self_iff_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
              Nat.cast_add, Nat.cast_zero]
            omega
          split_ifs with hlt
          · exact ⟨by change st.1.toNat ≤ intervalDepth Is x; omega, hlt.le⟩
          · exact ⟨hok, le_rfl⟩
      have hrec := ih (done ++ [e]) (stepEv st e) (by simpa [List.append_assoc] using hsplit)
        hnext_cur hnext_ok.1
      -- Helper: if `(ofLex e).2 = 1` and `done` has no `(x, 1)`, then `depth x ≤ (stepEv st
      -- e).2.2`.
      have htag1_hit : (ofLex e).2 = 1 → (∀ d ∈ done, (ofLex d).1 = x → (ofLex d).2 = 0) →
          intervalDepth Is x ≤ (stepEv st e).2.2 := by
        intro h1 hno1
        have hdone_eq1 : done.countP (fun u ↦ decide ((ofLex u).2 = 1)) =
            done.countP (fun u ↦ decide ((ofLex u).1 < x) && decide ((ofLex u).2 = 1)) := by
          refine List.countP_congr (fun u hu ↦ ?_)
          by_cases hu1 : (ofLex u).2 = 1
          · have hlt_u : (ofLex u).1 < x := by
              rcases Prod.Lex.le_iff.mp (hpw_split u hu) with hlt | ⟨heq, _⟩
              · exact hlt
              · have := hno1 u hu heq; omega
            simp [hu1, hlt_u]
          · simp [hu1]
        have hrem_no_le0 : rem.countP (fun u ↦ decide ((ofLex u).1 ≤ x) && decide ((ofLex u).2 =
          0)) = 0 := by
          rw [List.countP_eq_zero]
          intro u hu; simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
          intro hle hu0
          rcases Prod.Lex.le_iff.mp (hpw_rem u hu) with hlt | ⟨_, htag⟩
          · linarith
          · rw [h1, hu0] at htag; omega
        have heq_dep : st.1 = (intervalDepth Is x : ℤ) := by
          rw [hdepth_x, hsplit_c, hsplit_c, hcur, hdone_le0, hdone_eq1, hrem_no_le0, hrem_no_lt1]
          have he1 : (ofLex e).1 = x := rfl
          simp only [he1, h1, show (1 : ℕ) ≠ 0 by decide, decide_false, Bool.and_false,
            lt_self_iff_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
            Nat.cast_add, Nat.cast_zero]
          omega
        dsimp only [stepEv]; simp only [h1, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
        split_ifs with hlt <;> omega
      refine ⟨hnext_ok.2.trans hrec.1, hrec.2.1, fun u hu hno1 ↦ ?_⟩
      rcases List.mem_cons.mp hu with rfl | hu'
      · rcases he_tag with h0 | h1
        · by_cases hmore0 : ∃ u' ∈ rem, (ofLex u').1 = x ∧ (ofLex u').2 = 0
          · rcases hmore0 with ⟨u', hu', hux, _⟩
            rw [show (ofLex u).1 = (ofLex u').1 from hux.symm]
            apply hrec.2.2 u' hu'
            intro d hd hdx
            rcases List.mem_append.mp hd with hd1 | hd2
            · exact hno1 d hd1 (hdx.trans hux)
            · simp only [List.mem_singleton] at hd2; rw [hd2]; exact h0
          · push Not at hmore0
            have hdone_eq1 : done.countP (fun u ↦ decide ((ofLex u).2 = 1)) =
                done.countP (fun u ↦ decide ((ofLex u).1 < x) && decide ((ofLex u).2 = 1)) := by
              refine List.countP_congr (fun u hu ↦ ?_)
              by_cases hu1 : (ofLex u).2 = 1
              · have hlt_u : (ofLex u).1 < x := by
                  rcases Prod.Lex.le_iff.mp (hpw_split u hu) with hlt | ⟨heq, _⟩
                  · exact hlt
                  · have := hno1 u hu heq; omega
                simp [hu1, hlt_u]
              · simp [hu1]
            have hrem_no_le0 : rem.countP (fun u ↦ decide ((ofLex u).1 ≤ x) && decide ((ofLex u).2 =
              0)) = 0 := by
              rw [List.countP_eq_zero]
              intro u hu; simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
              intro hle hu0
              rcases Prod.Lex.le_iff.mp (hpw_rem u hu) with hlt | ⟨heq, _⟩
              · linarith
              · exact hmore0 u hu heq.symm hu0
            have heq_dep : st.1 + 1 = (intervalDepth Is x : ℤ) := by
              rw [hdepth_x, hsplit_c, hsplit_c, hcur, hdone_le0, hdone_eq1, hrem_no_le0,
                hrem_no_lt1]
              have he1 : (ofLex u).1 = x := rfl
              simp only [he1, h0, decide_true, Bool.and_true, le_refl, lt_self_iff_false,
                decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
                Nat.cast_add, Nat.cast_one, Nat.cast_zero]
              omega
            have hle_st : intervalDepth Is x ≤ (stepEv st u).2.2 := by
              dsimp only [stepEv]; simp only [h0, ↓reduceIte]
              split_ifs with hlt <;> omega
            exact hle_st.trans hrec.1
        · exact (htag1_hit h1 hno1).trans hrec.1
      · by_cases hsame : (ofLex u).1 = x ∧ (ofLex e).2 = 1
        · rw [hsame.1]
          exact (htag1_hit hsame.2 (fun d hd hdx ↦ hno1 d hd (hdx.trans hsame.1.symm))).trans hrec.1
        · apply hrec.2.2 u hu'
          intro d hd hdx
          rcases List.mem_append.mp hd with hd1 | hd2
          · exact hno1 d hd1 hdx
          · simp only [List.mem_singleton] at hd2
            rw [hd2] at hdx ⊢
            rcases he_tag with h0 | h1
            · exact h0
            · exact absurd ⟨hdx.symm, h1⟩ hsame
  have hscan_res := hscan sorted [] ((Is.countP (fun I ↦ I.lo.isNone) : ℤ),
    (initX, Is.countP (fun I ↦ I.lo.isNone))) rfl (by simp) (by rw [hinit_depth])
  have hret_eq : (maxOverlapSweepT Is).ret = (sorted.foldl stepEv
      ((Is.countP (fun I ↦ I.lo.isNone) : ℤ), (initX, Is.countP (fun I ↦ I.lo.isNone)))).2 := by
    unfold maxOverlapSweepT
    simp only [TimeM.ret_bind, TimeM.ret_pure, ret_foldlT, ret_flatMapT, ret_stepT]
    rw [hbase_eq]
    have hevs_eq : Is.flatMap (fun I ↦
        (match I.lo with | some a => [toLex (a, 0)] | none => []) ++
        (match I.hi with | some b => [toLex (b, 1)] | none => [])) = evs := rfl
    rw [hevs_eq]
    congr 1; congr 1
    funext st e; dsimp only [stepEv]; split_ifs <;> simp only [ret_stepT]
  refine ⟨?_, ?_, ?_⟩
  · rw [hret_eq]; exact hscan_res.2.1
  · intro x
    rw [hret_eq]
    -- Find the largest finite endpoint `≤ x` in `sorted`, if any.
    let leEvs := sorted.filter (fun e ↦ decide ((ofLex e).1 ≤ x))
    by_cases hle_empty : leEvs = []
    · -- No finite endpoint `≤ x`, so `intervalDepth Is x ≤ baseCount ≤ fin.2.2`!
      have hno_lo : Is.countP (fun I ↦ match I.lo with | some a => decide (a ≤ x) | none => false) =
        0 := by
        rw [← hevs_count0 (fun a ↦ decide (a ≤ x)), ← hcount_perm, List.countP_eq_zero]
        intro e he; simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
        intro hle _
        have hmem : e ∈ leEvs := List.mem_filter.mpr ⟨he, decide_eq_true_eq.mpr hle⟩
        rw [hle_empty] at hmem; simp at hmem
      have hd := hdepth_formula x
      rw [hno_lo] at hd
      have hle_base : intervalDepth Is x ≤ Is.countP (fun I ↦ I.lo.isNone) := by omega
      exact hle_base.trans hscan_res.1
    · -- Pick `eMax ∈ leEvs` maximizing `(ofLex e).1`; depth at `x` is at most depth at `eMax`!
      have hle_ne : leEvs.toFinset.Nonempty := by
        cases h : leEvs with
        | nil => exact absurd h hle_empty
        | cons a _ => exact ⟨a, by simp⟩
      rcases leEvs.toFinset.exists_max_image (fun e ↦ (ofLex e).1) hle_ne with
        ⟨eMax, heMax_mem, heMax_max⟩
      have heMax_f := List.mem_filter.mp (List.mem_toFinset.mp heMax_mem)
      have heMax_sorted : eMax ∈ sorted := heMax_f.1
      have heMax_le : (ofLex eMax).1 ≤ x := decide_eq_true_eq.mp heMax_f.2
      have hdep_le : intervalDepth Is x ≤ intervalDepth Is (ofLex eMax).1 := by
        unfold intervalDepth
        suffices h : ∀ xs : List ClosedInterval,
            (∀ I ∈ xs, I.mem x → I.mem (ofLex eMax).1) →
            xs.countP (fun I ↦ decide (I.mem x)) ≤
              xs.countP (fun I ↦ decide (I.mem (ofLex eMax).1)) by
          apply h Is
          intro I hI hxI
          refine ⟨fun a ha ↦ ?_, fun b hb ↦ heMax_le.trans (hxI.2 b hb)⟩
          have ha_le : a ≤ x := hxI.1 a ha
          have ha_evs : toLex (a, 0) ∈ evs := by
            rw [List.mem_flatMap]; refine ⟨I, hI, ?_⟩
            dsimp only [evsOf]; rw [ha]; simp
          have ha_sorted : toLex (a, 0) ∈ sorted := hperm.symm.mem_iff.mp ha_evs
          have ha_in : toLex (a, 0) ∈ leEvs.toFinset :=
            List.mem_toFinset.mpr (List.mem_filter.mpr ⟨ha_sorted, decide_eq_true_eq.mpr ha_le⟩)
          simpa using heMax_max (toLex (a, 0)) ha_in
        intro xs hsub
        induction xs with
        | nil => simp
        | cons y ys ih =>
          simp only [List.countP_cons]
          have h1 := ih (fun I hI ↦ hsub I (List.mem_cons_of_mem y hI))
          by_cases hx : y.mem x
          · have hm := hsub y List.mem_cons_self hx
            simp [hx, hm]; omega
          · simp [hx]; omega
      exact hdep_le.trans (hscan_res.2.2 eMax heMax_sorted (by simp))
  · -- Time bound: `≤ 2 m clog 2 (2m) + 14 m + 10`.
    unfold maxOverlapSweepT
    simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
    have ht1 := time_foldlT_le (fun (acc : ℕ) (I : ClosedInterval) ↦
      stepT 1 (if I.lo.isNone then acc + 1 else acc)) 1 (fun _ _ ↦ by simp [time_stepT]) 0 Is
    have hbase_ret : (foldlT (fun (acc : ℕ) (I : ClosedInterval) ↦
        stepT 1 (if I.lo.isNone then acc + 1 else acc)) 0 Is).ret =
        Is.countP (fun I ↦ I.lo.isNone) := by
      rw [ret_foldlT]; simpa only [ret_stepT] using hbase_eq
    have ht2 := time_flatMapT_le (fun (I : ClosedInterval) ↦
      stepT 1 ((match I.lo with | some a => [toLex (a, 0)] | none => []) ++
        (match I.hi with | some b => [toLex (b, 1)] | none => []))) 1 2
      (fun _ ↦ by simp [time_stepT])
      (fun I ↦ by cases I.lo <;> cases I.hi <;> simp) Is
    have hevs_ret : (flatMapT (fun (I : ClosedInterval) ↦
      stepT 1 ((match I.lo with | some a => [toLex (a, 0)] | none => []) ++
        (match I.hi with | some b => [toLex (b, 1)] | none => []))) Is).ret = evs := by
      rw [ret_flatMapT]; simp only [ret_stepT]; rfl
    rw [hevs_ret, hbase_ret]
    have ht3 := time_mergeSortLexT_le evs
    have hclog_mono : evs.length * Nat.clog 2 evs.length ≤
      (2 * Is.length) * Nat.clog 2 (2 * Is.length) :=
      Nat.mul_le_mul hevs_len (Nat.clog_mono_right 2 hevs_len)
    have ht4 := time_foldlT_le (fun (st : ℤ × ℝ × ℕ) (e : ℝ ×ₗ ℕ) ↦
      if (ofLex e).2 = 0 then
        stepT 1 (st.1 + 1, if st.2.2 < (st.1 + 1).toNat then ((ofLex e).1, (st.1 + 1).toNat)
          else st.2)
      else
        stepT 1 (st.1 - 1, if st.2.2 < st.1.toNat then ((ofLex e).1, st.1.toNat) else st.2)) 1
      (fun st e ↦ by split_ifs <;> simp [time_stepT])
      ((Is.countP (fun I ↦ I.lo.isNone) : ℤ), (initX, Is.countP (fun I ↦ I.lo.isNone))) sorted
    have hslen : sorted.length = evs.length := mergeSortLexT_length evs
    rw [hslen] at ht4
    change _ + (_ + (_ + ((foldlT _ _ sorted).time + 1))) ≤ _
    dsimp only [initX, sorted] at ht4 ⊢
    omega


end Papers.arxiv_2607_19754
