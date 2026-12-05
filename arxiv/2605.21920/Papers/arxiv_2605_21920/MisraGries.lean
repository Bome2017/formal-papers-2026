module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongyi Zhang, Yixin Cao, "Minimum Sum Set
   Cover: Structures and Algorithm", arXiv:2605.21920, https://arxiv.org/abs/2605.21920.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Algebra.GroupWithZero.Nat

import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Executable Misra–Gries Heavy-Hitter Finder

This module implements and verifies the classic streaming Misra–Gries heavy-hitter algorithm in
`Cslib.Algorithms.Lean.TimeM ℕ`, used as a subroutine of the repaired FPT algorithm `msscFPT`
for minimum sum set cover in `Papers.«arxiv-2605.21920».Algorithm`.

## Main definitions

- `Papers.«arxiv-2605.21920».mgIncM`, `Papers.«arxiv-2605.21920».mgDecM`,
  `Papers.«arxiv-2605.21920».mgStepM`, `Papers.«arxiv-2605.21920».misraGriesAuxM`,
  `Papers.«arxiv-2605.21920».misraGriesM`: executable heavy-hitter finder in `TimeM ℕ`.

## Main results

- `Papers.«arxiv-2605.21920».misraGriesM_spec`: `misraGriesM cap stream` outputs at most `cap`
  candidates, contains every element `y` satisfying `stream.length < (cap + 1) * stream.count y`,
  and runs in at most `(2 * cap + 1) * (stream.length + 1)` steps.
-/

public section

namespace Papers.arxiv_2605_21920

open Cslib.Algorithms.Lean

private lemma ret_tbind_mg {T γ δ : Type*} [Add T] (m : TimeM T γ) (f : γ → TimeM T δ) :
    (TimeM.bind m f).ret = (f m.ret).ret := rfl

private lemma time_tbind_mg {T γ δ : Type*} [Add T] (m : TimeM T γ) (f : γ → TimeM T δ) :
    (TimeM.bind m f).time = m.time + (f m.ret).time := rfl

variable {V : Type*} [DecidableEq V]

/-- Scan Misra–Gries table `tab` for key `x`, incrementing its count if present. -/
def mgIncM (x : V) : List (V × ℕ) → TimeM ℕ (Bool × List (V × ℕ))
  | [] => pure (false, [])
  | (y, c) :: rest =>
    TimeM.bind (TimeM.tick.{0, 0} (1 : ℕ)) fun _ =>
      if x = y then pure (true, (y, c + 1) :: rest)
      else
        TimeM.bind (mgIncM x rest) fun r =>
          pure (r.1, (y, c) :: r.2)

/-- Decrement every entry of a Misra–Gries table by 1 and remove entries reaching 0. -/
def mgDecM : List (V × ℕ) → TimeM ℕ (List (V × ℕ))
  | [] => pure []
  | (y, c) :: rest =>
    TimeM.bind (TimeM.tick.{0, 0} (1 : ℕ)) fun _ =>
      TimeM.bind (mgDecM rest) fun r =>
        if c ≤ 1 then pure r else pure ((y, c - 1) :: r)

/-- Single streaming step of the Misra–Gries heavy-hitter algorithm with capacity `cap`. -/
def mgStepM (cap : ℕ) (x : V) (tab : List (V × ℕ)) : TimeM ℕ (List (V × ℕ)) :=
  TimeM.bind (mgIncM x tab) fun r =>
    if r.1 then pure r.2
    else if tab.length < cap then
      TimeM.bind (TimeM.tick.{0, 0} (1 : ℕ)) fun _ => pure ((x, 1) :: tab)
    else mgDecM tab

/-- Streaming fold of `mgStepM` over a list of vertices. -/
def misraGriesAuxM (cap : ℕ) : List V → List (V × ℕ) → TimeM ℕ (List (V × ℕ))
  | [], tab => pure tab
  | x :: xs, tab =>
    TimeM.bind (mgStepM cap x tab) fun tab' =>
      misraGriesAuxM cap xs tab'

/-- Executable Misra–Gries heavy-hitter finder in `TimeM ℕ`: returns at most `cap` candidate
vertices including every element occurring strictly more than `stream.length / (cap + 1)` times. -/
def misraGriesM (cap : ℕ) (stream : List V) : TimeM ℕ (List V) :=
  TimeM.bind (misraGriesAuxM cap stream []) fun tab =>
    TimeM.bind (TimeM.tick.{0, 0} (tab.length : ℕ)) fun _ =>
      pure (tab.map Prod.fst)

/-- Count associated with `y` in Misra–Gries table `tab` (`0` if absent). -/
private def mgCount (y : V) : List (V × ℕ) → ℕ
  | [] => 0
  | (z, c) :: rest => if y = z then c else mgCount y rest

/-- Sum of all counters in a Misra–Gries table. -/
private def mgSum (tab : List (V × ℕ)) : ℕ :=
  (tab.map Prod.snd).sum

private lemma mgCount_eq_zero_of_not_mem {y : V} {tab : List (V × ℕ)}
    (h : y ∉ tab.map Prod.fst) : mgCount y tab = 0 := by
  induction tab with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨z, c⟩
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp only [mgCount, h.1, ↓reduceIte]
    exact ih h.2

private lemma mgIncM_time_le (x : V) (tab : List (V × ℕ)) :
    (mgIncM x tab).time ≤ tab.length := by
  induction tab with
  | nil => simp [mgIncM]
  | cons p rest ih =>
    rcases p with ⟨y, c⟩
    unfold mgIncM
    rw [time_tbind_mg, TimeM.time_tick]
    by_cases h : x = y
    · simp [h]
    · simp only [h, ↓reduceIte, time_tbind_mg, TimeM.time_pure, add_zero, List.length_cons]
      omega

omit [DecidableEq V] in
private lemma mgDecM_time_le (tab : List (V × ℕ)) : (mgDecM tab).time ≤ tab.length := by
  induction tab with
  | nil => simp [mgDecM]
  | cons p rest ih =>
    rcases p with ⟨y, c⟩
    unfold mgDecM
    rw [time_tbind_mg, TimeM.time_tick, time_tbind_mg]
    by_cases hc : c ≤ 1 <;> simp [hc] <;> omega

private lemma mgIncM_spec (x : V) (tab : List (V × ℕ))
    (hnd : (tab.map Prod.fst).Nodup) (hpos : ∀ p ∈ tab, 1 ≤ p.2) :
    let r := (mgIncM x tab).ret
    (r.1 = true ↔ x ∈ tab.map Prod.fst) ∧
    (r.1 = true →
      (r.2.map Prod.fst).Nodup ∧
      (∀ p ∈ r.2, 1 ≤ p.2) ∧
      r.2.length = tab.length ∧
      mgSum r.2 = mgSum tab + 1 ∧
      ∀ y, mgCount y r.2 = mgCount y tab + if y = x then 1 else 0) := by
  induction tab with
  | nil => simp [mgIncM]
  | cons p rest ih =>
    rcases p with ⟨z, c⟩
    have hnd_r : (rest.map Prod.fst).Nodup := (List.nodup_cons.mp hnd).2
    have hz_not : z ∉ rest.map Prod.fst := (List.nodup_cons.mp hnd).1
    have hpos_r : ∀ q ∈ rest, 1 ≤ q.2 := fun q hq => hpos q (List.mem_cons_of_mem _ hq)
    have hc_pos : 1 ≤ c := hpos (z, c) (List.mem_cons_self ..)
    unfold mgIncM
    rw [ret_tbind_mg]
    by_cases hxz : x = z
    · subst hxz
      simp only [↓reduceIte, TimeM.ret_pure]
      refine ⟨by simp, fun _ => ⟨hnd, ?_, rfl, ?_, ?_⟩⟩
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq'
        · dsimp; omega
        · exact hpos_r q hq'
      · simp only [mgSum, List.map_cons, List.sum_cons]; omega
      · intro y
        simp only [mgCount]
        by_cases hy : y = x <;> simp [hy]
    · simp only [hxz, ↓reduceIte, ret_tbind_mg, TimeM.ret_pure]
      obtain ⟨hiff, himp⟩ := ih hnd_r hpos_r
      have hmap_eq : ((mgIncM x rest).ret.2.map Prod.fst) = rest.map Prod.fst ∨
          (mgIncM x rest).ret.1 = false := by
        cases hf : (mgIncM x rest).ret.1 with
        | false => exact Or.inr rfl
        | true =>
          left
          clear ih hnd hpos hiff himp hnd_r hz_not hpos_r hc_pos
          induction rest with
          | nil => simp [mgIncM] at hf
          | cons q qs ihq =>
            rcases q with ⟨a, b⟩
            unfold mgIncM at hf ⊢
            rw [ret_tbind_mg] at hf ⊢
            by_cases hxa : x = a
            · simp [hxa]
            · simp only [hxa, ↓reduceIte, ret_tbind_mg, TimeM.ret_pure] at hf ⊢
              simp [ihq hf]
      refine ⟨?_, ?_⟩
      · simp only [List.map_cons, List.mem_cons, hxz, false_or]
        exact hiff
      · intro htrue
        obtain ⟨hnd', hpos', hlen', hsum', hcnt'⟩ := himp htrue
        have hkeys : (mgIncM x rest).ret.2.map Prod.fst = rest.map Prod.fst := by
          rcases hmap_eq with h1 | h2
          · exact h1
          · rw [htrue] at h2; cases h2
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · simp only [List.map_cons, List.nodup_cons, hkeys]
          exact ⟨hz_not, hnd_r⟩
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hq'
          · exact hc_pos
          · exact hpos' q hq'
        · simp [hlen']
        · simp only [mgSum, List.map_cons, List.sum_cons] at hsum' ⊢
          omega
        · intro y
          simp only [mgCount]
          by_cases hyz : y = z
          · subst hyz
            have hyx : y ≠ x := fun h => hxz h.symm
            simp [hyx]
          · simp only [hyz, ↓reduceIte]
            exact hcnt' y

private lemma mgDecM_spec (tab : List (V × ℕ))
    (hnd : (tab.map Prod.fst).Nodup) (hpos : ∀ p ∈ tab, 1 ≤ p.2) :
    let tab' := (mgDecM tab).ret
    (tab'.map Prod.fst).Nodup ∧
    (∀ p ∈ tab', 1 ≤ p.2) ∧
    tab'.length ≤ tab.length ∧
    mgSum tab' + tab.length = mgSum tab ∧
    ∀ y, mgCount y tab ≤ mgCount y tab' + 1 := by
  induction tab with
  | nil => simp [mgDecM, mgSum, mgCount]
  | cons p rest ih =>
    rcases p with ⟨z, c⟩
    have hnd_r : (rest.map Prod.fst).Nodup := (List.nodup_cons.mp hnd).2
    have hz_not : z ∉ rest.map Prod.fst := (List.nodup_cons.mp hnd).1
    have hpos_r : ∀ q ∈ rest, 1 ≤ q.2 := fun q hq => hpos q (List.mem_cons_of_mem _ hq)
    have hc_pos : 1 ≤ c := hpos (z, c) (List.mem_cons_self ..)
    obtain ⟨hnd', hpos', hlen', hsum', hcnt'⟩ := ih hnd_r hpos_r
    have hsub_keys : ∀ a ∈ (mgDecM rest).ret.map Prod.fst, a ∈ rest.map Prod.fst := by
      clear hnd' hpos' hlen' hsum' hcnt' ih hnd hpos hnd_r hz_not hpos_r hc_pos
      induction rest with
      | nil => simp [mgDecM]
      | cons q qs ihq =>
        rcases q with ⟨a', b'⟩
        unfold mgDecM
        rw [ret_tbind_mg, ret_tbind_mg]
        by_cases hb : b' ≤ 1
        · simp only [hb, ↓reduceIte, TimeM.ret_pure, List.map_cons, List.mem_cons]
          intro a ha; exact Or.inr (ihq a ha)
        · simp only [hb, ↓reduceIte, TimeM.ret_pure, List.map_cons, List.mem_cons]
          intro a ha
          rcases ha with rfl | ha'
          · exact Or.inl rfl
          · exact Or.inr (ihq a ha')
    unfold mgDecM
    rw [ret_tbind_mg, ret_tbind_mg]
    by_cases hc : c ≤ 1
    · simp only [hc, ↓reduceIte, TimeM.ret_pure]
      refine ⟨hnd', hpos', by simp; omega, ?_, ?_⟩
      · simp only [mgSum, List.map_cons, List.sum_cons, List.length_cons] at hsum' ⊢
        omega
      · intro y
        simp only [mgCount]
        by_cases hyz : y = z
        · subst hyz; simp only [↓reduceIte]; omega
        · simp only [hyz, ↓reduceIte]; exact hcnt' y
    · simp only [hc, ↓reduceIte, TimeM.ret_pure]
      refine ⟨?_, ?_, by simp; omega, ?_, ?_⟩
      · simp only [List.map_cons, List.nodup_cons]
        exact ⟨fun h => hz_not (hsub_keys z h), hnd'⟩
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq'
        · dsimp; omega
        · exact hpos' q hq'
      · simp only [mgSum, List.map_cons, List.sum_cons, List.length_cons] at hsum' ⊢
        omega
      · intro y
        simp only [mgCount]
        by_cases hyz : y = z
        · subst hyz; simp; omega
        · simp only [hyz, ↓reduceIte]; exact hcnt' y

private lemma mgStepM_spec (cap : ℕ) (x : V) (tab : List (V × ℕ)) (d total : ℕ) (f : V → ℕ)
    (hnd : (tab.map Prod.fst).Nodup) (hpos : ∀ p ∈ tab, 1 ≤ p.2) (hlen : tab.length ≤ cap)
    (hsum : mgSum tab + (cap + 1) * d = total)
    (hcnt : ∀ y, f y ≤ mgCount y tab + d) :
    let tab' := (mgStepM cap x tab).ret
    (mgStepM cap x tab).time ≤ 2 * cap + 1 ∧
    ∃ d' : ℕ,
      (tab'.map Prod.fst).Nodup ∧
      (∀ p ∈ tab', 1 ≤ p.2) ∧
      tab'.length ≤ cap ∧
      mgSum tab' + (cap + 1) * d' = total + 1 ∧
      ∀ y, f y + (if y = x then 1 else 0) ≤ mgCount y tab' + d' := by
  unfold mgStepM
  rw [time_tbind_mg, ret_tbind_mg]
  have hinc_t := (mgIncM_time_le x tab).trans hlen
  obtain ⟨hiff, himp⟩ := mgIncM_spec x tab hnd hpos
  cases hf : (mgIncM x tab).ret.1 with
  | true =>
    simp only [↓reduceIte, TimeM.time_pure, add_zero, TimeM.ret_pure]
    obtain ⟨hnd', hpos', hlen', hsum', hcnt'⟩ := himp hf
    refine ⟨by omega, d, hnd', hpos', by omega, by omega, fun y => ?_⟩
    have h1 := hcnt y
    have h2 := hcnt' y
    omega
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hx_not : x ∉ tab.map Prod.fst := by
      intro hmem; have := hiff.mpr hmem; rw [hf] at this; cases this
    by_cases hlt : tab.length < cap
    · simp only [hlt, ↓reduceIte, time_tbind_mg, TimeM.time_tick, TimeM.time_pure, add_zero,
        ret_tbind_mg, TimeM.ret_pure]
      refine ⟨by omega, d, ?_, ?_, by simp; omega, ?_, ?_⟩
      · simp only [List.map_cons, List.nodup_cons]
        exact ⟨hx_not, hnd⟩
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq'
        · simp
        · exact hpos q hq'
      · simp only [mgSum, List.map_cons, List.sum_cons] at hsum ⊢
        omega
      · intro y
        simp only [mgCount]
        have h1 := hcnt y
        by_cases hyx : y = x
        · subst hyx
          have h0 := mgCount_eq_zero_of_not_mem hx_not
          simp only [↓reduceIte]; omega
        · simp only [hyx, ↓reduceIte]; omega
    · simp only [hlt, ↓reduceIte]
      have hlen_eq : tab.length = cap := by omega
      have hdec_t := (mgDecM_time_le tab).trans hlen
      obtain ⟨hnd', hpos', hlen', hsum', hcnt'⟩ := mgDecM_spec tab hnd hpos
      refine ⟨by omega, d + 1, hnd', hpos', hlen'.trans hlen, ?_, ?_⟩
      · have : (cap + 1) * (d + 1) = (cap + 1) * d + cap + 1 := by ring
        omega
      · intro y
        have h1 := hcnt y
        have h2 := hcnt' y
        by_cases hyx : y = x
        · subst hyx
          have h0 := mgCount_eq_zero_of_not_mem hx_not
          simp only [↓reduceIte]; omega
        · simp only [hyx, ↓reduceIte]; omega

private lemma misraGriesAuxM_spec (cap : ℕ) (xs : List V) :
    ∀ (tab : List (V × ℕ)) (d total : ℕ) (f : V → ℕ),
      (tab.map Prod.fst).Nodup → (∀ p ∈ tab, 1 ≤ p.2) → tab.length ≤ cap →
      mgSum tab + (cap + 1) * d = total →
      (∀ y, f y ≤ mgCount y tab + d) →
      let tab_end := (misraGriesAuxM cap xs tab).ret
      (misraGriesAuxM cap xs tab).time ≤ xs.length * (2 * cap + 1) ∧
      ∃ d' : ℕ,
        (tab_end.map Prod.fst).Nodup ∧
        (∀ p ∈ tab_end, 1 ≤ p.2) ∧
        tab_end.length ≤ cap ∧
        mgSum tab_end + (cap + 1) * d' = total + xs.length ∧
        ∀ y, f y + xs.count y ≤ mgCount y tab_end + d' := by
  induction xs with
  | nil =>
    intro tab d total f hnd hpos hlen hsum hcnt
    simp only [misraGriesAuxM, TimeM.ret_pure, TimeM.time_pure, List.length_nil, zero_mul, le_refl,
      add_zero, List.count_nil, true_and]
    exact ⟨d, hnd, hpos, hlen, hsum, hcnt⟩
  | cons x xs ih =>
    intro tab d total f hnd hpos hlen hsum hcnt
    unfold misraGriesAuxM
    rw [time_tbind_mg, ret_tbind_mg]
    obtain ⟨ht1, d₁, hnd₁, hpos₁, hlen₁, hsum₁, hcnt₁⟩ :=
      mgStepM_spec cap x tab d total f hnd hpos hlen hsum hcnt
    obtain ⟨ht2, d₂, hnd₂, hpos₂, hlen₂, hsum₂, hcnt₂⟩ :=
      ih (mgStepM cap x tab).ret d₁ (total + 1) (fun y => f y + if y = x then 1 else 0)
        hnd₁ hpos₁ hlen₁ hsum₁ hcnt₁
    refine ⟨?_, d₂, hnd₂, hpos₂, hlen₂, by simp only [List.length_cons]; omega, fun y => ?_⟩
    · simp only [List.length_cons]
      nlinarith
    · have h2 := hcnt₂ y
      rw [List.count_cons]
      by_cases hyx : y = x
      · subst hyx; simp only [beq_self_eq_true, ↓reduceIte] at h2 ⊢; omega
      · have hbeq : (x == y) = false := beq_false_of_ne (Ne.symm hyx)
        simp only [hyx, hbeq, ↓reduceIte, Bool.false_eq_true, add_zero] at h2 ⊢
        omega

/-- **Misra–Gries specification**: `misraGriesM cap stream` outputs at most `cap` vertices, includes
every vertex with `(cap + 1) * stream.count y > stream.length`, and runs in
`≤ (2 * cap + 1) * (stream.length + 1)` steps. -/
theorem misraGriesM_spec (cap : ℕ) (stream : List V) :
    (misraGriesM cap stream).ret.length ≤ cap ∧
    (∀ y : V, stream.length < (cap + 1) * stream.count y → y ∈ (misraGriesM cap stream).ret) ∧
    (misraGriesM cap stream).time ≤ (2 * cap + 1) * (stream.length + 1) := by
  obtain ⟨ht, d, -, -, hlen, hsum, hcnt⟩ :=
    misraGriesAuxM_spec cap stream [] 0 0 (fun _ => 0) (by simp) (by simp) (Nat.zero_le _)
      (by simp [mgSum]) (by simp [mgCount])
  simp only [zero_add] at hsum hcnt
  unfold misraGriesM
  simp only [ret_tbind_mg, TimeM.ret_pure, time_tbind_mg, TimeM.time_tick, TimeM.time_pure,
    add_zero, List.length_map]
  refine ⟨hlen, ?_, ?_⟩
  · intro y hgt
    by_contra hnot
    have h0 := mgCount_eq_zero_of_not_mem hnot
    have hy_le : stream.count y ≤ d := by have := hcnt y; omega
    have hmul : (cap + 1) * stream.count y ≤ (cap + 1) * d := Nat.mul_le_mul_left _ hy_le
    omega
  · nlinarith

end Papers.arxiv_2605_21920
