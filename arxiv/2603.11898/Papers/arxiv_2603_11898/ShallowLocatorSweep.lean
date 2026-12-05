module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erwin Glazenburg, Frank Staals, "On
   strictly output sensitive color frequency reporting", arXiv:2603.11898,
   https://arxiv.org/abs/2603.11898, DOI: https://doi.org/10.46298/dmtcs.17715. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_11898.ShallowCuttingCore

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# 3D Dominance Upper-Envelope Sweep for Linear-Space Point Location

Sweeps a `z`-sorted array of `m` 3D open dominance corners `γ : Fin 3 → WithTop β` while
maintaining the 1D upper-envelope step function
`xEnv0 sorted (j + 1) y = max ({⊥} ∪ {a_i | i ≤ j, y < b_i})` as a partition of `[⊥, some ⊤)` into
active `y`-segments. Each insertion creates at most `2` new segments, yielding at most `2 * m + 1`
time-stamped vertical segments `EnvSeg β` (`buildAllSegs_spec`) consumed by `ShallowLocator`.

## Main definitions

* `YKey`, `liftY`, `topY`, `EnvSeg`, `xEnv0`, `buildAllSegs`.

## Main results

* `xEnv0_mono`, `liftY_lt_xEnv0_iff`, `buildAllSegs_spec`.
-/

public section

namespace Papers.arxiv_2603_11898

/-- Lifted coordinate type `WithBot (WithTop β)` providing both `⊥` (`-∞`) and `some ⊤` (`+∞`). -/
public abbrev YKey (β : Type*) := WithBot (WithTop β)

/-- Lift a finite coordinate `y : β` into `YKey β`. -/
@[expose] public def liftY {β : Type*} (y : β) : YKey β := ((y : WithTop β) : WithBot (WithTop β))

/-- Underlying coercion representation of `liftY y`. -/
public theorem liftY_eq_coe {β : Type*} (y : β) :
    liftY y = ((y : WithTop β) : WithBot (WithTop β)) := rfl

/-- Strict order reflection for `liftY`. -/
@[simp] public theorem liftY_lt_liftY_iff {β : Type*} [LinearOrder β] (a b : β) :
    liftY a < liftY b ↔ a < b := by
  simp [liftY]

/-- Non-strict order reflection for `liftY`. -/
@[simp] public theorem liftY_le_liftY_iff {β : Type*} [LinearOrder β] (a b : β) :
    liftY a ≤ liftY b ↔ a ≤ b := by
  simp [liftY]

/-- Injectivity of `liftY`. -/
@[simp] public theorem liftY_inj {β : Type*} (a b : β) : liftY a = liftY b ↔ a = b := by
  simp [liftY]

/-- Upper sentinel `+∞` inside `YKey β`. -/
@[expose] public def topY {β : Type*} : YKey β := ((⊤ : WithTop β) : WithBot (WithTop β))

/-- Strict lower bound `⊥ < liftY y` in `YKey β`. -/
public theorem bot_lt_liftY {β : Type*} [LinearOrder β] (y : β) : (⊥ : YKey β) < liftY y :=
  WithBot.bot_lt_coe _

/-- Strict upper bound `liftY y < topY` in `YKey β`. -/
public theorem liftY_lt_topY {β : Type*} [LinearOrder β] (y : β) : liftY y < topY :=
  WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top y)

/-- A time-stamped vertical segment `[yLo, yHi)` of the sweeping 2D upper envelope, carrying
constant value `xVal` over step indices `j ∈ [birth, death)`. -/
public structure EnvSeg (β : Type*) where
  /-- Lower `y`-endpoint (inclusive). -/
  yLo : YKey β
  /-- Upper `y`-endpoint (exclusive). -/
  yHi : YKey β
  /-- Envelope `x`-value on `[yLo, yHi)`. -/
  xVal : YKey β
  /-- First step index `j` at which this segment is active. -/
  birth : ℕ
  /-- Exclusive upper step index at which this segment ceases to be active. -/
  death : ℕ

/-- An active segment during the `z`-decreasing envelope sweep (before its `death` is known). -/
private structure ActiveSeg (β : Type*) where
  yLo : YKey β
  yHi : YKey β
  xVal : YKey β
  birth : ℕ

/-- Close an active segment at step `j`, omitting empty `[j, j)` intervals. -/
private def ActiveSeg.closeAt {β : Type*} (j : ℕ) (e : ActiveSeg β) : Option (EnvSeg β) :=
  if e.birth < j then some ⟨e.yLo, e.yHi, e.xVal, e.birth, j⟩ else none

/-- Reference `x`-envelope after inserting the first `j` sorted corners:
`xEnv0 sorted j y = max ({⊥} ∪ {sorted[i].1 0 | i < j, y < sorted[i].1 1})`. -/
public def xEnv0 {β : Type*} [LinearOrder β] {m : ℕ}
    (sorted : Array (OpenCorner β × Fin m)) : ℕ → β → YKey β
  | 0, _ => ⊥
  | j + 1, y =>
    match sorted[j]? with
    | none => xEnv0 sorted j y
    | some p =>
      if (y : WithTop β) < p.1 1 then
        max (xEnv0 sorted j y) (p.1 0 : YKey β)
      else
        xEnv0 sorted j y

/-- Monotonicity of the reference `x`-envelope `xEnv0` in the prefix length `j`. -/
public theorem xEnv0_mono {β : Type*} [LinearOrder β] {m : ℕ}
    (sorted : Array (OpenCorner β × Fin m)) {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) (y : β) :
    xEnv0 sorted j₁ y ≤ xEnv0 sorted j₂ y := by
  induction h with
  | refl => exact le_rfl
  | @step j₂ _ ih =>
    refine le_trans ih ?_
    simp only [xEnv0]
    cases sorted[j₂]? with
    | none => exact le_rfl
    | some p =>
      dsimp only
      split_ifs
      · exact le_max_left _ _
      · exact le_rfl

/-- Exact characterization of `liftY x < xEnv0 sorted j y`: some prefix corner `i < j` dominates
`(x, y)` strictly on axes `0` and `1`. -/
public theorem liftY_lt_xEnv0_iff {β : Type*} [LinearOrder β] {m : ℕ}
    (sorted : Array (OpenCorner β × Fin m)) (j : ℕ) (x y : β) :
    liftY x < xEnv0 sorted j y ↔
      ∃ i : Fin sorted.size, i.val < j ∧
        (x : WithTop β) < sorted[i].1 0 ∧ (y : WithTop β) < sorted[i].1 1 := by
  induction j with
  | zero => simp [xEnv0]
  | succ j ih =>
    simp only [xEnv0]
    by_cases hj : j < sorted.size
    · rw [Array.getElem?_eq_getElem hj]
      dsimp only
      by_cases hy : (y : WithTop β) < sorted[j].1 1
      · simp only [hy, ↓reduceIte, lt_max_iff, ih]
        constructor
        · rintro (⟨i, hi, hx, hyi⟩ | hx)
          · exact ⟨i, Nat.lt_succ_of_lt hi, hx, hyi⟩
          · exact ⟨⟨j, hj⟩, Nat.lt_succ_self j, WithBot.coe_lt_coe.mp hx, hy⟩
        · rintro ⟨i, hi, hx, hyi⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
          · exact Or.inl ⟨i, hlt, hx, hyi⟩
          · refine Or.inr (WithBot.coe_lt_coe.mpr ?_)
            have hi_eq : i = ⟨j, hj⟩ := Fin.ext heq
            subst hi_eq; exact hx
      · simp only [hy, ↓reduceIte, ih]
        constructor
        · rintro ⟨i, hi, hx, hyi⟩; exact ⟨i, Nat.lt_succ_of_lt hi, hx, hyi⟩
        · rintro ⟨i, hi, hx, hyi⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
          · exact ⟨i, hlt, hx, hyi⟩
          · have hi_eq : i = ⟨j, hj⟩ := Fin.ext heq
            subst hi_eq; exact absurd hyi hy
    · rw [Array.getElem?_eq_none (not_lt.mp hj), ih]
      constructor
      · rintro ⟨i, hi, hx, hyi⟩; exact ⟨i, Nat.lt_succ_of_lt hi, hx, hyi⟩
      · rintro ⟨i, hi, hx, hyi⟩
        have : i.val < j := by omega
        exact ⟨i, this, hx, hyi⟩

/-! ### Part 1: Active-segment partition sweep (`≤ 2 * m + 1` total segments) -/

/-- Structural partition invariant on `active : List (ActiveSeg β)` covering `[lo, topY)` with
non-increasing `xVal`. -/
private def ActivePartition {β : Type*} [LinearOrder β] :
    YKey β → List (ActiveSeg β) → Prop
  | lo, [] => lo = topY
  | lo, [e] => e.yLo = lo ∧ e.yLo < e.yHi ∧ e.yHi = topY
  | lo, e₁ :: e₂ :: rest =>
    e₁.yLo = lo ∧ e₁.yLo < e₁.yHi ∧ e₂.xVal ≤ e₁.xVal ∧ ActivePartition e₁.yHi (e₂ :: rest)

private lemma activePartition_head_yLo {β : Type*} [LinearOrder β] {lo : YKey β}
    {e : ActiveSeg β} {rest : List (ActiveSeg β)} (h : ActivePartition lo (e :: rest)) :
    e.yLo = lo ∧ e.yLo < e.yHi := by
  cases rest with
  | nil => exact ⟨h.1, h.2.1⟩
  | cons _ _ => exact ⟨h.1, h.2.1⟩

private lemma activePartition_antitone {β : Type*} [LinearOrder β] {lo : YKey β}
    {e : ActiveSeg β} {rest : List (ActiveSeg β)} (h : ActivePartition lo (e :: rest)) :
    ∀ s ∈ rest, s.xVal ≤ e.xVal := by
  induction rest generalizing lo e with
  | nil => intro s hs; cases hs
  | cons e₂ tl ih =>
    intro s hs
    obtain ⟨_, _, hle, hrest⟩ := h
    rcases List.mem_cons.mp hs with rfl | hmem
    · exact hle
    · exact le_trans (ih hrest s hmem) hle

private lemma activePartition_yLo_le {β : Type*} [LinearOrder β] {lo : YKey β}
    {l : List (ActiveSeg β)} (h : ActivePartition lo l) :
    ∀ s ∈ l, lo ≤ s.yLo ∧ s.yLo < s.yHi := by
  induction l generalizing lo with
  | nil => intro s hs; cases hs
  | cons e rest ih =>
    cases rest with
    | nil =>
      intro s hs; rw [List.mem_singleton.mp hs]
      exact ⟨le_of_eq h.1.symm, h.2.1⟩
    | cons e₂ tl =>
      obtain ⟨h1, hlt, _, hrest⟩ := h
      intro s hs
      rcases List.mem_cons.mp hs with rfl | hmem
      · exact ⟨le_of_eq h1.symm, hlt⟩
      · obtain ⟨hlo, hslt⟩ := ih hrest s hmem
        exact ⟨le_trans (le_of_lt (h1 ▸ hlt)) hlo, hslt⟩

private lemma activePartition_disjoint {β : Type*} [LinearOrder β] {lo : YKey β}
    {l : List (ActiveSeg β)} (h : ActivePartition lo l) :
    l.Pairwise fun e₁ e₂ ↦ e₁.yHi ≤ e₂.yLo := by
  induction l generalizing lo with
  | nil => exact List.Pairwise.nil
  | cons e rest ih =>
    cases rest with
    | nil => exact List.pairwise_singleton _ _
    | cons e₂ tl =>
      obtain ⟨_, _, _, hrest⟩ := h
      refine List.pairwise_cons.mpr ⟨fun s hs ↦ (activePartition_yLo_le hrest s hs).1, ih hrest⟩

private lemma activePartition_cover {β : Type*} [LinearOrder β] {lo y : YKey β}
    {l : List (ActiveSeg β)} (h : ActivePartition lo l) (hlo : lo ≤ y) (hhi : y < topY) :
    ∃ e ∈ l, e.yLo ≤ y ∧ y < e.yHi := by
  induction l generalizing lo with
  | nil => exact absurd (h ▸ hlo) (not_le_of_gt hhi)
  | cons e rest ih =>
    cases rest with
    | nil =>
      exact ⟨e, List.mem_singleton_self e, h.1.symm ▸ hlo, h.2.2.symm ▸ hhi⟩
    | cons e₂ tl =>
      obtain ⟨h1, _, _, hrest⟩ := h
      by_cases hy : y < e.yHi
      · exact ⟨e, List.mem_cons_self, h1.symm ▸ hlo, hy⟩
      · obtain ⟨s, hs, hslo, hshi⟩ := ih hrest (le_of_not_gt hy)
        exact ⟨s, List.mem_cons_of_mem e hs, hslo, hshi⟩

/-- Update the active segment list when inserting corner `(aVal, yCut)` at step `j`, returning
`(newActive, newlyClosed)`. Creates at most `2` new active segments! -/
private def updateActive {β : Type*} [LinearOrder β] (j : ℕ) (aVal yCut : YKey β)
    (active : List (ActiveSeg β)) : List (ActiveSeg β) × List (EnvSeg β) :=
  let pref := active.takeWhile fun e ↦ decide (e.yHi ≤ yCut ∧ aVal ≤ e.xVal)
  let rem := active.dropWhile fun e ↦ decide (e.yHi ≤ yCut ∧ aVal ≤ e.xVal)
  match rem with
  | [] => (active, [])
  | e :: _ =>
    if yCut ≤ e.yLo ∨ aVal ≤ e.xVal then
      (active, [])
    else
      let yStart := e.yLo
      let killed := rem.takeWhile fun s ↦ decide (s.yHi ≤ yCut)
      let after := rem.dropWhile fun s ↦ decide (s.yHi ≤ yCut)
      match after with
      | [] =>
        (pref ++ [⟨yStart, yCut, aVal, j⟩], killed.filterMap (ActiveSeg.closeAt j))
      | s :: rest =>
        if s.yLo < yCut then
          (pref ++ [⟨yStart, yCut, aVal, j⟩, ⟨yCut, s.yHi, s.xVal, j⟩] ++ rest,
            (killed ++ [s]).filterMap (ActiveSeg.closeAt j))
        else
          (pref ++ [⟨yStart, yCut, aVal, j⟩] ++ (s :: rest),
            killed.filterMap (ActiveSeg.closeAt j))

-- Clean direct helper: `ActivePartition` splits at any `l₁ ++ l₂`.
private lemma activePartition_split {β : Type*} [LinearOrder β] {lo : YKey β}
    {l₁ l₂ : List (ActiveSeg β)} (h : ActivePartition lo (l₁ ++ l₂)) :
    ∃ mid,
      (l₁ = [] → mid = lo) ∧
      (∀ e, l₁.getLast? = some e → e.yHi = mid ∧
        (∀ e₂, l₂.head? = some e₂ → e₂.xVal ≤ e.xVal)) ∧
      ActivePartition mid l₂ := by
  induction l₁ generalizing lo with
  | nil => exact ⟨lo, fun _ ↦ rfl, fun e he ↦ by simp at he, h⟩
  | cons e₁ tl ih =>
    cases tl with
    | nil =>
      cases l₂ with
      | nil =>
        refine ⟨topY, fun hnil ↦ by simp at hnil, fun e he ↦ ?_, rfl⟩
        simp only [List.getLast?_singleton, Option.some.injEq] at he
        subst he; exact ⟨h.2.2, fun _ h2 ↦ by simp at h2⟩
      | cons e₂ tl₂ =>
        obtain ⟨_, _, hle, hrest⟩ := h
        refine ⟨e₁.yHi, fun hnil ↦ by simp at hnil, fun e he ↦ ?_, hrest⟩
        simp only [List.getLast?_singleton, Option.some.injEq] at he
        subst he
        refine ⟨rfl, fun e' he' ↦ ?_⟩
        simp only [List.head?_cons, Option.some.injEq] at he'
        exact he' ▸ hle
    | cons e₂ tl' =>
      obtain ⟨_, _, _, hrest⟩ := h
      obtain ⟨mid, _, hlast, hpart⟩ := ih hrest
      refine ⟨mid, fun hnil ↦ by simp at hnil, fun e he ↦ ?_, hpart⟩
      rw [List.getLast?_cons_cons] at he
      exact hlast e he

private lemma activePartition_join {β : Type*} [LinearOrder β] {lo mid : YKey β}
    {l₁ l₂ l₂' : List (ActiveSeg β)}
    (horig : ActivePartition lo (l₁ ++ l₂))
    (hmid : (l₁ = [] → mid = lo) ∧ (∀ e, l₁.getLast? = some e → e.yHi = mid))
    (hconn : ∀ e₁ e₂, l₁.getLast? = some e₁ → l₂'.head? = some e₂ → e₂.xVal ≤ e₁.xVal)
    (hpart2 : ActivePartition mid l₂') :
    ActivePartition lo (l₁ ++ l₂') := by
  induction l₁ generalizing lo with
  | nil => exact hmid.1 rfl ▸ hpart2
  | cons e₁ tl ih =>
    cases tl with
    | nil =>
      have hmid_eq : e₁.yHi = mid := hmid.2 e₁ rfl
      have hhead := activePartition_head_yLo horig
      cases l₂' with
      | nil => exact ⟨hhead.1, hhead.2, hmid_eq.trans hpart2⟩
      | cons e₂ tl₂ =>
        exact ⟨hhead.1, hhead.2, hconn e₁ e₂ rfl rfl, hmid_eq.symm ▸ hpart2⟩
    | cons e₂ tl' =>
      obtain ⟨h1, hlt, hle, hrest⟩ := horig
      refine ⟨h1, hlt, hle, ih hrest ⟨fun hnil ↦ by simp at hnil, fun e he ↦ ?_⟩ ?_⟩
      · exact hmid.2 e (by rw [List.getLast?_cons_cons]; exact he)
      · intro e e' he he'
        exact hconn e e' (by rw [List.getLast?_cons_cons]; exact he) he'

private lemma mem_takeWhile_true {α : Type*} (p : α → Bool) :
    ∀ {l : List α} {x : α}, x ∈ l.takeWhile p → p x = true
  | [], _, h => by simp at h
  | a :: tl, x, h => by
    simp only [List.takeWhile_cons] at h
    cases hp : p a with
    | false => simp [hp] at h
    | true =>
      simp only [hp, ↓reduceIte] at h
      rcases List.mem_cons.mp h with rfl | htl
      · exact hp
      · exact mem_takeWhile_true p htl

private lemma head?_dropWhile_false {α : Type*} (p : α → Bool) :
    ∀ {l : List α} {x : α}, (l.dropWhile p).head? = some x → p x = false
  | [], _, h => by simp at h
  | a :: tl, x, h => by
    simp only [List.dropWhile_cons] at h
    cases hp : p a with
    | true =>
      simp only [hp, ↓reduceIte] at h
      exact head?_dropWhile_false p h
    | false =>
      simp only [hp, Bool.false_eq_true, ↓reduceIte, List.head?_cons, Option.some.injEq] at h
      subst h; exact hp

private lemma updateActive_spec {β : Type*} [LinearOrder β] (j : ℕ) (aVal yCut : YKey β)
    (hyCut_le : yCut ≤ topY) (active : List (ActiveSeg β))
    (hpart : ActivePartition ⊥ active)
    (hbirth : ∀ e ∈ active, e.birth ≤ j) :
    let res := updateActive j aVal yCut active
    ActivePartition ⊥ res.1 ∧
      res.1.length + res.2.length ≤ active.length + 2 ∧
      (∀ e ∈ res.1, e.birth ≤ j) ∧
      (∀ e ∈ res.1, e.birth < j → e ∈ active) ∧
      (∀ e ∈ res.2, e.birth < e.death ∧ e.death = j ∧ e.yLo < e.yHi) ∧
      (∀ e ∈ res.2, ∃ s ∈ active, s.yLo = e.yLo ∧ s.yHi = e.yHi ∧ s.xVal = e.xVal ∧
        s.birth = e.birth) ∧
      (∀ e ∈ res.2, ∀ s ∈ res.1, s.birth < j → s.yLo ≠ e.yLo) ∧
      (∀ e ∈ active, e.birth < j →
        (e ∈ res.1 ∨ ⟨e.yLo, e.yHi, e.xVal, e.birth, j⟩ ∈ res.2)) ∧
      (∀ y : YKey β, (⊥ : YKey β) ≤ y → y < topY →
        ∀ e ∈ res.1, e.yLo ≤ y → y < e.yHi →
          ∃ s ∈ active, s.yLo ≤ y ∧ y < s.yHi ∧
            e.xVal = if y < yCut then max s.xVal aVal else s.xVal) := by
  dsimp only [updateActive]
  set pref := active.takeWhile fun e ↦ decide (e.yHi ≤ yCut ∧ aVal ≤ e.xVal)
  set rem := active.dropWhile fun e ↦ decide (e.yHi ≤ yCut ∧ aVal ≤ e.xVal)
  have hsplit_eq : pref ++ rem = active := by
    dsimp only [pref, rem]; exact List.takeWhile_append_dropWhile
  have hpref_prop : ∀ e ∈ pref, e.yHi ≤ yCut ∧ aVal ≤ e.xVal := fun e he ↦ by
    dsimp only [pref] at he
    exact of_decide_eq_true
      (mem_takeWhile_true (fun s : ActiveSeg β ↦ decide (s.yHi ≤ yCut ∧ aVal ≤ s.xVal)) he)
  -- Helper for unchanged branch.
  have hunchanged :
      (∀ s ∈ active, s.yLo < yCut → aVal ≤ s.xVal) →
      ActivePartition ⊥ active ∧
        active.length + ([] : List (EnvSeg β)).length ≤ active.length + 2 ∧
        (∀ e ∈ active, e.birth ≤ j) ∧
        (∀ e ∈ active, e.birth < j → e ∈ active) ∧
        (∀ e ∈ ([] : List (EnvSeg β)), e.birth < e.death ∧ e.death = j ∧ e.yLo < e.yHi) ∧
        (∀ e ∈ ([] : List (EnvSeg β)), ∃ s ∈ active, s.yLo = e.yLo ∧ s.yHi = e.yHi ∧
          s.xVal = e.xVal ∧ s.birth = e.birth) ∧
        (∀ e ∈ ([] : List (EnvSeg β)), ∀ s ∈ active, s.birth < j → s.yLo ≠ e.yLo) ∧
        (∀ e ∈ active, e.birth < j →
          (e ∈ active ∨ ⟨e.yLo, e.yHi, e.xVal, e.birth, j⟩ ∈ ([] : List (EnvSeg β)))) ∧
        (∀ y : YKey β, (⊥ : YKey β) ≤ y → y < topY →
          ∀ e ∈ active, e.yLo ≤ y → y < e.yHi →
            ∃ s ∈ active, s.yLo ≤ y ∧ y < s.yHi ∧
              e.xVal = if y < yCut then max s.xVal aVal else s.xVal) := by
    intro hall
    refine ⟨hpart, by simp, hbirth, fun e he _ ↦ he, by simp, by simp, by simp,
      fun e he _ ↦ Or.inl he, ?_⟩
    intro y _ _ e he hlo hhi
    refine ⟨e, he, hlo, hhi, ?_⟩
    split_ifs with hy
    · exact (max_eq_left (hall e he (lt_of_le_of_lt hlo hy))).symm
    · rfl
  cases hrem : rem with
  | nil =>
    apply hunchanged
    intro s hs _
    have hsp : s ∈ pref := by rw [← hsplit_eq, hrem, List.append_nil] at hs; exact hs
    exact (hpref_prop s hsp).2
  | cons e₀ remTail =>
    dsimp only
    have horig : ActivePartition ⊥ (pref ++ (e₀ :: remTail)) := by
      rw [← hrem, hsplit_eq]; exact hpart
    obtain ⟨mid, hmid_nil, hmid_last, hpart_rem⟩ := activePartition_split horig
    have he₀_head := activePartition_head_yLo hpart_rem
    have hrem_anti := activePartition_antitone hpart_rem
    have hrem_yLo := activePartition_yLo_le hpart_rem
    split_ifs with hskip
    · apply hunchanged
      intro s hs hslt
      rw [← hsplit_eq, hrem, List.mem_append] at hs
      rcases hs with hsp | hsr
      · exact (hpref_prop s hsp).2
      · rcases hskip with hycut_le | ha_le
        · have hs_ge : mid ≤ s.yLo := (hrem_yLo s hsr).1
          exact absurd
            (lt_of_le_of_lt (le_trans hycut_le (he₀_head.1.symm ▸ hs_ge)) hslt) (lt_irrefl _)
        · rcases List.mem_cons.mp hsr with rfl | hst
          · exact ha_le
          · -- Wait: `e₀` had `aVal ≤ e₀.xVal`, and `e₀` failed `takeWhile`, so `¬(e₀.yHi ≤ yCut)`!
            -- Therefore `yCut < e₀.yHi ≤ s.yLo` for all `s ∈ remTail`!
            have he₀_not_tw : ¬ (e₀.yHi ≤ yCut ∧ aVal ≤ e₀.xVal) := by
              have hdw : (active.dropWhile fun e ↦ decide (e.yHi ≤ yCut ∧ aVal ≤ e.xVal)).head? =
                  some e₀ := by change rem.head? = some e₀; rw [hrem]; rfl
              have hfail := head?_dropWhile_false
                (fun e : ActiveSeg β ↦ decide (e.yHi ≤ yCut ∧ aVal ≤ e.xVal)) hdw
              exact of_decide_eq_false hfail
            have hycut_lt : yCut < e₀.yHi := lt_of_not_ge fun hle ↦ he₀_not_tw ⟨hle, ha_le⟩
            have hpw := activePartition_disjoint hpart_rem
            have hs_ge : e₀.yHi ≤ s.yLo := (List.pairwise_cons.mp hpw).1 s hst
            exact absurd (lt_trans hycut_lt (lt_of_le_of_lt hs_ge hslt)) (lt_irrefl _)
    · push Not at hskip
      obtain ⟨he₀_lt_yCut, he₀_x_lt⟩ := hskip
      set killed := (e₀ :: remTail).takeWhile fun s ↦ decide (s.yHi ≤ yCut)
      set after := (e₀ :: remTail).dropWhile fun s ↦ decide (s.yHi ≤ yCut)
      have hka_eq : killed ++ after = e₀ :: remTail := by
        dsimp only [killed, after]; exact List.takeWhile_append_dropWhile
      have hkill_prop : ∀ s ∈ killed, s.yHi ≤ yCut := fun s hs ↦ by
        dsimp only [killed] at hs
        exact of_decide_eq_true
          (mem_takeWhile_true (fun t : ActiveSeg β ↦ decide (t.yHi ≤ yCut)) hs)
      have hpart_ka : ActivePartition mid (killed ++ after) := hka_eq.symm ▸ hpart_rem
      obtain ⟨mid2, hmid2_nil, hmid2_last, hpart_after⟩ := activePartition_split hpart_ka
      have hlen_split : active.length = pref.length + killed.length + after.length := by
        have h1 : active.length = pref.length + (e₀ :: remTail).length := by
          rw [← hsplit_eq, hrem, List.length_append]
        have h2 : (e₀ :: remTail).length = killed.length + after.length := by
          rw [← hka_eq, List.length_append]
        omega
      have hclose_len :
          ∀ l : List (ActiveSeg β), (l.filterMap (ActiveSeg.closeAt j)).length ≤ l.length :=
        fun _ ↦ List.length_filterMap_le _ _
      have hclose_spec : ∀ (l : List (ActiveSeg β)) (hl_sub : ∀ s ∈ l, s ∈ active),
          (∀ e ∈ l.filterMap (ActiveSeg.closeAt j),
            e.birth < e.death ∧ e.death = j ∧ e.yLo < e.yHi) ∧
          (∀ e ∈ l.filterMap (ActiveSeg.closeAt j),
            ∃ s ∈ active, s.yLo = e.yLo ∧ s.yHi = e.yHi ∧ s.xVal = e.xVal ∧ s.birth = e.birth) ∧
          (∀ s ∈ l, s.birth < j →
            ⟨s.yLo, s.yHi, s.xVal, s.birth, j⟩ ∈ l.filterMap (ActiveSeg.closeAt j)) := by
        intro l hl_sub
        refine ⟨?_, ?_, ?_⟩
        · intro e he
          obtain ⟨s, hs, hcl⟩ := List.mem_filterMap.mp he
          dsimp only [ActiveSeg.closeAt] at hcl
          split_ifs at hcl with hlt
          injection hcl with hEq; subst hEq
          exact ⟨hlt, rfl, (activePartition_yLo_le hpart s (hl_sub s hs)).2⟩
        · intro e he
          obtain ⟨s, hs, hcl⟩ := List.mem_filterMap.mp he
          dsimp only [ActiveSeg.closeAt] at hcl
          split_ifs at hcl with hlt
          injection hcl with hEq; subst hEq
          exact ⟨s, hl_sub s hs, rfl, rfl, rfl, rfl⟩
        · intro s hs hlt
          refine List.mem_filterMap.mpr ⟨s, hs, ?_⟩
          simp [ActiveSeg.closeAt, hlt]
      have hkill_sub : ∀ s ∈ killed, s ∈ active := fun s hs ↦ by
        rw [← hsplit_eq, hrem, ← hka_eq]
        exact List.mem_append_right _ (List.mem_append_left _ hs)
      have hafter_sub : ∀ s ∈ after, s ∈ active := fun s hs ↦ by
        rw [← hsplit_eq, hrem, ← hka_eq]
        exact List.mem_append_right _ (List.mem_append_right _ hs)
      -- Every segment `s ∈ e₀ :: remTail` satisfies `s.xVal < aVal`!
      have hrem_xlt : ∀ s ∈ e₀ :: remTail, s.xVal < aVal := by
        intro s hs
        rcases List.mem_cons.mp hs with rfl | hst
        · exact he₀_x_lt
        · exact lt_of_le_of_lt (hrem_anti s hst) he₀_x_lt
      have hpref_conn : ∀ e₁ e₂, pref.getLast? = some e₁ →
          ([⟨e₀.yLo, yCut, aVal, j⟩] : List (ActiveSeg β)).head? = some e₂ → e₂.xVal ≤ e₁.xVal := by
        intro e₁ e₂ h1 h2
        simp only [List.head?_cons, Option.some.injEq] at h2; subst h2
        exact (hpref_prop e₁ (List.mem_of_getLast? h1)).2
      cases hafter : after with
      | nil =>
        dsimp only
        rw [hafter] at hpart_after
        have hmid2_top : mid2 = topY := hpart_after
        have hyCut_eq_top : yCut = topY := by
          apply le_antisymm hyCut_le
          have hkill_ne : killed ≠ [] := by
            intro hnil; rw [hnil, hafter] at hka_eq; simp at hka_eq
          obtain ⟨klast, hklast⟩ := Option.ne_none_iff_exists'.mp
            (mt List.getLast?_eq_none_iff.mp hkill_ne)
          have h1 := (hmid2_last klast hklast).1
          have h2 := hkill_prop klast (List.mem_of_getLast? hklast)
          rw [← hmid2_top, ← h1]; exact h2
        have hpart_new : ActivePartition ⊥ (pref ++ [⟨e₀.yLo, yCut, aVal, j⟩]) :=
          activePartition_join horig ⟨hmid_nil, fun e he ↦ (hmid_last e he).1⟩
            (fun e₁ e₂ h1 h2 ↦ hpref_conn e₁ e₂ h1 h2)
            ⟨he₀_head.1, he₀_lt_yCut, hyCut_eq_top⟩
        obtain ⟨hcl1, hcl2, hcl3⟩ := hclose_spec killed hkill_sub
        refine ⟨hpart_new, ?_, ?_, ?_, hcl1, hcl2, ?_, ?_, ?_⟩
        · have := hclose_len killed
          rw [List.length_append, List.length_singleton]; omega
        · intro s hs
          rcases List.mem_append.mp hs with hsp | hss
          · exact hbirth s (by rw [← hsplit_eq]; exact List.mem_append_left _ hsp)
          · rw [List.mem_singleton.mp hss]
        · intro s hs hlt
          rcases List.mem_append.mp hs with hsp | hss
          · rw [← hsplit_eq]; exact List.mem_append_left _ hsp
          · rw [List.mem_singleton.mp hss] at hlt; exact absurd hlt (lt_irrefl _)
        · intro e he s hs hlt heq
          obtain ⟨kseg, hkseg, hcl_eq⟩ := List.mem_filterMap.mp he
          dsimp only [ActiveSeg.closeAt] at hcl_eq
          split_ifs at hcl_eq with hb
          injection hcl_eq with hE; subst hE
          dsimp only at heq
          rcases List.mem_append.mp hs with hsp | hss
          · have hpw := activePartition_disjoint horig
            have hpr := (List.pairwise_append.mp hpw).2.2 s hsp kseg
              (by rw [← hka_eq]; exact List.mem_append_left _ hkseg)
            have hslt := (activePartition_yLo_le hpart s
              (by rw [← hsplit_eq]; exact List.mem_append_left _ hsp)).2
            rw [heq] at hslt; exact absurd hslt (not_lt_of_ge hpr)
          · rw [List.mem_singleton.mp hss] at hlt; exact absurd hlt (lt_irrefl _)
        · intro s hs hlt
          rw [← hsplit_eq, hrem, ← hka_eq, hafter, List.append_nil, List.mem_append] at hs
          rcases hs with hsp | hsk
          · exact Or.inl (List.mem_append_left _ hsp)
          · exact Or.inr (hcl3 s hsk hlt)
        · intro y hy0 hytop s hs hslo hshi
          rcases List.mem_append.mp hs with hsp | hss
          · refine ⟨s, by rw [← hsplit_eq]; exact List.mem_append_left _ hsp, hslo, hshi, ?_⟩
            have hp := hpref_prop s hsp
            simp only [lt_of_lt_of_le hshi hp.1, ↓reduceIte, max_eq_left hp.2]
          · rw [List.mem_singleton.mp hss] at hslo hshi ⊢
            obtain ⟨orig, horig_m, holo, hohi⟩ :=
              activePartition_cover hpart_rem (he₀_head.1 ▸ hslo) hytop
            refine ⟨orig, by rw [← hsplit_eq, hrem]; exact List.mem_append_right _ horig_m,
              holo, hohi, ?_⟩
            simp only [hshi, ↓reduceIte, max_eq_right (le_of_lt (hrem_xlt orig horig_m))]
      | cons s₀ rest =>
        dsimp only
        rw [hafter] at hpart_after hlen_split hafter_sub
        have hs₀_head := activePartition_head_yLo hpart_after
        have hs₀_not_le : ¬ (s₀.yHi ≤ yCut) := by
          have hdw : ((e₀ :: remTail).dropWhile fun s ↦ decide (s.yHi ≤ yCut)).head? = some s₀ := by
            change after.head? = some s₀; rw [hafter]; rfl
          exact of_decide_eq_false
            (head?_dropWhile_false (fun s : ActiveSeg β ↦ decide (s.yHi ≤ yCut)) hdw)
        have hyCut_lt_s₀ : yCut < s₀.yHi := lt_of_not_ge hs₀_not_le
        have hs₀_in_rem : s₀ ∈ e₀ :: remTail := by
          rw [← hka_eq, hafter]; exact List.mem_append_right _ List.mem_cons_self
        have hs₀_xlt : s₀.xVal < aVal := hrem_xlt s₀ hs₀_in_rem
        split_ifs with hsplit_s₀
        · -- Split `s₀` into `[s₀.yLo, yCut)` (merged) and `[yCut, s₀.yHi)` (remnant).
          have hpart_tail : ActivePartition yCut (⟨yCut, s₀.yHi, s₀.xVal, j⟩ :: rest) := by
            cases rest with
            | nil => exact ⟨rfl, hyCut_lt_s₀, hpart_after.2.2⟩
            | cons e₂ tl => exact ⟨rfl, hyCut_lt_s₀, hpart_after.2.2.1, hpart_after.2.2.2⟩
          have hpart_mid : ActivePartition mid
              (⟨e₀.yLo, yCut, aVal, j⟩ :: ⟨yCut, s₀.yHi, s₀.xVal, j⟩ :: rest) :=
            ⟨he₀_head.1, he₀_lt_yCut, le_of_lt hs₀_xlt, hpart_tail⟩
          have hpart_new : ActivePartition ⊥
              (pref ++ [⟨e₀.yLo, yCut, aVal, j⟩, ⟨yCut, s₀.yHi, s₀.xVal, j⟩] ++ rest) := by
            rw [List.append_assoc]
            exact activePartition_join horig ⟨hmid_nil, fun e he ↦ (hmid_last e he).1⟩
              (fun e₁ e₂ h1 h2 ↦ by
                simp only [List.cons_append, List.nil_append, List.head?_cons,
                  Option.some.injEq] at h2
                subst h2
                exact (hpref_prop e₁ (List.mem_of_getLast? h1)).2)
              hpart_mid
          have hks_sub : ∀ s ∈ killed ++ [s₀], s ∈ active := fun s hs ↦ by
            rcases List.mem_append.mp hs with hk | hss
            · exact hkill_sub s hk
            · rw [List.mem_singleton.mp hss]; exact hafter_sub s₀ List.mem_cons_self
          obtain ⟨hcl1, hcl2, hcl3⟩ := hclose_spec (killed ++ [s₀]) hks_sub
          refine ⟨hpart_new, ?_, ?_, ?_, hcl1, hcl2, ?_, ?_, ?_⟩
          · have hcl_len := hclose_len (killed ++ [s₀])
            rw [List.length_append, List.length_singleton] at hcl_len
            simp only [List.length_append, List.length_cons, List.length_nil] at hlen_split ⊢
            omega
          · intro s hs
            rw [List.append_assoc, List.mem_append] at hs
            rcases hs with hsp | hsr
            · exact hbirth s (by rw [← hsplit_eq]; exact List.mem_append_left _ hsp)
            · rcases List.mem_cons.mp hsr with rfl | hsr2
              · exact le_rfl
              · rcases List.mem_cons.mp hsr2 with rfl | hsr3
                · exact le_rfl
                · exact hbirth s (hafter_sub s (List.mem_cons_of_mem s₀ hsr3))
          · intro s hs hlt
            rw [List.append_assoc, List.mem_append] at hs
            rcases hs with hsp | hsr
            · rw [← hsplit_eq]; exact List.mem_append_left _ hsp
            · rcases List.mem_cons.mp hsr with rfl | hsr2
              · exact absurd hlt (lt_irrefl _)
              · rcases List.mem_cons.mp hsr2 with rfl | hsr3
                · exact absurd hlt (lt_irrefl _)
                · exact hafter_sub s (List.mem_cons_of_mem s₀ hsr3)
          · intro e he s hs hlt heq
            obtain ⟨kseg, hkseg, hcl_eq⟩ := List.mem_filterMap.mp he
            dsimp only [ActiveSeg.closeAt] at hcl_eq
            split_ifs at hcl_eq with hb
            injection hcl_eq with hE; subst hE
            dsimp only at heq
            rw [List.append_assoc, List.mem_append] at hs
            rcases hs with hsp | hsr
            · have hpw := activePartition_disjoint horig
              have hkr : kseg ∈ e₀ :: remTail := by
                rcases List.mem_append.mp hkseg with hk | hss
                · rw [← hka_eq]; exact List.mem_append_left _ hk
                · rw [List.mem_singleton.mp hss, ← hka_eq, hafter]
                  exact List.mem_append_right _ List.mem_cons_self
              have hpr := (List.pairwise_append.mp hpw).2.2 s hsp kseg hkr
              have hslt := (activePartition_yLo_le hpart s
                (by rw [← hsplit_eq]; exact List.mem_append_left _ hsp)).2
              rw [heq] at hslt; exact absurd hslt (not_lt_of_ge hpr)
            · rcases List.mem_cons.mp hsr with rfl | hsr2
              · exact absurd hlt (lt_irrefl _)
              · rcases List.mem_cons.mp hsr2 with rfl | hsr3
                · exact absurd hlt (lt_irrefl _)
                · have hpw_ka := activePartition_disjoint hpart_ka
                  rw [hafter] at hpw_ka
                  have hkr_le : kseg.yHi ≤ s.yLo := by
                    rcases List.mem_append.mp hkseg with hk | hss
                    · exact (List.pairwise_append.mp hpw_ka).2.2 kseg hk s
                        (List.mem_cons_of_mem s₀ hsr3)
                    · rw [List.mem_singleton.mp hss]
                      exact (List.pairwise_cons.mp (List.pairwise_append.mp hpw_ka).2.1).1 s hsr3
                  have hklt := (activePartition_yLo_le hpart kseg (hks_sub kseg hkseg)).2
                  rw [← heq] at hklt; exact absurd hklt (not_lt_of_ge hkr_le)
          · intro s hs hlt
            rw [← hsplit_eq, hrem, ← hka_eq, hafter, List.mem_append] at hs
            rcases hs with hsp | hsr
            · exact Or.inl (by rw [List.append_assoc]; exact List.mem_append_left _ hsp)
            · rcases List.mem_append.mp hsr with hsk | hsa
              · exact Or.inr (hcl3 s (List.mem_append_left _ hsk) hlt)
              · rcases List.mem_cons.mp hsa with rfl | hst
                · exact Or.inr (hcl3 s (List.mem_append_right _ (List.mem_singleton_self s)) hlt)
                · exact Or.inl (List.mem_append_right _ hst)
          · intro y hy0 hytop s hs hslo hshi
            rw [List.append_assoc, List.mem_append] at hs
            rcases hs with hsp | hsr
            · refine ⟨s, by rw [← hsplit_eq]; exact List.mem_append_left _ hsp, hslo, hshi, ?_⟩
              have hp := hpref_prop s hsp
              simp only [lt_of_lt_of_le hshi hp.1, ↓reduceIte, max_eq_left hp.2]
            · rcases List.mem_cons.mp hsr with rfl | hsr2
              · obtain ⟨orig, horig_m, holo, hohi⟩ :=
                  activePartition_cover hpart_rem (he₀_head.1 ▸ hslo) hytop
                refine ⟨orig, by rw [← hsplit_eq, hrem]; exact List.mem_append_right _ horig_m,
                  holo, hohi, ?_⟩
                simp only [hshi, ↓reduceIte, max_eq_right (le_of_lt (hrem_xlt orig horig_m))]
              · rcases List.mem_cons.mp hsr2 with rfl | hsr3
                · refine ⟨s₀, hafter_sub s₀ List.mem_cons_self,
                    le_trans (le_of_lt hsplit_s₀) hslo, hshi, ?_⟩
                  simp only [not_lt_of_ge hslo, ↓reduceIte]
                · refine ⟨s, hafter_sub s (List.mem_cons_of_mem s₀ hsr3), hslo, hshi, ?_⟩
                  have hs_ge : s₀.yHi ≤ s.yLo :=
                    (List.pairwise_cons.mp (activePartition_disjoint hpart_after)).1 s hsr3
                  simp only [not_lt_of_ge (le_trans (le_of_lt hyCut_lt_s₀) (le_trans hs_ge hslo)),
                    ↓reduceIte]
        · -- `yCut ≤ s₀.yLo`, and in fact `s₀.yLo = mid2 ≤ yCut` so `yCut = s₀.yLo`!
          have hs₀_ge : yCut ≤ s₀.yLo := le_of_not_gt hsplit_s₀
          have hkill_ne : killed ≠ [] := by
            intro hnil
            rw [hnil, hafter] at hka_eq
            simp only [List.nil_append, List.cons.injEq] at hka_eq
            exact not_le_of_gt he₀_lt_yCut (hka_eq.1 ▸ hs₀_ge)
          obtain ⟨klast, hklast⟩ := Option.ne_none_iff_exists'.mp
            (mt List.getLast?_eq_none_iff.mp hkill_ne)
          have hmid2_eq : yCut = mid2 := by
            apply le_antisymm
            · exact hs₀_head.1 ▸ hs₀_ge
            · exact (hmid2_last klast hklast).1 ▸ hkill_prop klast (List.mem_of_getLast? hklast)
          have hpart_mid : ActivePartition mid (⟨e₀.yLo, yCut, aVal, j⟩ :: s₀ :: rest) :=
            ⟨he₀_head.1, he₀_lt_yCut, le_of_lt hs₀_xlt, hmid2_eq ▸ hpart_after⟩
          have hpart_new : ActivePartition ⊥
              (pref ++ [⟨e₀.yLo, yCut, aVal, j⟩] ++ (s₀ :: rest)) := by
            rw [List.append_assoc]
            exact activePartition_join horig ⟨hmid_nil, fun e he ↦ (hmid_last e he).1⟩
              (fun e₁ e₂ h1 h2 ↦ by
                simp only [List.cons_append, List.nil_append, List.head?_cons,
                  Option.some.injEq] at h2
                subst h2
                exact (hpref_prop e₁ (List.mem_of_getLast? h1)).2)
              hpart_mid
          obtain ⟨hcl1, hcl2, hcl3⟩ := hclose_spec killed hkill_sub
          refine ⟨hpart_new, ?_, ?_, ?_, hcl1, hcl2, ?_, ?_, ?_⟩
          · have hcl_len := hclose_len killed
            simp only [List.length_append, List.length_cons, List.length_nil] at hlen_split ⊢
            omega
          · intro s hs
            rw [List.append_assoc, List.mem_append] at hs
            rcases hs with hsp | hsr
            · exact hbirth s (by rw [← hsplit_eq]; exact List.mem_append_left _ hsp)
            · rcases List.mem_cons.mp hsr with rfl | hsr2
              · exact le_rfl
              · exact hbirth s (hafter_sub s hsr2)
          · intro s hs hlt
            rw [List.append_assoc, List.mem_append] at hs
            rcases hs with hsp | hsr
            · rw [← hsplit_eq]; exact List.mem_append_left _ hsp
            · rcases List.mem_cons.mp hsr with rfl | hsr2
              · exact absurd hlt (lt_irrefl _)
              · exact hafter_sub s hsr2
          · intro e he s hs hlt heq
            obtain ⟨kseg, hkseg, hcl_eq⟩ := List.mem_filterMap.mp he
            dsimp only [ActiveSeg.closeAt] at hcl_eq
            split_ifs at hcl_eq with hb
            injection hcl_eq with hE; subst hE
            dsimp only at heq
            rw [List.append_assoc, List.mem_append] at hs
            rcases hs with hsp | hsr
            · have hpw := activePartition_disjoint horig
              have hpr := (List.pairwise_append.mp hpw).2.2 s hsp kseg
                (by rw [← hka_eq]; exact List.mem_append_left _ hkseg)
              have hslt := (activePartition_yLo_le hpart s
                (by rw [← hsplit_eq]; exact List.mem_append_left _ hsp)).2
              rw [heq] at hslt; exact absurd hslt (not_lt_of_ge hpr)
            · rcases List.mem_cons.mp hsr with rfl | hsr2
              · exact absurd hlt (lt_irrefl _)
              · have hpw_ka := activePartition_disjoint hpart_ka
                rw [hafter] at hpw_ka
                have hkr_le := (List.pairwise_append.mp hpw_ka).2.2 kseg hkseg s hsr2
                have hklt := (activePartition_yLo_le hpart kseg (hkill_sub kseg hkseg)).2
                rw [← heq] at hklt; exact absurd hklt (not_lt_of_ge hkr_le)
          · intro s hs hlt
            rw [← hsplit_eq, hrem, ← hka_eq, hafter, List.mem_append] at hs
            rcases hs with hsp | hsr
            · exact Or.inl (by rw [List.append_assoc]; exact List.mem_append_left _ hsp)
            · rcases List.mem_append.mp hsr with hsk | hsa
              · exact Or.inr (hcl3 s hsk hlt)
              · exact Or.inl (List.mem_append_right _ hsa)
          · intro y hy0 hytop s hs hslo hshi
            rw [List.append_assoc, List.mem_append] at hs
            rcases hs with hsp | hsr
            · refine ⟨s, by rw [← hsplit_eq]; exact List.mem_append_left _ hsp, hslo, hshi, ?_⟩
              have hp := hpref_prop s hsp
              simp only [lt_of_lt_of_le hshi hp.1, ↓reduceIte, max_eq_left hp.2]
            · rcases List.mem_cons.mp hsr with rfl | hsr2
              · obtain ⟨orig, horig_m, holo, hohi⟩ :=
                  activePartition_cover hpart_rem (he₀_head.1 ▸ hslo) hytop
                refine ⟨orig, by rw [← hsplit_eq, hrem]; exact List.mem_append_right _ horig_m,
                  holo, hohi, ?_⟩
                simp only [hshi, ↓reduceIte, max_eq_right (le_of_lt (hrem_xlt orig horig_m))]
              · refine ⟨s, hafter_sub s hsr2, hslo, hshi, ?_⟩
                have hs_ge : mid2 ≤ s.yLo := (activePartition_yLo_le hpart_after s hsr2).1
                simp only [not_lt_of_ge (le_trans (hmid2_eq ▸ hs_ge) hslo), ↓reduceIte]

/-- Sweep `j = 0, 1, ..., k - 1` across `sorted`, returning `(active, closed)`. -/
private def sweepSegsAux {β : Type*} [LinearOrder β] {m : ℕ}
    (sorted : Array (OpenCorner β × Fin m)) : ℕ → List (ActiveSeg β) × List (EnvSeg β)
  | 0 => ([⟨⊥, topY, ⊥, 0⟩], [])
  | j + 1 =>
    let prev := sweepSegsAux sorted j
    match sorted[j]? with
    | none => prev
    | some p =>
      let upd := updateActive j (p.1 0 : YKey β) (p.1 1 : YKey β) prev.1
      (upd.1, prev.2 ++ upd.2)

/-- Complete pool of `≤ 2 * sorted.size + 1` time-stamped vertical segments covering
`0 .. m - 1`. -/
public def buildAllSegs {β : Type*} [LinearOrder β] {m : ℕ}
    (sorted : Array (OpenCorner β × Fin m)) : List (EnvSeg β) :=
  let fin := sweepSegsAux sorted sorted.size
  fin.2 ++ fin.1.filterMap (ActiveSeg.closeAt sorted.size)

private lemma sweepSegsAux_spec {β : Type*} [LinearOrder β] {m : ℕ}
    (sorted : Array (OpenCorner β × Fin m)) (k : ℕ) (hk : k ≤ sorted.size) :
    let st := sweepSegsAux sorted k
    ActivePartition ⊥ st.1 ∧
      st.1.length + st.2.length ≤ 2 * k + 1 ∧
      (∀ e ∈ st.1, e.birth ≤ k) ∧
      (∀ e ∈ st.2, e.birth < e.death ∧ e.death < k ∧ e.yLo < e.yHi) ∧
      -- Active segments evaluate `xEnv0 sorted k` at step `k` and `xEnv0 (j + 1)` on `[birth, k)`.
      (∀ (y : β) (e : ActiveSeg β), e ∈ st.1 → e.yLo ≤ liftY y → liftY y < e.yHi →
        e.xVal = xEnv0 sorted k y ∧
          ∀ j : ℕ, e.birth ≤ j → j < k → e.xVal = xEnv0 sorted (j + 1) y) ∧
      -- Closed segments evaluate `xEnv0 sorted (j + 1)` for every `j ∈ [e.birth, e.death)`.
      (∀ e ∈ st.2, ∀ j : ℕ, e.birth ≤ j → j < e.death →
        ∀ y : β, e.yLo ≤ liftY y → liftY y < e.yHi → e.xVal = xEnv0 sorted (j + 1) y) ∧
      -- Every `j < k` and `y : β` is covered by some segment in `st.2` or `st.1`.
      (∀ j < k, ∀ y : β,
        (∃ e ∈ st.2, e.birth ≤ j ∧ j < e.death ∧ e.yLo ≤ liftY y ∧ liftY y < e.yHi) ∨
        (∃ e ∈ st.1, e.birth ≤ j ∧ e.yLo ≤ liftY y ∧ liftY y < e.yHi)) ∧
      -- Any two segments active at `j < k` are equal if they share `yLo`, else disjoint.
      (∀ j < k, ∀ e₁ e₂ : EnvSeg β,
        (e₁ ∈ st.2 ∨ ∃ s₁ ∈ st.1, e₁ = ⟨s₁.yLo, s₁.yHi, s₁.xVal, s₁.birth, k⟩) →
        (e₂ ∈ st.2 ∨ ∃ s₂ ∈ st.1, e₂ = ⟨s₂.yLo, s₂.yHi, s₂.xVal, s₂.birth, k⟩) →
        e₁.birth ≤ j → j < e₁.death → e₂.birth ≤ j → j < e₂.death →
        e₁.yLo = e₂.yLo → e₁ = e₂) ∧
      (∀ j < k, ∀ e₁ e₂ : EnvSeg β,
        (e₁ ∈ st.2 ∨ ∃ s₁ ∈ st.1, e₁ = ⟨s₁.yLo, s₁.yHi, s₁.xVal, s₁.birth, k⟩) →
        (e₂ ∈ st.2 ∨ ∃ s₂ ∈ st.1, e₂ = ⟨s₂.yLo, s₂.yHi, s₂.xVal, s₂.birth, k⟩) →
        e₁.birth ≤ j → j < e₁.death → e₂.birth ≤ j → j < e₂.death →
        e₁.yLo < e₂.yLo → e₁.yHi ≤ e₂.yLo) := by
  induction k with
  | zero =>
    refine ⟨⟨rfl, WithBot.bot_lt_coe _, rfl⟩, by simp [sweepSegsAux], ?_, by simp [sweepSegsAux],
      ?_, by simp [sweepSegsAux], fun j hj ↦ by omega, fun j hj ↦ by omega, fun j hj ↦ by omega⟩
    · intro e he; simp only [sweepSegsAux, List.mem_singleton] at he; subst he; exact le_rfl
    · intro y e he _ _
      simp only [sweepSegsAux, List.mem_singleton] at he; subst he
      exact ⟨rfl, fun j _ hj ↦ by omega⟩
  | succ k ih =>
    obtain ⟨hpart, hlen, hbirth, hcl_bd, hact_val, hcl_val, hcov, huniq, hdisj⟩ :=
      ih (Nat.le_of_succ_le hk)
    have hk_lt : k < sorted.size := hk
    have hget : sorted[k]? = some sorted[k] := Array.getElem?_eq_getElem hk_lt
    simp only [sweepSegsAux, hget]
    set prev := sweepSegsAux sorted k
    have hyCut_le : (sorted[k].1 1 : YKey β) ≤ topY := WithBot.coe_le_coe.mpr le_top
    obtain ⟨hpart', hlen', hbirth', hsurv_back, hcl_bd', hcl_orig, hdisj_cl, hsurv_fwd, hval'⟩ :=
      updateActive_spec k (sorted[k].1 0 : YKey β) (sorted[k].1 1 : YKey β) hyCut_le prev.1 hpart
        hbirth
    set upd := updateActive k (sorted[k].1 0 : YKey β) (sorted[k].1 1 : YKey β) prev.1
    -- Helper: value at step `k + 1` for active segments in `upd.1`.
    have hact_k1 : ∀ (y : β) (e : ActiveSeg β), e ∈ upd.1 → e.yLo ≤ liftY y → liftY y < e.yHi →
        e.xVal = xEnv0 sorted (k + 1) y := by
      intro y e he hlo hhi
      obtain ⟨s, hs, hslo, hshi, hxval⟩ :=
        hval' (liftY y) (le_of_lt (bot_lt_liftY y)) (liftY_lt_topY y) e he hlo hhi
      rw [hxval, (hact_val y s hs hslo hshi).1]
      simp only [xEnv0, hget]
      have hlt_iff : liftY y < (sorted[k].1 1 : YKey β) ↔ (y : WithTop β) < sorted[k].1 1 :=
        WithBot.coe_lt_coe
      by_cases hy : (y : WithTop β) < sorted[k].1 1
      · simp only [hlt_iff.mpr hy, hy, ↓reduceIte]
      · simp only [show ¬(liftY y < (sorted[k].1 1 : YKey β)) from fun h ↦ hy (hlt_iff.mp h),
          hy, ↓reduceIte]
    -- Helper: segments alive at `j < k` in `(prev.2 ++ upd.2) ∪ upd.1` come from `prev`.
    have hpull_prev : ∀ (j : ℕ), j < k → ∀ (e : EnvSeg β),
        (e ∈ prev.2 ++ upd.2 ∨ ∃ s ∈ upd.1, e = ⟨s.yLo, s.yHi, s.xVal, s.birth, k + 1⟩) →
        e.birth ≤ j → j < e.death →
        ∃ e₀ : EnvSeg β,
          (e₀ ∈ prev.2 ∨ ∃ s₀ ∈ prev.1, e₀ = ⟨s₀.yLo, s₀.yHi, s₀.xVal, s₀.birth, k⟩) ∧
          e₀.yLo = e.yLo ∧ e₀.yHi = e.yHi ∧ e₀.xVal = e.xVal ∧ e₀.birth = e.birth ∧
          e₀.birth ≤ j ∧ j < e₀.death ∧
          (e ∈ prev.2 → e₀.death = e.death) ∧
          ((e ∈ upd.2 ∨ ∃ s ∈ upd.1, e = ⟨s.yLo, s.yHi, s.xVal, s.birth, k + 1⟩) →
            e₀.death = k) := by
      intro j hjk e he hbj hjd
      rcases he with hcl | ⟨s, hs, rfl⟩
      · rcases List.mem_append.mp hcl with h1 | h2
        · refine ⟨e, Or.inl h1, rfl, rfl, rfl, rfl, hbj, hjd, fun _ ↦ rfl, fun hnot ↦ ?_⟩
          have hd_lt : e.death < k := (hcl_bd e h1).2.1
          rcases hnot with h2 | ⟨s, _, heq⟩
          · have hd_eq := (hcl_bd' e h2).2.1; omega
          · have hd_eq : e.death = k + 1 := congrArg EnvSeg.death heq; omega
        · obtain ⟨s, hs, hyl, hyh, hxv, hbi⟩ := hcl_orig e h2
          refine ⟨⟨s.yLo, s.yHi, s.xVal, s.birth, k⟩, Or.inr ⟨s, hs, rfl⟩,
            hyl, hyh, hxv, hbi, hbi ▸ hbj, hjk, fun h1 ↦ ?_, fun _ ↦ rfl⟩
          have hd_lt := (hcl_bd e h1).2.1
          have hd_eq := (hcl_bd' e h2).2.1; omega
      · have hs_prev : s ∈ prev.1 := hsurv_back s hs (lt_of_le_of_lt hbj hjk)
        refine ⟨⟨s.yLo, s.yHi, s.xVal, s.birth, k⟩, Or.inr ⟨s, hs_prev, rfl⟩,
          rfl, rfl, rfl, rfl, hbj, hjk, fun h1 ↦ ?_, fun _ ↦ rfl⟩
        have hd_lt := (hcl_bd _ h1).2.1; dsimp only at hd_lt; omega
    -- Helper: active partition uniqueness/disjointness for `upd.1`.
    have hpart'_pw := activePartition_disjoint hpart'
    have hpart'_uniq_disj : ∀ (s₁ s₂ : ActiveSeg β), s₁ ∈ upd.1 → s₂ ∈ upd.1 →
        (s₁.yLo = s₂.yLo → s₁ = s₂) ∧ (s₁.yLo < s₂.yLo → s₁.yHi ≤ s₂.yLo) := by
      have haux : ∀ (l : List (ActiveSeg β)),
          (∀ s ∈ l, s.yLo < s.yHi) → l.Pairwise (fun a b ↦ a.yHi ≤ b.yLo) →
          ∀ s₁ ∈ l, ∀ s₂ ∈ l,
            (s₁.yLo = s₂.yLo → s₁ = s₂) ∧ (s₁.yLo < s₂.yLo → s₁.yHi ≤ s₂.yLo) := by
        intro l
        induction l with
        | nil => intro _ _ s₁ hs₁; cases hs₁
        | cons a tl ihtl =>
          intro hlt hpw s₁ hs₁ s₂ hs₂
          rw [List.pairwise_cons] at hpw
          rcases List.mem_cons.mp hs₁ with rfl | h1 <;> rcases List.mem_cons.mp hs₂ with rfl | h2
          · exact ⟨fun _ ↦ rfl, fun h ↦ absurd h (lt_irrefl _)⟩
          · have ha_lt := hlt s₁ List.mem_cons_self
            have hle := hpw.1 s₂ h2
            exact ⟨fun heq ↦ absurd (heq ▸ ha_lt) (not_lt_of_ge hle), fun _ ↦ hle⟩
          · have hle := hpw.1 s₁ h1
            have ha_lt := hlt s₂ List.mem_cons_self
            exact ⟨fun heq ↦ absurd (heq.symm ▸ ha_lt) (not_lt_of_ge hle),
              fun hlt' ↦ absurd (lt_trans ha_lt (lt_of_le_of_lt hle hlt')) (lt_irrefl _)⟩
          · exact ihtl (fun s hs ↦ hlt s (List.mem_cons_of_mem a hs)) hpw.2 s₁ h1 s₂ h2
      exact fun s₁ s₂ h1 h2 ↦
        haux upd.1 (fun s hs ↦ (activePartition_yLo_le hpart' s hs).2) hpart'_pw s₁ h1 s₂ h2
    refine ⟨hpart', ?_, fun e he ↦ Nat.le_succ_of_le (hbirth' e he), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [List.length_append]; omega
    · intro e he
      rcases List.mem_append.mp he with h1 | h2
      · obtain ⟨ha, hb, hc⟩ := hcl_bd e h1; exact ⟨ha, Nat.lt_succ_of_lt hb, hc⟩
      · obtain ⟨ha, hb, hc⟩ := hcl_bd' e h2; exact ⟨ha, by omega, hc⟩
    · intro y e he hlo hhi
      refine ⟨hact_k1 y e he hlo hhi, fun j hbj hjk1 ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hjk1 with hjk | rfl
      · exact (hact_val y e (hsurv_back e he (lt_of_le_of_lt hbj hjk)) hlo hhi).2 j hbj hjk
      · exact hact_k1 y e he hlo hhi
    · intro e he j hbj hjd y hlo hhi
      rcases List.mem_append.mp he with h1 | h2
      · exact hcl_val e h1 j hbj hjd y hlo hhi
      · obtain ⟨_, hdk, _⟩ := hcl_bd' e h2
        obtain ⟨s, hs, hyl, hyh, hxv, hbi⟩ := hcl_orig e h2
        rw [← hxv]
        exact (hact_val y s hs (hyl ▸ hlo) (hyh ▸ hhi)).2 j (hbi ▸ hbj) (hdk ▸ hjd)
    · intro j hjk1 y
      rcases Nat.lt_succ_iff_lt_or_eq.mp hjk1 with hjk | rfl
      · rcases hcov j hjk y with ⟨e, he, hbj, hjd, hlo, hhi⟩ | ⟨s, hs, hbj, hlo, hhi⟩
        · exact Or.inl ⟨e, List.mem_append_left _ he, hbj, hjd, hlo, hhi⟩
        · rcases hsurv_fwd s hs (lt_of_le_of_lt hbj hjk) with h1 | h2
          · exact Or.inr ⟨s, h1, hbj, hlo, hhi⟩
          · exact Or.inl ⟨⟨s.yLo, s.yHi, s.xVal, s.birth, k⟩, List.mem_append_right _ h2,
              hbj, hjk, hlo, hhi⟩
      · obtain ⟨e, he, hlo, hhi⟩ :=
          activePartition_cover hpart' (le_of_lt (bot_lt_liftY y)) (liftY_lt_topY y)
        exact Or.inr ⟨e, he, hbirth' e he, hlo, hhi⟩
    · intro j hjk1 e₁ e₂ he₁ he₂ hb₁ hd₁ hb₂ hd₂ hyEq
      rcases Nat.lt_succ_iff_lt_or_eq.mp hjk1 with hjk | rfl
      · obtain ⟨e₁', h1', hyl1, hyh1, hxv1, hbi1, hb1', hd1', hd1p, hd1k⟩ :=
          hpull_prev j hjk e₁ he₁ hb₁ hd₁
        obtain ⟨e₂', h2', hyl2, hyh2, hxv2, hbi2, hb2', hd2', hd2p, hd2k⟩ :=
          hpull_prev j hjk e₂ he₂ hb₂ hd₂
        have heq' : e₁' = e₂' :=
          huniq j hjk e₁' e₂' h1' h2' hb1' hd1' hb2' hd2' (hyl1.trans (hyEq.trans hyl2.symm))
        have hdeq' : e₁'.death = e₂'.death := congrArg EnvSeg.death heq'
        have hdeath_eq : e₁.death = e₂.death := by
          rcases he₁ with hcl1 | ⟨s₁, hs₁, rfl⟩ <;> rcases he₂ with hcl2 | ⟨s₂, hs₂, rfl⟩
          · rcases List.mem_append.mp hcl1 with h1a | h1b <;>
              rcases List.mem_append.mp hcl2 with h2a | h2b
            · exact (hd1p h1a).symm.trans (hdeq'.trans (hd2p h2a))
            · have := (hcl_bd e₁ h1a).2.1
              have := hd1p h1a; have := hd2k (Or.inl h2b); omega
            · have := (hcl_bd e₂ h2a).2.1
              have := hd2p h2a; have := hd1k (Or.inl h1b); omega
            · exact (hcl_bd' e₁ h1b).2.1.trans (hcl_bd' e₂ h2b).2.1.symm
          · rcases List.mem_append.mp hcl1 with h1a | h1b
            · have := (hcl_bd e₁ h1a).2.1
              have := hd1p h1a; have := hd2k (Or.inr ⟨s₂, hs₂, rfl⟩); omega
            · exact absurd hyEq.symm (hdisj_cl e₁ h1b s₂ hs₂ (lt_of_le_of_lt hb₂ hjk))
          · rcases List.mem_append.mp hcl2 with h2a | h2b
            · have := (hcl_bd e₂ h2a).2.1
              have := hd2p h2a; have := hd1k (Or.inr ⟨s₁, hs₁, rfl⟩); omega
            · exact absurd hyEq (hdisj_cl e₂ h2b s₁ hs₁ (lt_of_le_of_lt hb₁ hjk))
          · rfl
        cases e₁; cases e₂
        simp only [EnvSeg.mk.injEq] at hyl1 hyh1 hxv1 hbi1 hyl2 hyh2 hxv2 hbi2 heq' hdeath_eq ⊢
        refine ⟨?_, ?_, ?_, ?_, hdeath_eq⟩
        · exact hyl1.symm.trans ((congrArg EnvSeg.yLo heq').trans hyl2)
        · exact hyh1.symm.trans ((congrArg EnvSeg.yHi heq').trans hyh2)
        · exact hxv1.symm.trans ((congrArg EnvSeg.xVal heq').trans hxv2)
        · exact hbi1.symm.trans ((congrArg EnvSeg.birth heq').trans hbi2)
      · -- `j = k`: any segment with `j < death` MUST be in `upd.1`.
        have hnotcl : ∀ e ∈ prev.2 ++ upd.2, ¬(j < e.death) := by
          intro e he
          rcases List.mem_append.mp he with h1 | h2
          · have := (hcl_bd e h1).2.1; omega
          · have := (hcl_bd' e h2).2.1; omega
        rcases he₁ with h1 | ⟨s₁, hs₁, rfl⟩
        · exact absurd hd₁ (hnotcl e₁ h1)
        · rcases he₂ with h2 | ⟨s₂, hs₂, rfl⟩
          · exact absurd hd₂ (hnotcl e₂ h2)
          · have hs_eq := (hpart'_uniq_disj s₁ s₂ hs₁ hs₂).1 hyEq
            subst hs_eq; rfl
    · intro j hjk1 e₁ e₂ he₁ he₂ hb₁ hd₁ hb₂ hd₂ hylt
      rcases Nat.lt_succ_iff_lt_or_eq.mp hjk1 with hjk | rfl
      · obtain ⟨e₁', h1', hyl1, hyh1, _, _, hb1', hd1', _, _⟩ := hpull_prev j hjk e₁ he₁ hb₁ hd₁
        obtain ⟨e₂', h2', hyl2, _, _, _, hb2', hd2', _, _⟩ := hpull_prev j hjk e₂ he₂ hb₂ hd₂
        have hle := hdisj j hjk e₁' e₂' h1' h2' hb1' hd1' hb2' hd2' (hyl1.symm ▸ hyl2.symm ▸ hylt)
        exact hyh1 ▸ hyl2 ▸ hle
      · have hnotcl : ∀ e ∈ prev.2 ++ upd.2, ¬(j < e.death) := by
          intro e he
          rcases List.mem_append.mp he with h1 | h2
          · have := (hcl_bd e h1).2.1; omega
          · have := (hcl_bd' e h2).2.1; omega
        rcases he₁ with h1 | ⟨s₁, hs₁, rfl⟩
        · exact absurd hd₁ (hnotcl e₁ h1)
        · rcases he₂ with h2 | ⟨s₂, hs₂, rfl⟩
          · exact absurd hd₂ (hnotcl e₂ h2)
          · exact (hpart'_uniq_disj s₁ s₂ hs₁ hs₂).2 hylt

/-- Full specification of `buildAllSegs`: produces `≤ 2 * sorted.size + 1` valid segments covering
every `(j, y)` (`j < sorted.size`), matching `xEnv0 sorted (j + 1) y`, and pairwise disjoint at
every fixed step `j`. -/
public theorem buildAllSegs_spec {β : Type*} [LinearOrder β] {m : ℕ}
    (sorted : Array (OpenCorner β × Fin m)) :
    let segs := buildAllSegs sorted
    segs.length ≤ 2 * sorted.size + 1 ∧
      (∀ e ∈ segs, e.birth < e.death ∧ e.death ≤ sorted.size ∧ e.yLo < e.yHi) ∧
      (∀ e ∈ segs, ∀ j : ℕ, e.birth ≤ j → j < e.death →
        ∀ y : β, e.yLo ≤ liftY y → liftY y < e.yHi → e.xVal = xEnv0 sorted (j + 1) y) ∧
      (∀ j < sorted.size, ∀ y : β,
        ∃ e ∈ segs, e.birth ≤ j ∧ j < e.death ∧ e.yLo ≤ liftY y ∧ liftY y < e.yHi) ∧
      (∀ j < sorted.size, ∀ e₁ ∈ segs, ∀ e₂ ∈ segs,
        e₁.birth ≤ j → j < e₁.death → e₂.birth ≤ j → j < e₂.death →
        (e₁.yLo = e₂.yLo → e₁ = e₂) ∧ (e₁.yLo < e₂.yLo → e₁.yHi ≤ e₂.yLo)) := by
  obtain ⟨hpart, hlen, hbirth, hcl_bd, hact_val, hcl_val, hcov, huniq, hdisj⟩ :=
    sweepSegsAux_spec sorted sorted.size le_rfl
  set fin := sweepSegsAux sorted sorted.size
  have hmem_iff : ∀ e : EnvSeg β, e ∈ buildAllSegs sorted →
      e ∈ fin.2 ∨ ∃ s ∈ fin.1, s.birth < sorted.size ∧
        e = ⟨s.yLo, s.yHi, s.xVal, s.birth, sorted.size⟩ := by
    intro e he
    rcases List.mem_append.mp he with h1 | h2
    · exact Or.inl h1
    · obtain ⟨s, hs, hcl⟩ := List.mem_filterMap.mp h2
      dsimp only [ActiveSeg.closeAt] at hcl
      split_ifs at hcl with hb
      injection hcl with hE
      exact Or.inr ⟨s, hs, hb, hE.symm⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [buildAllSegs]
    change (fin.2 ++ fin.1.filterMap (ActiveSeg.closeAt sorted.size)).length ≤ 2 * sorted.size + 1
    rw [List.length_append]
    have := List.length_filterMap_le (ActiveSeg.closeAt sorted.size) fin.1
    omega
  · intro e he
    rcases hmem_iff e he with h1 | ⟨s, hs, hlt, rfl⟩
    · obtain ⟨ha, hb, hc⟩ := hcl_bd e h1
      exact ⟨ha, le_of_lt hb, hc⟩
    · exact ⟨hlt, le_rfl, (activePartition_yLo_le hpart s hs).2⟩
  · intro e he j hbj hjd y hlo hhi
    rcases hmem_iff e he with h1 | ⟨s, hs, _, rfl⟩
    · exact hcl_val e h1 j hbj hjd y hlo hhi
    · exact (hact_val y s hs hlo hhi).2 j hbj hjd
  · intro j hj y
    rcases hcov j hj y with ⟨e, he, hbj, hjd, hlo, hhi⟩ | ⟨s, hs, hbj, hlo, hhi⟩
    · exact ⟨e, List.mem_append_left _ he, hbj, hjd, hlo, hhi⟩
    · have hlt : s.birth < sorted.size := lt_of_le_of_lt hbj hj
      refine ⟨⟨s.yLo, s.yHi, s.xVal, s.birth, sorted.size⟩,
        List.mem_append_right _ (List.mem_filterMap.mpr ⟨s, hs, ?_⟩), hbj, hj, hlo, hhi⟩
      simp only [ActiveSeg.closeAt, hlt, ↓reduceIte]
  · intro j hj e₁ he₁ e₂ he₂ hb₁ hd₁ hb₂ hd₂
    have h1 : e₁ ∈ fin.2 ∨ ∃ s₁ ∈ fin.1,
        e₁ = ⟨s₁.yLo, s₁.yHi, s₁.xVal, s₁.birth, sorted.size⟩ := by
      rcases hmem_iff e₁ he₁ with ha | ⟨s, hs, _, rfl⟩
      · exact Or.inl ha
      · exact Or.inr ⟨s, hs, rfl⟩
    have h2 : e₂ ∈ fin.2 ∨ ∃ s₂ ∈ fin.1,
        e₂ = ⟨s₂.yLo, s₂.yHi, s₂.xVal, s₂.birth, sorted.size⟩ := by
      rcases hmem_iff e₂ he₂ with ha | ⟨s, hs, _, rfl⟩
      · exact Or.inl ha
      · exact Or.inr ⟨s, hs, rfl⟩
    exact ⟨huniq j hj e₁ e₂ h1 h2 hb₁ hd₁ hb₂ hd₂, hdisj j hj e₁ e₂ h1 h2 hb₁ hd₁ hb₂ hd₂⟩

end Papers.arxiv_2603_11898
