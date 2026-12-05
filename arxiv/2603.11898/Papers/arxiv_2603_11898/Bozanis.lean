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

public import Papers.arxiv_2603_11898.Defs
public import Mathlib.Order.WithBot

import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.Linarith

/-!
# Bozanis et al. (1995) 1D-to-2D Rightward-Ray Reduction

Reduces 1D colored weighted dominance reporting on `n` points (handling duplicate coordinates via
weight aggregation) to vertical-ray stabbing of at most `n` rightward horizontal rays in
`O(n log n)` steps (`sec:Preliminaries`, `lem:1d_dominance_fc`, `main.tex:312-363`).

## Main definitions

* `HStripRay`: rightward horizontal ray `[xLeft, +∞) × {yVal}` with payload.
* `groupColorCoord`, `emitBozanisRays`, `bozanisRaysTimed`: `O(n log n)` 1D-to-2D reduction.

## Main results

* `bozanisRaysTimed_spec`: size `≤ n`, `O(n log n)` build time, and exact `CorrectReport`
  correspondence for every query `q`.
-/

public section

namespace Papers.arxiv_2603_11898

/-! ### Part 1: Bozanis et al. (1995) 1D-to-2D rightward-ray reduction -/

/-- A rightward horizontal ray `[xLeft, +∞) × {yVal}` in `α × WithTop α` carrying payload `β`. -/
@[ext]
public structure HStripRay (α β : Type*) where
  /-- Left endpoint `x`-coordinate. -/
  xLeft : α
  /-- Height `y`-coordinate (in `WithTop α`, with `⊤` representing `+∞`). -/
  yVal : WithTop α
  /-- Associated payload (e.g. `(color, cumulativeWeight)`). -/
  payload : β

/-- Group consecutive entries with identical `(color, x)` in a `(color, x)`-sorted list,
summing their weights. -/
public def groupColorCoord {φ : ℕ} {α W : Type*} [AddCommMonoid W] [DecidableEq α] :
    List (ColoredPoint 1 φ α W) → List (Fin φ × α × W)
  | [] => []
  | p :: rest =>
    match groupColorCoord rest with
    | [] => [(p.color, p.coord 0, p.weight)]
    | (c, x, w) :: tail =>
      if p.color = c ∧ p.coord 0 = x then
        (c, x, p.weight + w) :: tail
      else
        (p.color, p.coord 0, p.weight) :: (c, x, w) :: tail

/-- Length of `groupColorCoord xs` is at most `xs.length`. -/
public theorem groupColorCoord_length_le {φ : ℕ} {α W : Type*} [AddCommMonoid W] [DecidableEq α]
    (xs : List (ColoredPoint 1 φ α W)) :
    (groupColorCoord xs).length ≤ xs.length := by
  induction xs with
  | nil => simp [groupColorCoord]
  | cons p rest ih =>
    unfold groupColorCoord
    cases h : groupColorCoord rest with
    | nil => simp
    | cons hd tl =>
      rcases hd with ⟨c, x, w⟩
      dsimp only
      split_ifs <;> simp_all
      omega

/-- Every entry in `groupColorCoord xs` has `(c, x)` equal to `(p.color, p.coord 0)` for some
`p ∈ xs`. -/
private theorem mem_groupColorCoord_exists {φ : ℕ} {α W : Type*} [AddCommMonoid W] [DecidableEq α]
    {xs : List (ColoredPoint 1 φ α W)} {c : Fin φ} {x : α} {w : W}
    (h : (c, x, w) ∈ groupColorCoord xs) :
    ∃ p ∈ xs, p.color = c ∧ p.coord 0 = x := by
  induction xs generalizing c x w with
  | nil => simp [groupColorCoord] at h
  | cons p rest ih =>
    unfold groupColorCoord at h
    cases hrest : groupColorCoord rest with
    | nil =>
      rw [hrest] at h
      simp only [List.mem_singleton, Prod.mk.injEq] at h
      exact ⟨p, by simp, h.1.symm, h.2.1.symm⟩
    | cons hd tl =>
      rcases hd with ⟨c', x', w'⟩
      rw [hrest] at h
      dsimp only at h
      split_ifs at h with heq
      · rcases List.mem_cons.mp h with heq' | htl
        · rcases Prod.mk.injEq .. |>.mp heq' with ⟨rfl, hx⟩
          rcases Prod.mk.injEq .. |>.mp hx with ⟨rfl, _⟩
          exact ⟨p, by simp, heq.1, heq.2⟩
        · obtain ⟨q, hq, hqc, hqx⟩ := ih (by rw [hrest]; exact List.mem_cons_of_mem _ htl)
          exact ⟨q, List.mem_cons_of_mem _ hq, hqc, hqx⟩
      · rcases List.mem_cons.mp h with heq' | htl
        · rcases Prod.mk.injEq .. |>.mp heq' with ⟨rfl, hx⟩
          rcases Prod.mk.injEq .. |>.mp hx with ⟨rfl, _⟩
          exact ⟨p, by simp, rfl, rfl⟩
        · obtain ⟨q, hq, hqc, hqx⟩ := ih (by rw [hrest]; exact htl)
          exact ⟨q, List.mem_cons_of_mem _ hq, hqc, hqx⟩

/-- If `xs` is sorted by `toLex (p.color, p.coord 0)`, then `groupColorCoord xs` is strictly
increasing in `toLex (c, x)`. -/
public theorem groupColorCoord_pairwise_lt {φ : ℕ} {α W : Type*} [LinearOrder α]
    [AddCommMonoid W] {xs : List (ColoredPoint 1 φ α W)}
    (hsorted : xs.Pairwise fun a b ↦ toLex (a.color, a.coord 0) ≤ toLex (b.color, b.coord 0)) :
    (groupColorCoord xs).Pairwise fun a b ↦ toLex (a.1, a.2.1) < toLex (b.1, b.2.1) := by
  induction xs with
  | nil => simp [groupColorCoord]
  | cons p rest ih =>
    rw [List.pairwise_cons] at hsorted
    have ih' := ih hsorted.2
    unfold groupColorCoord
    cases hrest : groupColorCoord rest with
    | nil => simp
    | cons hd tl =>
      rcases hd with ⟨c, x, w⟩
      rw [hrest] at ih'
      dsimp only
      split_ifs with heq
      · simpa [List.pairwise_cons] using ih'
      · rw [List.pairwise_cons]
        refine ⟨?_, ih'⟩
        intro b hb
        obtain ⟨q, hq, hqc, hqx⟩ := mem_groupColorCoord_exists (by rw [hrest]; exact hb)
        have hle : toLex (p.color, p.coord 0) ≤ toLex (b.1, b.2.1) := by
          rw [← hqc, ← hqx]
          exact hsorted.1 q hq
        have hlt_or_eq := lt_or_eq_of_le hle
        rcases hlt_or_eq with hlt | heqb
        · exact hlt
        · exfalso
          have hpair : (p.color, p.coord 0) = (b.1, b.2.1) := by
            simpa using heqb
          have hpc : p.color = b.1 := congrArg Prod.fst hpair
          have hpx : p.coord 0 = b.2.1 := congrArg Prod.snd hpair
          rcases List.mem_cons.mp hb with rfl | htl
          · exact heq ⟨hpc, hpx⟩
          · have hlt_cb : toLex (c, x) < toLex (b.1, b.2.1) :=
              (List.pairwise_cons.mp ih').1 b htl
            obtain ⟨q', hq', hq'c, hq'x⟩ :=
              mem_groupColorCoord_exists (by rw [hrest]; exact List.mem_cons_self)
            have hle_pc : toLex (p.color, p.coord 0) ≤ toLex (c, x) := by
              rw [← hq'c, ← hq'x]
              exact hsorted.1 q' hq'
            rw [heqb] at hle_pc
            exact not_lt_of_ge hle_pc hlt_cb

/-- `groupColorCoord` preserves the exact total weight of every color `c` in `(-∞, q]`. -/
public theorem groupColorCoord_sum_eq {φ : ℕ} {α W : Type*} [LinearOrder α] [AddCommMonoid W]
    (xs : List (ColoredPoint 1 φ α W)) (c : Fin φ) (q : α) :
    (((groupColorCoord xs).filter fun r ↦ decide (r.1 = c ∧ r.2.1 ≤ q)).map fun r ↦ r.2.2).sum =
      colorWeight xs (fun y ↦ y 0 ≤ q) c := by
  induction xs with
  | nil => simp [groupColorCoord]
  | cons p rest ih =>
    unfold groupColorCoord
    have hcw : colorWeight (p :: rest) (fun y ↦ y 0 ≤ q) c =
        (if p.coord 0 ≤ q ∧ p.color = c then p.weight else 0) +
          colorWeight rest (fun y ↦ y 0 ≤ q) c := by
      have h1 := colorWeight_append [p] rest (fun y ↦ y 0 ≤ q) c
      rw [List.singleton_append, colorWeight_singleton] at h1
      exact h1
    rw [hcw, ← ih]
    cases hrest : groupColorCoord rest with
    | nil =>
      by_cases h : p.coord 0 ≤ q ∧ p.color = c
      · simp [h]
      · have h' : ¬ (p.color = c ∧ p.coord 0 ≤ q) := fun ⟨h1, h2⟩ ↦ h ⟨h2, h1⟩
        simp [h, h']
    | cons hd tl =>
      rcases hd with ⟨c', x', w'⟩
      dsimp only
      split_ifs with heq h h
      · have h' : c' = c ∧ x' ≤ q := ⟨heq.1.symm.trans h.2, heq.2.symm ▸ h.1⟩
        simp [h'.1, h'.2, add_assoc]
      · have h' : ¬ (c' = c ∧ x' ≤ q) := fun ⟨a, b⟩ ↦ h ⟨heq.2 ▸ b, heq.1.trans a⟩
        simp [h']
      · simp [h.1, h.2]
      · have h' : ¬ (p.color = c ∧ p.coord 0 ≤ q) := fun ⟨a, b⟩ ↦ h ⟨b, a⟩
        simp [h']

/-- Running prefix weight for color `c` given optional previous `(color, weight)` pair. -/
private def bozanisPref {φ : ℕ} {W : Type*} [AddCommMonoid W]
    (prev : Option (Fin φ × W)) (c : Fin φ) (w : W) : W :=
  match prev with
  | some (pc, pw) => if pc = c then pw + w else w
  | none => w

/-- Upper `y`-coordinate (`next x` of the same color, or `⊤`) for a Bozanis ray. -/
private def bozanisNextY {φ : ℕ} {α W : Type*} (c : Fin φ) :
    List (Fin φ × α × W) → WithTop α
  | (c', x', _) :: _ => if c' = c then WithTop.some x' else ⊤
  | [] => ⊤

/-- Accumulated base weight of color `c` carried in `prev`. -/
private def bozanisBaseW {φ : ℕ} {W : Type*} [AddCommMonoid W]
    (prev : Option (Fin φ × W)) (c : Fin φ) : W :=
  match prev with
  | some (pc, pw) => if pc = c then pw else 0
  | none => 0

/-- Convert a strictly `(color, x)`-sorted list of nonzero `(color, x, weight)` triples into
Bozanis rightward horizontal rays `(x_i, x_{i+1}, (c, prefixSum_i))`. -/
public def emitBozanisRays {φ : ℕ} {α W : Type*} [AddCommMonoid W] :
    Option (Fin φ × W) → List (Fin φ × α × W) → List (HStripRay α (Fin φ × W))
  | _, [] => []
  | prev, (c, x, w) :: rest =>
    let pref : W := bozanisPref prev c w
    ⟨x, bozanisNextY c rest, (c, pref)⟩ :: emitBozanisRays (some (c, pref)) rest

/-- Length of `emitBozanisRays` equals the length of the input list. -/
@[simp] public theorem emitBozanisRays_length {φ : ℕ} {α W : Type*} [AddCommMonoid W]
    (prev : Option (Fin φ × W)) (gs : List (Fin φ × α × W)) :
    (emitBozanisRays prev gs).length = gs.length := by
  induction gs generalizing prev with
  | nil => rfl
  | cons g rest ih =>
    rcases g with ⟨c, x, w⟩
    simp [emitBozanisRays, ih]

/-- If every color-`c` entry in `gs` lies strictly right of `q`, then no ray emitted by
`emitBozanisRays prev gs` of color `c` is stabbed by `{q} × (q, +∞)`. -/
private theorem emitBozanisRays_hits_color {φ : ℕ} {α W : Type*} [LinearOrder α]
    [AddCommMonoid W] (c : Fin φ) (q : α) :
    ∀ (gs : List (Fin φ × α × W)) (prev : Option (Fin φ × W)),
      (∀ g ∈ gs, g.1 = c → q < g.2.1) →
      ((emitBozanisRays prev gs).filter
        fun r ↦ decide (r.payload.1 = c ∧ r.xLeft ≤ q ∧ WithTop.some q < r.yVal)) = [] := by
  intro gs
  induction gs with
  | nil => intro prev _; simp [emitBozanisRays]
  | cons g rest ih =>
    intro prev hall
    rcases g with ⟨c₀, x₀, w₀⟩
    simp only [emitBozanisRays, List.filter_cons]
    have hnot_head : ¬ (c₀ = c ∧ x₀ ≤ q ∧ WithTop.some q < bozanisNextY c₀ rest) := by
      rintro ⟨rfl, hle, _⟩
      exact not_lt_of_ge hle (hall (c₀, x₀, w₀) (by simp) rfl)
    split_ifs with hcond
    · exact absurd (of_decide_eq_true hcond) hnot_head
    · exact ih _ fun g' hg' hc' ↦ hall g' (List.mem_cons_of_mem _ hg') hc'

/-- Exact single-hit lemma for `emitBozanisRays` on a fixed color `c` and query `q`. -/
private theorem emitBozanisRays_hits_singleton {φ : ℕ} {α W : Type*} [LinearOrder α]
    [AddCommMonoid W]
    (hzero : ∀ a b : W, a + b = 0 → a = 0 ∧ b = 0)
    (c : Fin φ) (q : α) :
    ∀ (gs : List (Fin φ × α × W)) (prev : Option (Fin φ × W)),
      gs.Pairwise (fun a b ↦ toLex (a.1, a.2.1) < toLex (b.1, b.2.1)) →
      (∀ g ∈ gs, g.2.2 ≠ 0) →
      (∀ pc pw, prev = some (pc, pw) → ∀ g ∈ gs, pc ≤ g.1) →
      (∃ g ∈ gs, g.1 = c ∧ g.2.1 ≤ q) →
      let cSum : W := bozanisBaseW prev c +
        ((gs.filter fun g ↦ decide (g.1 = c ∧ g.2.1 ≤ q)).map fun g ↦ g.2.2).sum
      let hits := (emitBozanisRays prev gs).filter
        fun r ↦ decide (r.payload.1 = c ∧ r.xLeft ≤ q ∧ WithTop.some q < r.yVal)
      ∃ r, hits = [r] ∧ r.payload = (c, cSum) ∧ cSum ≠ 0 := by
  intro gs
  induction gs with
  | nil =>
    intro _ _ _ _ hex
    rcases hex with ⟨_, hmem, _⟩
    simp at hmem
  | cons g rest ih =>
    intro prev hsorted hnz hprev hex
    rcases g with ⟨c₀, x₀, w₀⟩
    rw [List.pairwise_cons] at hsorted
    have hw0 : w₀ ≠ 0 := hnz (c₀, x₀, w₀) (by simp)
    set pref : W := bozanisPref prev c₀ w₀
    set yNext : WithTop α := bozanisNextY c₀ rest
    have hprev_next : ∀ pc pw, some (c₀, pref) = some (pc, pw) → ∀ g' ∈ rest, pc ≤ g'.1 := by
      intro pc pw heq g' hg'
      injection heq with hpair
      have hpc : c₀ = pc := congrArg Prod.fst hpair
      subst hpc
      rcases Prod.Lex.lt_iff.mp (hsorted.1 g' hg') with h1 | ⟨h1, _⟩
      · exact le_of_lt h1
      · exact le_of_eq h1
    by_cases hc0 : c₀ = c
    · subst hc0
      have hx0_le : x₀ ≤ q := by
        rcases hex with ⟨g', hg', hg'c, hg'x⟩
        rcases List.mem_cons.mp hg' with rfl | htl
        · exact hg'x
        · have hlt := hsorted.1 g' htl
          rcases Prod.Lex.lt_iff.mp hlt with h1 | ⟨_, h2⟩
          · exact absurd hg'c (ne_of_gt h1)
          · exact le_trans (le_of_lt h2) hg'x
      by_cases hex_rest : ∃ g' ∈ rest, g'.1 = c₀ ∧ g'.2.1 ≤ q
      · cases rest with
        | nil =>
          rcases hex_rest with ⟨_, hm, _⟩
          simp at hm
        | cons g₁ rest' =>
          rcases g₁ with ⟨c₁, x₁, w₁⟩
          have hc1 : c₁ = c₀ := by
            rcases hex_rest with ⟨g', hg', hg'c, _⟩
            rcases List.mem_cons.mp hg' with rfl | htl'
            · exact hg'c
            · have hle1 : c₀ ≤ c₁ := by
                rcases Prod.Lex.lt_iff.mp (hsorted.1 (c₁, x₁, w₁) (by simp)) with h | ⟨h, _⟩
                · exact le_of_lt h
                · exact le_of_eq h
              have hle2 : c₁ ≤ c₀ := by
                rw [← hg'c]
                rcases Prod.Lex.lt_iff.mp ((List.pairwise_cons.mp hsorted.2).1 g' htl') with
                  h | ⟨h, _⟩
                · exact le_of_lt h
                · exact le_of_eq h
              exact le_antisymm hle2 hle1
          have hx1_le : x₁ ≤ q := by
            rcases hex_rest with ⟨g', hg', hg'c, hg'x⟩
            rcases List.mem_cons.mp hg' with rfl | htl'
            · exact hg'x
            · have hlt := (List.pairwise_cons.mp hsorted.2).1 g' htl'
              rcases Prod.Lex.lt_iff.mp hlt with h1 | ⟨_, h2⟩
              · rw [hc1, hg'c] at h1
                exact absurd rfl (ne_of_lt h1)
              · exact le_trans (le_of_lt h2) hg'x
          have hnot_y : ¬ (WithTop.some q < bozanisNextY c₀ ((c₁, x₁, w₁) :: rest')) := by
            simp only [bozanisNextY, hc1, ↓reduceIte, WithTop.coe_lt_coe]
            exact not_lt_of_ge hx1_le
          obtain ⟨r, hr_eq, hr_pay, hr_nz⟩ :=
            ih (some (c₀, pref)) hsorted.2 (fun g' hg' ↦ hnz g' (List.mem_cons_of_mem _ hg'))
              hprev_next hex_rest
          have hbase_eq :
              pref + ((List.filter (fun g ↦ decide (g.1 = c₀ ∧ g.2.1 ≤ q))
                  ((c₁, x₁, w₁) :: rest')).map fun g ↦ g.2.2).sum =
              bozanisBaseW prev c₀ +
                ((List.filter (fun g ↦ decide (g.1 = c₀ ∧ g.2.1 ≤ q))
                  ((c₀, x₀, w₀) :: (c₁, x₁, w₁) :: rest')).map fun g ↦ g.2.2).sum := by
            have hdec : decide (c₀ = c₀ ∧ x₀ ≤ q) = true := decide_eq_true ⟨rfl, hx0_le⟩
            conv_rhs => rw [List.filter_cons, hdec]
            simp only [↓reduceIte, List.map_cons, List.sum_cons]
            cases prev with
            | none => simp [pref, bozanisPref, bozanisBaseW]
            | some pr =>
              rcases pr with ⟨pc, pw⟩
              by_cases hpc : pc = c₀ <;> simp [pref, bozanisPref, bozanisBaseW, hpc, add_assoc]
          have hr_pay' :
              r.payload = (c₀, pref + ((List.filter (fun g ↦ decide (g.1 = c₀ ∧ g.2.1 ≤ q))
                ((c₁, x₁, w₁) :: rest')).map fun g ↦ g.2.2).sum) := by
            simpa [bozanisBaseW] using hr_pay
          have hr_nz' :
              pref + ((List.filter (fun g ↦ decide (g.1 = c₀ ∧ g.2.1 ≤ q))
                ((c₁, x₁, w₁) :: rest')).map fun g ↦ g.2.2).sum ≠ 0 := by
            simpa [bozanisBaseW] using hr_nz
          refine ⟨r, ?_, ?_, ?_⟩
          · rw [emitBozanisRays, List.filter_cons]
            split_ifs with hcond
            · exact absurd (of_decide_eq_true hcond).2.2 hnot_y
            · exact hr_eq
          · rw [hr_pay', hbase_eq]
          · rw [← hbase_eq]
            exact hr_nz'
      · have hall_gt : ∀ g' ∈ rest, g'.1 = c₀ → q < g'.2.1 := by
          intro g' hg' hc'
          by_contra hle
          exact hex_rest ⟨g', hg', hc', le_of_not_gt hle⟩
        have hy_gt : WithTop.some q < bozanisNextY c₀ rest := by
          cases rest with
          | nil => exact WithTop.coe_lt_top q
          | cons g₁ rest' =>
            rcases g₁ with ⟨c₁, x₁, w₁⟩
            simp only [bozanisNextY]
            split_ifs with hc1
            · exact WithTop.coe_lt_coe.mpr (hall_gt (c₁, x₁, w₁) (by simp) hc1)
            · exact WithTop.coe_lt_top q
        have htail_nil :
            ((emitBozanisRays (some (c₀, pref)) rest).filter
              fun r ↦ decide (r.payload.1 = c₀ ∧ r.xLeft ≤ q ∧ WithTop.some q < r.yVal)) = [] :=
          emitBozanisRays_hits_color c₀ q rest (some (c₀, pref)) hall_gt
        have hrest_filter_nil :
            (rest.filter fun g' ↦ decide (g'.1 = c₀ ∧ g'.2.1 ≤ q)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro g' hg'
          simp only [decide_eq_true_eq, not_and, not_le]
          exact hall_gt g' hg'
        have hpref_nz : pref ≠ 0 := by
          cases prev with
          | none => exact hw0
          | some pr =>
            rcases pr with ⟨pc', pw'⟩
            simp only [pref, bozanisPref]
            split_ifs
            · intro h0; exact hw0 (hzero _ _ h0).2
            · exact hw0
        have hsum_eq :
            bozanisBaseW prev c₀ +
              ((List.filter (fun g ↦ decide (g.1 = c₀ ∧ g.2.1 ≤ q))
                ((c₀, x₀, w₀) :: rest)).map fun g ↦ g.2.2).sum = pref := by
          have hdec : decide (c₀ = c₀ ∧ x₀ ≤ q) = true := decide_eq_true ⟨rfl, hx0_le⟩
          rw [List.filter_cons, hdec]
          simp only [↓reduceIte, hrest_filter_nil, List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil, add_zero]
          cases prev with
          | none => simp [pref, bozanisPref, bozanisBaseW]
          | some pr =>
            rcases pr with ⟨pc, pw⟩
            by_cases hpc : pc = c₀ <;> simp [pref, bozanisPref, bozanisBaseW, hpc]
        refine ⟨⟨x₀, bozanisNextY c₀ rest, (c₀, pref)⟩, ?_, ?_, ?_⟩
        · rw [emitBozanisRays, List.filter_cons]
          split_ifs with hcond
          · exact congrArg (List.cons _) htail_nil
          · exact absurd (decide_eq_true ⟨rfl, hx0_le, hy_gt⟩) hcond
        · dsimp only
          rw [hsum_eq]
        · rw [hsum_eq]
          exact hpref_nz
    · have hex_rest : ∃ g' ∈ rest, g'.1 = c ∧ g'.2.1 ≤ q := by
        rcases hex with ⟨g', hg', hg'c, hg'x⟩
        rcases List.mem_cons.mp hg' with rfl | htl
        · exact absurd hg'c hc0
        · exact ⟨g', htl, hg'c, hg'x⟩
      have hprev_not_c : ∀ pc pw, prev = some (pc, pw) → pc ≠ c := by
        intro pc pw hpeq hpc
        subst hpc
        have hle1 : pc ≤ c₀ := hprev pc pw hpeq (c₀, x₀, w₀) (by simp)
        rcases hex_rest with ⟨g', hg', hg'c, _⟩
        have hle2 : c₀ ≤ pc := by
          rw [← hg'c]
          rcases Prod.Lex.lt_iff.mp (hsorted.1 g' hg') with h | ⟨h, _⟩
          · exact le_of_lt h
          · exact le_of_eq h
        exact hc0 (le_antisymm hle2 hle1)
      obtain ⟨r, hr_eq, hr_pay, hr_nz⟩ :=
        ih (some (c₀, pref)) hsorted.2 (fun g' hg' ↦ hnz g' (List.mem_cons_of_mem _ hg'))
          hprev_next hex_rest
      have hbase0 : bozanisBaseW prev c = 0 := by
        cases hpeq : prev with
        | none => rfl
        | some pr =>
          rcases pr with ⟨pc, pw⟩
          simp [bozanisBaseW, hprev_not_c pc pw hpeq]
      have hfilt_c :
          (((c₀, x₀, w₀) :: rest).filter fun g' ↦ decide (g'.1 = c ∧ g'.2.1 ≤ q)) =
            rest.filter fun g' ↦ decide (g'.1 = c ∧ g'.2.1 ≤ q) := by
        simp [hc0]
      have hsum_eq :
          bozanisBaseW (some (c₀, pref)) c +
            ((rest.filter fun g' ↦ decide (g'.1 = c ∧ g'.2.1 ≤ q)).map fun g' ↦ g'.2.2).sum =
          bozanisBaseW prev c +
            ((((c₀, x₀, w₀) :: rest).filter fun g' ↦ decide (g'.1 = c ∧ g'.2.1 ≤ q)).map
              fun g' ↦ g'.2.2).sum := by
        rw [hbase0, hfilt_c]
        simp [bozanisBaseW, hc0]
      refine ⟨r, ?_, ?_, ?_⟩
      · rw [emitBozanisRays, List.filter_cons]
        split_ifs with hcond
        · exact absurd (of_decide_eq_true hcond).1 hc0
        · exact hr_eq
      · rw [hr_pay, hsum_eq]
      · rw [← hsum_eq]
        exact hr_nz

/-- Step-counted Bozanis et al. (1995) reduction of a 1D colored point set to at most `n`
rightward horizontal rays in `O(n log n)` steps. -/
public def bozanisRaysTimed {φ : ℕ} {α W : Type*} [LinearOrder α] [AddCommMonoid W]
    [DecidableEq W] (P : PointSet 1 φ α W) : Timed (List (HStripRay α (Fin φ × W))) :=
  let rSort := mergeSortTimed (fun p : ColoredPoint 1 φ α W ↦ toLex (p.color, p.coord 0)) P
  let grouped := (groupColorCoord rSort.val).filter fun g ↦ decide (g.2.2 ≠ 0)
  let rays := emitBozanisRays none grouped
  ⟨rays, rSort.steps + 3 * P.length + 1⟩

/-- Full correctness, size bound (`≤ n`), and `O(n log n)` build-time bound of
`bozanisRaysTimed`. -/
public theorem bozanisRaysTimed_spec {φ : ℕ} {α W : Type*} [LinearOrder α] [AddCommMonoid W]
    [DecidableEq W] (hzero : ∀ a b : W, a + b = 0 → a = 0 ∧ b = 0) (P : PointSet 1 φ α W) :
    let r := bozanisRaysTimed P
    r.val.length ≤ P.length ∧
      r.steps ≤ 2 * P.length * Nat.clog 2 P.length + 4 * P.length + 2 ∧
      ∀ q : α,
        CorrectReport P (fun y ↦ y 0 ≤ q)
          ((r.val.filter fun ray ↦ decide (ray.xLeft ≤ q ∧ WithTop.some q < ray.yVal)).map
            HStripRay.payload) := by
  dsimp only [bozanisRaysTimed]
  set rSort := mergeSortTimed (fun p : ColoredPoint 1 φ α W ↦ toLex (p.color, p.coord 0)) P
  obtain ⟨hperm, hpw, hst⟩ :=
    mergeSortTimed_spec (fun p : ColoredPoint 1 φ α W ↦ toLex (p.color, p.coord 0)) P
  set grouped := (groupColorCoord rSort.val).filter fun g ↦ decide (g.2.2 ≠ 0)
  have hlen_le : grouped.length ≤ P.length := by
    calc
      grouped.length ≤ (groupColorCoord rSort.val).length := List.length_filter_le _ _
      _ ≤ rSort.val.length := groupColorCoord_length_le _
      _ = P.length := hperm.length_eq
  have hpw_grp : grouped.Pairwise fun a b ↦ toLex (a.1, a.2.1) < toLex (b.1, b.2.1) :=
    (groupColorCoord_pairwise_lt hpw).filter _
  have hnz_grp : ∀ g ∈ grouped, g.2.2 ≠ 0 := by
    intro g hg
    exact of_decide_eq_true (List.mem_filter.mp hg).2
  have hst' : rSort.steps ≤ 2 * P.length * Nat.clog 2 P.length + max 1 P.length := hst
  refine ⟨by rw [emitBozanisRays_length]; exact hlen_le, by omega, ?_⟩
  intro q
  -- First show the sum over `grouped` equals `colorWeight P (· 0 ≤ q) c`
  have hgrp_sum : ∀ c : Fin φ,
      ((grouped.filter fun g ↦ decide (g.1 = c ∧ g.2.1 ≤ q)).map fun g ↦ g.2.2).sum =
        colorWeight P (fun y ↦ y 0 ≤ q) c := by
    intro c
    rw [← colorWeight_perm hperm, ← groupColorCoord_sum_eq rSort.val c q]
    have hfilt : ∀ xs : List (Fin φ × α × W),
        (((xs.filter fun g ↦ decide (g.2.2 ≠ 0)).filter
            fun g ↦ decide (g.1 = c ∧ g.2.1 ≤ q)).map fun g ↦ g.2.2).sum =
          ((xs.filter fun g ↦ decide (g.1 = c ∧ g.2.1 ≤ q)).map fun g ↦ g.2.2).sum := by
      intro xs
      induction xs with
      | nil => simp
      | cons hd tl ih =>
        by_cases h1 : hd.2.2 = 0
        · have hf1 : decide (hd.2.2 ≠ 0) = false := decide_eq_false (by simp [h1])
          simp only [List.filter_cons, hf1, Bool.false_eq_true, ↓reduceIte]
          by_cases h2 : hd.1 = c ∧ hd.2.1 ≤ q
          · rw [decide_eq_true h2]
            simp only [↓reduceIte, List.map_cons, List.sum_cons, h1, zero_add]
            exact ih
          · rw [decide_eq_false h2]
            simp only [Bool.false_eq_true, ↓reduceIte]
            exact ih
        · have hf1 : decide (hd.2.2 ≠ 0) = true := decide_eq_true h1
          rw [List.filter_cons, hf1]
          simp only [↓reduceIte, List.filter_cons]
          by_cases h2 : hd.1 = c ∧ hd.2.1 ≤ q
          · rw [decide_eq_true h2]
            simp only [↓reduceIte, List.map_cons, List.sum_cons]
            rw [ih]
          · rw [decide_eq_false h2]
            simp only [Bool.false_eq_true, ↓reduceIte]
            exact ih
    exact hfilt (groupColorCoord rSort.val)
  -- For each color `c`, either `colorWeight = 0` (0 hits) or `colorWeight ≠ 0` (unique hit)
  have hcolor_hits : ∀ c : Fin φ,
      let chits := (emitBozanisRays none grouped).filter
        fun ray ↦ decide (ray.payload.1 = c ∧ ray.xLeft ≤ q ∧ WithTop.some q < ray.yVal)
      (colorWeight P (fun y ↦ y 0 ≤ q) c = 0 → chits = []) ∧
      (colorWeight P (fun y ↦ y 0 ≤ q) c ≠ 0 →
        ∃ ray, chits = [ray] ∧ ray.payload = (c, colorWeight P (fun y ↦ y 0 ≤ q) c)) := by
    intro c
    constructor
    · intro h0
      have hall_gt : ∀ g ∈ grouped, g.1 = c → q < g.2.1 := by
        intro g hg hgc
        by_contra hle
        have hle' : g.2.1 ≤ q := le_of_not_gt hle
        have hmem_filt : g ∈ grouped.filter fun g' ↦ decide (g'.1 = c ∧ g'.2.1 ≤ q) :=
          List.mem_filter.mpr ⟨hg, decide_eq_true ⟨hgc, hle'⟩⟩
        have hsum0 : ((grouped.filter fun g' ↦ decide (g'.1 = c ∧ g'.2.1 ≤ q)).map
            fun g' ↦ g'.2.2).sum = 0 := by
          rw [hgrp_sum c, h0]
        have hmem_map : g.2.2 ∈
            (grouped.filter fun g' ↦ decide (g'.1 = c ∧ g'.2.1 ≤ q)).map fun g' ↦ g'.2.2 :=
          List.mem_map.mpr ⟨g, hmem_filt, rfl⟩
        have hzero_all : ∀ xs : List W, xs.sum = 0 → ∀ x ∈ xs, x = 0 := by
          intro xs
          induction xs with
          | nil => simp
          | cons a l ihl =>
            intro hsum x hx
            simp only [List.sum_cons] at hsum
            obtain ⟨ha0, hl0⟩ := hzero a l.sum hsum
            rcases List.mem_cons.mp hx with rfl | hxl
            · exact ha0
            · exact ihl hl0 x hxl
        exact hnz_grp g hg (hzero_all _ hsum0 g.2.2 hmem_map)
      exact emitBozanisRays_hits_color c q grouped none hall_gt
    · intro hne
      have hex : ∃ g ∈ grouped, g.1 = c ∧ g.2.1 ≤ q := by
        by_contra hno
        push Not at hno
        have hnil : (grouped.filter fun g ↦ decide (g.1 = c ∧ g.2.1 ≤ q)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro g hg
          simp only [decide_eq_true_eq, not_and]
          exact fun hc ↦ not_le.mpr (hno g hg hc)
        have := hgrp_sum c
        rw [hnil] at this
        simp at this
        exact hne this.symm
      obtain ⟨ray, hray_eq, hray_pay, _⟩ :=
        emitBozanisRays_hits_singleton hzero c q grouped none hpw_grp hnz_grp
          (by intro _ _ h; cases h) hex
      refine ⟨ray, hray_eq, ?_⟩
      simp only [bozanisBaseW, zero_add, hgrp_sum c] at hray_pay
      exact hray_pay
  set hits := (emitBozanisRays none grouped).filter
    fun ray ↦ decide (ray.xLeft ≤ q ∧ WithTop.some q < ray.yVal)
  -- Helper: filtering `hits` by color `c` equals `chits`
  have hhits_filter : ∀ c : Fin φ,
      (hits.filter fun ray ↦ decide (ray.payload.1 = c)) =
        (emitBozanisRays none grouped).filter
          fun ray ↦ decide (ray.payload.1 = c ∧ ray.xLeft ≤ q ∧ WithTop.some q < ray.yVal) := by
    intro c
    simp only [hits, List.filter_filter]
    apply List.filter_congr
    intro ray _
    by_cases h1 : ray.payload.1 = c <;> by_cases h2 : ray.xLeft ≤ q <;>
      by_cases h3 : WithTop.some q < ray.yVal <;> simp [h1, h2, h3]
  refine ⟨?_, ?_, ?_⟩
  · -- `nodup_colors`: each color `c` appears at most once in `hits`
    rw [List.map_map, List.nodup_iff_count_le_one]
    intro c
    have hcount_eq :
        List.count c (hits.map (Prod.fst ∘ HStripRay.payload)) =
          (hits.filter fun ray ↦ decide (ray.payload.1 = c)).length := by
      induction hits with
      | nil => simp
      | cons a l ihl =>
        by_cases hca : a.payload.1 = c <;> simp [hca, ihl]
    rw [hcount_eq, hhits_filter c]
    by_cases h0 : colorWeight P (fun y ↦ y 0 ≤ q) c = 0
    · rw [(hcolor_hits c).1 h0]; simp
    · obtain ⟨ray, hray, _⟩ := (hcolor_hits c).2 h0
      rw [hray]; simp
  · -- `sound`
    intro c w hmem
    rcases List.mem_map.mp hmem with ⟨ray, hray_mem, hray_pay⟩
    have hrc : ray.payload.1 = c := congrArg Prod.fst hray_pay
    have hrw : ray.payload.2 = w := congrArg Prod.snd hray_pay
    have hmem_c : ray ∈ hits.filter fun r ↦ decide (r.payload.1 = c) :=
      List.mem_filter.mpr ⟨hray_mem, decide_eq_true hrc⟩
    rw [hhits_filter c] at hmem_c
    by_cases h0 : colorWeight P (fun y ↦ y 0 ≤ q) c = 0
    · rw [(hcolor_hits c).1 h0] at hmem_c
      simp at hmem_c
    · obtain ⟨ray', hray', hpay'⟩ := (hcolor_hits c).2 h0
      rw [hray', List.mem_singleton] at hmem_c
      subst hmem_c
      have hw' : ray.payload.2 = colorWeight P (fun y ↦ y 0 ≤ q) c := congrArg Prod.snd hpay'
      exact ⟨by rw [← hrw, hw'], by rw [← hrw, hw']; exact h0⟩
  · -- `complete`
    intro c hne
    obtain ⟨ray, hray, hpay⟩ := (hcolor_hits c).2 hne
    have hmem_c : ray ∈ hits.filter fun r ↦ decide (r.payload.1 = c) := by
      rw [hhits_filter c, hray]
      simp
    exact List.mem_map.mpr ⟨ray, (List.mem_filter.mp hmem_c).1, hpay⟩


end Papers.arxiv_2603_11898
