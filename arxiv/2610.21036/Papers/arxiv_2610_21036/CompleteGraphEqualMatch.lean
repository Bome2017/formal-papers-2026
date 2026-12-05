module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangxu Kong, "Linear bounds for
   rich-neighbor edge-colorings", arXiv:2610.21036, https://arxiv.org/abs/2610.21036. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_21036.CompleteGraphEqualBase

import Mathlib.Tactic.FinCases

/-!
# Edge-Partitioning Matchings for Construction III (`arXiv:2610.21036`)

Constructs the `12 * h + 5 = 6 * k + 5` pairwise edge-disjoint matchings `equalM ctx`
partitioning `E(K_{6h+4})` in Construction III (`\label{c-equal-leaves}`, Tables `c-tab-a-p` and
`c-tab-a-s`, and the center-triangle modification), together with palette-adjacency lemmas,
formalized under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2610_21036

section Matchings

private lemma fin3_add_one_ne_self (q : Fin 3) : q + 1 ≠ q := by fin_cases q <;> decide
private lemma fin3_add_two_ne_self (q : Fin 3) : q + 2 ≠ q := by fin_cases q <;> decide
private lemma fin3_add_one_ne_add_two (q : Fin 3) : q + 1 ≠ q + 2 := by fin_cases q <;> decide
private lemma fin3_add_two_add_one (q : Fin 3) : (q + 2) + 1 = q := by fin_cases q <;> rfl
private lemma fin3_add_one_add_two (q : Fin 3) : (q + 1) + 2 = q := by fin_cases q <;> rfl

private lemma fin3_cases_rel (r q : Fin 3) : r = q ∨ r = q + 1 ∨ r = q + 2 := by
  fin_cases r <;> fin_cases q <;> decide

private lemma fin3_eq_add_two_of_add_one {a b : Fin 3} (h : a + 1 = b) : a = b + 2 := by
  fin_cases a <;> fin_cases b <;> cases h <;> rfl

private lemma fin3_eq_add_one_of_add_two {a b : Fin 3} (h : a + 2 = b) : a = b + 1 := by
  fin_cases a <;> fin_cases b <;> cases h <;> rfl

private lemma fin3_not_swap {a b : Fin 3} (h1 : a + 1 = b) (h2 : b + 1 = a) : False := by
  fin_cases a <;> fin_cases b <;> simp_all

private def equalSInvol {h : ℕ} {hh : 1 ≤ h} (ctx : EqualCtx h hh)
    (q : Fin 3) (t : Fin (2 * h)) (v : EqualVert h) : EqualVert h :=
  if ht : t ∈ ctx.P then
    if q = 2 ∧ t = ctx.γStar then
      match v with
      | .leaf q' i => if q' = q then .leaf q (ctx.mate t i) else v
      | .ctr 0 => .ctr 1
      | .ctr 1 => .ctr 0
      | _ => v
    else
      match v with
      | .leaf q' i =>
        if q' = q then .leaf q (ctx.mate t i)
        else if q' = q + 1 ∧ i = ctx.x₀ t ht then .ctr (q + 1)
        else if q' = q + 2 ∧ i = ctx.x₁ t ht then .ctr (q + 2)
        else v
      | .ctr r =>
        if r = q + 1 then .leaf (q + 1) (ctx.x₀ t ht)
        else if r = q + 2 then .leaf (q + 2) (ctx.x₁ t ht)
        else v
      | .x => v
  else
    match v with
    | .leaf q' i =>
      if q' = q then
        if i = ctx.u₀ t then .ctr (q + 2)
        else if i = ctx.u₁ t then .ctr (q + 1)
        else .leaf q (ctx.mate t i)
      else v
    | .ctr r =>
      if r = q + 2 then .leaf q (ctx.u₀ t)
      else if r = q + 1 then .leaf q (ctx.u₁ t)
      else v
    | .x => v

private lemma equalSInvol_star {h : ℕ} {hh : 1 ≤ h} (ctx : EqualCtx h hh)
    (ht : ctx.γStar ∈ ctx.P) (v : EqualVert h) :
    equalSInvol ctx 2 ctx.γStar v =
      match v with
      | .leaf q' i => if q' = 2 then .leaf 2 (ctx.mate ctx.γStar i) else v
      | .ctr 0 => .ctr 1
      | .ctr 1 => .ctr 0
      | _ => v := by
  simp only [equalSInvol, ht, and_self, ↓reduceDIte, ↓reduceIte]

private lemma equalSInvol_mem {h : ℕ} {hh : 1 ≤ h} (ctx : EqualCtx h hh)
    {q : Fin 3} {t : Fin (2 * h)} (ht : t ∈ ctx.P) (hsp : ¬ (q = 2 ∧ t = ctx.γStar))
    (v : EqualVert h) :
    equalSInvol ctx q t v =
      match v with
      | .leaf q' i =>
        if q' = q then .leaf q (ctx.mate t i)
        else if q' = q + 1 ∧ i = ctx.x₀ t ht then .ctr (q + 1)
        else if q' = q + 2 ∧ i = ctx.x₁ t ht then .ctr (q + 2)
        else v
      | .ctr r =>
        if r = q + 1 then .leaf (q + 1) (ctx.x₀ t ht)
        else if r = q + 2 then .leaf (q + 2) (ctx.x₁ t ht)
        else v
      | .x => v := by
  simp only [equalSInvol, ht, hsp, ↓reduceDIte, ↓reduceIte]

private lemma equalSInvol_notMem {h : ℕ} {hh : 1 ≤ h} (ctx : EqualCtx h hh)
    (q : Fin 3) {t : Fin (2 * h)} (ht : t ∉ ctx.P) (v : EqualVert h) :
    equalSInvol ctx q t v =
      match v with
      | .leaf q' i =>
        if q' = q then
          if i = ctx.u₀ t then .ctr (q + 2)
          else if i = ctx.u₁ t then .ctr (q + 1)
          else .leaf q (ctx.mate t i)
        else v
      | .ctr r =>
        if r = q + 2 then .leaf q (ctx.u₀ t)
        else if r = q + 1 then .leaf q (ctx.u₁ t)
        else v
      | .x => v := by
  simp only [equalSInvol, ht, ↓reduceDIte]

private lemma equalSInvol_invol {h : ℕ} {hh : 1 ≤ h} (ctx : EqualCtx h hh)
    (q : Fin 3) (t : Fin (2 * h)) : Function.Involutive (equalSInvol ctx q t) := by
  intro v
  have hq1 : q + 1 ≠ q := fin3_add_one_ne_self q
  have hq2 : q + 2 ≠ q := fin3_add_two_ne_self q
  have hq12 : q + 1 ≠ q + 2 := fin3_add_one_ne_add_two q
  by_cases ht : t ∈ ctx.P
  · by_cases hsp : q = 2 ∧ t = ctx.γStar
    · rcases hsp with ⟨rfl, rfl⟩
      cases v with
      | ctr r => fin_cases r <;> simp [equalSInvol_star ctx ht]
      | x => simp [equalSInvol_star ctx ht]
      | leaf q' i =>
        by_cases hq : q' = 2
        · simp [equalSInvol_star ctx ht, hq, ctx.mate_invol ctx.γStar i]
        · simp [equalSInvol_star ctx ht, hq]
    · cases v with
      | x => simp [equalSInvol_mem ctx ht hsp]
      | ctr r =>
        by_cases hr1 : r = q + 1
        · simp [equalSInvol_mem ctx ht hsp, hr1, hq1]
        · by_cases hr2 : r = q + 2
          · simp [equalSInvol_mem ctx ht hsp, hr2, hq2, hq12.symm]
          · simp [equalSInvol_mem ctx ht hsp, hr1, hr2]
      | leaf q' i =>
        by_cases h1 : q' = q
        · simp [equalSInvol_mem ctx ht hsp, h1, ctx.mate_invol t i]
        · by_cases h2 : q' = q + 1 ∧ i = ctx.x₀ t ht
          · simp [equalSInvol_mem ctx ht hsp, h2]
          · by_cases h3 : q' = q + 2 ∧ i = ctx.x₁ t ht
            · simp [equalSInvol_mem ctx ht hsp, h3, hq12.symm]
            · simp [equalSInvol_mem ctx ht hsp, h1, h2, h3]
  · have hu : ctx.u₀ t ≠ ctx.u₁ t := ctx.u₀_ne_u₁ ht ht
    cases v with
    | x => simp [equalSInvol_notMem ctx q ht]
    | ctr r =>
      by_cases hr2 : r = q + 2
      · simp [equalSInvol_notMem ctx q ht, hr2]
      · by_cases hr1 : r = q + 1
        · simp [equalSInvol_notMem ctx q ht, hr1, hu.symm]
        · simp [equalSInvol_notMem ctx q ht, hr2, hr1]
    | leaf q' i =>
      by_cases hq : q' = q
      · by_cases h0 : i = ctx.u₀ t
        · simp [equalSInvol_notMem ctx q ht, hq, h0]
        · by_cases h1 : i = ctx.u₁ t
          · simp [equalSInvol_notMem ctx q ht, hq, h1, hu.symm, hq12]
          · have hm0 : ctx.mate t i ≠ ctx.u₀ t := fun heq ↦ h0 (by
              rw [← ctx.mate_invol t i, heq, (ctx.mate_miss_iff ht _).mpr (Or.inl rfl)])
            have hm1 : ctx.mate t i ≠ ctx.u₁ t := fun heq ↦ h1 (by
              rw [← ctx.mate_invol t i, heq, (ctx.mate_miss_iff ht _).mpr (Or.inr rfl)])
            simp [equalSInvol_notMem ctx q ht, hq, h0, h1, hm0, hm1, ctx.mate_invol t i]
      · simp [equalSInvol_notMem ctx q ht, hq]

private def equalO0Invol {h : ℕ} {hh : 1 ≤ h} (ctx : EqualCtx h hh) :
    EqualVert h → EqualVert h
  | .ctr 0 => .leaf 0 ctx.uStar
  | .ctr 1 => .ctr 2
  | .ctr 2 => .ctr 1
  | .leaf q i => if q = 0 ∧ i = ctx.uStar then .ctr 0 else .leaf q i
  | v => v

private lemma equalO0Invol_invol {h : ℕ} {hh : 1 ≤ h} (ctx : EqualCtx h hh) :
    Function.Involutive (equalO0Invol ctx) := by
  intro v
  cases v with
  | ctr r => fin_cases r <;> simp [equalO0Invol]
  | x => rfl
  | leaf q i =>
    dsimp only [equalO0Invol]
    split_ifs with hqi
    · rw [hqi.1, hqi.2]; rfl
    · dsimp only [equalO0Invol]; split_ifs; rfl

private def equalO1Invol {h : ℕ} {hh : 1 ≤ h} (ctx : EqualCtx h hh) :
    EqualVert h → EqualVert h
  | .ctr 1 => .leaf 1 ctx.vStar
  | .ctr 0 => .ctr 2
  | .ctr 2 => .ctr 0
  | .leaf q i => if q = 1 ∧ i = ctx.vStar then .ctr 1 else .leaf q i
  | v => v

private lemma equalO1Invol_invol {h : ℕ} {hh : 1 ≤ h} (ctx : EqualCtx h hh) :
    Function.Involutive (equalO1Invol ctx) := by
  intro v
  cases v with
  | ctr r => fin_cases r <;> simp [equalO1Invol]
  | x => rfl
  | leaf q i =>
    dsimp only [equalO1Invol]
    split_ifs with hqi
    · rw [hqi.1, hqi.2]; rfl
    · dsimp only [equalO1Invol]; split_ifs; rfl

private def equalOInvol {h : ℕ} {hh : 1 ≤ h} (ctx : EqualCtx h hh) (r : Fin 2) :
    EqualVert h → EqualVert h :=
  if r = 0 then equalO0Invol ctx else equalO1Invol ctx

private lemma equalOInvol_invol {h : ℕ} {hh : 1 ≤ h} (ctx : EqualCtx h hh) (r : Fin 2) :
    Function.Involutive (equalOInvol ctx r) := by
  dsimp only [equalOInvol]
  split_ifs
  · exact equalO0Invol_invol ctx
  · exact equalO1Invol_invol ctx

/-- The matching assigned to each color `γ : EqualColor h` in Construction III. -/
def equalM {h : ℕ} {hh : 1 ≤ h} (ctx : EqualCtx h hh) :
    EqualColor h → SimpleGraph (EqualVert h)
  | .p q t => ctx.Mp q t
  | .s q t => graphOfInvol (equalSInvol ctx q t) (equalSInvol_invol ctx q t)
  | .o r => graphOfInvol (equalOInvol ctx r) (equalOInvol_invol ctx r)

/-- Each color class `equalM ctx γ` is a matching (maximum degree at most `1`). -/
theorem equalM_match {h : ℕ} {hh : 1 ≤ h} (ctx : EqualCtx h hh) (γ : EqualColor h)
    {u v₁ v₂ : EqualVert h} (h₁ : (equalM ctx γ).Adj u v₁) (h₂ : (equalM ctx γ).Adj u v₂) :
    v₁ = v₂ := by
  cases γ with
  | p q t =>
    by_cases hu : u ∈ leafFinset h q ∪ leafFinset h (q + 1) ∪ {.ctr (q + 2), .x}
    · obtain ⟨w, _, hw⟩ := ctx.Mp_reg q t u hu
      exact (hw v₁ h₁).trans (hw v₂ h₂).symm
    · exact absurd h₁ (ctx.Mp_out q t u hu v₁)
  | s q t => exact graphOfInvol_match _ _ h₁ h₂
  | o r => exact graphOfInvol_match _ _ h₁ h₂

private lemma equalM_adj_x {h : ℕ} {hh : 1 ≤ h} (ctx : EqualCtx h hh)
    {γ : EqualColor h} {v : EqualVert h} (hadj : (equalM ctx γ).Adj .x v) :
    ∃ q t, γ = .p q t := by
  cases γ with
  | p q t => exact ⟨q, t, rfl⟩
  | s q t =>
    rw [equalM, graphOfInvol_adj] at hadj
    exfalso
    dsimp only [equalSInvol] at hadj
    split_ifs at hadj <;> exact hadj.1 hadj.2
  | o r =>
    rw [equalM, graphOfInvol_adj] at hadj
    exfalso
    dsimp only [equalOInvol] at hadj
    split_ifs at hadj <;> exact hadj.1 hadj.2

private lemma equalM_adj_leaf_leaf {h : ℕ} {hh : 1 ≤ h} (ctx : EqualCtx h hh)
    {γ : EqualColor h} {q₁ q₂ : Fin 3} {i j : Fin (2 * h)}
    (hadj : (equalM ctx γ).Adj (.leaf q₁ i) (.leaf q₂ j)) :
    (q₁ = q₂ → ∃ t, γ = .s q₁ t ∧ ctx.mate t i = j) ∧
    (q₁ ≠ q₂ → (q₂ = q₁ + 1 → ∃ t, γ = .p q₁ t) ∧ (q₁ = q₂ + 1 → ∃ t, γ = .p q₂ t)) := by
  cases γ with
  | p q' t' =>
    have hp := (switchedPGraph_adj_leaf_leaf ctx.hX_disj ctx.hX_union).mp (ctx.Mp_le q' t' hadj)
    refine ⟨fun hq ↦ by
        subst hq
        rcases hp with ⟨rfl, hb⟩ | ⟨rfl, ha⟩
        · exact absurd hb.symm (fin3_add_one_ne_self _)
        · exact absurd ha.symm (fin3_add_one_ne_self _),
      fun _ ↦ ⟨fun h21 ↦ ?_, fun h12 ↦ ?_⟩⟩
    · rcases hp with ⟨rfl, _⟩ | ⟨hq2, hq1⟩
      · exact ⟨t', rfl⟩
      · exact False.elim (fin3_not_swap (h21.symm.trans hq2) hq1.symm)
    · rcases hp with ⟨hq1, hq2⟩ | ⟨rfl, _⟩
      · exact False.elim (fin3_not_swap (h12.symm.trans hq1) hq2.symm)
      · exact ⟨t', rfl⟩
  | s q' t' =>
    rw [equalM, graphOfInvol_adj] at hadj
    rcases hadj with ⟨hne, heq⟩
    have hs : q' = q₁ ∧ q₁ = q₂ ∧ ctx.mate t' i = j := by
      by_cases ht : t' ∈ ctx.P
      · by_cases hsp : q' = 2 ∧ t' = ctx.γStar
        · rcases hsp with ⟨rfl, rfl⟩
          rw [equalSInvol_star ctx ht] at heq
          by_cases hq : q₁ = 2
          · simp only [hq, ↓reduceIte] at heq
            obtain ⟨hq2, hj⟩ := EqualVert.leaf.inj heq
            exact ⟨hq.symm, hq.trans hq2, hj⟩
          · simp only [hq, ↓reduceIte] at heq
            exact absurd heq hne
        · rw [equalSInvol_mem ctx ht hsp] at heq
          by_cases hq : q₁ = q'
          · simp only [hq, ↓reduceIte] at heq
            obtain ⟨hq2, hj⟩ := EqualVert.leaf.inj heq
            exact ⟨hq.symm, hq.trans hq2, hj⟩
          · by_cases h1 : q₁ = q' + 1 ∧ i = ctx.x₀ t' ht
            · have hne1 : q' + 1 ≠ q' := fin3_add_one_ne_self q'
              simp only [h1.1, h1.2, hne1, and_self, ↓reduceIte] at heq
              cases heq
            · by_cases h2 : q₁ = q' + 2 ∧ i = ctx.x₁ t' ht
              · have hne2 : q' + 2 ≠ q' := fin3_add_two_ne_self q'
                have hne21 : q' + 2 ≠ q' + 1 := (fin3_add_one_ne_add_two q').symm
                simp only [h2.1, h2.2, hne2, hne21, false_and, and_self, ↓reduceIte] at heq
                cases heq
              · simp only [hq, h1, h2, ↓reduceIte] at heq
                exact absurd heq hne
      · rw [equalSInvol_notMem ctx q' ht] at heq
        by_cases hq : q₁ = q'
        · simp only [hq, ↓reduceIte] at heq
          by_cases h0 : i = ctx.u₀ t'
          · simp only [h0, ↓reduceIte] at heq; cases heq
          · by_cases h1 : i = ctx.u₁ t'
            · have h10 : ctx.u₁ t' ≠ ctx.u₀ t' := (ctx.u₀_ne_u₁ ht ht).symm
              simp only [h1, h10, ↓reduceIte] at heq
              cases heq
            · simp only [h0, h1, ↓reduceIte] at heq
              obtain ⟨hq2, hj⟩ := EqualVert.leaf.inj heq
              exact ⟨hq.symm, hq.trans hq2, hj⟩
        · simp only [hq, ↓reduceIte] at heq
          exact absurd heq hne
    rcases hs with ⟨rfl, rfl, hm⟩
    exact ⟨fun _ ↦ ⟨t', rfl, hm⟩, fun hne' ↦ absurd rfl hne'⟩
  | o r =>
    exfalso
    rw [equalM, graphOfInvol_adj] at hadj
    rcases hadj with ⟨hne, heq⟩
    by_cases hr : r = 0
    · by_cases hqi : q₁ = 0 ∧ i = ctx.uStar
      · simp only [equalOInvol, hr, ↓reduceIte, equalO0Invol, hqi, and_self] at heq
        cases heq
      · simp only [equalOInvol, hr, ↓reduceIte, equalO0Invol, hqi] at heq
        exact hne heq
    · by_cases hqi : q₁ = 1 ∧ i = ctx.vStar
      · simp only [equalOInvol, hr, ↓reduceIte, equalO1Invol, hqi, and_self] at heq
        cases heq
      · simp only [equalOInvol, hr, ↓reduceIte, equalO1Invol, hqi] at heq
        exact hne heq

private lemma equalM_adj_ctr_ctr {h : ℕ} {hh : 1 ≤ h} (ctx : EqualCtx h hh)
    {γ : EqualColor h} {r₁ r₂ : Fin 3} (hadj : (equalM ctx γ).Adj (.ctr r₁) (.ctr r₂)) :
    ((r₁ = 0 ∧ r₂ = 1) ∨ (r₁ = 1 ∧ r₂ = 0) → γ = .s 2 ctx.γStar) ∧
    ((r₁ = 1 ∧ r₂ = 2) ∨ (r₁ = 2 ∧ r₂ = 1) → γ = .o 0) ∧
    ((r₁ = 0 ∧ r₂ = 2) ∨ (r₁ = 2 ∧ r₂ = 0) → γ = .o 1) := by
  cases γ with
  | p q' t' =>
    exact absurd (ctx.Mp_le q' t' hadj) (switchedPGraph_not_adj_ctr_ctr ctx.hX_disj ctx.hX_union)
  | s q' t' =>
    rw [equalM, graphOfInvol_adj] at hadj
    rcases hadj with ⟨hne, heq⟩
    have hsp : q' = 2 ∧ t' = ctx.γStar ∧ ((r₁ = 0 ∧ r₂ = 1) ∨ (r₁ = 1 ∧ r₂ = 0)) := by
      by_cases ht : t' ∈ ctx.P
      · by_cases h0 : q' = 2 ∧ t' = ctx.γStar
        · rcases h0 with ⟨rfl, rfl⟩
          rw [equalSInvol_star ctx ht] at heq
          fin_cases r₁
          · exact ⟨rfl, rfl, Or.inl ⟨rfl, (EqualVert.ctr.inj heq).symm⟩⟩
          · exact ⟨rfl, rfl, Or.inr ⟨rfl, (EqualVert.ctr.inj heq).symm⟩⟩
          · exact absurd heq hne
        · rw [equalSInvol_mem ctx ht h0] at heq
          dsimp only at heq
          split_ifs at heq; exact absurd heq hne
      · rw [equalSInvol_notMem ctx q' ht] at heq
        dsimp only at heq
        split_ifs at heq; exact absurd heq hne
    rcases hsp with ⟨rfl, rfl, hpair⟩
    refine ⟨fun _ ↦ rfl, fun h12 ↦ ?_, fun h02 ↦ ?_⟩ <;>
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      exact absurd (by assumption) (by decide)
  | o r =>
    rw [equalM, graphOfInvol_adj] at hadj
    rcases hadj with ⟨hne, heq⟩
    dsimp only [equalOInvol] at heq
    split_ifs at heq with hr
    · subst hr
      fin_cases r₁ <;> dsimp only [equalO0Invol] at heq
      · cases heq
      · have : r₂ = 2 := (EqualVert.ctr.inj heq).symm
        subst this
        exact ⟨fun h' ↦ absurd h' (by decide), fun _ ↦ rfl, fun h' ↦ absurd h' (by decide)⟩
      · have : r₂ = 1 := (EqualVert.ctr.inj heq).symm
        subst this
        exact ⟨fun h' ↦ absurd h' (by decide), fun _ ↦ rfl, fun h' ↦ absurd h' (by decide)⟩
    · have hr1 : r = 1 := by fin_cases r <;> first | exact absurd rfl hr | rfl
      subst hr1
      fin_cases r₁ <;> dsimp only [equalO1Invol] at heq
      · have : r₂ = 2 := (EqualVert.ctr.inj heq).symm
        subst this
        exact ⟨fun h' ↦ absurd h' (by decide), fun h' ↦ absurd h' (by decide), fun _ ↦ rfl⟩
      · cases heq
      · have : r₂ = 0 := (EqualVert.ctr.inj heq).symm
        subst this
        exact ⟨fun h' ↦ absurd h' (by decide), fun h' ↦ absurd h' (by decide), fun _ ↦ rfl⟩

private lemma equalM_adj_ctr_leaf_same {h : ℕ} {hh : 1 ≤ h} (ctx : EqualCtx h hh)
    {γ : EqualColor h} {q : Fin 3} {i : Fin (2 * h)}
    (hadj : (equalM ctx γ).Adj (.ctr q) (.leaf q i)) :
    (∀ hi : i ∈ ctx.X₀,
      (q = 0 ∧ i = ctx.uStar → γ = .o 0) ∧
      (¬ (q = 0 ∧ i = ctx.uStar) → γ = .s (q + 2) (ctx.tOfP₀ i hi))) ∧
    (∀ hi : i ∈ ctx.X₁,
      (q = 1 ∧ i = ctx.vStar → γ = .o 1) ∧
      (¬ (q = 1 ∧ i = ctx.vStar) → γ = .s (q + 1) (ctx.tOfP₁ i hi))) := by
  cases γ with
  | p q' t' =>
    exfalso
    rcases ((switchedPGraph_adj_ctr_leaf ctx.hX_disj ctx.hX_union).mp
      (ctx.Mp_le q' t' hadj)) with ⟨hq2, ⟨hq0, _⟩ | ⟨hq1, _⟩⟩
    · exact fin3_add_two_ne_self q' (hq2.symm.trans hq0)
    · exact (fin3_add_one_ne_add_two q').symm (hq2.symm.trans hq1)
  | s q' t' =>
    rw [equalM, graphOfInvol_adj] at hadj
    rcases hadj with ⟨_, heq⟩
    by_cases ht : t' ∈ ctx.P
    · by_cases hsp : q' = 2 ∧ t' = ctx.γStar
      · rcases hsp with ⟨rfl, rfl⟩
        rw [equalSInvol_star ctx ht] at heq
        fin_cases q <;> cases heq
      · rw [equalSInvol_mem ctx ht hsp] at heq
        by_cases hr1 : q = q' + 1
        · simp only [hr1, ↓reduceIte] at heq
          obtain ⟨_, hi⟩ := EqualVert.leaf.inj heq
          have hq'eq : q' = q + 2 := fin3_eq_add_two_of_add_one hr1.symm
          subst hq'eq
          have hnot0 : ¬ (q = 0 ∧ i = ctx.uStar) := by
            rintro ⟨rfl, rfl⟩
            exact hsp ⟨rfl, (ctx.x₀_eq_uStar_iff ht).mp hi⟩
          have ht' : t' = ctx.tOfP₀ i (hi ▸ ctx.x₀_mem ht) := by
            subst hi; exact (ctx.tOfP₀_x₀ ht).symm
          refine ⟨fun _ ↦ ⟨fun h0 ↦ absurd h0 hnot0, fun _ ↦ congrArg (EqualColor.s _) ht'⟩,
            fun hi1 ↦ absurd (hi ▸ ctx.x₀_mem ht) (ctx.not_mem_X₀_of_mem_X₁ hi1)⟩
        · by_cases hr2 : q = q' + 2
          · have h21 : q' + 2 ≠ q' + 1 := (fin3_add_one_ne_add_two q').symm
            simp only [hr2, h21, ↓reduceIte] at heq
            obtain ⟨_, hi⟩ := EqualVert.leaf.inj heq
            have hq'eq : q' = q + 1 := fin3_eq_add_one_of_add_two hr2.symm
            subst hq'eq
            have hnot1 : ¬ (q = 1 ∧ i = ctx.vStar) := by
              rintro ⟨rfl, rfl⟩
              exact hsp ⟨rfl, (ctx.x₁_eq_vStar_iff ht).mp hi⟩
            have ht' : t' = ctx.tOfP₁ i (hi ▸ ctx.x₁_mem ht) := by
              subst hi; exact (ctx.tOfP₁_x₁ ht).symm
            refine ⟨fun hi0 ↦ absurd (hi ▸ ctx.x₁_mem ht) (ctx.not_mem_X₁_of_mem_X₀ hi0),
              fun _ ↦ ⟨fun h1 ↦ absurd h1 hnot1, fun _ ↦ congrArg (EqualColor.s _) ht'⟩⟩
          · simp only [hr1, hr2, ↓reduceIte] at heq
            cases heq
    · rw [equalSInvol_notMem ctx q' ht] at heq
      by_cases hr2 : q = q' + 2
      · simp only [hr2, ↓reduceIte] at heq
        obtain ⟨hq', _⟩ := EqualVert.leaf.inj heq
        exact absurd hq'.symm (fin3_add_two_ne_self q')
      · by_cases hr1 : q = q' + 1
        · have h12 : q' + 1 ≠ q' + 2 := fin3_add_one_ne_add_two q'
          simp only [hr1, h12, ↓reduceIte] at heq
          obtain ⟨hq', _⟩ := EqualVert.leaf.inj heq
          exact absurd hq'.symm (fin3_add_one_ne_self q')
        · simp only [hr2, hr1, ↓reduceIte] at heq
          cases heq
  | o r =>
    rw [equalM, graphOfInvol_adj] at hadj
    rcases hadj with ⟨_, heq⟩
    dsimp only [equalOInvol] at heq
    split_ifs at heq with hr
    · subst hr
      fin_cases q <;> dsimp only [equalO0Invol] at heq
      · obtain ⟨_, hi⟩ := EqualVert.leaf.inj heq
        subst hi
        refine ⟨fun _ ↦ ⟨fun _ ↦ rfl, fun h0 ↦ absurd ⟨rfl, rfl⟩ h0⟩,
          fun hi1 ↦ absurd ctx.uStar_mem (ctx.not_mem_X₀_of_mem_X₁ hi1)⟩
      · cases heq
      · cases heq
    · have hr1 : r = 1 := by fin_cases r <;> first | exact absurd rfl hr | rfl
      subst hr1
      fin_cases q <;> dsimp only [equalO1Invol] at heq
      · cases heq
      · obtain ⟨_, hi⟩ := EqualVert.leaf.inj heq
        subst hi
        refine ⟨fun hi0 ↦ absurd ctx.vStar_mem (ctx.not_mem_X₁_of_mem_X₀ hi0),
          fun _ ↦ ⟨fun _ ↦ rfl, fun h1 ↦ absurd ⟨rfl, rfl⟩ h1⟩⟩
      · cases heq

private lemma equalM_adj_ctr_leaf_ne {h : ℕ} {hh : 1 ≤ h} (ctx : EqualCtx h hh)
    {γ : EqualColor h} {r q : Fin 3} {i : Fin (2 * h)} (hne : r ≠ q)
    (hadj : (equalM ctx γ).Adj (.ctr r) (.leaf q i)) :
    (r = q + 2 → (i ∈ ctx.X₀ → γ = .s q (ctx.tOf₀ i)) ∧
      (i ∈ ctx.X₁ → ∃ t, γ = .p q t)) ∧
    (r = q + 1 → (i ∈ ctx.X₀ → ∃ t, γ = .p (q + 2) t) ∧
      (i ∈ ctx.X₁ → γ = .s q (ctx.tOf₁ i))) := by
  cases γ with
  | p q' t' =>
    rcases ((switchedPGraph_adj_ctr_leaf ctx.hX_disj ctx.hX_union).mp
      (ctx.Mp_le q' t' hadj)) with ⟨hr, ⟨hq0, hi1⟩ | ⟨hq1, hi0⟩⟩
    · rcases hq0 with rfl
      refine ⟨fun _ ↦ ⟨fun hi0 ↦ absurd hi0 (ctx.not_mem_X₀_of_mem_X₁ hi1),
        fun _ ↦ ⟨t', rfl⟩⟩, fun hr1 ↦ absurd (hr1.symm.trans hr) (fin3_add_one_ne_add_two q)⟩
    · have hq'2 : q' = q + 2 := fin3_eq_add_two_of_add_one hq1.symm
      rcases hq'2 with rfl
      have hr2 : r = q + 1 := hr.trans (by fin_cases q <;> rfl)
      refine ⟨fun hr2' ↦ absurd (hr2'.symm.trans hr2) (fin3_add_one_ne_add_two q).symm,
        fun _ ↦ ⟨fun _ ↦ ⟨t', rfl⟩, fun hi1 ↦ absurd hi1 (ctx.not_mem_X₁_of_mem_X₀ hi0)⟩⟩
  | s q' t' =>
    rw [equalM, graphOfInvol_adj] at hadj
    rcases hadj with ⟨_, heq⟩
    by_cases ht : t' ∈ ctx.P
    · by_cases hsp : q' = 2 ∧ t' = ctx.γStar
      · rcases hsp with ⟨rfl, rfl⟩
        rw [equalSInvol_star ctx ht] at heq
        fin_cases r <;> cases heq
      · rw [equalSInvol_mem ctx ht hsp] at heq
        by_cases hr1 : r = q' + 1
        · simp only [hr1, ↓reduceIte] at heq
          obtain ⟨hreq, _⟩ := EqualVert.leaf.inj heq
          exact absurd (hr1.trans hreq) hne
        · by_cases hr2 : r = q' + 2
          · have h21 : q' + 2 ≠ q' + 1 := (fin3_add_one_ne_add_two q').symm
            simp only [hr2, h21, ↓reduceIte] at heq
            obtain ⟨hreq, _⟩ := EqualVert.leaf.inj heq
            exact absurd (hr2.trans hreq) hne
          · simp only [hr1, hr2, ↓reduceIte] at heq
            cases heq
    · rw [equalSInvol_notMem ctx q' ht] at heq
      by_cases hr2 : r = q' + 2
      · simp only [hr2, ↓reduceIte] at heq
        obtain ⟨rfl, rfl⟩ := EqualVert.leaf.inj heq
        have ht' : t' = ctx.tOf₀ (ctx.u₀ t') := (ctx.tOf₀_u₀ ht).symm
        refine ⟨fun _ ↦ ⟨fun _ ↦ congrArg (EqualColor.s q') ht',
          fun hi1 ↦ absurd (ctx.u₀_mem ht) (ctx.not_mem_X₀_of_mem_X₁ hi1)⟩,
          fun hr1'' ↦ absurd (hr1''.symm.trans hr2) (fin3_add_one_ne_add_two q')⟩
      · by_cases hr1 : r = q' + 1
        · have h12 : q' + 1 ≠ q' + 2 := fin3_add_one_ne_add_two q'
          simp only [hr1, h12, ↓reduceIte] at heq
          obtain ⟨rfl, rfl⟩ := EqualVert.leaf.inj heq
          have ht' : t' = ctx.tOf₁ (ctx.u₁ t') := (ctx.tOf₁_u₁ ht).symm
          refine ⟨fun hr2'' ↦ absurd (hr2''.symm.trans hr1) (fin3_add_one_ne_add_two q').symm,
            fun _ ↦ ⟨fun hi0 ↦ absurd (ctx.u₁_mem ht) (ctx.not_mem_X₁_of_mem_X₀ hi0),
              fun _ ↦ congrArg (EqualColor.s q') ht'⟩⟩
        · simp only [hr2, hr1, ↓reduceIte] at heq
          cases heq
  | o r' =>
    exfalso
    rw [equalM, graphOfInvol_adj] at hadj
    rcases hadj with ⟨_, heq⟩
    by_cases hr : r' = 0
    · simp only [equalOInvol, hr, ↓reduceIte] at heq
      fin_cases r <;> dsimp only [equalO0Invol] at heq
      · exact absurd (EqualVert.leaf.inj heq).1.symm (by simpa using hne.symm)
      · cases heq
      · cases heq
    · simp only [equalOInvol, hr, ↓reduceIte] at heq
      fin_cases r <;> dsimp only [equalO1Invol] at heq
      · cases heq
      · exact absurd (EqualVert.leaf.inj heq).1.symm (by simpa using hne.symm)
      · cases heq

/-- Distinct colors in `EqualColor h` have edge-disjoint matchings. -/
theorem equalM_disj {h : ℕ} {hh : 1 ≤ h} (ctx : EqualCtx h hh)
    (γ₁ γ₂ : EqualColor h) (u v : EqualVert h)
    (h₁ : (equalM ctx γ₁).Adj u v) (h₂ : (equalM ctx γ₂).Adj u v) : γ₁ = γ₂ := by
  have hp_eq : ∀ {q₁ q₂ t₁ t₂}, (equalM ctx (.p q₁ t₁)).Adj u v →
      (equalM ctx (.p q₂ t₂)).Adj u v → EqualColor.p q₁ t₁ = .p q₂ t₂ := by
    intro q₁ q₂ t₁ t₂ hp1 hp2
    have hq : q₁ = q₂ := by
      by_contra hne
      exact switchedPGraph_disj ctx.hX_disj ctx.hX_union hne
        (ctx.Mp_le q₁ t₁ hp1) (ctx.Mp_le q₂ t₂ hp2)
    subst hq
    have ht : t₁ = t₂ := by
      by_contra hne
      have hinf : (ctx.Mp q₁ t₁ ⊓ ctx.Mp q₁ t₂).Adj u v := ⟨hp1, hp2⟩
      rw [disjoint_iff.mp (ctx.Mp_disj q₁ hne)] at hinf
      exact hinf
    subst ht
    rfl
  cases u with
  | x =>
    obtain ⟨q₁, t₁, rfl⟩ := equalM_adj_x ctx h₁
    obtain ⟨q₂, t₂, rfl⟩ := equalM_adj_x ctx h₂
    exact hp_eq h₁ h₂
  | ctr r₁ =>
    cases v with
    | x =>
      obtain ⟨q₁, t₁, rfl⟩ := equalM_adj_x ctx h₁.symm
      obtain ⟨q₂, t₂, rfl⟩ := equalM_adj_x ctx h₂.symm
      exact hp_eq h₁ h₂
    | ctr r₂ =>
      have hne : r₁ ≠ r₂ := fun heq ↦ h₁.ne (congrArg EqualVert.ctr heq)
      have c1 := equalM_adj_ctr_ctr ctx h₁
      have c2 := equalM_adj_ctr_ctr ctx h₂
      fin_cases r₁ <;> fin_cases r₂
      · exact absurd rfl hne
      · exact (c1.1 (Or.inl ⟨rfl, rfl⟩)).trans (c2.1 (Or.inl ⟨rfl, rfl⟩)).symm
      · exact (c1.2.2 (Or.inl ⟨rfl, rfl⟩)).trans (c2.2.2 (Or.inl ⟨rfl, rfl⟩)).symm
      · exact (c1.1 (Or.inr ⟨rfl, rfl⟩)).trans (c2.1 (Or.inr ⟨rfl, rfl⟩)).symm
      · exact absurd rfl hne
      · exact (c1.2.1 (Or.inl ⟨rfl, rfl⟩)).trans (c2.2.1 (Or.inl ⟨rfl, rfl⟩)).symm
      · exact (c1.2.2 (Or.inr ⟨rfl, rfl⟩)).trans (c2.2.2 (Or.inr ⟨rfl, rfl⟩)).symm
      · exact (c1.2.1 (Or.inr ⟨rfl, rfl⟩)).trans (c2.2.1 (Or.inr ⟨rfl, rfl⟩)).symm
      · exact absurd rfl hne
    | leaf q i =>
      by_cases hrq : r₁ = q
      · subst hrq
        have c1 := equalM_adj_ctr_leaf_same ctx h₁
        have c2 := equalM_adj_ctr_leaf_same ctx h₂
        rcases ctx.mem_X₀_or_X₁ i with hi | hi
        · by_cases hsp : r₁ = 0 ∧ i = ctx.uStar
          · exact ((c1.1 hi).1 hsp).trans ((c2.1 hi).1 hsp).symm
          · exact ((c1.1 hi).2 hsp).trans ((c2.1 hi).2 hsp).symm
        · by_cases hsp : r₁ = 1 ∧ i = ctx.vStar
          · exact ((c1.2 hi).1 hsp).trans ((c2.2 hi).1 hsp).symm
          · exact ((c1.2 hi).2 hsp).trans ((c2.2 hi).2 hsp).symm
      · have c1 := equalM_adj_ctr_leaf_ne ctx hrq h₁
        have c2 := equalM_adj_ctr_leaf_ne ctx hrq h₂
        rcases fin3_cases_rel r₁ q with rfl | rfl | rfl
        · exact absurd rfl hrq
        · rcases ctx.mem_X₀_or_X₁ i with hi | hi
          · obtain ⟨t₁, rfl⟩ := (c1.2 rfl).1 hi
            obtain ⟨t₂, rfl⟩ := (c2.2 rfl).1 hi
            exact hp_eq h₁ h₂
          · exact ((c1.2 rfl).2 hi).trans ((c2.2 rfl).2 hi).symm
        · rcases ctx.mem_X₀_or_X₁ i with hi | hi
          · exact ((c1.1 rfl).1 hi).trans ((c2.1 rfl).1 hi).symm
          · obtain ⟨t₁, rfl⟩ := (c1.1 rfl).2 hi
            obtain ⟨t₂, rfl⟩ := (c2.1 rfl).2 hi
            exact hp_eq h₁ h₂
  | leaf q₁ i =>
    cases v with
    | x =>
      obtain ⟨q₁', t₁, rfl⟩ := equalM_adj_x ctx h₁.symm
      obtain ⟨q₂', t₂, rfl⟩ := equalM_adj_x ctx h₂.symm
      exact hp_eq h₁ h₂
    | ctr r =>
      by_cases hrq : r = q₁
      · subst hrq
        have c1 := equalM_adj_ctr_leaf_same ctx h₁.symm
        have c2 := equalM_adj_ctr_leaf_same ctx h₂.symm
        rcases ctx.mem_X₀_or_X₁ i with hi | hi
        · by_cases hsp : r = 0 ∧ i = ctx.uStar
          · exact ((c1.1 hi).1 hsp).trans ((c2.1 hi).1 hsp).symm
          · exact ((c1.1 hi).2 hsp).trans ((c2.1 hi).2 hsp).symm
        · by_cases hsp : r = 1 ∧ i = ctx.vStar
          · exact ((c1.2 hi).1 hsp).trans ((c2.2 hi).1 hsp).symm
          · exact ((c1.2 hi).2 hsp).trans ((c2.2 hi).2 hsp).symm
      · have c1 := equalM_adj_ctr_leaf_ne ctx hrq h₁.symm
        have c2 := equalM_adj_ctr_leaf_ne ctx hrq h₂.symm
        rcases fin3_cases_rel r q₁ with rfl | rfl | rfl
        · exact absurd rfl hrq
        · rcases ctx.mem_X₀_or_X₁ i with hi | hi
          · obtain ⟨t₁, rfl⟩ := (c1.2 rfl).1 hi
            obtain ⟨t₂, rfl⟩ := (c2.2 rfl).1 hi
            exact hp_eq h₁ h₂
          · exact ((c1.2 rfl).2 hi).trans ((c2.2 rfl).2 hi).symm
        · rcases ctx.mem_X₀_or_X₁ i with hi | hi
          · exact ((c1.1 rfl).1 hi).trans ((c2.1 rfl).1 hi).symm
          · obtain ⟨t₁, rfl⟩ := (c1.1 rfl).2 hi
            obtain ⟨t₂, rfl⟩ := (c2.1 rfl).2 hi
            exact hp_eq h₁ h₂
    | leaf q₂ j =>
      have c1 := equalM_adj_leaf_leaf ctx h₁
      have c2 := equalM_adj_leaf_leaf ctx h₂
      by_cases hqq : q₁ = q₂
      · subst hqq
        obtain ⟨t₁, rfl, hm1⟩ := c1.1 rfl
        obtain ⟨t₂, rfl, hm2⟩ := c2.1 rfl
        have hij : i ≠ j := fun heq ↦ h₁.ne (congrArg (EqualVert.leaf q₁) heq)
        rw [ctx.mate_disj t₁ t₂ i j hij hm1 hm2]
      · rcases fin3_cases_rel q₂ q₁ with h0 | h21 | h22
        · exact absurd h0.symm hqq
        · obtain ⟨t₁, rfl⟩ := (c1.2 hqq).1 h21
          obtain ⟨t₂, rfl⟩ := (c2.2 hqq).1 h21
          exact hp_eq h₁ h₂
        · have h12 : q₁ = q₂ + 1 := fin3_eq_add_one_of_add_two h22.symm
          obtain ⟨t₁, rfl⟩ := (c1.2 hqq).2 h12
          obtain ⟨t₂, rfl⟩ := (c2.2 hqq).2 h12
          exact hp_eq h₁ h₂

private lemma equalM_cov_p {h : ℕ} {hh : 1 ≤ h} (ctx : EqualCtx h hh)
    (q : Fin 3) {u v : EqualVert h} (hadj : (switchedPGraph ctx.X₁ q).Adj u v) :
    ∃ γ : EqualColor h, (equalM ctx γ).Adj u v := by
  obtain ⟨t, ht⟩ := SimpleGraph.iSup_adj.mp (ctx.Mp_sup q ▸ hadj)
  exact ⟨.p q t, ht⟩

private lemma equalM_cov_s_ctr_leaf_same {h : ℕ} {hh : 1 ≤ h} (ctx : EqualCtx h hh)
    (q : Fin 3) (i : Fin (2 * h)) :
    ∃ γ : EqualColor h, (equalM ctx γ).Adj (.ctr q) (.leaf q i) := by
  rcases ctx.mem_X₀_or_X₁ i with hi | hi
  · by_cases hsp : q = 0 ∧ i = ctx.uStar
    · rcases hsp with ⟨rfl, rfl⟩
      refine ⟨.o 0, graphOfInvol_adj.mpr ⟨by simp, rfl⟩⟩
    · have ht : ctx.tOfP₀ i hi ∈ ctx.P := ctx.tOfP₀_mem hi
      have hnotsp : ¬ (q + 2 = 2 ∧ ctx.tOfP₀ i hi = ctx.γStar) := by
        rintro ⟨hq2, ht'⟩
        have hq0 : q = 0 := by fin_cases q <;> first | rfl | cases hq2
        exact hsp ⟨hq0, (ctx.tOfP₀_eq_γStar_iff hi).mp ht'⟩
      refine ⟨.s (q + 2) (ctx.tOfP₀ i hi), graphOfInvol_adj.mpr ⟨by simp, ?_⟩⟩
      rw [equalSInvol_mem ctx ht hnotsp]
      have hq21 : (q + 2) + 1 = q := fin3_add_two_add_one q
      simp only [hq21, ↓reduceIte, ctx.x₀_tOfP₀ hi]
  · by_cases hsp : q = 1 ∧ i = ctx.vStar
    · rcases hsp with ⟨rfl, rfl⟩
      refine ⟨.o 1, graphOfInvol_adj.mpr ⟨by simp, rfl⟩⟩
    · have ht : ctx.tOfP₁ i hi ∈ ctx.P := ctx.tOfP₁_mem hi
      have hnotsp : ¬ (q + 1 = 2 ∧ ctx.tOfP₁ i hi = ctx.γStar) := by
        rintro ⟨hq1, ht'⟩
        have hq1' : q = 1 := by fin_cases q <;> first | rfl | cases hq1
        exact hsp ⟨hq1', (ctx.tOfP₁_eq_γStar_iff hi).mp ht'⟩
      refine ⟨.s (q + 1) (ctx.tOfP₁ i hi), graphOfInvol_adj.mpr ⟨by simp, ?_⟩⟩
      rw [equalSInvol_mem ctx ht hnotsp]
      have hq11 : q ≠ (q + 1) + 1 := by fin_cases q <;> decide
      have hq12 : (q + 1) + 2 = q := fin3_add_one_add_two q
      simp only [hq11, hq12, ↓reduceIte, ctx.x₁_tOfP₁ hi]

/-- The matchings `equalM ctx γ` cover every edge of `completeGraph (EqualVert h)`. -/
theorem equalM_cov {h : ℕ} {hh : 1 ≤ h} (ctx : EqualCtx h hh)
    (u v : EqualVert h) (huv : u ≠ v) :
    ∃ γ : EqualColor h, (equalM ctx γ).Adj u v := by
  cases u with
  | x =>
    cases v with
    | x => exact absurd rfl huv
    | ctr r =>
      have hr : r = (r + 1) + 2 := (fin3_add_one_add_two r).symm
      exact equalM_cov_p ctx (r + 1)
        ((switchedPGraph_adj_ctr_x ctx.hX_disj ctx.hX_union).mpr hr).symm
    | leaf q i =>
      rcases ctx.mem_X₀_or_X₁ i with hi | hi
      · exact equalM_cov_p ctx q
          ((switchedPGraph_adj_x_leaf ctx.hX_disj ctx.hX_union).mpr (Or.inl ⟨rfl, hi⟩))
      · have hq : q = (q + 2) + 1 := (fin3_add_two_add_one q).symm
        exact equalM_cov_p ctx (q + 2)
          ((switchedPGraph_adj_x_leaf ctx.hX_disj ctx.hX_union).mpr (Or.inr ⟨hq, hi⟩))
  | ctr r₁ =>
    cases v with
    | x =>
      have hr : r₁ = (r₁ + 1) + 2 := (fin3_add_one_add_two r₁).symm
      exact equalM_cov_p ctx (r₁ + 1)
        ((switchedPGraph_adj_ctr_x ctx.hX_disj ctx.hX_union).mpr hr)
    | ctr r₂ =>
      have hne : r₁ ≠ r₂ := fun heq ↦ huv (congrArg EqualVert.ctr heq)
      fin_cases r₁ <;> fin_cases r₂
      · exact absurd rfl hne
      · refine ⟨.s 2 ctx.γStar, graphOfInvol_adj.mpr ⟨huv, ?_⟩⟩
        rw [equalSInvol_star ctx ctx.γStar_mem]
        rfl
      · exact ⟨.o 1, graphOfInvol_adj.mpr ⟨huv, rfl⟩⟩
      · refine ⟨.s 2 ctx.γStar, graphOfInvol_adj.mpr ⟨huv, ?_⟩⟩
        rw [equalSInvol_star ctx ctx.γStar_mem]
        rfl
      · exact absurd rfl hne
      · exact ⟨.o 0, graphOfInvol_adj.mpr ⟨huv, rfl⟩⟩
      · exact ⟨.o 1, graphOfInvol_adj.mpr ⟨huv, rfl⟩⟩
      · exact ⟨.o 0, graphOfInvol_adj.mpr ⟨huv, rfl⟩⟩
      · exact absurd rfl hne
    | leaf q i =>
      rcases fin3_cases_rel r₁ q with rfl | rfl | rfl
      · exact equalM_cov_s_ctr_leaf_same ctx r₁ i
      · rcases ctx.mem_X₀_or_X₁ i with hi | hi
        · have hq : q = (q + 2) + 1 := (fin3_add_two_add_one q).symm
          have hr : q + 1 = (q + 2) + 2 := by fin_cases q <;> rfl
          exact equalM_cov_p ctx (q + 2)
            ((switchedPGraph_adj_ctr_leaf ctx.hX_disj ctx.hX_union).mpr
              ⟨hr, Or.inr ⟨hq, hi⟩⟩)
        · have ht : ctx.tOf₁ i ∉ ctx.P := ctx.tOf₁_notP hi
          refine ⟨.s q (ctx.tOf₁ i), graphOfInvol_adj.mpr ⟨huv, ?_⟩⟩
          rw [equalSInvol_notMem ctx q ht]
          have h12 : q + 1 ≠ q + 2 := fin3_add_one_ne_add_two q
          simp only [h12, ↓reduceIte, ctx.u₁_tOf₁ hi]
      · rcases ctx.mem_X₀_or_X₁ i with hi | hi
        · have ht : ctx.tOf₀ i ∉ ctx.P := ctx.tOf₀_notP hi
          refine ⟨.s q (ctx.tOf₀ i), graphOfInvol_adj.mpr ⟨huv, ?_⟩⟩
          rw [equalSInvol_notMem ctx q ht]
          simp only [↓reduceIte, ctx.u₀_tOf₀ hi]
        · exact equalM_cov_p ctx q
            ((switchedPGraph_adj_ctr_leaf ctx.hX_disj ctx.hX_union).mpr
              ⟨rfl, Or.inl ⟨rfl, hi⟩⟩)
  | leaf q₁ i =>
    cases v with
    | x =>
      rcases ctx.mem_X₀_or_X₁ i with hi | hi
      · exact equalM_cov_p ctx q₁
          ((switchedPGraph_adj_x_leaf ctx.hX_disj ctx.hX_union).mpr (Or.inl ⟨rfl, hi⟩)).symm
      · have hq : q₁ = (q₁ + 2) + 1 := (fin3_add_two_add_one q₁).symm
        exact equalM_cov_p ctx (q₁ + 2)
          ((switchedPGraph_adj_x_leaf ctx.hX_disj ctx.hX_union).mpr (Or.inr ⟨hq, hi⟩)).symm
    | ctr r =>
      rcases fin3_cases_rel r q₁ with rfl | rfl | rfl
      · obtain ⟨γ, hadj⟩ := equalM_cov_s_ctr_leaf_same ctx r i
        exact ⟨γ, hadj.symm⟩
      · rcases ctx.mem_X₀_or_X₁ i with hi | hi
        · have hq : q₁ = (q₁ + 2) + 1 := (fin3_add_two_add_one q₁).symm
          have hr : q₁ + 1 = (q₁ + 2) + 2 := by fin_cases q₁ <;> rfl
          exact equalM_cov_p ctx (q₁ + 2)
            ((switchedPGraph_adj_ctr_leaf ctx.hX_disj ctx.hX_union).mpr
              ⟨hr, Or.inr ⟨hq, hi⟩⟩).symm
        · have ht : ctx.tOf₁ i ∉ ctx.P := ctx.tOf₁_notP hi
          refine ⟨.s q₁ (ctx.tOf₁ i), (graphOfInvol_adj.mpr ⟨huv.symm, ?_⟩).symm⟩
          rw [equalSInvol_notMem ctx q₁ ht]
          have h12 : q₁ + 1 ≠ q₁ + 2 := fin3_add_one_ne_add_two q₁
          simp only [h12, ↓reduceIte, ctx.u₁_tOf₁ hi]
      · rcases ctx.mem_X₀_or_X₁ i with hi | hi
        · have ht : ctx.tOf₀ i ∉ ctx.P := ctx.tOf₀_notP hi
          refine ⟨.s q₁ (ctx.tOf₀ i), (graphOfInvol_adj.mpr ⟨huv.symm, ?_⟩).symm⟩
          rw [equalSInvol_notMem ctx q₁ ht]
          simp only [↓reduceIte, ctx.u₀_tOf₀ hi]
        · exact equalM_cov_p ctx q₁
            ((switchedPGraph_adj_ctr_leaf ctx.hX_disj ctx.hX_union).mpr
              ⟨rfl, Or.inl ⟨rfl, hi⟩⟩).symm
    | leaf q₂ j =>
      by_cases hqq : q₁ = q₂
      · subst hqq
        have hij : i ≠ j := fun heq ↦ huv (congrArg (EqualVert.leaf q₁) heq)
        obtain ⟨t, hmate⟩ := ctx.mate_cov i j hij
        refine ⟨.s q₁ t, graphOfInvol_adj.mpr ⟨huv, ?_⟩⟩
        by_cases ht : t ∈ ctx.P
        · by_cases hsp : q₁ = 2 ∧ t = ctx.γStar
          · rcases hsp with ⟨rfl, rfl⟩
            rw [equalSInvol_star ctx ht]
            simp [hmate]
          · rw [equalSInvol_mem ctx ht hsp]
            simp [hmate]
        · have hni0 : i ≠ ctx.u₀ t := fun heq ↦ by
            have hm := (ctx.mate_miss_iff ht (ctx.u₀ t)).mpr (Or.inl rfl)
            exact hij (by rw [← hmate, heq, hm])
          have hni1 : i ≠ ctx.u₁ t := fun heq ↦ by
            have hm := (ctx.mate_miss_iff ht (ctx.u₁ t)).mpr (Or.inr rfl)
            exact hij (by rw [← hmate, heq, hm])
          rw [equalSInvol_notMem ctx q₁ ht]
          simp [hni0, hni1, hmate]
      · rcases fin3_cases_rel q₂ q₁ with h0 | rfl | h2
        · exact absurd h0.symm hqq
        · exact equalM_cov_p ctx q₁
            ((switchedPGraph_adj_leaf_leaf ctx.hX_disj ctx.hX_union).mpr (Or.inl ⟨rfl, rfl⟩))
        · have hq1 : q₁ = q₂ + 1 := fin3_eq_add_one_of_add_two h2.symm
          exact equalM_cov_p ctx q₂
            ((switchedPGraph_adj_leaf_leaf ctx.hX_disj ctx.hX_union).mpr (Or.inr ⟨rfl, hq1⟩))

/-- `ctr q` has no incident edges in `equalM ctx (.p r t)` when `r = q` or `r = q + 2`. -/
theorem equalM_p_not_adj_ctr {h : ℕ} {hh : 1 ≤ h} (ctx : EqualCtx h hh)
    {q r : Fin 3} (hr : r = q ∨ r = q + 2) (t : Fin (2 * h + 1)) (w : EqualVert h) :
    ¬ (equalM ctx (.p r t)).Adj (.ctr q) w := by
  have hnot : EqualVert.ctr q ∉ leafFinset h r ∪ leafFinset h (r + 1) ∪ {.ctr (r + 2), .x} := by
    intro hmem
    simp only [Finset.mem_union, mem_leafFinset, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with (⟨_, h'⟩ | ⟨_, h'⟩) | (h' | h')
    · cases h'
    · cases h'
    · have hq := EqualVert.ctr.inj h'
      rcases hr with rfl | rfl
      · exact (fin3_add_two_ne_self r).symm hq
      · fin_cases q <;> cases hq
    · cases h'
  exact ctx.Mp_out r t (.ctr q) hnot w

/-- `ctr q` has no incident edges in `equalM ctx (.s q t)`. -/
theorem equalM_s_not_adj_ctr_self {h : ℕ} {hh : 1 ≤ h} (ctx : EqualCtx h hh)
    (q : Fin 3) (t : Fin (2 * h)) (w : EqualVert h) :
    ¬ (equalM ctx (.s q t)).Adj (.ctr q) w := by
  intro hadj
  rw [equalM, graphOfInvol_adj] at hadj
  rcases hadj with ⟨hne, heq⟩
  by_cases ht : t ∈ ctx.P
  · by_cases hsp : q = 2 ∧ t = ctx.γStar
    · rcases hsp with ⟨rfl, rfl⟩
      rw [equalSInvol_star ctx ht] at heq
      exact hne heq
    · rw [equalSInvol_mem ctx ht hsp] at heq
      have hne1 : q ≠ q + 1 := (fin3_add_one_ne_self q).symm
      have hne2 : q ≠ q + 2 := (fin3_add_two_ne_self q).symm
      simp only [hne1, hne2, ↓reduceIte] at heq
      exact hne heq
  · rw [equalSInvol_notMem ctx q ht] at heq
    have hne2 : q ≠ q + 2 := (fin3_add_two_ne_self q).symm
    have hne1 : q ≠ q + 1 := (fin3_add_one_ne_self q).symm
    simp only [hne2, hne1, ↓reduceIte] at heq
    exact hne heq

/-- Every leaf `leaf q i` hits every color `p q t`. -/
theorem equalM_p_exists_adj_leaf_left {h : ℕ} {hh : 1 ≤ h} (ctx : EqualCtx h hh)
    (q : Fin 3) (t : Fin (2 * h + 1)) (i : Fin (2 * h)) :
    ∃ w : EqualVert h, (equalM ctx (.p q t)).Adj (.leaf q i) w := by
  have hmem : EqualVert.leaf q i ∈ leafFinset h q ∪ leafFinset h (q + 1) ∪ {.ctr (q + 2), .x} :=
    Finset.mem_union_left _ (Finset.mem_union_left _ (mem_leafFinset.mpr ⟨i, rfl⟩))
  obtain ⟨w, hw, _⟩ := ctx.Mp_reg q t (.leaf q i) hmem
  exact ⟨w, hw⟩

/-- Every leaf `leaf (q + 1) i` hits every color `p q t`. -/
theorem equalM_p_exists_adj_leaf_right {h : ℕ} {hh : 1 ≤ h} (ctx : EqualCtx h hh)
    (q : Fin 3) (t : Fin (2 * h + 1)) (i : Fin (2 * h)) :
    ∃ w : EqualVert h, (equalM ctx (.p q t)).Adj (.leaf (q + 1) i) w := by
  have hmem :
      EqualVert.leaf (q + 1) i ∈ leafFinset h q ∪ leafFinset h (q + 1) ∪ {.ctr (q + 2), .x} :=
    Finset.mem_union_left _ (Finset.mem_union_right _ (mem_leafFinset.mpr ⟨i, rfl⟩))
  obtain ⟨w, hw, _⟩ := ctx.Mp_reg q t (.leaf (q + 1) i) hmem
  exact ⟨w, hw⟩

/-- Every leaf `leaf q i` hits every color `s q t`. -/
theorem equalM_s_exists_adj_leaf {h : ℕ} {hh : 1 ≤ h} (ctx : EqualCtx h hh)
    (q : Fin 3) (t : Fin (2 * h)) (i : Fin (2 * h)) :
    ∃ w : EqualVert h, (equalM ctx (.s q t)).Adj (.leaf q i) w := by
  refine ⟨equalSInvol ctx q t (.leaf q i), graphOfInvol_adj.mpr ⟨?_, rfl⟩⟩
  by_cases ht : t ∈ ctx.P
  · by_cases hsp : q = 2 ∧ t = ctx.γStar
    · rcases hsp with ⟨rfl, rfl⟩
      rw [equalSInvol_star ctx ht]
      simp only [↓reduceIte]
      exact fun heq ↦ ctx.mate_P_ne ht i (EqualVert.leaf.inj heq).2.symm
    · rw [equalSInvol_mem ctx ht hsp]
      simp only [↓reduceIte]
      exact fun heq ↦ ctx.mate_P_ne ht i (EqualVert.leaf.inj heq).2.symm
  · rw [equalSInvol_notMem ctx q ht]
    simp only [↓reduceIte]
    by_cases h0 : i = ctx.u₀ t
    · simp [h0]
    · by_cases h1 : i = ctx.u₁ t
      · have h10 : ctx.u₁ t ≠ ctx.u₀ t := (ctx.u₀_ne_u₁ ht ht).symm
        simp [h1, h10]
      · simp only [h0, h1, ↓reduceIte]
        intro heq
        rcases (ctx.mate_miss_iff ht i).mp (EqualVert.leaf.inj heq).2.symm with hi0 | hi1
        · exact h0 hi0
        · exact h1 hi1

end Matchings

end Papers.arxiv_2610_21036
