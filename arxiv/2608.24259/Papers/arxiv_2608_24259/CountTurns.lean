module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanni Pighizzini, "Turn Complexity and
   Bounded Languages", arXiv:2608.24259, https://arxiv.org/abs/2608.24259, DOI:
   https://doi.org/10.4204/EPTCS.451.18. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Sum
public import Papers.arxiv_2608_24259.PDA

import Mathlib.Data.Finset.Image
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Count
import Mathlib.Logic.Equiv.Defs
import Mathlib.Tactic.Linarith

/-!
# Turn-Counting PDA Construction (`Lemma \ref{lemma:countTurns}`)

This module formalizes `Lemma \ref{lemma:countTurns}` (`main.tex:507–574`) from Section 3 of
Giovanni Pighizzini, *Turn Complexity and Bounded Languages* (`arXiv:2608.24259`):

- `projSigma`: the projection `π_Σ : (Σ ∪ {a₀})* → Σ*` deleting occurrences of `a₀ = none`.
- `countTurnsPDA M`: the turn-counting PDA `ℳ₀` over `Option α` tracking the pushdown phase
  (`unmarked`, `inc`, `dec`, `stay`) and reading `a₀` on each turn transition.
- `countTurnsPDA_sound`, `countTurnsPDA_complete`, `lemma_countTurns`,
  `countTurnsPDA_parikh_letterBounded`: every accepting run on `w` makes `|w|_{a₀}` turns, and
  `(∃ w ∈ L(ℳ₀), π_Σ(w) = u ∧ |w|_{a₀} = k)` holds iff `M` has an accepting run on `u` making `k`
  turns. (See `CountTurnsDisproof.lean` for the proof that the literal universal shuffle
  equivalence in `main.tex:509–511` fails for general PDAs.)
-/

public section

namespace Papers.arxiv_2608_24259

/-! ### Projection `π_Σ` on `(Σ ∪ {a₀})*` -/

/-- Projection `π_Σ : (Σ ∪ {a₀})* → Σ*` deleting occurrences of the turn marker `a₀ = none`
(`main.tex:259–260`). -/
@[expose] def projSigma {α : Type*} (w : List (Option α)) : List α :=
  w.filterMap id

@[simp] theorem projSigma_nil {α : Type*} : projSigma ([] : List (Option α)) = [] := rfl

@[simp] theorem projSigma_cons_none {α : Type*} (w : List (Option α)) :
    projSigma (none :: w) = projSigma w := rfl

@[simp] theorem projSigma_cons_some {α : Type*} (a : α) (w : List (Option α)) :
    projSigma (some a :: w) = a :: projSigma w := rfl

@[simp] theorem projSigma_append {α : Type*} (w₁ w₂ : List (Option α)) :
    projSigma (w₁ ++ w₂) = projSigma w₁ ++ projSigma w₂ :=
  List.filterMap_append

@[simp] theorem projSigma_replicate_none {α : Type*} (n : ℕ) :
    projSigma (List.replicate n (none : Option α)) = [] := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]

@[simp] theorem projSigma_replicate_some {α : Type*} (n : ℕ) (a : α) :
    projSigma (List.replicate n (some a)) = List.replicate n a := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]

@[simp] theorem projSigma_map_some {α : Type*} (w : List α) :
    projSigma (w.map some) = w := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [ih]

theorem count_projSigma {α : Type*} [DecidableEq α] (w : List (Option α)) (a : α) :
    (projSigma w).count a = w.count (some a) := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | none => simp [ih]
    | some b => simp only [projSigma_cons_some, List.count_cons, beq_iff_eq, Option.some.injEq, ih]

theorem length_projSigma {α : Type*} [DecidableEq α] (w : List (Option α)) :
    (projSigma w).length + w.count none = w.length := by
  induction w with
  | nil => simp
  | cons x xs ih =>
    cases x with
    | none => simp; omega
    | some b => simp; omega

/-! ### `Lemma \ref{lemma:countTurns}`: the turn-counting PDA `ℳ₀` -/

/-- Finite control states of the turn-counting PDA `ℳ₀` (`main.tex:518, 566`): unmarked `Q`,
increasing `Q̄`, decreasing `Q̲`, and intermediate stay states `Q̂`. -/
inductive CountTurnsState (Q : Type) where
  /-- Unmarked state `q ∈ Q` (phase `.none`: no increase yet). -/
  | unmarked (q : Q)
  /-- Increasing-phase state `q̄ ∈ Q̄` (phase `.inc`). -/
  | inc (q : Q)
  /-- Decreasing-phase state `q̲ ∈ Q̲` (phase `.dec`). -/
  | dec (q : Q)
  /-- Stay state `q̂ ∈ Q̂` waiting to read `a₀` and finish a turn pop. -/
  | stay (q : Q)
  deriving DecidableEq

instance instFintypeCountTurnsState {Q : Type} [Fintype Q] : Fintype (CountTurnsState Q) :=
  Fintype.ofEquiv (Q ⊕ Q ⊕ Q ⊕ Q)
    { toFun := fun
        | .inl q => .unmarked q
        | .inr (.inl q) => .inc q
        | .inr (.inr (.inl q)) => .dec q
        | .inr (.inr (.inr q)) => .stay q
      invFun := fun
        | .unmarked q => .inl q
        | .inc q => .inr (.inl q)
        | .dec q => .inr (.inr (.inl q))
        | .stay q => .inr (.inr (.inr q))
      left_inv := fun x ↦ by rcases x with q | q | q | q <;> rfl
      right_inv := fun x ↦ by cases x <;> rfl }

/-- Embed `(q, ph)` into the non-stay states of `CountTurnsState Q`. -/
def CountTurnsState.ofPhase {Q : Type} (q : Q) : Phase → CountTurnsState Q
  | .none => .unmarked q
  | .inc => .inc q
  | .dec => .dec q

/-- The turn-counting PDA `ℳ₀` over `Option α` (`none = a₀`, `some σ = σ`) built from `M`
following `main.tex:515–570`. -/
def countTurnsPDA {Q α Γ : Type} [DecidableEq Q] [DecidableEq Γ]
    (M : PDA Q α Γ) : PDA (CountTurnsState Q) (Option α) Γ where
  start := .unmarked M.start
  bottom := M.bottom
  transition s a? A :=
    match s, a? with
    | .unmarked q, none =>
        (M.transition q none A).image fun x ↦
          (if 1 < x.2.length then .inc x.1 else .unmarked x.1, x.2)
    | .unmarked q, some (some σ) =>
        (M.transition q (some σ) A).image fun x ↦
          (if 1 < x.2.length then .inc x.1 else .unmarked x.1, x.2)
    | .unmarked _, some none => ∅
    | .dec q, none =>
        (M.transition q none A).image fun x ↦
          (if 1 < x.2.length then .inc x.1 else .dec x.1, x.2)
    | .dec q, some (some σ) =>
        (M.transition q (some σ) A).image fun x ↦
          (if 1 < x.2.length then .inc x.1 else .dec x.1, x.2)
    | .dec _, some none => ∅
    | .inc q, none =>
        ((M.transition q none A).filter fun x ↦ x.2 ≠ []).image fun x ↦ (.inc x.1, x.2)
    | .inc q, some none =>
        ((M.transition q none A).filter fun x ↦ x.2 = []).image fun x ↦ (.dec x.1, [])
    | .inc q, some (some σ) =>
        (M.transition q (some σ) A).image fun x ↦
          if x.2 = [] then (.stay x.1, [A]) else (.inc x.1, x.2)
    | .stay q, some none => {(.dec q, [])}
    | .stay _, _ => ∅

private def prependRun {Q α Γ : Type*} {M : PDA Q α Γ} {c₀ c₁ d : PDA.Config Q α Γ}
    (hstep : M.Step c₀ c₁) (r : M.Run c₁ d) : M.Run c₀ d where
  configs := c₀ :: r.configs
  ne_nil := List.cons_ne_nil _ _
  head_eq := rfl
  last_eq := by simp [List.getLast_cons r.ne_nil, r.last_eq]
  chain_step := by
    cases hr : r.configs with
    | nil => exact absurd hr r.ne_nil
    | cons y ys =>
      have hy : y = c₁ := by simpa [hr] using r.head_eq
      rw [List.isChain_cons_cons]
      exact ⟨hy ▸ hstep, hr ▸ r.chain_step⟩

private lemma prependRun_heights_tail {Q α Γ : Type*} {M : PDA Q α Γ} {c₀ c₁ d : PDA.Config Q α Γ}
    (hstep : M.Step c₀ c₁) (r : M.Run c₁ d) :
    (prependRun hstep r).heights.tail = c₁.stack.length :: r.heights.tail := by
  rw [PDA.Run.heights_eq, PDA.Run.heights_eq]
  cases hr : r.configs with
  | nil => exact absurd hr r.ne_nil
  | cons y ys =>
    have hy : y = c₁ := by simpa [hr] using r.head_eq
    simp [prependRun, hr, hy]

private lemma updatePhase_of_step_unmarked {Γ : Type*} (h : ℕ) (γ : List Γ) :
    updatePhase .none (h + 1) (γ.length + h) = if 1 < γ.length then .inc else .none := by
  by_cases hgt : 1 < γ.length
  · simp only [hgt, ↓reduceIte]
    exact updatePhase_of_lt .none (by omega)
  · simp only [hgt, ↓reduceIte]
    exact updatePhase_none_of_ge (by omega)

private lemma updatePhase_of_step_dec {Γ : Type*} (h : ℕ) (γ : List Γ) :
    updatePhase .dec (h + 1) (γ.length + h) = if 1 < γ.length then .inc else .dec := by
  by_cases hgt : 1 < γ.length
  · simp only [hgt, ↓reduceIte]
    exact updatePhase_of_lt .dec (by omega)
  · simp only [hgt, ↓reduceIte]
    exact updatePhase_dec_of_ge (by omega)

private lemma updatePhase_of_step_inc_ne_nil {Γ : Type*} (h : ℕ) {γ : List Γ} (hne : γ ≠ []) :
    updatePhase .inc (h + 1) (γ.length + h) = .inc := by
  have hpos : 1 ≤ γ.length := List.length_pos_of_ne_nil hne
  by_cases hgt : 1 < γ.length
  · exact updatePhase_of_lt .inc (by omega)
  · have heq : γ.length + h = h + 1 := by omega
    rw [heq, updatePhase_self]

private lemma isTurnStep_of_not_inc {ph : Phase} (hph : ph ≠ .inc) (h₁ h₂ : ℕ) :
    isTurnStep ph h₁ h₂ = false := by
  cases ph with
  | none => exact isTurnStep_none h₁ h₂
  | inc => exact absurd rfl hph
  | dec => exact isTurnStep_dec h₁ h₂

private lemma isTurnStep_inc_of_ne_nil {Γ : Type*} (h : ℕ) {γ : List Γ} (hne : γ ≠ []) :
    isTurnStep .inc (h + 1) (γ.length + h) = false := by
  have hpos : 1 ≤ γ.length := List.length_pos_of_ne_nil hne
  exact isTurnStep_of_le .inc (by omega)

private lemma isTurnStep_inc_nil (h : ℕ) : isTurnStep .inc (h + 1) h = true :=
  isTurnStep_inc_of_gt (by omega)

private lemma countTurnsPDA_sound_aux {Q α Γ : Type} [DecidableEq Q] [DecidableEq α]
    [DecidableEq Γ] (M : PDA Q α Γ) :
    ∀ n : ℕ, ∀ (q : Q) (ph : Phase) (w : List (Option α)) (stk : List Γ)
      (s_end : CountTurnsState Q)
      (r₀ : (countTurnsPDA M).Run ⟨.ofPhase q ph, w, stk⟩ ⟨s_end, [], []⟩),
      r₀.configs.length ≤ n →
      (phaseCountAux ph stk.length r₀.heights.tail).2 = w.count none ∧
      ∃ (q_end : Q) (r : M.Run ⟨q, projSigma w, stk⟩ ⟨q_end, [], []⟩),
        (phaseCountAux ph stk.length r.heights.tail).2 = w.count none := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro q ph w stk s_end r₀ hlen
    rcases r₀ with ⟨l, hne, hhead, hlast, hchain⟩
    cases l with
    | nil => exact absurd rfl hne
    | cons c₀ rest =>
      simp only [List.head_cons] at hhead
      subst hhead
      cases rest with
      | nil =>
        simp only [List.getLast_singleton] at hlast
        have hw : w = [] := congrArg PDA.Config.input hlast
        have hstk : stk = [] := congrArg PDA.Config.stack hlast
        subst hw hstk
        refine ⟨by simp [PDA.Run.heights_eq, phaseCountAux_nil], q,
          ⟨[⟨q, [], []⟩], List.cons_ne_nil _ _, rfl, rfl, List.isChain_singleton _⟩,
          by simp [PDA.Run.heights_eq, phaseCountAux_nil]⟩
      | cons c₁ rest' =>
        rw [List.isChain_cons_cons] at hchain
        have hne1 : c₁ :: rest' ≠ [] := List.cons_ne_nil _ _
        have hlast1 : (c₁ :: rest').getLast hne1 = ⟨s_end, [], []⟩ := by
          simpa [List.getLast_cons hne1] using hlast
        have hlen1 : (c₁ :: rest').length < n := by simp at hlen; omega
        -- Helper step wrapper: given a direct 1-step reduction to `⟨.ofPhase p ph', w', stk'⟩`,
        -- close the goal in 5 lines.
        have hdirect :
            ∀ (p : Q) (ph' : Phase) (w' : List (Option α)) (stk' : List Γ)
              (hc1 : c₁ = ⟨.ofPhase p ph', w', stk'⟩)
              (hstepM : M.Step ⟨q, projSigma w, stk⟩ ⟨p, projSigma w', stk'⟩)
              (hup : updatePhase ph stk.length stk'.length = ph')
              (hcnt : w.count none = w'.count none +
                if isTurnStep ph stk.length stk'.length then 1 else 0),
              (phaseCountAux ph stk.length
                ((⟨.ofPhase q ph, w, stk⟩ :: c₁ :: rest').map fun c ↦ c.stack.length).tail).2 =
                w.count none ∧
              ∃ (q_end : Q) (r : M.Run ⟨q, projSigma w, stk⟩ ⟨q_end, [], []⟩),
                (phaseCountAux ph stk.length r.heights.tail).2 = w.count none := by
          intro p ph' w' stk' hc1 hstepM hup hcnt
          let r₁ : (countTurnsPDA M).Run ⟨.ofPhase p ph', w', stk'⟩ ⟨s_end, [], []⟩ :=
            ⟨c₁ :: rest', hne1, by simp [hc1], hlast1, hchain.2⟩
          rcases ih _ hlen1 p ph' w' stk' s_end r₁ le_rfl with ⟨hcnt1, q_end, rM1, hcntM1⟩
          have htail0 : ((⟨.ofPhase q ph, w, stk⟩ :: c₁ :: rest').map
              fun c ↦ c.stack.length).tail = stk'.length :: r₁.heights.tail := by
            simp [r₁, PDA.Run.heights_eq, hc1]
          refine ⟨?_, q_end, prependRun hstepM rM1, ?_⟩
          · rw [htail0, phaseCountAux_cons, hup, hcnt]
            simpa using hcnt1
          · rw [prependRun_heights_tail, phaseCountAux_cons, hup, hcnt]
            simpa using hcntM1
        rw [PDA.Run.heights_eq]
        have hstep : (countTurnsPDA M).Step ⟨.ofPhase q ph, w, stk⟩ c₁ := hchain.1
        cases ph with
        | none =>
          cases hstep with
          | @eps _ s₁ _ A stkRest γ htr =>
            simp only [CountTurnsState.ofPhase, countTurnsPDA, Finset.mem_image] at htr
            rcases htr with ⟨⟨p, γ'⟩, hMtr, hEq⟩
            rcases Prod.mk.inj hEq with ⟨hs₁, hγ⟩
            let ph' : Phase := if 1 < γ'.length then .inc else .none
            have hc1 : (⟨s₁, w, γ ++ stkRest⟩ : PDA.Config _ _ _) =
                ⟨.ofPhase p ph', w, γ' ++ stkRest⟩ := by
              rw [← hs₁, ← hγ]
              by_cases h : 1 < γ'.length <;> simp [ph', h, CountTurnsState.ofPhase]
            exact hdirect p ph' w (γ' ++ stkRest) hc1 (.eps hMtr)
              (by simpa [List.length_cons, List.length_append, ph'] using
                updatePhase_of_step_unmarked stkRest.length γ')
              (by simp [isTurnStep_of_not_inc (by decide : Phase.none ≠ .inc)])
          | @sym _ s₁ a w' A stkRest γ htr =>
            cases a with
            | none => simp [CountTurnsState.ofPhase, countTurnsPDA] at htr
            | some σ =>
              simp only [CountTurnsState.ofPhase, countTurnsPDA, Finset.mem_image] at htr
              rcases htr with ⟨⟨p, γ'⟩, hMtr, hEq⟩
              rcases Prod.mk.inj hEq with ⟨hs₁, hγ⟩
              let ph' : Phase := if 1 < γ'.length then .inc else .none
              have hc1 : (⟨s₁, w', γ ++ stkRest⟩ : PDA.Config _ _ _) =
                  ⟨.ofPhase p ph', w', γ' ++ stkRest⟩ := by
                rw [← hs₁, ← hγ]
                by_cases h : 1 < γ'.length <;> simp [ph', h, CountTurnsState.ofPhase]
              exact hdirect p ph' w' (γ' ++ stkRest) hc1 (.sym hMtr)
                (by simpa [List.length_cons, List.length_append, ph'] using
                  updatePhase_of_step_unmarked stkRest.length γ')
                (by simp [isTurnStep_of_not_inc (by decide : Phase.none ≠ .inc)])
        | dec =>
          cases hstep with
          | @eps _ s₁ _ A stkRest γ htr =>
            simp only [CountTurnsState.ofPhase, countTurnsPDA, Finset.mem_image] at htr
            rcases htr with ⟨⟨p, γ'⟩, hMtr, hEq⟩
            rcases Prod.mk.inj hEq with ⟨hs₁, hγ⟩
            let ph' : Phase := if 1 < γ'.length then .inc else .dec
            have hc1 : (⟨s₁, w, γ ++ stkRest⟩ : PDA.Config _ _ _) =
                ⟨.ofPhase p ph', w, γ' ++ stkRest⟩ := by
              rw [← hs₁, ← hγ]
              by_cases h : 1 < γ'.length <;> simp [ph', h, CountTurnsState.ofPhase]
            exact hdirect p ph' w (γ' ++ stkRest) hc1 (.eps hMtr)
              (by simpa [List.length_cons, List.length_append, ph'] using
                updatePhase_of_step_dec stkRest.length γ')
              (by simp [isTurnStep_of_not_inc (by decide : Phase.dec ≠ .inc)])
          | @sym _ s₁ a w' A stkRest γ htr =>
            cases a with
            | none => simp [CountTurnsState.ofPhase, countTurnsPDA] at htr
            | some σ =>
              simp only [CountTurnsState.ofPhase, countTurnsPDA, Finset.mem_image] at htr
              rcases htr with ⟨⟨p, γ'⟩, hMtr, hEq⟩
              rcases Prod.mk.inj hEq with ⟨hs₁, hγ⟩
              let ph' : Phase := if 1 < γ'.length then .inc else .dec
              have hc1 : (⟨s₁, w', γ ++ stkRest⟩ : PDA.Config _ _ _) =
                  ⟨.ofPhase p ph', w', γ' ++ stkRest⟩ := by
                rw [← hs₁, ← hγ]
                by_cases h : 1 < γ'.length <;> simp [ph', h, CountTurnsState.ofPhase]
              exact hdirect p ph' w' (γ' ++ stkRest) hc1 (.sym hMtr)
                (by simpa [List.length_cons, List.length_append, ph'] using
                  updatePhase_of_step_dec stkRest.length γ')
                (by simp [isTurnStep_of_not_inc (by decide : Phase.dec ≠ .inc)])
        | inc =>
          cases hstep with
          | @eps _ s₁ _ A stkRest γ htr =>
            simp only [CountTurnsState.ofPhase, countTurnsPDA, Finset.mem_image,
              Finset.mem_filter] at htr
            rcases htr with ⟨⟨p, γ'⟩, ⟨hMtr, hγne⟩, hEq⟩
            rcases Prod.mk.inj hEq with ⟨hs₁, hγ⟩
            have hc1 : (⟨s₁, w, γ ++ stkRest⟩ : PDA.Config _ _ _) =
                ⟨.ofPhase p .inc, w, γ' ++ stkRest⟩ := by
              rw [← hs₁, ← hγ]; rfl
            exact hdirect p .inc w (γ' ++ stkRest) hc1 (.eps hMtr)
              (by simpa [List.length_cons, List.length_append] using
                updatePhase_of_step_inc_ne_nil stkRest.length hγne)
              (by simp [isTurnStep_inc_of_ne_nil stkRest.length hγne])
          | @sym _ s₁ a w' A stkRest γ htr =>
            cases a with
            | none =>
              simp only [CountTurnsState.ofPhase, countTurnsPDA, Finset.mem_image,
                Finset.mem_filter] at htr
              rcases htr with ⟨⟨p, γ'⟩, ⟨hMtr, hγnil⟩, hEq⟩
              rcases Prod.mk.inj hEq with ⟨hs₁, hγ⟩
              subst hγnil
              have hc1 : (⟨s₁, w', γ ++ stkRest⟩ : PDA.Config _ _ _) =
                  ⟨.ofPhase p .dec, w', stkRest⟩ := by
                rw [← hs₁, ← hγ]; rfl
              exact hdirect p .dec w' stkRest hc1
                (by simpa using PDA.Step.eps (M := M) (rest := stkRest) hMtr)
                (updatePhase_of_gt_inc (by simp))
                (by simp [isTurnStep_inc_nil])
            | some σ =>
              simp only [CountTurnsState.ofPhase, countTurnsPDA, Finset.mem_image] at htr
              rcases htr with ⟨⟨p, γ'⟩, hMtr, hEq⟩
              by_cases hγnil : γ' = []
              · subst hγnil
                simp only [↓reduceIte, Prod.mk.injEq] at hEq
                rcases hEq with ⟨hs₁, hγ⟩
                subst hs₁ hγ
                cases rest' with
                | nil =>
                  simp only [List.getLast_singleton] at hlast1
                  have hstk := congrArg PDA.Config.stack hlast1
                  simp at hstk
                | cons c₂ rest'' =>
                  have hc12 := hchain.2
                  rw [List.isChain_cons_cons] at hc12
                  have hstep2 : (countTurnsPDA M).Step ⟨.stay p, w', A :: stkRest⟩ c₂ := hc12.1
                  cases hstep2 with
                  | eps htr2 => simp [countTurnsPDA] at htr2
                  | @sym _ s₂ a₂ w'' _ _ γ₂ htr2 =>
                    cases a₂ with
                    | some _ => simp [countTurnsPDA] at htr2
                    | none =>
                      simp only [countTurnsPDA, Finset.mem_singleton, Prod.mk.injEq] at htr2
                      rcases htr2 with ⟨hs₂, hγ₂⟩
                      subst hs₂ hγ₂
                      have hne2 : (⟨.dec p, w'', [] ++ stkRest⟩ :: rest'' :
                          List (PDA.Config _ _ _)) ≠ [] := List.cons_ne_nil _ _
                      have hlast2 : (⟨.dec p, w'', [] ++ stkRest⟩ :: rest'').getLast hne2 =
                          ⟨s_end, [], []⟩ := by
                        simpa [List.getLast_cons hne2] using hlast1
                      have hlen2 : (⟨.dec p, w'', [] ++ stkRest⟩ :: rest'').length < n := by
                        simp only [List.length_cons] at hlen ⊢; omega
                      let r₂ : (countTurnsPDA M).Run ⟨.ofPhase p .dec, w'', stkRest⟩
                          ⟨s_end, [], []⟩ :=
                        ⟨⟨.dec p, w'', [] ++ stkRest⟩ :: rest'', hne2,
                          by simp [CountTurnsState.ofPhase], hlast2, hc12.2⟩
                      rcases ih _ hlen2 p .dec w'' stkRest s_end r₂ le_rfl with
                        ⟨hcnt2, q_end, rM2, hcntM2⟩
                      have hstepM : M.Step ⟨q, projSigma (some σ :: none :: w''), A :: stkRest⟩
                          ⟨p, projSigma w'', stkRest⟩ := by
                        simpa using PDA.Step.sym (M := M) (rest := stkRest) hMtr
                      have hup : updatePhase .inc (A :: stkRest).length stkRest.length = .dec :=
                        updatePhase_of_gt_inc (by simp)
                      have hturn : isTurnStep .inc (A :: stkRest).length stkRest.length = true :=
                        isTurnStep_inc_nil stkRest.length
                      have htail0 : ((⟨.ofPhase q .inc, some σ :: none :: w'', A :: stkRest⟩ ::
                          ⟨.stay p, none :: w'', [A] ++ stkRest⟩ ::
                          ⟨.dec p, w'', [] ++ stkRest⟩ :: rest'').map
                            fun c ↦ c.stack.length).tail =
                          (A :: stkRest).length :: stkRest.length :: r₂.heights.tail := by
                        simp [r₂, PDA.Run.heights_eq]
                      refine ⟨?_, q_end, prependRun hstepM rM2, ?_⟩
                      · rw [htail0, phaseCountAux_stutter, phaseCountAux_cons, hup, hturn]
                        simp only [List.count_cons, beq_iff_eq, Option.some_ne_none, ↓reduceIte,
                          add_zero, beq_self_eq_true]
                        simpa using hcnt2
                      · rw [prependRun_heights_tail, phaseCountAux_cons, hup, hturn]
                        simp only [List.count_cons, beq_iff_eq, Option.some_ne_none, ↓reduceIte,
                          add_zero, beq_self_eq_true]
                        simpa using hcntM2
              · simp only [hγnil, ↓reduceIte, Prod.mk.injEq] at hEq
                rcases hEq with ⟨hs₁, hγ⟩
                have hc1 : (⟨s₁, w', γ ++ stkRest⟩ : PDA.Config _ _ _) =
                    ⟨.ofPhase p .inc, w', γ' ++ stkRest⟩ := by
                  rw [← hs₁, ← hγ]; rfl
                exact hdirect p .inc w' (γ' ++ stkRest) hc1 (.sym hMtr)
                  (by simpa [List.length_cons, List.length_append] using
                    updatePhase_of_step_inc_ne_nil stkRest.length hγnil)
                  (by simp [isTurnStep_inc_of_ne_nil stkRest.length hγnil])

private lemma countTurnsPDA_complete_aux {Q α Γ : Type} [DecidableEq Q] [DecidableEq α]
    [DecidableEq Γ] (M : PDA Q α Γ) :
    ∀ (l : List (PDA.Config Q α Γ)) (hne : l ≠ [])
      (q : Q) (u : List α) (stk : List Γ) (q_end : Q),
      l.head hne = ⟨q, u, stk⟩ →
      l.getLast hne = ⟨q_end, [], []⟩ →
      l.IsChain M.Step →
      ∀ ph : Phase,
        ∃ (w : List (Option α)) (s_end : CountTurnsState Q)
          (_ : (countTurnsPDA M).Run ⟨.ofPhase q ph, w, stk⟩ ⟨s_end, [], []⟩),
          projSigma w = u ∧
          w.count none = (phaseCountAux ph stk.length (l.map fun c ↦ c.stack.length).tail).2 := by
  intro l
  induction l with
  | nil => intro hne; exact absurd rfl hne
  | cons c₀ rest ih =>
    intro hne q u stk q_end hhead hlast hchain ph
    simp only [List.head_cons] at hhead
    subst hhead
    cases rest with
    | nil =>
      simp only [List.getLast_singleton] at hlast
      have hu : u = [] := congrArg PDA.Config.input hlast
      have hstk : stk = [] := congrArg PDA.Config.stack hlast
      subst hu hstk
      exact ⟨[], .ofPhase q ph,
        ⟨[⟨.ofPhase q ph, [], []⟩], List.cons_ne_nil _ _, rfl, rfl, List.isChain_singleton _⟩,
        rfl, by simp [phaseCountAux_nil]⟩
    | cons c₁ rest' =>
      rw [List.isChain_cons_cons] at hchain
      have hne1 : c₁ :: rest' ≠ [] := List.cons_ne_nil _ _
      have hlast1 : (c₁ :: rest').getLast hne1 = ⟨q_end, [], []⟩ := by
        simpa [List.getLast_cons hne1] using hlast
      cases hstep : hchain.1 with
      | @eps _ p _ A stkRest γ htr =>
        cases ph with
        | none =>
          let ph' : Phase := if 1 < γ.length then .inc else .none
          rcases ih hne1 p u (γ ++ stkRest) q_end rfl hlast1 hchain.2 ph' with
            ⟨w, s_end, r₁, hproj, hcnt⟩
          have htr0 : (.ofPhase p ph', γ) ∈
              (countTurnsPDA M).transition (.ofPhase q .none) none A := by
            simp only [CountTurnsState.ofPhase, countTurnsPDA, Finset.mem_image]
            refine ⟨(p, γ), htr, ?_⟩
            by_cases h : 1 < γ.length <;> simp [ph', h]
          have hup : updatePhase .none (A :: stkRest).length (γ ++ stkRest).length = ph' := by
            simpa [List.length_cons, List.length_append, ph'] using
              updatePhase_of_step_unmarked stkRest.length γ
          have hnt : isTurnStep .none (A :: stkRest).length (γ ++ stkRest).length = false :=
            isTurnStep_of_not_inc (by decide) _ _
          refine ⟨w, s_end, prependRun (.eps htr0) r₁, hproj, ?_⟩
          simp only [List.map_cons, List.tail_cons, phaseCountAux_cons, hup, hnt]
          simpa using hcnt
        | dec =>
          let ph' : Phase := if 1 < γ.length then .inc else .dec
          rcases ih hne1 p u (γ ++ stkRest) q_end rfl hlast1 hchain.2 ph' with
            ⟨w, s_end, r₁, hproj, hcnt⟩
          have htr0 : (.ofPhase p ph', γ) ∈
              (countTurnsPDA M).transition (.ofPhase q .dec) none A := by
            simp only [CountTurnsState.ofPhase, countTurnsPDA, Finset.mem_image]
            refine ⟨(p, γ), htr, ?_⟩
            by_cases h : 1 < γ.length <;> simp [ph', h]
          have hup : updatePhase .dec (A :: stkRest).length (γ ++ stkRest).length = ph' := by
            simpa [List.length_cons, List.length_append, ph'] using
              updatePhase_of_step_dec stkRest.length γ
          have hnt : isTurnStep .dec (A :: stkRest).length (γ ++ stkRest).length = false :=
            isTurnStep_of_not_inc (by decide) _ _
          refine ⟨w, s_end, prependRun (.eps htr0) r₁, hproj, ?_⟩
          simp only [List.map_cons, List.tail_cons, phaseCountAux_cons, hup, hnt]
          simpa using hcnt
        | inc =>
          by_cases hγnil : γ = []
          · subst hγnil
            rcases ih hne1 p u stkRest q_end (by simp) hlast1 hchain.2 .dec with
              ⟨w, s_end, r₁, hproj, hcnt⟩
            have htr0 : (.dec p, []) ∈ (countTurnsPDA M).transition (.inc q) (some none) A := by
              simp only [countTurnsPDA, Finset.mem_image, Finset.mem_filter]
              exact ⟨(p, []), ⟨htr, rfl⟩, rfl⟩
            have hstep0 : (countTurnsPDA M).Step ⟨.ofPhase q .inc, none :: w, A :: stkRest⟩
                ⟨.ofPhase p .dec, w, stkRest⟩ := by
              simpa [CountTurnsState.ofPhase] using
                PDA.Step.sym (M := countTurnsPDA M) (rest := stkRest) htr0
            have hup : updatePhase .inc (A :: stkRest).length stkRest.length = .dec :=
              updatePhase_of_gt_inc (by simp)
            have hturn : isTurnStep .inc (A :: stkRest).length stkRest.length = true :=
              isTurnStep_inc_nil stkRest.length
            refine ⟨none :: w, s_end, prependRun hstep0 r₁, by simp [hproj], ?_⟩
            simp only [List.count_cons, beq_self_eq_true, ↓reduceIte, List.map_cons, List.tail_cons,
              List.nil_append, phaseCountAux_cons, hup, hturn]
            simpa using hcnt
          · rcases ih hne1 p u (γ ++ stkRest) q_end rfl hlast1 hchain.2 .inc with
              ⟨w, s_end, r₁, hproj, hcnt⟩
            have htr0 : (.inc p, γ) ∈ (countTurnsPDA M).transition (.inc q) none A := by
              simp only [countTurnsPDA, Finset.mem_image, Finset.mem_filter]
              exact ⟨(p, γ), ⟨htr, hγnil⟩, rfl⟩
            have hup : updatePhase .inc (A :: stkRest).length (γ ++ stkRest).length = .inc := by
              simpa [List.length_cons, List.length_append] using
                updatePhase_of_step_inc_ne_nil stkRest.length hγnil
            have hnt : isTurnStep .inc (A :: stkRest).length (γ ++ stkRest).length = false := by
              simpa [List.length_cons, List.length_append] using
                isTurnStep_inc_of_ne_nil stkRest.length hγnil
            refine ⟨w, s_end, prependRun (.eps htr0) r₁, hproj, ?_⟩
            simp only [List.map_cons, List.tail_cons, phaseCountAux_cons, hup, hnt]
            simpa using hcnt
      | @sym _ p σ u' A stkRest γ htr =>
        cases ph with
        | none =>
          let ph' : Phase := if 1 < γ.length then .inc else .none
          rcases ih hne1 p u' (γ ++ stkRest) q_end rfl hlast1 hchain.2 ph' with
            ⟨w, s_end, r₁, hproj, hcnt⟩
          have htr0 : (.ofPhase p ph', γ) ∈
              (countTurnsPDA M).transition (.ofPhase q .none) (some (some σ)) A := by
            simp only [CountTurnsState.ofPhase, countTurnsPDA, Finset.mem_image]
            refine ⟨(p, γ), htr, ?_⟩
            by_cases h : 1 < γ.length <;> simp [ph', h]
          have hup : updatePhase .none (A :: stkRest).length (γ ++ stkRest).length = ph' := by
            simpa [List.length_cons, List.length_append, ph'] using
              updatePhase_of_step_unmarked stkRest.length γ
          have hnt : isTurnStep .none (A :: stkRest).length (γ ++ stkRest).length = false :=
            isTurnStep_of_not_inc (by decide) _ _
          refine ⟨some σ :: w, s_end, prependRun (.sym htr0) r₁, by simp [hproj], ?_⟩
          simp only [List.count_cons, beq_iff_eq, Option.some_ne_none, ↓reduceIte, add_zero,
            List.map_cons, List.tail_cons, phaseCountAux_cons, hup, hnt]
          simpa using hcnt
        | dec =>
          let ph' : Phase := if 1 < γ.length then .inc else .dec
          rcases ih hne1 p u' (γ ++ stkRest) q_end rfl hlast1 hchain.2 ph' with
            ⟨w, s_end, r₁, hproj, hcnt⟩
          have htr0 : (.ofPhase p ph', γ) ∈
              (countTurnsPDA M).transition (.ofPhase q .dec) (some (some σ)) A := by
            simp only [CountTurnsState.ofPhase, countTurnsPDA, Finset.mem_image]
            refine ⟨(p, γ), htr, ?_⟩
            by_cases h : 1 < γ.length <;> simp [ph', h]
          have hup : updatePhase .dec (A :: stkRest).length (γ ++ stkRest).length = ph' := by
            simpa [List.length_cons, List.length_append, ph'] using
              updatePhase_of_step_dec stkRest.length γ
          have hnt : isTurnStep .dec (A :: stkRest).length (γ ++ stkRest).length = false :=
            isTurnStep_of_not_inc (by decide) _ _
          refine ⟨some σ :: w, s_end, prependRun (.sym htr0) r₁, by simp [hproj], ?_⟩
          simp only [List.count_cons, beq_iff_eq, Option.some_ne_none, ↓reduceIte, add_zero,
            List.map_cons, List.tail_cons, phaseCountAux_cons, hup, hnt]
          simpa using hcnt
        | inc =>
          by_cases hγnil : γ = []
          · subst hγnil
            rcases ih hne1 p u' stkRest q_end (by simp) hlast1 hchain.2 .dec with
              ⟨w, s_end, r₁, hproj, hcnt⟩
            have htr1 : (.stay p, [A]) ∈
                (countTurnsPDA M).transition (.inc q) (some (some σ)) A := by
              simp only [countTurnsPDA, Finset.mem_image]
              exact ⟨(p, []), htr, by simp⟩
            have htr2 : (.dec p, []) ∈
                (countTurnsPDA M).transition (.stay p) (some none) A := by
              simp [countTurnsPDA]
            have hstep1 : (countTurnsPDA M).Step
                ⟨.ofPhase q .inc, some σ :: none :: w, A :: stkRest⟩
                ⟨.stay p, none :: w, A :: stkRest⟩ := by
              simpa [CountTurnsState.ofPhase] using
                PDA.Step.sym (M := countTurnsPDA M) (rest := stkRest) htr1
            have hstep2 : (countTurnsPDA M).Step
                ⟨.stay p, none :: w, A :: stkRest⟩
                ⟨.ofPhase p .dec, w, stkRest⟩ := by
              simpa [CountTurnsState.ofPhase] using
                PDA.Step.sym (M := countTurnsPDA M) (rest := stkRest) htr2
            have hup : updatePhase .inc (A :: stkRest).length stkRest.length = .dec :=
              updatePhase_of_gt_inc (by simp)
            have hturn : isTurnStep .inc (A :: stkRest).length stkRest.length = true :=
              isTurnStep_inc_nil stkRest.length
            refine ⟨some σ :: none :: w, s_end, prependRun hstep1 (prependRun hstep2 r₁),
              by simp [hproj], ?_⟩
            simp only [List.count_cons, beq_iff_eq, Option.some_ne_none, ↓reduceIte, add_zero,
              beq_self_eq_true, List.map_cons, List.tail_cons, List.nil_append, phaseCountAux_cons,
              hup, hturn]
            simpa using hcnt
          · rcases ih hne1 p u' (γ ++ stkRest) q_end rfl hlast1 hchain.2 .inc with
              ⟨w, s_end, r₁, hproj, hcnt⟩
            have htr0 : (.inc p, γ) ∈
                (countTurnsPDA M).transition (.inc q) (some (some σ)) A := by
              simp only [countTurnsPDA, Finset.mem_image]
              exact ⟨(p, γ), htr, by simp [hγnil]⟩
            have hup : updatePhase .inc (A :: stkRest).length (γ ++ stkRest).length = .inc := by
              simpa [List.length_cons, List.length_append] using
                updatePhase_of_step_inc_ne_nil stkRest.length hγnil
            have hnt : isTurnStep .inc (A :: stkRest).length (γ ++ stkRest).length = false := by
              simpa [List.length_cons, List.length_append] using
                isTurnStep_inc_of_ne_nil stkRest.length hγnil
            refine ⟨some σ :: w, s_end, prependRun (.sym htr0) r₁, by simp [hproj], ?_⟩
            simp only [List.count_cons, beq_iff_eq, Option.some_ne_none, ↓reduceIte, add_zero,
              List.map_cons, List.tail_cons, phaseCountAux_cons, hup, hnt]
            simpa using hcnt

private lemma numTurns_eq_phaseCountAux {Q α Γ : Type} {M : PDA Q α Γ} {w : List α}
    (r : M.AcceptingRun w) :
    r.numTurns = (phaseCountAux .none 1 r.run.heights.tail).2 := by
  rw [PDA.AcceptingRun.numTurns_eq, PDA.Run.numTurns_eq, ← countTurnsPhase_eq_countTurns,
    countTurnsPhase_eq, PDA.Run.heights_eq]
  cases hr : r.run.configs with
  | nil => exact absurd hr r.run.ne_nil
  | cons c cs =>
    have hc : c = M.initial w := by simpa [hr] using r.run.head_eq
    simp [hc, PDA.initial_eq, phaseCount_cons]

/-- Every accepting computation of `countTurnsPDA M` on `w` makes `|w|_{a₀}` turns, and projects
to an accepting computation of `M` on `π_Σ(w)` with the same turn count
(`Lemma \ref{lemma:countTurns}`, soundness and second statement, `main.tex:509–512`). -/
theorem countTurnsPDA_sound {Q α Γ : Type} [DecidableEq Q] [DecidableEq α] [DecidableEq Γ]
    (M : PDA Q α Γ) {w : List (Option α)} (r₀ : (countTurnsPDA M).AcceptingRun w) :
    r₀.numTurns = w.count none ∧
      ∃ r : M.AcceptingRun (projSigma w), r.numTurns = w.count none := by
  let hrun : (countTurnsPDA M).Run ⟨.ofPhase M.start .none, w, [M.bottom]⟩
      ⟨r₀.endState, [], []⟩ := r₀.run
  rcases countTurnsPDA_sound_aux M hrun.configs.length M.start .none w [M.bottom]
      r₀.endState hrun le_rfl with ⟨hcnt0, q_end, rM, hcntM⟩
  refine ⟨?_, ⟨q_end, rM⟩, ?_⟩
  · rw [numTurns_eq_phaseCountAux r₀, PDA.Run.heights_eq]
    rw [PDA.Run.heights_eq] at hcnt0
    simpa [hrun] using hcnt0
  · rw [numTurns_eq_phaseCountAux ⟨q_end, rM⟩, PDA.Run.heights_eq]
    rw [PDA.Run.heights_eq] at hcntM
    simpa using hcntM

/-- Every accepting computation `r` of `M` on `u` lifts to an accepting computation of
`countTurnsPDA M` on some `w` with `π_Σ(w) = u` and `|w|_{a₀} = r.numTurns`
(`Lemma \ref{lemma:countTurns}` completeness, `main.tex:509–573`). -/
theorem countTurnsPDA_complete {Q α Γ : Type} [DecidableEq Q] [DecidableEq α] [DecidableEq Γ]
    (M : PDA Q α Γ) {u : List α} (r : M.AcceptingRun u) :
    ∃ (w : List (Option α)) (r₀ : (countTurnsPDA M).AcceptingRun w),
      projSigma w = u ∧ w.count none = r.numTurns ∧ r₀.numTurns = r.numTurns := by
  rcases countTurnsPDA_complete_aux M r.run.configs r.run.ne_nil M.start u [M.bottom]
      r.endState r.run.head_eq r.run.last_eq r.run.chain_step .none with
    ⟨w, s_end, r₀, hproj, hcnt⟩
  have hnum : r.numTurns = w.count none := by
    rw [numTurns_eq_phaseCountAux r, PDA.Run.heights_eq]
    exact hcnt.symm
  let acc₀ : (countTurnsPDA M).AcceptingRun w := ⟨s_end, r₀⟩
  have hnum0 : acc₀.numTurns = w.count none := (countTurnsPDA_sound M acc₀).1
  exact ⟨w, acc₀, hproj, hnum.symm, hnum0.trans hnum.symm⟩

/-- Sharp repaired `Lemma \ref{lemma:countTurns}` (`main.tex:507–574`):
1. `M` has an accepting computation on `u` making `k` turns iff `countTurnsPDA M` accepts some
   `w` with `π_Σ(w) = u` and `|w|_{a₀} = k`.
2. Every accepting computation of `countTurnsPDA M` on `w` makes exactly `|w|_{a₀}` turns. -/
theorem lemma_countTurns {Q α Γ : Type} [DecidableEq Q] [DecidableEq α] [DecidableEq Γ]
    (M : PDA Q α Γ) :
    (∀ (u : List α) (k : ℕ),
      (∃ w ∈ (countTurnsPDA M).language, projSigma w = u ∧ w.count none = k) ↔
        ∃ r : M.AcceptingRun u, r.numTurns = k) ∧
    (∀ (w : List (Option α)) (r₀ : (countTurnsPDA M).AcceptingRun w),
      r₀.numTurns = w.count none) := by
  refine ⟨fun u k ↦ ?_, fun w r₀ ↦ (countTurnsPDA_sound M r₀).1⟩
  constructor
  · rintro ⟨w, hw, rfl, rfl⟩
    rcases (PDA.mem_language_iff _ _).1 hw with ⟨r₀⟩
    exact (countTurnsPDA_sound M r₀).2
  · rintro ⟨r, rfl⟩
    rcases countTurnsPDA_complete M r with ⟨w, r₀, hproj, hcnt, _⟩
    exact ⟨w, (PDA.mem_language_iff _ _).2 ⟨r₀⟩, hproj, hcnt⟩

/-- For a strictly letter-bounded PDA (`L(M) ⊆ a₁* ⋯ aₘ*` with `a₁, …, aₘ` distinct), membership
in `ψ(L(countTurnsPDA M))` is equivalent to `M` accepting `letterWord as e` in `k` turns
(`main.tex:603–604`). -/
theorem countTurnsPDA_parikh_letterBounded {Q α Γ : Type} [DecidableEq Q] [DecidableEq α]
    [DecidableEq Γ] (M : PDA Q α Γ) {as : List α} (hnodup : as.Nodup)
    (hL : M.language ≤ letterBoundedLang as) (k : ℕ) (e : Fin as.length → ℕ) :
    (∃ w ∈ (countTurnsPDA M).language,
        w.count none = k ∧
        (∀ i : Fin as.length, w.count (some (as.get i)) = e i) ∧
        (∀ a : α, a ∉ as → w.count (some a) = 0)) ↔
      ∃ r : M.AcceptingRun (letterWord as e), r.numTurns = k := by
  constructor
  · rintro ⟨w, hw, hcnt, hci, hc0⟩
    rcases (PDA.mem_language_iff _ _).1 hw with ⟨r₀⟩
    rcases (countTurnsPDA_sound M r₀).2 with ⟨r, hr⟩
    have hmemL : projSigma w ∈ M.language := (PDA.mem_language_iff _ _).2 ⟨r⟩
    have hpar : parikhWord (projSigma w) = parikhWord (letterWord as e) := by
      ext a
      rw [parikhWord_apply, parikhWord_apply, count_projSigma]
      by_cases ha : a ∈ as
      · rcases List.mem_iff_get.1 ha with ⟨i, rfl⟩
        rw [hci i, count_letterWord hnodup e i]
      · rw [hc0 a ha, count_letterWord_of_notMem e ha]
    have heq : projSigma w = letterWord as e :=
      parikhWord_injOn_letterBoundedLang hnodup (hL hmemL)
        ((mem_letterBoundedLang_iff as _).2 ⟨e, rfl⟩) hpar
    have hres : ∃ r' : M.AcceptingRun (letterWord as e), r'.numTurns = w.count none :=
      heq ▸ ⟨r, hr⟩
    rcases hres with ⟨r', hr'⟩
    exact ⟨r', hr'.trans hcnt⟩
  · rintro ⟨r, hr⟩
    rcases countTurnsPDA_complete M r with ⟨w, r₀, hproj, hcnt, _⟩
    refine ⟨w, (PDA.mem_language_iff _ _).2 ⟨r₀⟩, hcnt.trans hr, fun i ↦ ?_, fun a ha ↦ ?_⟩
    · rw [← count_projSigma, hproj, count_letterWord hnodup e i]
    · rw [← count_projSigma, hproj, count_letterWord_of_notMem e ha]

end Papers.arxiv_2608_24259
