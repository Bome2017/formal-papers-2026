module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jana Schulz, "Parallel Communicating Finite
   Automata: The Non-Forgetting Model", arXiv:2606.26684, https://arxiv.org/abs/2606.26684, DOI:
   https://doi.org/10.4204/EPTCS.446.6. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_26684.Inclusions

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Subsingleton
import Mathlib.Tactic.Linarith

/-!
# Returning Multi-Head Automata Simulations (Theorems 3–4 and Corollary 1)

Formalization of Theorems 3–4 and Corollary 1 (`main.tex:395-460`) of Jana Schulz,
*"Parallel Communicating Finite Automata: The Non-Forgetting Model"* (`arXiv:2606.26684`).

## Main results

* `kDFALang_subset_nfDRCPCFALang` (Theorem 3, `\label{Th-kDFA-in-nfDRCPCFAk}`):
  `ℒ(k-DFA) ⊆ ℒ(nfDRCPCFA(k))` for all `k ≥ 1`.
* `nfDRCPCFALang_eq_kDFALang` (Corollary 1, `\label{Cor-nfDRCPCFAk=kDFA}`):
  `ℒ(nfDRCPCFA(k)) = ℒ(k-DFA)` for all `k ≥ 1`.
* `nfRCPCFALang_eq_kNFALang` (Theorem 4, `\label{Th-kNFA-in-nfRCPCFAk}`):
  `ℒ(nfRCPCFA(k)) = ℒ(k-NFA)` for all `k ≥ 1`.
-/

public section

namespace Papers.arxiv_2606_26684

universe u v

/-! ### Helper: finding the smallest pending head component to query -/

private def firstNeed {k : ℕ} (c₀ : Fin k) (need : Fin k → Bool) :
    Option { j : Fin k // j ≠ c₀ } :=
  match h : (List.finRange k).find? (fun j => decide (j ≠ c₀) && need j) with
  | none => none
  | some j =>
    have hpred : (decide (j ≠ c₀) && need j) = true :=
      List.find?_some (p := fun j => decide (j ≠ c₀) && need j) h
    some ⟨j, of_decide_eq_true (Bool.and_eq_true_iff.1 hpred).1⟩

private theorem firstNeed_eq_none_iff {k : ℕ} (c₀ : Fin k) (need : Fin k → Bool) :
    firstNeed c₀ need = none ↔ ∀ j : Fin k, j ≠ c₀ → need j = false := by
  unfold firstNeed
  split
  · rename_i h
    simp only [true_iff]
    intro j hne
    have hmem : j ∈ List.finRange k := List.mem_finRange j
    have hf := List.find?_eq_none.1 h j hmem
    simp only [Bool.not_eq_true] at hf
    rw [decide_eq_true hne, Bool.true_and] at hf
    exact hf
  · rename_i j h
    simp only [reduceCtorEq, false_iff, not_forall]
    have hpred : (decide (j ≠ c₀) && need j) = true :=
      List.find?_some (p := fun j => decide (j ≠ c₀) && need j) h
    have hne : j ≠ c₀ := of_decide_eq_true (Bool.and_eq_true_iff.1 hpred).1
    have hnj : need j = true := (Bool.and_eq_true_iff.1 hpred).2
    exact ⟨j, hne, fun hall => Bool.noConfusion (hnj.symm.trans hall)⟩

private theorem firstNeed_eq_some_need {k : ℕ} {c₀ : Fin k} {need : Fin k → Bool}
    {j : Fin k} {hne : j ≠ c₀} (h : firstNeed c₀ need = some ⟨j, hne⟩) :
    need j = true := by
  unfold firstNeed at h
  split at h
  · cases h
  · rename_i j' hj'
    simp only [Option.some.injEq, Subtype.mk.injEq] at h
    subst h
    exact (Bool.and_eq_true_iff.1
      (List.find?_some (p := fun j => decide (j ≠ c₀) && need j) hj')).2

private def countNeed {k : ℕ} (c₀ : Fin k) (need : Fin k → Bool) : ℕ :=
  (Finset.univ.filter fun j : Fin k => j ≠ c₀ ∧ need j = true).card

private theorem countNeed_update_false_lt {k : ℕ} {c₀ : Fin k} {need : Fin k → Bool}
    {j : Fin k} (hne : j ≠ c₀) (hnj : need j = true) :
    countNeed c₀ (Function.update need j false) < countNeed c₀ need := by
  classical
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  constructor
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    refine ⟨hi.1, ?_⟩
    by_cases hij : i = j
    · subst hij; simp at hi
    · simpa [Function.update_of_ne hij] using hi.2
  · intro heq
    have hmem : j ∈ Finset.univ.filter (fun i : Fin k => i ≠ c₀ ∧ need i = true) := by
      simp [hne, hnj]
    rw [← heq] at hmem
    simp at hmem

/-! ### Construction A: `k-NFA → nfRCPCFA(k)` (Theorems 3 & 4, Corollary 1) -/

section ReturningCentralized

variable {k : ℕ} {α : Type u} {S : Type v}

/-- Control-component states for the returning centralized simulation of a `k`-head FA
(Theorems 3 & 4, `main.tex:395-460`). -/
inductive RetCtrlState (k : ℕ) (α : Type u) (S : Type v) : Type (max u v)
  | init
  | run (s : S) (need : Fin k → Bool) (sym : Fin k → TapeSymbol α)

/-- Head-component states for the returning centralized simulation of a `k`-head FA. -/
inductive RetHeadState (α : Type u) : Type u
  | init
  | held (σ : TapeSymbol α)

instance instFiniteRetCtrlState [Finite α] [Finite S] : Finite (RetCtrlState k α S) := by
  refine Finite.of_equiv (Unit ⊕ (S × (Fin k → Bool) × (Fin k → TapeSymbol α))) ?_
  exact
    { toFun := fun x => match x with
        | .inl () => .init
        | .inr (s, need, sym) => .run s need sym
      invFun := fun st => match st with
        | .init => .inl ()
        | .run s need sym => .inr (s, need, sym)
      left_inv := fun x => by cases x with | inl u => cases u; rfl | inr _ => rfl
      right_inv := fun st => by cases st <;> rfl }

instance instFiniteRetHeadState [Finite α] : Finite (RetHeadState α) := by
  refine Finite.of_equiv (Unit ⊕ TapeSymbol α) ?_
  exact
    { toFun := fun x => match x with | .inl () => .init | .inr σ => .held σ
      invFun := fun st => match st with | .init => .inl () | .held σ => .inr σ
      left_inv := fun x => by cases x with | inl u => cases u; rfl | inr _ => rfl
      right_inv := fun st => by cases st <;> rfl }

/-- Simulate a `k`-head FA `M` (for `k ≥ 1`) by a centralized returning `nfRCPCFA(k)`
preserving determinism (Theorems 3 & 4, `main.tex:395-460`). -/
def MultiHeadFA.toNfRCPCFA (hk : 1 ≤ k) (M : MultiHeadFA k α S) :
    NfPCFA k α (fun _ => RetCtrlState k α S ⊕ RetHeadState α) :=
  let c₀ : Fin k := ⟨0, hk⟩
  { δ := fun i st σ =>
      if hi : i = c₀ then
        match st with
        | .inr _ => ∅
        | .inl .init =>
          {(.innate (.inl (.run M.init (fun j => decide (j ≠ c₀)) (fun _ => σ))), .right)}
        | .inl (.run s need sym) =>
          match firstNeed c₀ need with
          | some ⟨j, hne⟩ =>
            {(.query (.inl (.run s need sym)) j (hi ▸ hne), .stay)}
          | none =>
            { p | ∃ (t : S) (d : Fin k → Move), (t, d) ∈ M.δ s sym ∧
                p = (.innate (.inl (.run t
                  (fun j => decide (j ≠ c₀ ∧ d j = .right))
                  (Function.update sym c₀ (if d c₀ = .right then σ else sym c₀)))), d c₀) }
      else
        match st with
        | .inl _ => ∅
        | .inr .init => {(.innate (.inr (.held σ)), .right)}
        | .inr (.held τ) => {(.innate (.inr (.held τ)), .stay)}
    κ := fun i st j s =>
      if i = c₀ then
        match st, s with
        | .inl (.run s₀ need sym), .inr (.held σ) =>
          {.inl (.run s₀ (Function.update need j false) (Function.update sym j σ))}
        | _, _ => ∅
      else ∅
    init := fun i => if i = c₀ then .inl .init else .inr .init
    accept := fun i =>
      if i = c₀ then
        { st | ∃ s need sym, st = .inl (.run s need sym) ∧ s ∈ M.accept ∧
            ∀ j, j ≠ c₀ → need j = false }
      else ∅ }

theorem MultiHeadFA.isCentralized_toNfRCPCFA (hk : 1 ≤ k) (M : MultiHeadFA k α S) :
    (M.toNfRCPCFA hk).IsCentralized := by
  refine (NfPCFA.isCentralized_iff _).2 ⟨⟨0, hk⟩, (NfPCFA.isCentralizedAt_iff _ ⟨0, hk⟩).2 ?_⟩
  intro i hne st σ st' d hmem
  simp only [MultiHeadFA.toNfRCPCFA, hne, ↓reduceDIte] at hmem
  cases st with
  | inl _ => exact False.elim hmem
  | inr hs =>
    cases hs with
    | init =>
      rw [Set.mem_singleton_iff] at hmem
      rcases Prod.mk.inj hmem with ⟨rfl, _⟩; rfl
    | held τ =>
      rw [Set.mem_singleton_iff] at hmem
      rcases Prod.mk.inj hmem with ⟨rfl, _⟩; rfl

theorem MultiHeadFA.isDeterministic_toNfRCPCFA (hk : 1 ≤ k) {M : MultiHeadFA k α S}
    (hdet : M.IsDeterministic) : (M.toNfRCPCFA hk).IsDeterministic := by
  rw [MultiHeadFA.isDeterministic_iff] at hdet
  rw [NfPCFA.isDeterministic_iff, NfPCFA.isSingleValuedKappa_iff]
  refine ⟨fun i st σ => ?_, fun i st j s => ?_⟩
  · by_cases hi : i = ⟨0, hk⟩
    · simp only [MultiHeadFA.toNfRCPCFA, hi, ↓reduceDIte]
      cases st with
      | inr _ => exact Set.subsingleton_empty
      | inl cs =>
        cases cs with
        | init => exact Set.subsingleton_singleton
        | run s need sym =>
          dsimp only
          cases hfn : firstNeed ⟨0, hk⟩ need with
          | some jh => exact Set.subsingleton_singleton
          | none =>
            rintro p₁ ⟨t₁, d₁, h1, rfl⟩ p₂ ⟨t₂, d₂, h2, rfl⟩
            have heq := hdet s sym h1 h2
            rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
            rfl
    · simp only [MultiHeadFA.toNfRCPCFA, hi, ↓reduceDIte]
      cases st with
      | inl _ => exact Set.subsingleton_empty
      | inr hs => cases hs <;> exact Set.subsingleton_singleton
  · by_cases hi : i = ⟨0, hk⟩
    · simp only [MultiHeadFA.toNfRCPCFA, hi, ↓reduceIte]
      cases st with
      | inr _ => exact Set.subsingleton_empty
      | inl cs =>
        cases cs with
        | init => exact Set.subsingleton_empty
        | run _ _ _ =>
          cases s with
          | inl _ => exact Set.subsingleton_empty
          | inr hs =>
            cases hs with
            | init => exact Set.subsingleton_empty
            | held _ => exact Set.subsingleton_singleton
    · simp only [MultiHeadFA.toNfRCPCFA, hi, ↓reduceIte]
      exact Set.subsingleton_empty

/-- Simulation invariant for Construction A (`MultiHeadFA.toNfRCPCFA`):
`RetInv hk cM cA` holds when `cA` is in an innate state after the initialization step and is
either ready to simulate `M.Step` from `cM` (when all `need j = false`) or mid-query-round
collecting updated symbols from the head components `j` with `need j = true`. -/
private def RetInv (hk : 1 ≤ k) (cM : MultiHeadFAConfig k α S)
    (cA : NfPCFAConfig k α (fun _ => RetCtrlState k α S ⊕ RetHeadState α)) : Prop :=
  ∃ (need : Fin k → Bool) (sym : Fin k → TapeSymbol α),
    cA.state ⟨0, hk⟩ = .innate (.inl (.run cM.state need sym)) ∧
    cA.tape ⟨0, hk⟩ = advanceTape (cM.tape ⟨0, hk⟩) .right ∧
    sym ⟨0, hk⟩ = headSym (cM.tape ⟨0, hk⟩) ∧
    ∀ j : Fin k, j ≠ ⟨0, hk⟩ →
      if need j = true then
        cA.state j = .innate (.inr (.held (headSym (cM.tape j)))) ∧
        cA.tape j = advanceTape (cM.tape j) .right
      else
        sym j = headSym (cM.tape j) ∧
        ((cA.state j = .innate (.inr .init) ∧
          cA.tape j = advanceTape (cM.tape j) .right) ∨
         (cA.state j = .innate (.inr (.held (headSym (advanceTape (cM.tape j) .right)))) ∧
          cA.tape j = advanceTape (advanceTape (cM.tape j) .right) .right))

private theorem retInv_allInnate {hk : 1 ≤ k} {cM : MultiHeadFAConfig k α S}
    {cA : NfPCFAConfig k α (fun _ => RetCtrlState k α S ⊕ RetHeadState α)}
    (h : RetInv hk cM cA) : cA.AllInnate := by
  rcases h with ⟨need, sym, hc0, _, _, hheads⟩
  rw [NfPCFAConfig.allInnate_iff]
  intro i
  by_cases hi : i = ⟨0, hk⟩
  · rw [hi, hc0]; rfl
  · have hhi := hheads i hi
    by_cases hn : need i = true
    · simp only [hn, ↓reduceIte] at hhi
      rw [hhi.1]; rfl
    · simp only [hn] at hhi
      rcases hhi.2 with ⟨hs, _⟩ | ⟨hs, _⟩ <;> rw [hs] <;> rfl

/-- In `RetInv`, executing one query-and-communication pair clears `firstNeed` and preserves
`RetInv` on the exact same `cM`. -/
private theorem retInv_query_step (hk : 1 ≤ k) (M : MultiHeadFA k α S)
    {cM : MultiHeadFAConfig k α S}
    {cA : NfPCFAConfig k α (fun _ => RetCtrlState k α S ⊕ RetHeadState α)}
    {need : Fin k → Bool} {sym : Fin k → TapeSymbol α}
    (hc0 : cA.state ⟨0, hk⟩ = .innate (.inl (.run cM.state need sym)))
    (ht0 : cA.tape ⟨0, hk⟩ = advanceTape (cM.tape ⟨0, hk⟩) .right)
    (hs0 : sym ⟨0, hk⟩ = headSym (cM.tape ⟨0, hk⟩))
    (hheads : ∀ j : Fin k, j ≠ ⟨0, hk⟩ →
      if need j = true then
        cA.state j = .innate (.inr (.held (headSym (cM.tape j)))) ∧
        cA.tape j = advanceTape (cM.tape j) .right
      else
        sym j = headSym (cM.tape j) ∧
        ((cA.state j = .innate (.inr .init) ∧
          cA.tape j = advanceTape (cM.tape j) .right) ∨
         (cA.state j = .innate (.inr (.held (headSym (advanceTape (cM.tape j) .right)))) ∧
          cA.tape j = advanceTape (advanceTape (cM.tape j) .right) .right)))
    {j₀ : Fin k} {hne₀ : j₀ ≠ ⟨0, hk⟩}
    (hfn : firstNeed ⟨0, hk⟩ need = some ⟨j₀, hne₀⟩) :
    ∃ cA' : NfPCFAConfig k α (fun _ => RetCtrlState k α S ⊕ RetHeadState α),
      Relation.ReflTransGen ((M.toNfRCPCFA hk).Step true) cA cA' ∧
      cA'.state ⟨0, hk⟩ = .innate (.inl (.run cM.state (Function.update need j₀ false)
        (Function.update sym j₀ (headSym (cM.tape j₀))))) ∧
      cA'.tape ⟨0, hk⟩ = advanceTape (cM.tape ⟨0, hk⟩) .right ∧
      (Function.update sym j₀ (headSym (cM.tape j₀))) ⟨0, hk⟩ = headSym (cM.tape ⟨0, hk⟩) ∧
      ∀ j : Fin k, j ≠ ⟨0, hk⟩ →
        if Function.update need j₀ false j = true then
          cA'.state j = .innate (.inr (.held (headSym (cM.tape j)))) ∧
          cA'.tape j = advanceTape (cM.tape j) .right
        else
          Function.update sym j₀ (headSym (cM.tape j₀)) j = headSym (cM.tape j) ∧
          ((cA'.state j = .innate (.inr .init) ∧
            cA'.tape j = advanceTape (cM.tape j) .right) ∨
           (cA'.state j = .innate (.inr (.held (headSym (advanceTape (cM.tape j) .right)))) ∧
            cA'.tape j = advanceTape (advanceTape (cM.tape j) .right) .right)) := by
  have hnj0 : need j₀ = true := firstNeed_eq_some_need hfn
  have hinn : cA.AllInnate := retInv_allInnate ⟨need, sym, hc0, ht0, hs0, hheads⟩
  let cMid : NfPCFAConfig k α (fun _ => RetCtrlState k α S ⊕ RetHeadState α) :=
    { state := fun i =>
        if hi : i = ⟨0, hk⟩ then
          .query (.inl (.run cM.state need sym)) j₀ (hi ▸ hne₀)
        else
          match (cA.state i).innateState with
          | .inr .init => .innate (.inr (.held (headSym (cA.tape i))))
          | .inr (.held τ) => .innate (.inr (.held τ))
          | .inl _ => .innate (.inr .init)
      tape := fun i =>
        if i = ⟨0, hk⟩ then cA.tape ⟨0, hk⟩
        else
          match (cA.state i).innateState with
          | .inr .init => advanceTape (cA.tape i) .right
          | _ => cA.tape i }
  let cA' : NfPCFAConfig k α (fun _ => RetCtrlState k α S ⊕ RetHeadState α) :=
    { state := fun i =>
        if i = ⟨0, hk⟩ then
          .innate (.inl (.run cM.state (Function.update need j₀ false)
            (Function.update sym j₀ (headSym (cM.tape j₀)))))
        else if i = j₀ then .innate (.inr .init)
        else cMid.state i
      tape := cMid.tape }
  have hmid_j0 : cMid.state j₀ = .innate (.inr (.held (headSym (cM.tape j₀)))) ∧
      cMid.tape j₀ = advanceTape (cM.tape j₀) .right := by
    have hj0 := hheads j₀ hne₀
    simp only [hnj0, ↓reduceIte] at hj0
    simp [cMid, hne₀, hj0.1, hj0.2]
  have hs1 : (M.toNfRCPCFA hk).Step true cA cMid := by
    apply NfPCFA.Step.ordinary hinn
    intro i
    by_cases hi : i = ⟨0, hk⟩
    · subst hi
      refine ⟨.stay, ?_, by simp [cMid]⟩
      simp only [hc0, CompState.innateState_innate, MultiHeadFA.toNfRCPCFA, ↓reduceDIte, hfn, cMid]
      rfl
    · have hhi := hheads i hi
      by_cases hni : need i = true
      · simp only [hni, ↓reduceIte] at hhi
        refine ⟨.stay, ?_, by simp [cMid, hi, hhi.1]⟩
        simp only [hhi.1, CompState.innateState_innate, MultiHeadFA.toNfRCPCFA, hi, ↓reduceDIte,
          cMid]
        rfl
      · simp only [hni] at hhi
        rcases hhi.2 with ⟨hst, htp⟩ | ⟨hst, htp⟩
        · refine ⟨.right, ?_, by simp [cMid, hi, hst]⟩
          simp only [hst, CompState.innateState_innate, MultiHeadFA.toNfRCPCFA, hi, ↓reduceDIte,
            cMid]
          rfl
        · refine ⟨.stay, ?_, by simp [cMid, hi, hst]⟩
          simp only [hst, CompState.innateState_innate, MultiHeadFA.toNfRCPCFA, hi, ↓reduceDIte,
            cMid]
          rfl
  have hq_iff : ∀ i : Fin k, cMid.IsQueried i ↔ i = j₀ := by
    intro i
    rw [NfPCFAConfig.isQueried_iff]
    constructor
    · rintro ⟨m, _, _, hm⟩
      by_cases hmc : m = ⟨0, hk⟩
      · subst hmc
        simp only [cMid, ↓reduceDIte, CompState.query.injEq] at hm
        exact hm.2.symm
      · simp only [cMid, hmc, ↓reduceDIte] at hm
        cases hst : (cA.state m).innateState with
        | inl _ => simp only [hst] at hm; cases hm
        | inr hs => cases hs <;> (simp only [hst] at hm; cases hm)
    · rintro rfl
      exact ⟨⟨0, hk⟩, .inl (.run cM.state need sym), hne₀, by simp [cMid]⟩
  have hs2 : (M.toNfRCPCFA hk).Step true cMid cA' := by
    refine NfPCFA.Step.comm ⟨⟨0, hk⟩, by simp [cMid]⟩ rfl ?_
    intro i
    by_cases hi : i = ⟨0, hk⟩
    · subst hi
      refine ⟨.inl (.run cM.state (Function.update need j₀ false)
          (Function.update sym j₀ (headSym (cM.tape j₀)))),
        by simp [cA'], ?_, ?_⟩
      · rintro ⟨_, hq⟩
        exact False.elim (hne₀ ((hq_iff ⟨0, hk⟩).1 hq).symm)
      · intro _
        have hst0 : cMid.state ⟨0, hk⟩ = .query (.inl (.run cM.state need sym)) j₀ hne₀ := by
          simp [cMid]
        rw [hst0]
        dsimp only
        rw [hmid_j0.1]
        simp only [CompState.innateState_innate, MultiHeadFA.toNfRCPCFA, ↓reduceIte]
        rfl
    · by_cases hij : i = j₀
      · subst hij
        refine ⟨.inr .init, by simp [cA', hne₀], fun _ => by simp [MultiHeadFA.toNfRCPCFA, hne₀],
          fun hn => False.elim (hn ⟨rfl, (hq_iff i).2 rfl⟩)⟩
      · have hmid_inn : ∃ p, cMid.state i = .innate p := by
          simp only [cMid, hi, ↓reduceDIte]
          cases (cA.state i).innateState with
          | inl _ => exact ⟨.inr .init, rfl⟩
          | inr hs => cases hs with | init => exact ⟨_, rfl⟩ | held _ => exact ⟨_, rfl⟩
        rcases hmid_inn with ⟨p, hp⟩
        refine ⟨p, by simp [cA', hi, hij, hp], ?_, ?_⟩
        · rintro ⟨_, hq⟩
          exact False.elim (hij ((hq_iff i).1 hq))
        · intro _; rw [hp]
  refine ⟨cA', .head hs1 (.head hs2 .refl), by simp [cA'], by simp [cA', cMid, ht0],
    by rw [Function.update_of_ne hne₀.symm, hs0], ?_⟩
  intro j hne
  by_cases hj : j = j₀
  · subst hj
    simp only [Function.update_self, Bool.false_eq_true, ↓reduceIte]
    exact ⟨trivial, Or.inl ⟨by simp [cA', hne₀], by simpa [cA'] using hmid_j0.2⟩⟩
  · simp only [Function.update_of_ne hj]
    have hhj := hheads j hne
    by_cases hnj : need j = true
    · simp only [hnj, ↓reduceIte] at hhj ⊢
      exact ⟨by simp [cA', hne, hj, cMid, hhj.1], by simp [cA', cMid, hne, hhj.1, hhj.2]⟩
    · simp only [hnj] at hhj ⊢
      refine ⟨hhj.1, Or.inr ?_⟩
      rcases hhj.2 with ⟨hst, htp⟩ | ⟨hst, htp⟩
      · exact ⟨by simp [cA', hne, hj, cMid, hst, htp], by simp [cA', cMid, hne, hst, htp]⟩
      · exact ⟨by simp [cA', hne, hj, cMid, hst], by simp [cA', cMid, hne, hst, htp]⟩

/-- Drain all pending queries (`need j = true`) in `RetInv`, reaching a ready configuration
with `need = all false`. -/
private theorem retInv_drain (hk : 1 ≤ k) (M : MultiHeadFA k α S) :
    ∀ m (cM : MultiHeadFAConfig k α S)
      (cA : NfPCFAConfig k α (fun _ => RetCtrlState k α S ⊕ RetHeadState α))
      (need : Fin k → Bool) (sym : Fin k → TapeSymbol α),
      countNeed ⟨0, hk⟩ need = m →
      cA.state ⟨0, hk⟩ = .innate (.inl (.run cM.state need sym)) →
      cA.tape ⟨0, hk⟩ = advanceTape (cM.tape ⟨0, hk⟩) .right →
      sym ⟨0, hk⟩ = headSym (cM.tape ⟨0, hk⟩) →
      (∀ j : Fin k, j ≠ ⟨0, hk⟩ →
        if need j = true then
          cA.state j = .innate (.inr (.held (headSym (cM.tape j)))) ∧
          cA.tape j = advanceTape (cM.tape j) .right
        else
          sym j = headSym (cM.tape j) ∧
          ((cA.state j = .innate (.inr .init) ∧
            cA.tape j = advanceTape (cM.tape j) .right) ∨
           (cA.state j = .innate (.inr (.held (headSym (advanceTape (cM.tape j) .right)))) ∧
            cA.tape j = advanceTape (advanceTape (cM.tape j) .right) .right))) →
      ∃ cA' : NfPCFAConfig k α (fun _ => RetCtrlState k α S ⊕ RetHeadState α),
        Relation.ReflTransGen ((M.toNfRCPCFA hk).Step true) cA cA' ∧
        ∃ need' : Fin k → Bool,
          (∀ j : Fin k, j ≠ ⟨0, hk⟩ → need' j = false) ∧
          cA'.state ⟨0, hk⟩ = .innate (.inl (.run cM.state need' (fun i => headSym (cM.tape i)))) ∧
          cA'.tape ⟨0, hk⟩ = advanceTape (cM.tape ⟨0, hk⟩) .right ∧
          ∀ j : Fin k, j ≠ ⟨0, hk⟩ →
            (cA'.state j = .innate (.inr .init) ∧
              cA'.tape j = advanceTape (cM.tape j) .right) ∨
            (cA'.state j = .innate (.inr (.held (headSym (advanceTape (cM.tape j) .right)))) ∧
              cA'.tape j = advanceTape (advanceTape (cM.tape j) .right) .right) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro cM cA need sym hm hc0 ht0 hs0 hheads
    cases hfn : firstNeed ⟨0, hk⟩ need with
    | none =>
      have hall := (firstNeed_eq_none_iff ⟨0, hk⟩ need).1 hfn
      have hsym_eq : sym = fun i => headSym (cM.tape i) := by
        funext i
        by_cases hi : i = ⟨0, hk⟩
        · rw [hi, hs0]
        · have hhi := hheads i hi
          simp only [hall i hi, Bool.false_eq_true, ↓reduceIte] at hhi
          exact hhi.1
      subst hsym_eq
      refine ⟨cA, .refl, need, hall, hc0, ht0, fun j hne => ?_⟩
      have hhj := hheads j hne
      simp only [hall j hne, Bool.false_eq_true, ↓reduceIte] at hhj
      exact hhj.2
    | some jh =>
      rcases jh with ⟨j₀, hne₀⟩
      rcases retInv_query_step hk M hc0 ht0 hs0 hheads hfn with
        ⟨cA₁, hr₁, hc0₁, ht0₁, hs0₁, hheads₁⟩
      have hlt : countNeed ⟨0, hk⟩ (Function.update need j₀ false) < m :=
        hm ▸ countNeed_update_false_lt hne₀ (firstNeed_eq_some_need hfn)
      rcases ih _ hlt cM cA₁ _ _ rfl hc0₁ ht0₁ hs0₁ hheads₁ with
        ⟨cA₂, hr₂, need', hall', hc0₂, ht0₂, hheads₂⟩
      exact ⟨cA₂, hr₁.trans hr₂, need', hall', hc0₂, ht0₂, hheads₂⟩

theorem MultiHeadFA.language_toNfRCPCFA (hk : 1 ≤ k) (M : MultiHeadFA k α S) :
    (M.toNfRCPCFA hk).language true = M.language := by
  ext w
  rw [NfPCFA.mem_language_iff, MultiHeadFA.mem_language_iff,
    NfPCFA.accepts_iff, MultiHeadFA.accepts_iff]
  constructor
  · -- Soundness: every accepting run of `M.toNfRCPCFA hk` projects to an accepting run of `M`
    rintro ⟨cEnd, hreach, hacc⟩
    rw [NfPCFA.isAcceptingConfig_iff] at hacc
    -- Track the stronger reachability invariant from `initConfig w`
    let ReachInv (c : NfPCFAConfig k α (fun _ => RetCtrlState k α S ⊕ RetHeadState α)) : Prop :=
      c = (M.toNfRCPCFA hk).initConfig w ∨
      (∃ cM, Relation.ReflTransGen M.Step (M.initConfig w) cM ∧ RetInv hk cM c) ∨
      (∃ (cM : MultiHeadFAConfig k α S) (need : Fin k → Bool) (sym : Fin k → TapeSymbol α)
          (j₀ : Fin k) (hne₀ : j₀ ≠ ⟨0, hk⟩),
        Relation.ReflTransGen M.Step (M.initConfig w) cM ∧
        firstNeed ⟨0, hk⟩ need = some ⟨j₀, hne₀⟩ ∧
        c.state ⟨0, hk⟩ = .query (.inl (.run cM.state need sym)) j₀ hne₀ ∧
        c.tape ⟨0, hk⟩ = advanceTape (cM.tape ⟨0, hk⟩) .right ∧
        sym ⟨0, hk⟩ = headSym (cM.tape ⟨0, hk⟩) ∧
        ∀ j : Fin k, j ≠ ⟨0, hk⟩ →
          if need j = true then
            c.state j = .innate (.inr (.held (headSym (cM.tape j)))) ∧
            c.tape j = advanceTape (cM.tape j) .right
          else
            sym j = headSym (cM.tape j) ∧
            c.state j = .innate (.inr (.held (headSym (advanceTape (cM.tape j) .right)))) ∧
            c.tape j = advanceTape (advanceTape (cM.tape j) .right) .right)
    have hinv : ∀ c₁ c₂, Relation.ReflTransGen ((M.toNfRCPCFA hk).Step true) c₁ c₂ →
        ReachInv c₁ → ReachInv c₂ := by
      intro c₁ c₂ hr
      induction hr with
      | refl => exact id
      | @tail cm cn _ hstep ih =>
        intro h1
        have hm := ih h1
        rcases hm with rfl | ⟨cM, hrcM, need, sym, hc0, ht0, hs0, hheads⟩ |
            ⟨cM, need, sym, j₀, hne₀, hrcM, hfn, hc0, ht0, hs0, hheads⟩
        · -- Step from `initConfig w`
          cases hstep with
          | comm hq _ _ =>
            rcases hq with ⟨i, hi⟩
            simp at hi
          | ordinary _ hord =>
            right; left
            refine ⟨M.initConfig w, .refl, fun j => decide (j ≠ ⟨0, hk⟩),
              fun _ => headSym w, ?_, ?_,
              rfl, ?_⟩
            · rcases hord ⟨0, hk⟩ with ⟨d, hm0, _⟩
              simp only [NfPCFA.initConfig_state, NfPCFA.initConfig_tape,
                CompState.innateState_innate, MultiHeadFA.toNfRCPCFA, ↓reduceDIte, ↓reduceIte,
                Set.mem_singleton_iff] at hm0
              exact congrArg Prod.fst hm0
            · rcases hord ⟨0, hk⟩ with ⟨d, hm0, ht⟩
              simp only [NfPCFA.initConfig_state, NfPCFA.initConfig_tape,
                CompState.innateState_innate, MultiHeadFA.toNfRCPCFA, ↓reduceDIte, ↓reduceIte,
                Set.mem_singleton_iff] at hm0
              have hd : d = .right := congrArg Prod.snd hm0
              simpa [hd] using ht
            · intro j hne
              simp only [show decide (j ≠ ⟨0, hk⟩) = true from decide_eq_true hne, ↓reduceIte]
              rcases hord j with ⟨d, hmj, htj⟩
              simp only [NfPCFA.initConfig_state, NfPCFA.initConfig_tape,
                CompState.innateState_innate, MultiHeadFA.toNfRCPCFA, hne, ↓reduceDIte, ↓reduceIte,
                Set.mem_singleton_iff] at hmj
              rcases Prod.mk.inj hmj with ⟨hs', rfl⟩
              exact ⟨hs', htj⟩
        · -- Step from an innate `RetInv` configuration
          cases hstep with
          | comm hq _ _ =>
            have hinn := retInv_allInnate ⟨need, sym, hc0, ht0, hs0, hheads⟩
            rcases hq with ⟨i, hi⟩
            have := (NfPCFAConfig.allInnate_iff _).1 hinn i
            rw [hi] at this; exact Bool.noConfusion this
          | ordinary _ hord =>
            have hhead_step : ∀ j : Fin k, j ≠ ⟨0, hk⟩ →
                if need j = true then
                  cn.state j = .innate (.inr (.held (headSym (cM.tape j)))) ∧
                  cn.tape j = advanceTape (cM.tape j) .right
                else
                  cn.state j = .innate (.inr (.held (headSym (advanceTape (cM.tape j) .right)))) ∧
                  cn.tape j = advanceTape (advanceTape (cM.tape j) .right) .right := by
              intro j hne
              have hhj := hheads j hne
              rcases hord j with ⟨d, hmj, htj⟩
              by_cases hnj : need j = true
              · simp only [hnj, ↓reduceIte] at hhj ⊢
                simp only [hhj.1, CompState.innateState_innate, MultiHeadFA.toNfRCPCFA, hne,
                  ↓reduceDIte, Set.mem_singleton_iff] at hmj
                rcases Prod.mk.inj hmj with ⟨hs', rfl⟩
                exact ⟨hs', by simpa [hhj.2] using htj⟩
              · simp only [hnj] at hhj ⊢
                rcases hhj.2 with ⟨hst, htp⟩ | ⟨hst, htp⟩
                · simp only [hst, CompState.innateState_innate, MultiHeadFA.toNfRCPCFA, hne,
                    ↓reduceDIte, Set.mem_singleton_iff] at hmj
                  rcases Prod.mk.inj hmj with ⟨hs', rfl⟩
                  exact ⟨by simpa [htp] using hs', by simpa [htp] using htj⟩
                · simp only [hst, CompState.innateState_innate, MultiHeadFA.toNfRCPCFA, hne,
                    ↓reduceDIte, Set.mem_singleton_iff] at hmj
                  rcases Prod.mk.inj hmj with ⟨hs', rfl⟩
                  exact ⟨hs', by simpa [htp] using htj⟩
            cases hfn : firstNeed ⟨0, hk⟩ need with
            | some jh =>
              rcases jh with ⟨j₀, hne₀⟩
              right; right
              rcases hord ⟨0, hk⟩ with ⟨d0, hm0, ht0'⟩
              simp only [hc0, CompState.innateState_innate, MultiHeadFA.toNfRCPCFA, ↓reduceDIte,
                hfn, Set.mem_singleton_iff] at hm0
              rcases Prod.mk.inj hm0 with ⟨hs', rfl⟩
              refine ⟨cM, need, sym, j₀, hne₀, hrcM, hfn, hs',
                by simpa [ht0] using ht0', hs0, fun j hne => ?_⟩
              have hhj := hheads j hne
              have hstepj := hhead_step j hne
              by_cases hnj : need j = true
              · simp only [hnj, ↓reduceIte] at hstepj ⊢; exact hstepj
              · simp only [hnj] at hhj hstepj ⊢; exact ⟨hhj.1, hstepj⟩
            | none =>
              have hall := (firstNeed_eq_none_iff ⟨0, hk⟩ need).1 hfn
              have hsym_eq : sym = fun i => headSym (cM.tape i) := by
                funext i
                by_cases hi : i = ⟨0, hk⟩
                · rw [hi, hs0]
                · have hhi := hheads i hi
                  simp only [hall i hi, Bool.false_eq_true, ↓reduceIte] at hhi
                  exact hhi.1
              rcases hord ⟨0, hk⟩ with ⟨d0, hm0, ht0'⟩
              simp only [hc0, CompState.innateState_innate, MultiHeadFA.toNfRCPCFA, ↓reduceDIte,
                hfn] at hm0
              rcases hm0 with ⟨t, d, htM, hpair⟩
              rcases Prod.mk.inj hpair with ⟨hcn0, hd0⟩
              let cM' : MultiHeadFAConfig k α S :=
                { state := t, tape := fun i => advanceTape (cM.tape i) (d i) }
              have hstepM : M.Step cM cM' := (MultiHeadFA.step_iff _ _ _).2
                ⟨d, by simpa [hsym_eq] using htM, fun _ => rfl⟩
              right; left
              refine ⟨cM', .tail hrcM hstepM,
                fun j => decide (j ≠ ⟨0, hk⟩ ∧ d j = .right),
                Function.update sym ⟨0, hk⟩
                  (if d ⟨0, hk⟩ = .right then headSym (cm.tape ⟨0, hk⟩) else sym ⟨0, hk⟩),
                hcn0, ?_, ?_, ?_⟩
              · rw [ht0', hd0, ht0]
                cases hd : d ⟨0, hk⟩ <;> simp [cM', hd]
              · rw [Function.update_self]
                cases hd : d ⟨0, hk⟩ with
                | stay => simp [cM', hd, hs0]
                | right => simp [cM', hd, ht0]
              · intro j hne
                have hstepj := hhead_step j hne
                simp only [hall j hne, Bool.false_eq_true, ↓reduceIte] at hstepj
                have hsymj : Function.update sym ⟨0, hk⟩
                    (if d ⟨0, hk⟩ = .right then headSym (cm.tape ⟨0, hk⟩) else sym ⟨0, hk⟩) j =
                    headSym (cM.tape j) := by
                  rw [Function.update_of_ne hne, hsym_eq]
                cases hdj : d j with
                | stay =>
                  simp only [hdj, reduceCtorEq, and_false, decide_false, Bool.false_eq_true,
                    ↓reduceIte]
                  exact ⟨by simpa [cM', hdj] using hsymj, Or.inr (by simpa [cM', hdj] using hstepj)⟩
                | right =>
                  simp only [show decide (j ≠ ⟨0, hk⟩ ∧ d j = .right) = true from
                    decide_eq_true ⟨hne, hdj⟩, ↓reduceIte]
                  simpa [cM', hdj] using hstepj
        · -- Communication step from a querying configuration
          cases hstep with
          | ordinary hinn _ =>
            have := (NfPCFAConfig.allInnate_iff _).1 hinn ⟨0, hk⟩
            rw [hc0] at this; exact Bool.noConfusion this
          | comm _ htape hstate =>
            have hnj0 : need j₀ = true := firstNeed_eq_some_need hfn
            have hj0 := hheads j₀ hne₀
            simp only [hnj0, ↓reduceIte] at hj0
            have hq_iff : ∀ i : Fin k, cm.IsQueried i ↔ i = j₀ := by
              intro i
              rw [NfPCFAConfig.isQueried_iff]
              constructor
              · rintro ⟨l, _, _, hl⟩
                by_cases hlc : l = ⟨0, hk⟩
                · subst hlc
                  rw [hc0] at hl
                  exact (CompState.query.inj hl).2.symm
                · have hhl := hheads l hlc
                  by_cases hnl : need l = true
                  · simp only [hnl, ↓reduceIte] at hhl; rw [hhl.1] at hl; cases hl
                  · simp only [hnl] at hhl; rw [hhl.2.1] at hl; cases hl
              · rintro rfl
                exact ⟨⟨0, hk⟩, .inl (.run cM.state need sym), hne₀, hc0⟩
            right; left
            refine ⟨cM, hrcM, Function.update need j₀ false,
              Function.update sym j₀ (headSym (cM.tape j₀)), ?_, ?_, ?_, ?_⟩
            · rcases hstate ⟨0, hk⟩ with ⟨p, hp, _, hn⟩
              have hnot : ¬ (true = true ∧ cm.IsQueried ⟨0, hk⟩) := by
                rintro ⟨_, hq⟩; exact hne₀ ((hq_iff ⟨0, hk⟩).1 hq).symm
              have hni := hn hnot
              simp only [hc0, hj0.1, CompState.innateState_innate, MultiHeadFA.toNfRCPCFA,
                ↓reduceIte, Set.mem_singleton_iff] at hni
              rw [hp, hni]
            · rw [htape, ht0]
            · rw [Function.update_of_ne hne₀.symm, hs0]
            · intro j hne
              by_cases hj : j = j₀
              · subst hj
                simp only [Function.update_self, Bool.false_eq_true, ↓reduceIte]
                rcases hstate j with ⟨p, hp, hy, _⟩
                have hp_eq := hy ⟨rfl, (hq_iff j).2 rfl⟩
                simp only [MultiHeadFA.toNfRCPCFA, hne₀, ↓reduceIte] at hp_eq
                exact ⟨trivial, Or.inl ⟨by rw [hp, hp_eq], by rw [htape, hj0.2]⟩⟩
              · simp only [Function.update_of_ne hj]
                rcases hstate j with ⟨p, hp, _, hn⟩
                have hnot : ¬ (true = true ∧ cm.IsQueried j) := by
                  rintro ⟨_, hq⟩; exact hj ((hq_iff j).1 hq)
                have hni := hn hnot
                have hhj := hheads j hne
                by_cases hnj : need j = true
                · simp only [hnj, ↓reduceIte] at hhj ⊢
                  rw [hhj.1] at hni
                  exact ⟨by rw [hp, hni], by rw [htape, hhj.2]⟩
                · simp only [hnj] at hhj ⊢
                  rw [hhj.2.1] at hni
                  exact ⟨hhj.1, Or.inr ⟨by rw [hp, hni], by rw [htape, hhj.2.2]⟩⟩
    have hEnd := hinv _ _ hreach (Or.inl rfl)
    rcases hEnd with hinit | ⟨cM, hrcM, need, sym, hc0, ht0, hs0, hheads⟩ |
        ⟨_, _, _, _, _, _, _, hc0, _, _, _⟩
    · rcases hacc.2 with ⟨i, hiacc, _⟩
      by_cases hi : i = ⟨0, hk⟩
      · subst hi
        simp only [hinit, NfPCFA.initConfig_state, CompState.innateState_innate,
          MultiHeadFA.toNfRCPCFA, ↓reduceIte] at hiacc
        rcases hiacc with ⟨_, _, _, hcontra, _⟩
        cases hcontra
      · simp [MultiHeadFA.toNfRCPCFA, hi] at hiacc
    · rcases hacc.2 with ⟨i, hiacc, hiδ⟩
      by_cases hi : i = ⟨0, hk⟩
      · subst hi
        simp only [hc0, CompState.innateState_innate, MultiHeadFA.toNfRCPCFA, ↓reduceIte,
          ↓reduceDIte] at hiacc hiδ
        rcases hiacc with ⟨s', need', sym', hst_eq, hsacc, hall⟩
        have hrun_eq := Sum.inl.inj hst_eq
        cases hrun_eq
        have hfn : firstNeed ⟨0, hk⟩ need = none := (firstNeed_eq_none_iff ⟨0, hk⟩ need).2 hall
        simp only [hfn] at hiδ
        have hsym_eq : sym = fun j => headSym (cM.tape j) := by
          funext j
          by_cases hj : j = ⟨0, hk⟩
          · rw [hj, hs0]
          · have hhj := hheads j hj
            simp only [hall j hj, Bool.false_eq_true, ↓reduceIte] at hhj
            exact hhj.1
        refine ⟨cM, hrcM, (MultiHeadFA.isAcceptingConfig_iff _ _).2 ⟨hsacc, ?_⟩⟩
        ext ⟨t, d⟩
        simp only [Set.mem_empty_iff_false, iff_false]
        intro hmem
        have : (CompState.innate (.inl (.run t (fun j => decide (j ≠ ⟨0, hk⟩ ∧ d j = .right))
            (Function.update sym ⟨0, hk⟩
              (if d ⟨0, hk⟩ = .right then headSym (cEnd.tape ⟨0, hk⟩) else sym ⟨0, hk⟩)))),
            d ⟨0, hk⟩) ∈ (M.toNfRCPCFA hk).δ ⟨0, hk⟩ (.inl (.run cM.state need sym))
            (headSym (cEnd.tape ⟨0, hk⟩)) := by
          simp only [MultiHeadFA.toNfRCPCFA, ↓reduceDIte, hfn]
          exact ⟨t, d, by simpa [hsym_eq] using hmem, rfl⟩
        simp only [MultiHeadFA.toNfRCPCFA, ↓reduceDIte, hfn] at this
        rw [hiδ] at this
        exact this
      · simp [MultiHeadFA.toNfRCPCFA, hi] at hiacc
    · have := (NfPCFAConfig.allInnate_iff _).1 hacc.1 ⟨0, hk⟩
      rw [hc0] at this; exact Bool.noConfusion this
  · -- Completeness: every accepting run of `M` is simulated by `M.toNfRCPCFA hk`
    rintro ⟨cM, hreach, hacc⟩
    rw [MultiHeadFA.isAcceptingConfig_iff] at hacc
    -- First step from `initConfig w` and drain the initial query round
    let cAfterInit : NfPCFAConfig k α (fun _ => RetCtrlState k α S ⊕ RetHeadState α) :=
      { state := fun i =>
          if i = ⟨0, hk⟩ then
            .innate (.inl (.run M.init (fun j => decide (j ≠ ⟨0, hk⟩)) (fun _ => headSym w)))
          else .innate (.inr (.held (headSym w)))
        tape := fun _ => advanceTape w .right }
    have hstep0 : (M.toNfRCPCFA hk).Step true ((M.toNfRCPCFA hk).initConfig w) cAfterInit := by
      apply NfPCFA.Step.ordinary ((M.toNfRCPCFA hk).initConfig_allInnate w)
      intro i
      by_cases hi : i = ⟨0, hk⟩
      · subst hi
        refine ⟨.right, ?_, rfl⟩
        simp [MultiHeadFA.toNfRCPCFA, cAfterInit]
      · refine ⟨.right, ?_, rfl⟩
        simp [MultiHeadFA.toNfRCPCFA, hi, cAfterInit]
    rcases retInv_drain hk M _ (M.initConfig w) cAfterInit
        (fun j => decide (j ≠ ⟨0, hk⟩)) (fun _ => headSym w) rfl
        (by simp [cAfterInit]) (by simp [cAfterInit]) rfl
        (fun j hne => by simp [cAfterInit, hne]) with
      ⟨cStart, hrStart, need0, hall0, hc0_0, ht0_0, hheads0⟩
    -- Induct along `hreach` maintaining a drained `RetInv` configuration
    have hsim : ∀ cM₁ cM₂, Relation.ReflTransGen M.Step cM₁ cM₂ →
        ∀ cA₁ need₁, (∀ j, j ≠ ⟨0, hk⟩ → need₁ j = false) →
        cA₁.state ⟨0, hk⟩ = .innate (.inl (.run cM₁.state need₁ (fun i => headSym (cM₁.tape i)))) →
        cA₁.tape ⟨0, hk⟩ = advanceTape (cM₁.tape ⟨0, hk⟩) .right →
        (∀ j, j ≠ ⟨0, hk⟩ →
          (cA₁.state j = .innate (.inr .init) ∧
            cA₁.tape j = advanceTape (cM₁.tape j) .right) ∨
          (cA₁.state j = .innate (.inr (.held (headSym (advanceTape (cM₁.tape j) .right)))) ∧
            cA₁.tape j = advanceTape (advanceTape (cM₁.tape j) .right) .right)) →
        ∃ cA₂ need₂, Relation.ReflTransGen ((M.toNfRCPCFA hk).Step true) cA₁ cA₂ ∧
          (∀ j, j ≠ ⟨0, hk⟩ → need₂ j = false) ∧
          cA₂.state ⟨0, hk⟩ =
            .innate (.inl (.run cM₂.state need₂ (fun i => headSym (cM₂.tape i)))) ∧
          cA₂.tape ⟨0, hk⟩ = advanceTape (cM₂.tape ⟨0, hk⟩) .right ∧
          (∀ j, j ≠ ⟨0, hk⟩ →
            (cA₂.state j = .innate (.inr .init) ∧
              cA₂.tape j = advanceTape (cM₂.tape j) .right) ∨
            (cA₂.state j = .innate (.inr (.held (headSym (advanceTape (cM₂.tape j) .right)))) ∧
              cA₂.tape j = advanceTape (advanceTape (cM₂.tape j) .right) .right)) := by
      intro cM₁ cM₂ hr
      induction hr with
      | refl => intro cA₁ need₁ h1 h2 h3 h4; exact ⟨cA₁, need₁, .refl, h1, h2, h3, h4⟩
      | @tail cm cn _ hstep ih =>
        intro cA₁ need₁ hall₁ hc0₁ ht0₁ hheads₁
        rcases ih cA₁ need₁ hall₁ hc0₁ ht0₁ hheads₁ with
          ⟨cAm, needm, hrm, hallm, hc0m, ht0m, hheadsm⟩
        rw [MultiHeadFA.step_iff] at hstep
        rcases hstep with ⟨d, hd, htp⟩
        have hfn : firstNeed ⟨0, hk⟩ needm = none := (firstNeed_eq_none_iff ⟨0, hk⟩ needm).2 hallm
        have htp_eq : ∀ i, cn.tape i = advanceTape (cm.tape i) (d i) := htp
        let sym' : Fin k → TapeSymbol α :=
          Function.update (fun i => headSym (cm.tape i)) ⟨0, hk⟩
            (if d ⟨0, hk⟩ = .right then headSym (cAm.tape ⟨0, hk⟩) else headSym (cm.tape ⟨0, hk⟩))
        let need' : Fin k → Bool := fun j => decide (j ≠ ⟨0, hk⟩ ∧ d j = .right)
        let cAn0 : NfPCFAConfig k α (fun _ => RetCtrlState k α S ⊕ RetHeadState α) :=
          { state := fun i =>
              if i = ⟨0, hk⟩ then .innate (.inl (.run cn.state need' sym'))
              else .innate (.inr (.held (headSym (advanceTape (cm.tape i) .right))))
            tape := fun i =>
              if i = ⟨0, hk⟩ then advanceTape (cAm.tape ⟨0, hk⟩) (d ⟨0, hk⟩)
              else advanceTape (advanceTape (cm.tape i) .right) .right }
        have hinnm : cAm.AllInnate := by
          rw [NfPCFAConfig.allInnate_iff]
          intro i
          by_cases hi : i = ⟨0, hk⟩
          · rw [hi, hc0m]; rfl
          · rcases hheadsm i hi with ⟨hs, _⟩ | ⟨hs, _⟩ <;> rw [hs] <;> rfl
        have hord : (M.toNfRCPCFA hk).Step true cAm cAn0 := by
          apply NfPCFA.Step.ordinary hinnm
          intro i
          by_cases hi : i = ⟨0, hk⟩
          · subst hi
            refine ⟨d ⟨0, hk⟩, ?_, by simp [cAn0]⟩
            simp only [hc0m, CompState.innateState_innate, MultiHeadFA.toNfRCPCFA, ↓reduceDIte,
              hfn, cAn0, ↓reduceIte]
            exact ⟨cn.state, d, hd, rfl⟩
          · rcases hheadsm i hi with ⟨hs, ht⟩ | ⟨hs, ht⟩
            · refine ⟨.right, ?_, by simp [cAn0, hi, ht]⟩
              simp only [hs, ht, CompState.innateState_innate, MultiHeadFA.toNfRCPCFA, hi,
                ↓reduceDIte, cAn0, ↓reduceIte]
              rfl
            · refine ⟨.stay, ?_, by simp [cAn0, hi, ht]⟩
              simp only [hs, CompState.innateState_innate, MultiHeadFA.toNfRCPCFA, hi,
                ↓reduceDIte, cAn0, ↓reduceIte]
              rfl
        have ht0n : cAn0.tape ⟨0, hk⟩ = advanceTape (cn.tape ⟨0, hk⟩) .right := by
          simp only [cAn0, ↓reduceIte, ht0m, htp_eq ⟨0, hk⟩]
          cases d ⟨0, hk⟩ <;> rfl
        have hs0n : sym' ⟨0, hk⟩ = headSym (cn.tape ⟨0, hk⟩) := by
          simp only [sym', Function.update_self, ht0m, htp_eq ⟨0, hk⟩]
          cases d ⟨0, hk⟩ <;> rfl
        have hheadsn : ∀ j : Fin k, j ≠ ⟨0, hk⟩ →
            if need' j = true then
              cAn0.state j = .innate (.inr (.held (headSym (cn.tape j)))) ∧
              cAn0.tape j = advanceTape (cn.tape j) .right
            else
              sym' j = headSym (cn.tape j) ∧
              ((cAn0.state j = .innate (.inr .init) ∧
                cAn0.tape j = advanceTape (cn.tape j) .right) ∨
               (cAn0.state j = .innate (.inr (.held (headSym (advanceTape (cn.tape j) .right)))) ∧
                cAn0.tape j = advanceTape (advanceTape (cn.tape j) .right) .right)) := by
          intro j hne
          cases hdj : d j with
          | stay =>
            simp only [need', hdj, reduceCtorEq, and_false, decide_false, Bool.false_eq_true,
              ↓reduceIte]
            exact ⟨by simp [sym', Function.update_of_ne hne, htp_eq j, hdj],
              Or.inr ⟨by simp [cAn0, hne, htp_eq j, hdj], by simp [cAn0, hne, htp_eq j, hdj]⟩⟩
          | right =>
            simp only [show need' j = true from decide_eq_true ⟨hne, hdj⟩, ↓reduceIte]
            exact ⟨by simp [cAn0, hne, htp_eq j, hdj], by simp [cAn0, hne, htp_eq j, hdj]⟩
        rcases retInv_drain hk M _ cn cAn0 need' sym' rfl (by simp [cAn0]) ht0n hs0n hheadsn with
          ⟨cAn, hrn, need₂, hall₂, hc0₂, ht0₂, hheads₂⟩
        exact ⟨cAn, need₂, (hrm.tail hord).trans hrn, hall₂, hc0₂, ht0₂, hheads₂⟩
    rcases hsim _ _ hreach cStart need0 hall0 hc0_0 ht0_0 hheads0 with
      ⟨cEnd, needEnd, hrEnd, hallEnd, hc0End, _, hheadsEnd⟩
    have hinnEnd : cEnd.AllInnate := by
      rw [NfPCFAConfig.allInnate_iff]
      intro i
      by_cases hi : i = ⟨0, hk⟩
      · rw [hi, hc0End]; rfl
      · rcases hheadsEnd i hi with ⟨hs, _⟩ | ⟨hs, _⟩ <;> rw [hs] <;> rfl
    refine ⟨cEnd, (Relation.ReflTransGen.head hstep0 hrStart).trans hrEnd,
      (NfPCFA.isAcceptingConfig_iff _ _).2 ⟨hinnEnd, ⟨0, hk⟩, ?_, ?_⟩⟩
    · simp only [hc0End, CompState.innateState_innate, MultiHeadFA.toNfRCPCFA, ↓reduceIte]
      exact ⟨cM.state, needEnd, fun i => headSym (cM.tape i), rfl, hacc.1, hallEnd⟩
    · have hfn : firstNeed ⟨0, hk⟩ needEnd = none :=
        (firstNeed_eq_none_iff ⟨0, hk⟩ needEnd).2 hallEnd
      simp only [hc0End, CompState.innateState_innate, MultiHeadFA.toNfRCPCFA, ↓reduceDIte, hfn]
      ext x
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨t, d, htM, _⟩
      rw [hacc.2] at htM; exact htM

/-- **Theorem 3** (`\label{Th-kDFA-in-nfDRCPCFAk}`, `main.tex:395-448`): for all `k ≥ 1`,
`ℒ(k-DFA) ⊆ ℒ(nfDRCPCFA(k))`. -/
theorem kDFALang_subset_nfDRCPCFALang {k : ℕ} (hk : 1 ≤ k) (α : Type u) [Finite α] :
    kDFALang k α ⊆ nfDRCPCFALang k α := by
  intro L hL
  rw [mem_kDFALang_iff] at hL
  rw [mem_nfPCFAFamily_iff]
  rcases hL with ⟨S, hfin, M, hdet, hlang⟩
  refine ⟨fun _ => RetCtrlState k α S ⊕ RetHeadState α, fun _ => inferInstance,
    M.toNfRCPCFA hk, fun _ => M.isDeterministic_toNfRCPCFA hk hdet,
    fun _ => M.isCentralized_toNfRCPCFA hk, by rw [M.language_toNfRCPCFA hk, hlang]⟩

/-- **Corollary 1** (`\label{Cor-nfDRCPCFAk=kDFA}`, `main.tex:450-455`): for all `k ≥ 1`,
`ℒ(nfDRCPCFA(k)) = ℒ(k-DFA)`. -/
theorem nfDRCPCFALang_eq_kDFALang {k : ℕ} (hk : 1 ≤ k) (α : Type u) [Finite α] :
    nfDRCPCFALang k α = kDFALang k α :=
  Set.Subset.antisymm (nfPCFAFamily_det_subset_kDFALang true true k α)
    (kDFALang_subset_nfDRCPCFALang hk α)

/-- **Theorem 4** (`\label{Th-kNFA-in-nfRCPCFAk}`, `main.tex:458-460`): for all `k ≥ 1`,
`ℒ(nfRCPCFA(k)) = ℒ(k-NFA)`. -/
theorem nfRCPCFALang_eq_kNFALang {k : ℕ} (hk : 1 ≤ k) (α : Type u) [Finite α] :
    nfRCPCFALang k α = kNFALang k α := by
  apply Set.Subset.antisymm (nfPCFAFamily_subset_kNFALang false true true k α)
  intro L hL
  rw [mem_kNFALang_iff] at hL
  rw [mem_nfPCFAFamily_iff]
  rcases hL with ⟨S, hfin, M, hlang⟩
  refine ⟨fun _ => RetCtrlState k α S ⊕ RetHeadState α, fun _ => inferInstance,
    M.toNfRCPCFA hk, fun h => Bool.noConfusion h,
    fun _ => M.isCentralized_toNfRCPCFA hk, by rw [M.language_toNfRCPCFA hk, hlang]⟩

end ReturningCentralized

end Papers.arxiv_2606_26684
