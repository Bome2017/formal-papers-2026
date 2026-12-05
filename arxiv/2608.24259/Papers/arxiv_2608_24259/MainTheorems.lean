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

public import Papers.arxiv_2608_24259.CFG
public import Papers.arxiv_2608_24259.CountTurns
public import Papers.arxiv_2608_24259.CountTurnsDisproof
public import Papers.arxiv_2608_24259.InverseHom
public import Papers.arxiv_2608_24259.Parikh
public import Papers.arxiv_2608_24259.PresburgerDec
public import Papers.arxiv_2608_24259.Semilinear
public import Papers.arxiv_2608_24259.WordBoundedDec
public import Papers.arxiv_2608_24259.WordCombinatorics

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Chain
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Main Decidability and Turn-Complexity Lower-Bound Theorems

This module proves all five headline results of Giovanni Pighizzini, *Turn Complexity and Bounded
Languages* (`arXiv:2608.24259`):

## Main definitions

- `decideStrictlyLetterBoundedInTurns`, `decideStrictlyLetterBoundedFiniteTurns`: computable
  decision procedures for `Theorem \ref{theorem:decLetterBounded}` (`main.tex:582–590`), together
  with computable `Decidable` instances.
- `decideWordBoundedInTurns`, `decideWordBoundedFiniteTurns`: computable decision procedures for
  `Theorem \ref{theorem:decWordBounded}` (`main.tex:708–716`), together with computable `Decidable`
  instances.
- `oneTurnPDA`: a concrete 2-state deterministic 1-turn PDA accepting `{falseⁿ ++ trueⁿ | n ≥ 1}`,
  providing a non-degenerate positive witness for the decidability theorems.

## Main results

- `theorem_decLetterBounded_inTurns`, `theorem_decLetterBounded_finiteTurns`:
  `Theorem \ref{theorem:decLetterBounded}` (`main.tex:582–590`).
- `theorem_decWordBounded_inTurns`, `theorem_decWordBounded_finiteTurns`:
  `Theorem \ref{theorem:decWordBounded}` (`main.tex:708–716`).
- `theorem_lowerBound`: `Theorem \ref{th:lowerBound}` (`main.tex:745–749`).
- `theorem_accept_lowerBound`, `theorem_accept_upperBound`:
  `Theorem \ref{th:accept}` (`main.tex:831–839`).
- `corollary_dpda_lowerBound`: `Corollary` (`main.tex:886–889`).
- `witness_lowerBound_counterexPDA`, `witness_accept_counterexPDA`, `witness_oneTurnPDA`:
  concrete non-degenerate joint-hypothesis witnesses on intended-domain automata.
-/

public section

namespace Papers.arxiv_2608_24259

open Filter Asymptotics

/-! ### Computable alphabet relabelings and unary collapsing -/

section AlphabetMaps

/-- Relabel the input alphabet of a PDA along an equivalence `e : α ≃ β`. -/
private def mapPDAAlphabet {Q α β Γ : Type} (e : α ≃ β) (M : PDA Q α Γ) : PDA Q β Γ where
  start := M.start
  bottom := M.bottom
  transition q b? A := M.transition q (b?.map e.symm) A

private lemma mapPDAAlphabet_step_iff {Q α β Γ : Type} (e : α ≃ β) (M : PDA Q α Γ)
    (c₁ c₂ : PDA.Config Q α Γ) :
    (mapPDAAlphabet e M).Step ⟨c₁.state, c₁.input.map e, c₁.stack⟩
        ⟨c₂.state, c₂.input.map e, c₂.stack⟩ ↔ M.Step c₁ c₂ := by
  constructor
  · intro h
    cases c₁ with
    | mk q₁ w₁ s₁ =>
      cases c₂ with
      | mk q₂ w₂ s₂ =>
        generalize hu₁ : w₁.map e = u₁ at h
        generalize hu₂ : w₂.map e = u₂ at h
        cases h with
        | eps htr =>
          have hw : w₁ = w₂ := List.map_injective_iff.2 e.injective (hu₁.trans hu₂.symm)
          subst hw
          exact PDA.Step.eps htr
        | @sym _ _ b w' _ _ γ htr =>
          cases w₁ with
          | nil => simp at hu₁
          | cons a w₁' =>
            simp only [List.map_cons, List.cons.injEq] at hu₁
            rcases hu₁ with ⟨rfl, hw'⟩
            have hw2 : w₁' = w₂ :=
              List.map_injective_iff.2 e.injective (hw'.trans hu₂.symm)
            subst hw2
            simp only [mapPDAAlphabet, Option.map_some, Equiv.symm_apply_apply] at htr
            exact PDA.Step.sym htr
  · intro h
    cases h with
    | eps htr => exact PDA.Step.eps (M := mapPDAAlphabet e M) htr
    | @sym q p a input A rest γ htr =>
      have htr' : (p, γ) ∈ (mapPDAAlphabet e M).transition q (some (e a)) A := by
        simpa [mapPDAAlphabet] using htr
      exact PDA.Step.sym htr'

private lemma mem_mapPDAAlphabet_language_iff {Q α β Γ : Type} (e : α ≃ β) (M : PDA Q α Γ)
    (w : List β) :
    w ∈ (mapPDAAlphabet e M).language ↔ w.map e.symm ∈ M.language := by
  rw [PDA.mem_language_iff, PDA.mem_language_iff]
  let f : PDA.Config Q α Γ → PDA.Config Q β Γ := fun c ↦ ⟨c.state, c.input.map e, c.stack⟩
  let g : PDA.Config Q β Γ → PDA.Config Q α Γ := fun c ↦ ⟨c.state, c.input.map e.symm, c.stack⟩
  have hfg : ∀ c, f (g c) = c := fun ⟨q, u, s⟩ ↦ by simp [f, g]
  constructor
  · rintro ⟨⟨q_end, ⟨cs, hne, hhd, hlt, hch⟩⟩⟩
    refine ⟨⟨q_end, ⟨cs.map g, by simpa using hne, ?_, ?_, ?_⟩⟩⟩
    · rw [List.head_map, hhd]; simp [g, PDA.initial_eq, mapPDAAlphabet]
    · rw [List.getLast_map, hlt]; simp [g]
    · rw [List.isChain_map]
      exact hch.imp fun {c₁ c₂} hstep ↦
        (mapPDAAlphabet_step_iff e M (g c₁) (g c₂)).1 (by simpa [f, hfg] using hstep)
  · rintro ⟨⟨q_end, ⟨cs, hne, hhd, hlt, hch⟩⟩⟩
    refine ⟨⟨q_end, ⟨cs.map f, by simpa using hne, ?_, ?_, ?_⟩⟩⟩
    · rw [List.head_map, hhd]; simp [f, PDA.initial_eq, mapPDAAlphabet]
    · rw [List.getLast_map, hlt]; simp [f]
    · rw [List.isChain_map]
      exact hch.imp fun {c₁ c₂} hstep ↦ (mapPDAAlphabet_step_iff e M c₁ c₂).2 hstep

/-- Computable equivalence `α ≃ Fin (sortedAlphabet α).length`. -/
private def sortedEquiv (α : Type) [Fintype α] [LinearOrder α] :
    α ≃ Fin (sortedAlphabet α).length where
  toFun a := ⟨(sortedAlphabet α).idxOf a, List.idxOf_lt_length_of_mem (mem_sortedAlphabet α a)⟩
  invFun i := (sortedAlphabet α).get i
  left_inv a := by
    simp [List.get_eq_getElem]
  right_inv i := by
    apply List.nodup_iff_injective_get.1 (sortedAlphabet_nodup α)
    simp [List.get_eq_getElem]

/-- Computable equivalence `Option α ≃ Fin ((sortedAlphabet α).length + 1)` sending `none ↦ 0` and
`some a ↦ (sortedEquiv α a).succ`. -/
private def optionSortedEquiv (α : Type) [Fintype α] [LinearOrder α] :
    Option α ≃ Fin ((sortedAlphabet α).length + 1) where
  toFun
    | none => 0
    | some a => (sortedEquiv α a).succ
  invFun := Fin.cases none (fun j ↦ some ((sortedEquiv α).symm j))
  left_inv x := by
    cases x with
    | none => simp
    | some a => simp
  right_inv i := by
    cases i using Fin.cases with
    | zero => simp
    | succ j => simp

/-- Canonical equivalence `Option (Fin m) ≃ Fin (m + 1)` sending `none ↦ 0` and
`some i ↦ i.succ`. -/
private def optionFinEquiv (m : ℕ) : Option (Fin m) ≃ Fin (m + 1) where
  toFun
    | none => 0
    | some i => i.succ
  invFun := Fin.cases none some
  left_inv x := by cases x <;> simp
  right_inv i := by cases i using Fin.cases <;> simp

private lemma parikhWord_map_equiv {α : Type} {m : ℕ} [BEq α] [LawfulBEq α]
    (e : α ≃ Fin m) (w : List α) (i : Fin m) :
    parikhWord (w.map e) i = w.count (e.symm i) := by
  rw [parikhWord_apply]
  induction w with
  | nil => simp
  | cons a w ih =>
    simp only [List.map_cons, List.count_cons, ih]
    have hbeq : (e a == i) = (a == e.symm i) := by
      by_cases h : a = e.symm i
      · subst h; simp
      · have h' : e a ≠ i := fun heq ↦ h (by rw [← heq, Equiv.symm_apply_apply])
        simp [h, h']
    rw [hbeq]

private lemma count_letterWord_of_nodup_mt {α : Type} [DecidableEq α] {as : List α}
    (hnodup : as.Nodup) (e : Fin as.length → ℕ) (j : Fin as.length) :
    (letterWord as e).count (as.get j) = e j := by
  induction as with
  | nil => exact Fin.elim0 j
  | cons a as ih =>
    rw [List.nodup_cons] at hnodup
    rw [letterWord_cons, List.count_append]
    cases j using Fin.cases with
    | zero =>
      have hzero : (letterWord as fun k ↦ e k.succ).count a = 0 := by
        rw [List.count_eq_zero]
        intro hmem
        have hsub : ∀ (bs : List α) (f : Fin bs.length → ℕ) (x : α),
            x ∈ letterWord bs f → x ∈ bs := by
          intro bs
          induction bs with
          | nil => intro f x hx; rw [letterWord_nil] at hx; cases hx
          | cons b bs ihbs =>
            intro f x hx
            rw [letterWord_cons, List.mem_append] at hx
            rcases hx with hx | hx
            · rw [List.mem_replicate] at hx; exact hx.2 ▸ List.mem_cons_self
            · exact List.mem_cons_of_mem _ (ihbs _ _ hx)
        exact hnodup.1 (hsub as _ a hmem)
      simp [hzero]
    | succ j' =>
      have hne : a ≠ as.get j' := fun h ↦ hnodup.1 (h ▸ List.get_mem as j')
      have hc0 : (List.replicate (e 0) a).count (as.get j') = 0 := by
        rw [List.count_replicate]
        have hbeq : (a == as.get j') = false := beq_false_of_ne hne
        rw [hbeq]
        rfl
      have hih := ih hnodup.2 (fun k ↦ e k.succ) j'
      change (List.replicate (e 0) a).count (as.get j') +
        (letterWord as fun k ↦ e k.succ).count (as.get j') = e j'.succ
      rw [hc0, Nat.zero_add, hih]

/-- Two words in the same strictly letter-bounded language `letterBoundedLang as` (`as.Nodup`) with
equal symbol counts are equal. -/
private lemma eq_of_mem_letterBoundedLang_of_count_eq {α : Type} [DecidableEq α]
    {as : List α} (hnodup : as.Nodup) {u₁ u₂ : List α}
    (hu₁ : u₁ ∈ letterBoundedLang as) (hu₂ : u₂ ∈ letterBoundedLang as)
    (hcnt : ∀ a : α, u₁.count a = u₂.count a) : u₁ = u₂ := by
  rcases (mem_letterBoundedLang_iff as u₁).1 hu₁ with ⟨e₁, rfl⟩
  rcases (mem_letterBoundedLang_iff as u₂).1 hu₂ with ⟨e₂, rfl⟩
  congr 1
  funext j
  have h1 := count_letterWord_of_nodup_mt hnodup e₁ j
  have h2 := count_letterWord_of_nodup_mt hnodup e₂ j
  rw [← h1, ← h2]
  exact hcnt (as.get j)

/-- Collapse every `some σ` symbol of a `PDA Q (Option α) Γ` to `1 : Fin 2` while keeping `none` as
`0 : Fin 2` (`main.tex:846–855`). -/
private def collapseToUnary {Q α Γ : Type} [Fintype α] [DecidableEq Q] [DecidableEq Γ]
    (M : PDA Q (Option α) Γ) : PDA Q (Fin 2) Γ where
  start := M.start
  bottom := M.bottom
  transition q a? A :=
    match a? with
    | none => M.transition q none A
    | some 0 => M.transition q (some none) A
    | some 1 => Finset.univ.biUnion fun σ : α ↦ M.transition q (some (some σ)) A

private def collapseSym {α : Type} : Option α → Fin 2
  | none => 0
  | some _ => 1

private lemma collapseToUnary_language {Q α Γ : Type} [Fintype α] [DecidableEq Q] [DecidableEq Γ]
    (M : PDA Q (Option α) Γ) (w : List (Fin 2)) :
    w ∈ (collapseToUnary M).language ↔
      ∃ u ∈ M.language, u.map collapseSym = w := by
  rw [PDA.mem_language_iff]
  constructor
  · rintro ⟨⟨q_end, ⟨cs, hne, hhd, hlt, hch⟩⟩⟩
    have hlift : ∀ (l : List (PDA.Config Q (Fin 2) Γ)) (hne' : l ≠ []),
        l.getLast hne' = ⟨q_end, [], []⟩ →
        l.IsChain (collapseToUnary M).Step →
        ∃ (u : List (Option α)) (l' : List (PDA.Config Q (Option α) Γ)) (hneM : l' ≠ []),
          u.map collapseSym = (l.head hne').input ∧
          l'.head hneM = ⟨(l.head hne').state, u, (l.head hne').stack⟩ ∧
          l'.getLast hneM = ⟨q_end, [], []⟩ ∧
          l'.IsChain M.Step := by
      intro l
      induction l with
      | nil => intro hne'; exact absurd rfl hne'
      | cons c₀ rest ih =>
        intro hne' hlt' hch'
        cases rest with
        | nil =>
          simp only [List.getLast_singleton] at hlt'
          subst hlt'
          exact ⟨[], [⟨q_end, [], []⟩], List.cons_ne_nil _ _, rfl, rfl, rfl,
            List.isChain_singleton _⟩
        | cons c₁ rest' =>
          rw [List.isChain_cons_cons] at hch'
          have hne1 : c₁ :: rest' ≠ [] := List.cons_ne_nil _ _
          have hlt1 : (c₁ :: rest').getLast hne1 = ⟨q_end, [], []⟩ := by
            simpa [List.getLast_cons hne1] using hlt'
          rcases ih hne1 hlt1 hch'.2 with ⟨u₁, l₁, hne₁, hmap₁, hhd₁, hlt₁, hch₁⟩
          have hstep := hch'.1
          cases hstep with
          | @eps q p inp A stk γ htr =>
            simp only [List.head_cons] at hmap₁ hhd₁ ⊢
            refine ⟨u₁, ⟨q, u₁, A :: stk⟩ :: l₁, List.cons_ne_nil _ _, hmap₁, rfl,
              by rw [List.getLast_cons hne₁, hlt₁], ?_⟩
            cases hl1 : l₁ with
            | nil => exact absurd hl1 hne₁
            | cons d ds =>
              have hd : d = ⟨p, u₁, γ ++ stk⟩ := by simpa [hl1] using hhd₁
              rw [List.isChain_cons_cons]
              exact ⟨hd ▸ PDA.Step.eps htr, hl1 ▸ hch₁⟩
          | @sym q p b inp A stk γ htr =>
            simp only [List.head_cons] at hmap₁ hhd₁ ⊢
            fin_cases b
            · refine ⟨none :: u₁, ⟨q, none :: u₁, A :: stk⟩ :: l₁, List.cons_ne_nil _ _,
                by simp [collapseSym, hmap₁], rfl, by rw [List.getLast_cons hne₁, hlt₁], ?_⟩
              cases hl1 : l₁ with
              | nil => exact absurd hl1 hne₁
              | cons d ds =>
                have hd : d = ⟨p, u₁, γ ++ stk⟩ := by simpa [hl1] using hhd₁
                rw [List.isChain_cons_cons]
                exact ⟨hd ▸ PDA.Step.sym htr, hl1 ▸ hch₁⟩
            · simp only [collapseToUnary, Finset.mem_biUnion, Finset.mem_univ, true_and] at htr
              rcases htr with ⟨σ, hMtr⟩
              refine ⟨some σ :: u₁, ⟨q, some σ :: u₁, A :: stk⟩ :: l₁, List.cons_ne_nil _ _,
                by simp [collapseSym, hmap₁], rfl, by rw [List.getLast_cons hne₁, hlt₁], ?_⟩
              cases hl1 : l₁ with
              | nil => exact absurd hl1 hne₁
              | cons d ds =>
                have hd : d = ⟨p, u₁, γ ++ stk⟩ := by simpa [hl1] using hhd₁
                rw [List.isChain_cons_cons]
                exact ⟨hd ▸ PDA.Step.sym hMtr, hl1 ▸ hch₁⟩
    rcases hlift cs hne hlt hch with ⟨u, l', hneM, hmap, hhdM, hltM, hchM⟩
    rw [hhd] at hmap hhdM
    refine ⟨u, ?_, hmap⟩
    rw [PDA.mem_language_iff]
    exact ⟨⟨q_end, ⟨l', hneM, hhdM, hltM, hchM⟩⟩⟩
  · rintro ⟨u, hu, rfl⟩
    rw [PDA.mem_language_iff] at hu
    rcases hu with ⟨⟨q_end, ⟨cs, hne, hhd, hlt, hch⟩⟩⟩
    let f : PDA.Config Q (Option α) Γ → PDA.Config Q (Fin 2) Γ :=
      fun c ↦ ⟨c.state, c.input.map collapseSym, c.stack⟩
    refine ⟨⟨q_end, ⟨cs.map f, by simpa using hne, ?_, ?_, ?_⟩⟩⟩
    · rw [List.head_map, hhd]; rfl
    · rw [List.getLast_map, hlt]; rfl
    · rw [List.isChain_map]
      refine hch.imp fun {c₁ c₂} hstep ↦ ?_
      cases hstep with
      | eps htr => exact PDA.Step.eps (M := collapseToUnary M) htr
      | @sym q p a inp A stk γ htr =>
        cases a with
        | none =>
          exact PDA.Step.sym (M := collapseToUnary M) (a := (0 : Fin 2)) htr
        | some σ =>
          have htr' : (p, γ) ∈ (collapseToUnary M).transition q (some 1) A := by
            simp only [collapseToUnary, Finset.mem_biUnion, Finset.mem_univ, true_and]
            exact ⟨σ, htr⟩
          exact PDA.Step.sym (M := collapseToUnary M) (a := (1 : Fin 2)) htr'

private lemma count_collapseSym_zero {α : Type} [DecidableEq α] (w : List (Option α)) :
    (w.map collapseSym).count 0 = w.count none := by
  induction w with
  | nil => simp
  | cons a w ih =>
    cases a <;> simp [collapseSym, ih]

private lemma count_collapseSym_one {α : Type} (w : List (Option α)) :
    (w.map collapseSym).count 1 = (projSigma w).length := by
  induction w with
  | nil => simp
  | cons a w ih =>
    cases a <;> simp [collapseSym, ih]

end AlphabetMaps

/-! ### `Theorem \ref{theorem:decLetterBounded}` (`main.tex:582–590`) -/

section DecLetterBounded

/-- Computable decision procedure for whether a PDA `M` accepts a strictly letter-bounded language
in at most `k` turns (`Theorem \ref{theorem:decLetterBounded}`, bullet 2). -/
def decideStrictlyLetterBoundedInTurns {Q α Γ : Type}
    [Fintype Q] [DecidableEq Q] [Fintype α] [LinearOrder α] [Fintype Γ] [DecidableEq Γ]
    (M : PDA Q α Γ) (k : ℕ) : Bool :=
  if decideStrictlyLetterBoundedCFG M.pdaToCFG then
    let M₀ := mapPDAAlphabet (optionSortedEquiv α) (countTurnsPDA M)
    decideSemilinearTurnBound (pdaParikhRep M₀) k
  else
    false

/-- Computable decision procedure for whether a PDA `M` accepts a strictly letter-bounded language
in a finite number of turns (`Theorem \ref{theorem:decLetterBounded}`, bullet 1). -/
def decideStrictlyLetterBoundedFiniteTurns {Q α Γ : Type}
    [Fintype Q] [DecidableEq Q] [Fintype α] [LinearOrder α] [Fintype Γ] [DecidableEq Γ]
    (M : PDA Q α Γ) : Bool :=
  if decideStrictlyLetterBoundedCFG M.pdaToCFG then
    let M₀ := mapPDAAlphabet (optionSortedEquiv α) (countTurnsPDA M)
    decideSemilinearFiniteTurns (pdaParikhRep M₀)
  else
    false

private lemma parikh_turnBound_iff {Q α Γ : Type}
    [DecidableEq Q] [Fintype α] [LinearOrder α] [DecidableEq Γ]
    (M : PDA Q α Γ) (hslb : IsStrictlyLetterBounded M.language) (k : ℕ) :
    (∀ v : Fin ((sortedAlphabet α).length + 1) → ℕ,
        v ∈ parikhImage (mapPDAAlphabet (optionSortedEquiv α) (countTurnsPDA M)).language →
        ∃ j₀ ≤ k, Fin.cons j₀ (fun i ↦ v i.succ) ∈
          parikhImage (mapPDAAlphabet (optionSortedEquiv α) (countTurnsPDA M)).language) ↔
      M.AcceptsInTurnBound (fun _ ↦ k) := by
  rcases (isStrictlyLetterBounded_iff_exists_perm M.language).1 hslb with ⟨as, hnodup, _, hsub⟩
  rw [PDA.acceptsInTurnBound_iff]
  let e := optionSortedEquiv α
  have he0 : e.symm 0 = none := rfl
  have heS : ∀ i : Fin (sortedAlphabet α).length,
      e.symm i.succ = some ((sortedAlphabet α).get i) := fun i ↦ rfl
  have hmem_par : ∀ v : Fin ((sortedAlphabet α).length + 1) → ℕ,
      v ∈ parikhImage (mapPDAAlphabet e (countTurnsPDA M)).language ↔
        ∃ w ∈ (countTurnsPDA M).language,
          w.count none = v 0 ∧
          ∀ i : Fin (sortedAlphabet α).length,
            (projSigma w).count ((sortedAlphabet α).get i) = v i.succ := by
    intro v
    rw [mem_parikhImage_iff]
    constructor
    · rintro ⟨w', hw', hpar⟩
      have hw : w'.map e.symm ∈ (countTurnsPDA M).language :=
        (mem_mapPDAAlphabet_language_iff e (countTurnsPDA M) w').1 hw'
      refine ⟨w'.map e.symm, hw, ?_, ?_⟩
      · have h0 := congrFun hpar 0
        have hmap : (w'.map e.symm).map e = w' := by simp
        rw [← hmap, parikhWord_map_equiv, he0] at h0
        exact h0
      · intro i
        have hi := congrFun hpar i.succ
        have hmap : (w'.map e.symm).map e = w' := by simp
        rw [← hmap, parikhWord_map_equiv, heS] at hi
        rw [count_projSigma]
        exact hi
    · rintro ⟨w, hw, h0, hi⟩
      refine ⟨w.map e, ?_, ?_⟩
      · rw [mem_mapPDAAlphabet_language_iff]; simpa using hw
      · funext j
        rw [parikhWord_map_equiv]
        cases j using Fin.cases with
        | zero => rw [he0]; exact h0
        | succ i =>
          rw [heS, ← count_projSigma]
          exact hi i
  constructor
  · intro hpar u hu
    rw [PDA.acceptsInTurns_iff]
    have hu_lang : u ∈ M.language := hu
    rw [PDA.mem_language_iff] at hu
    rcases hu with ⟨r⟩
    rcases ((lemma_countTurns M).1 u r.numTurns).2 ⟨r, rfl⟩ with ⟨w, hw, hproj, hcnt⟩
    let v : Fin ((sortedAlphabet α).length + 1) → ℕ :=
      Fin.cons r.numTurns (fun i ↦ u.count ((sortedAlphabet α).get i))
    have hv : v ∈ parikhImage (mapPDAAlphabet e (countTurnsPDA M)).language :=
      (hmem_par v).2 ⟨w, hw, by simpa [v] using hcnt, fun i ↦ by simp [v, hproj]⟩
    rcases hpar v hv with ⟨j₀, hj₀, hv'⟩
    rcases (hmem_par _).1 hv' with ⟨w', hw', hcnt', hproj_cnt'⟩
    have hu' : projSigma w' ∈ M.language := by
      rw [PDA.mem_language_iff] at hw' ⊢
      rcases hw' with ⟨r₀⟩
      rcases (countTurnsPDA_sound M r₀).2 with ⟨r', _⟩
      exact ⟨r'⟩
    have heq_u : projSigma w' = u := by
      refine eq_of_mem_letterBoundedLang_of_count_eq hnodup (hsub hu') (hsub hu_lang) fun a ↦ ?_
      have hi := hproj_cnt' (sortedEquiv α a)
      have hget : (sortedAlphabet α).get (sortedEquiv α a) = a := (sortedEquiv α).left_inv a
      dsimp only [v] at hi
      rw [Fin.cons_succ, Fin.cons_succ, hget] at hi
      exact hi
    rcases ((lemma_countTurns M).1 u j₀).1 ⟨w', hw', heq_u, hcnt'⟩ with ⟨r', hr'⟩
    exact ⟨r', hr'.symm ▸ hj₀⟩
  · intro hbound v hv
    rcases (hmem_par v).1 hv with ⟨w, hw, _, hproj_cnt⟩
    have hu : projSigma w ∈ M.language := by
      rw [PDA.mem_language_iff] at hw ⊢
      rcases hw with ⟨r₀⟩
      rcases (countTurnsPDA_sound M r₀).2 with ⟨r', _⟩
      exact ⟨r'⟩
    rcases (PDA.acceptsInTurns_iff M (projSigma w) k).1 (hbound (projSigma w) hu) with ⟨r', hr'⟩
    rcases ((lemma_countTurns M).1 (projSigma w) r'.numTurns).2 ⟨r', rfl⟩ with
      ⟨w', hw', hproj', hcnt'⟩
    refine ⟨r'.numTurns, hr', (hmem_par _).2 ⟨w', hw', hcnt', fun i ↦ ?_⟩⟩
    simpa [hproj'] using hproj_cnt i

/-- **`Theorem \ref{theorem:decLetterBounded}` (bullet 2, `main.tex:587–588`)**:
it is decidable whether a PDA accepts a strictly letter-bounded language in `k` turns,
for any given `k ≥ 0`. -/
theorem theorem_decLetterBounded_inTurns {Q α Γ : Type}
    [Fintype Q] [DecidableEq Q] [Fintype α] [LinearOrder α] [Fintype Γ] [DecidableEq Γ]
    (M : PDA Q α Γ) (k : ℕ) :
    decideStrictlyLetterBoundedInTurns M k = true ↔
      IsStrictlyLetterBounded M.language ∧ M.AcceptsInTurnBound (fun _ ↦ k) := by
  unfold decideStrictlyLetterBoundedInTurns
  by_cases hslb_b : decideStrictlyLetterBoundedCFG M.pdaToCFG = true
  · have hslb : IsStrictlyLetterBounded M.language := by
      rw [← PDA.pdaToCFG_language M]
      exact (decideStrictlyLetterBoundedCFG_eq_true_iff M.pdaToCFG).1 hslb_b
    simp only [hslb_b, ↓reduceIte, decideSemilinearTurnBound_eq_true_iff,
      evalSemilinearRep_pdaParikhRep]
    rw [parikh_turnBound_iff M hslb k]
    exact ⟨fun h ↦ ⟨hslb, h⟩, fun h ↦ h.2⟩
  · simp only [hslb_b, Bool.false_eq_true, ↓reduceIte, false_iff, not_and]
    intro hslb
    have htrue : decideStrictlyLetterBoundedCFG M.pdaToCFG = true := by
      rw [decideStrictlyLetterBoundedCFG_eq_true_iff, PDA.pdaToCFG_language]
      exact hslb
    exact absurd htrue hslb_b

/-- **`Theorem \ref{theorem:decLetterBounded}` (bullet 1, `main.tex:586`)**:
it is decidable whether a PDA accepts a strictly letter-bounded language in a finite number of
turns. -/
theorem theorem_decLetterBounded_finiteTurns {Q α Γ : Type}
    [Fintype Q] [DecidableEq Q] [Fintype α] [LinearOrder α] [Fintype Γ] [DecidableEq Γ]
    (M : PDA Q α Γ) :
    decideStrictlyLetterBoundedFiniteTurns M = true ↔
      IsStrictlyLetterBounded M.language ∧ M.AcceptsInFiniteTurns := by
  unfold decideStrictlyLetterBoundedFiniteTurns
  by_cases hslb_b : decideStrictlyLetterBoundedCFG M.pdaToCFG = true
  · have hslb : IsStrictlyLetterBounded M.language := by
      rw [← PDA.pdaToCFG_language M]
      exact (decideStrictlyLetterBoundedCFG_eq_true_iff M.pdaToCFG).1 hslb_b
    simp only [hslb_b, ↓reduceIte, decideSemilinearFiniteTurns_eq_true_iff,
      evalSemilinearRep_pdaParikhRep]
    rw [PDA.acceptsInFiniteTurns_iff]
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨hslb, k, (parikh_turnBound_iff M hslb k).1 hk⟩
    · rintro ⟨_, k, hk⟩
      exact ⟨k, (parikh_turnBound_iff M hslb k).2 hk⟩
  · simp only [hslb_b, Bool.false_eq_true, ↓reduceIte, false_iff, not_and]
    intro hslb
    have htrue : decideStrictlyLetterBoundedCFG M.pdaToCFG = true := by
      rw [decideStrictlyLetterBoundedCFG_eq_true_iff, PDA.pdaToCFG_language]
      exact hslb
    exact absurd htrue hslb_b

/-- Computable `Decidable` instance for `Theorem \ref{theorem:decLetterBounded}` (bullet 2). -/
def decidableStrictlyLetterBoundedInTurns {Q α Γ : Type}
    [Fintype Q] [DecidableEq Q] [Fintype α] [LinearOrder α] [Fintype Γ] [DecidableEq Γ]
    (M : PDA Q α Γ) (k : ℕ) :
    Decidable (IsStrictlyLetterBounded M.language ∧ M.AcceptsInTurnBound (fun _ ↦ k)) :=
  decidable_of_iff (decideStrictlyLetterBoundedInTurns M k = true)
    (theorem_decLetterBounded_inTurns M k)

/-- Computable `Decidable` instance for `Theorem \ref{theorem:decLetterBounded}` (bullet 1). -/
def decidableStrictlyLetterBoundedFiniteTurns {Q α Γ : Type}
    [Fintype Q] [DecidableEq Q] [Fintype α] [LinearOrder α] [Fintype Γ] [DecidableEq Γ]
    (M : PDA Q α Γ) :
    Decidable (IsStrictlyLetterBounded M.language ∧ M.AcceptsInFiniteTurns) :=
  decidable_of_iff (decideStrictlyLetterBoundedFiniteTurns M = true)
    (theorem_decLetterBounded_finiteTurns M)

end DecLetterBounded

/-! ### `Theorem \ref{theorem:decWordBounded}` (`main.tex:708–716`) -/

section DecWordBounded

/-- Computable decision procedure for whether a PDA `M` accepts a word-bounded language in at most
`k` turns (`Theorem \ref{theorem:decWordBounded}`, bullet 2). -/
def decideWordBoundedInTurns {Q α Γ : Type}
    [Fintype Q] [DecidableEq Q] [Fintype α] [LinearOrder α] [Fintype Γ] [DecidableEq Γ]
    (M : PDA Q α Γ) (k : ℕ) : Bool :=
  match decideWordBoundedWithWords M.pdaToCFG with
  | none => false
  | some ws => decideStrictlyLetterBoundedInTurns (invHomPDA M ws.get) k

/-- Computable decision procedure for whether a PDA `M` accepts a word-bounded language in a finite
number of turns (`Theorem \ref{theorem:decWordBounded}`, bullet 1). -/
def decideWordBoundedFiniteTurns {Q α Γ : Type}
    [Fintype Q] [DecidableEq Q] [Fintype α] [LinearOrder α] [Fintype Γ] [DecidableEq Γ]
    (M : PDA Q α Γ) : Bool :=
  match decideWordBoundedWithWords M.pdaToCFG with
  | none => false
  | some ws => decideStrictlyLetterBoundedFiniteTurns (invHomPDA M ws.get)

private lemma invHomPDA_isStrictlyLetterBounded {Q α Γ : Type} {m : ℕ}
    [DecidableEq Q] [DecidableEq Γ] (M : PDA Q α Γ) (w : Fin m → List α) :
    IsStrictlyLetterBounded (invHomPDA M w).language := by
  rw [isStrictlyLetterBounded_iff_exists_perm]
  refine ⟨List.finRange m, List.nodup_finRange m, fun i ↦ List.mem_finRange i, ?_⟩
  rw [invHomPDA_language]
  intro x hx
  exact ((mem_invHomLang_iff w M.language x).1 hx).2

/-- **`Theorem \ref{theorem:decWordBounded}` (bullet 2, `main.tex:713–714`)**:
it is decidable whether a PDA accepts a word-bounded language in `k` turns, for any `k ≥ 0`. -/
theorem theorem_decWordBounded_inTurns {Q α Γ : Type}
    [Fintype Q] [DecidableEq Q] [Fintype α] [LinearOrder α] [Fintype Γ] [DecidableEq Γ]
    (M : PDA Q α Γ) (k : ℕ) :
    decideWordBoundedInTurns M k = true ↔
      IsWordBounded M.language ∧ M.AcceptsInTurnBound (fun _ ↦ k) := by
  unfold decideWordBoundedInTurns
  cases hwb : decideWordBoundedWithWords M.pdaToCFG with
  | none =>
    simp only [Bool.false_eq_true, false_iff, not_and]
    intro h
    have hnot := decideWordBoundedWithWords_eq_none_imp_not M.pdaToCFG hwb
    rw [PDA.pdaToCFG_language] at hnot
    exact absurd h hnot
  | some ws =>
    have hsub : M.language ≤ wordBoundedLang ws := by
      have hs := decideWordBoundedWithWords_sound M.pdaToCFG hwb
      rwa [PDA.pdaToCFG_language] at hs
    have hsub' : M.language ≤ wordBoundedLang (List.ofFn ws.get) := by
      simpa [List.ofFn_get] using hsub
    rw [theorem_decLetterBounded_inTurns, invHomPDA_acceptsInTurnBound_const M ws.get hsub' k]
    exact ⟨fun h ↦ ⟨(isWordBounded_iff M.language).2 ⟨ws, hsub⟩, h.2⟩,
      fun h ↦ ⟨invHomPDA_isStrictlyLetterBounded M ws.get, h.2⟩⟩

/-- **`Theorem \ref{theorem:decWordBounded}` (bullet 1, `main.tex:712`)**:
it is decidable whether a PDA accepts a word-bounded language in a finite number of turns. -/
theorem theorem_decWordBounded_finiteTurns {Q α Γ : Type}
    [Fintype Q] [DecidableEq Q] [Fintype α] [LinearOrder α] [Fintype Γ] [DecidableEq Γ]
    (M : PDA Q α Γ) :
    decideWordBoundedFiniteTurns M = true ↔
      IsWordBounded M.language ∧ M.AcceptsInFiniteTurns := by
  unfold decideWordBoundedFiniteTurns
  cases hwb : decideWordBoundedWithWords M.pdaToCFG with
  | none =>
    simp only [Bool.false_eq_true, false_iff, not_and]
    intro h
    have hnot := decideWordBoundedWithWords_eq_none_imp_not M.pdaToCFG hwb
    rw [PDA.pdaToCFG_language] at hnot
    exact absurd h hnot
  | some ws =>
    have hsub : M.language ≤ wordBoundedLang ws := by
      have hs := decideWordBoundedWithWords_sound M.pdaToCFG hwb
      rwa [PDA.pdaToCFG_language] at hs
    have hsub' : M.language ≤ wordBoundedLang (List.ofFn ws.get) := by
      simpa [List.ofFn_get] using hsub
    rw [theorem_decLetterBounded_finiteTurns, invHomPDA_acceptsInFiniteTurns M ws.get hsub']
    exact ⟨fun h ↦ ⟨(isWordBounded_iff M.language).2 ⟨ws, hsub⟩, h.2⟩,
      fun h ↦ ⟨invHomPDA_isStrictlyLetterBounded M ws.get, h.2⟩⟩

/-- Computable `Decidable` instance for `Theorem \ref{theorem:decWordBounded}` (bullet 2). -/
def decidableWordBoundedInTurns {Q α Γ : Type}
    [Fintype Q] [DecidableEq Q] [Fintype α] [LinearOrder α] [Fintype Γ] [DecidableEq Γ]
    (M : PDA Q α Γ) (k : ℕ) :
    Decidable (IsWordBounded M.language ∧ M.AcceptsInTurnBound (fun _ ↦ k)) :=
  decidable_of_iff (decideWordBoundedInTurns M k = true)
    (theorem_decWordBounded_inTurns M k)

/-- Computable `Decidable` instance for `Theorem \ref{theorem:decWordBounded}` (bullet 1). -/
def decidableWordBoundedFiniteTurns {Q α Γ : Type}
    [Fintype Q] [DecidableEq Q] [Fintype α] [LinearOrder α] [Fintype Γ] [DecidableEq Γ]
    (M : PDA Q α Γ) :
    Decidable (IsWordBounded M.language ∧ M.AcceptsInFiniteTurns) :=
  decidable_of_iff (decideWordBoundedFiniteTurns M = true)
    (theorem_decWordBounded_finiteTurns M)

end DecWordBounded

/-! ### `Theorem \ref{th:lowerBound}` (`main.tex:745–749`) -/

section LowerBound

private def finRangeWord {m : ℕ} (e : Fin m → ℕ) : List (Fin m) :=
  letterWord (List.finRange m) (e ∘ Fin.cast List.length_finRange)

private lemma exists_homWord_letterWord_of_mem_wordBoundedLang {α : Type}
    (ws : List (List α)) {u : List α} (hu : u ∈ wordBoundedLang ws) :
    ∃ e : Fin ws.length → ℕ, u = homWord ws.get (finRangeWord e) := by
  induction ws generalizing u with
  | nil =>
    change u ∈ (1 : Language α) at hu
    rw [Language.mem_one] at hu
    subst hu
    exact ⟨Fin.elim0, by simp [finRangeWord, homWord_letterWord_finRange]⟩
  | cons w₀ ws ih =>
    change u ∈ KStar.kstar ({w₀} : Language α) * wordBoundedLang ws at hu
    rw [Language.mem_mul] at hu
    rcases hu with ⟨u₁, hu₁, u₂, hu₂, rfl⟩
    rcases mem_kstar_singleton_iff.1 hu₁ with ⟨k, rfl⟩
    rcases ih hu₂ with ⟨e', he'⟩
    refine ⟨Fin.cons k e', ?_⟩
    rw [finRangeWord, homWord_letterWord_finRange, List.ofFn_succ, List.flatten_cons,
      ← homWord_letterWord_finRange]
    simp only [Fin.cons_zero, Fin.cons_succ, List.get_eq_getElem]
    congr 1

private lemma length_homWord_finRangeWord {α : Type} {m : ℕ}
    (w : Fin m → List α) (e : Fin m → ℕ) :
    (homWord w (finRangeWord e)).length = ∑ i : Fin m, (w i).length * e i := by
  rw [length_homWord]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcnt : (finRangeWord e).count i = e i := by
    have h1 := count_letterWord_of_nodup_mt (List.nodup_finRange m)
      (e ∘ Fin.cast List.length_finRange) (i.cast List.length_finRange.symm)
    simpa [finRangeWord, List.get_eq_getElem] using h1
  rw [hcnt]

private lemma acceptingRun_numTurns_cast {Q α Γ : Type} {M : PDA Q α Γ} {u v : List α}
    (h : u = v) (r : M.AcceptingRun u) :
    (h ▸ r : M.AcceptingRun v).numTurns = r.numTurns := by
  subst h
  rfl

/-- **`Theorem \ref{th:lowerBound}` (`main.tex:745–749`)**:
for any PDA `M` accepting a word-bounded language, if its weak turn complexity `t(n)` is not
`O(1)`, then `t(n) ∈ O(n) \ o(n)`. -/
theorem theorem_lowerBound {Q α Γ : Type} [Finite Q] [Fintype α] [Finite Γ]
    (M : PDA Q α Γ) (hwb : IsWordBounded M.language)
    (hunb : ¬ ((fun n : ℕ ↦ (M.weakTurnComplexity n : ℝ)) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)))) :
    ((fun n : ℕ ↦ (M.weakTurnComplexity n : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ))) ∧
    ¬ ((fun n : ℕ ↦ (M.weakTurnComplexity n : ℝ)) =o[atTop] (fun n : ℕ ↦ (n : ℝ))) := by
  classical
  have hFQ : Fintype Q := Fintype.ofFinite Q
  have hFΓ : Fintype Γ := Fintype.ofFinite Γ
  rcases (isWordBounded_iff M.language).1 hwb with ⟨ws, hsub⟩
  let m := ws.length
  let w : Fin m → List α := ws.get
  let Mh := invHomPDA M w
  let M₀ := mapPDAAlphabet (optionFinEquiv m) (countTurnsPDA Mh)
  have hPar : IsSemilinearSet (parikhImage M₀.language) := pda_parikhImage_isSemilinearSet M₀
  let eSplit : (Fin (m + 1) → ℕ) ≃+ ℕ × (Fin m → ℕ) :=
    { toFun := fun v ↦ (v 0, fun i ↦ v i.succ)
      invFun := fun p ↦ Fin.cons p.1 p.2
      left_inv := fun v ↦ by funext i; cases i using Fin.cases <;> simp
      right_inv := fun ⟨k, e⟩ ↦ by ext <;> simp
      map_add' := fun u v ↦ by ext <;> simp }
  let S₀ : Set (ℕ × (Fin m → ℕ)) := eSplit '' parikhImage M₀.language
  have hS₀_semi : IsSemilinearSet S₀ := hPar.image eSplit.toAddMonoidHom
  have hS₀_mem : ∀ (k : ℕ) (e : Fin m → ℕ),
      (k, e) ∈ S₀ ↔
        ∃ r : M.AcceptingRun (homWord w (finRangeWord e)), r.numTurns = k := by
    intro k e
    have hmem_e : (k, e) ∈ S₀ ↔ Fin.cons k e ∈ parikhImage M₀.language := by
      constructor
      · rintro ⟨v, hv, hEq⟩
        have hv' : v = Fin.cons k e := by
          rw [← eSplit.symm_apply_apply v, hEq]
          rfl
        rwa [← hv']
      · intro h; exact ⟨Fin.cons k e, h, by ext <;> simp [eSplit]⟩
    rw [hmem_e, mem_parikhImage_iff]
    have hMh_lb : Mh.language ≤ letterBoundedLang (List.finRange m) := by
      rw [invHomPDA_language]
      intro x hx
      exact ((mem_invHomLang_iff w M.language x).1 hx).2
    have hpar_eq := countTurnsPDA_parikh_letterBounded Mh (List.nodup_finRange m) hMh_lb k
      (e ∘ Fin.cast List.length_finRange)
    rw [← lemma_inverseHomomorphism_turns M w
      ((mem_letterBoundedLang_iff (List.finRange m) (finRangeWord e)).2
        ⟨e ∘ Fin.cast List.length_finRange, rfl⟩) k]
    have hof0 : (optionFinEquiv m).symm 0 = none := rfl
    have hofS : ∀ i : Fin m, (optionFinEquiv m).symm i.succ = some i := fun _ ↦ rfl
    have h1 : (∃ w' ∈ M₀.language, parikhWord w' = Fin.cons k e) ↔
        ∃ x ∈ (countTurnsPDA Mh).language,
          x.count none = k ∧
          (∀ j : Fin (List.finRange m).length,
            x.count (some ((List.finRange m).get j)) = (e ∘ Fin.cast List.length_finRange) j) ∧
          ∀ a ∉ List.finRange m, x.count (some a) = 0 := by
      constructor
      · rintro ⟨w', hw', hpw⟩
        refine ⟨w'.map (optionFinEquiv m).symm,
          (mem_mapPDAAlphabet_language_iff _ _ _).1 hw', ?_, ?_,
          fun a ha ↦ absurd (List.mem_finRange a) ha⟩
        · have h0 := congrFun hpw 0
          have hmap : (w'.map (optionFinEquiv m).symm).map (optionFinEquiv m) = w' := by simp
          rw [← hmap, parikhWord_map_equiv, hof0] at h0
          exact h0
        · intro j
          have hj := congrFun hpw (j.cast List.length_finRange).succ
          have hmap : (w'.map (optionFinEquiv m).symm).map (optionFinEquiv m) = w' := by simp
          rw [← hmap, parikhWord_map_equiv, hofS] at hj
          simpa [List.get_eq_getElem] using hj
      · rintro ⟨x, hx, hx0, hxj, _⟩
        refine ⟨x.map (optionFinEquiv m), ?_, ?_⟩
        · rw [mem_mapPDAAlphabet_language_iff]; simpa using hx
        · funext idx
          rw [parikhWord_map_equiv]
          cases idx using Fin.cases with
          | zero => rw [hof0]; exact hx0
          | succ i =>
            have hi := hxj (i.cast List.length_finRange.symm)
            rw [hofS]
            simpa [List.get_eq_getElem] using hi
    rw [h1]
    exact hpar_eq
  let Smin := minSlice S₀
  have hSmin_semi : IsSemilinearSet Smin := lemma_minSemilinear_min hS₀_semi
  let T := weightedImage (fun i : Fin m ↦ (w i).length) Smin
  have hT_semi : IsSemilinearSet T := lemma_minSemilinear_semilinear _ hSmin_semi
  let Tmax : Set (ℕ × ℕ) := {p : ℕ × ℕ | p ∈ T ∧ ∀ k : ℕ, (k, p.2) ∈ T → k ≤ p.1}
  have hTmax_semi : IsSemilinearSet Tmax := isSemilinearSet_maxSlice_pair hT_semi
  have hTmax_func : IsFunctionalInSnd Tmax := isFunctionalInSnd_iff.2 fun n i₁ i₂ h₁ h₂ ↦
    le_antisymm (h₂.2 i₁ h₁.1) (h₁.2 i₂ h₂.1)
  have hT_mem : ∀ k n : ℕ, (k, n) ∈ T ↔
      ∃ u ∈ M.language, u.length = n ∧ k = M.minTurnsWord u := by
    intro k n
    rw [mem_weightedImage_iff]
    constructor
    · rintro ⟨⟨k', e⟩, hmin, hEq⟩
      rw [mem_minSlice_iff] at hmin
      rcases hmin with ⟨hmem₀, hmin₀⟩
      simp only [Prod.mk.injEq] at hEq
      rcases hEq with ⟨rfl, rfl⟩
      let u := homWord w (finRangeWord e)
      rcases (hS₀_mem k e).1 hmem₀ with ⟨r, hr⟩
      have hu : u ∈ M.language := (PDA.mem_language_iff M u).2 ⟨r⟩
      refine ⟨u, hu, length_homWord_finRangeWord w e, ?_⟩
      apply le_antisymm
      · rcases M.minTurnsWord_spec hu with ⟨rmin, hrmin⟩
        exact hmin₀ (M.minTurnsWord u) ((hS₀_mem _ e).2 ⟨rmin, hrmin⟩)
      · exact hr ▸ M.minTurnsWord_le r
    · rintro ⟨u, hu, rfl, rfl⟩
      rcases exists_homWord_letterWord_of_mem_wordBoundedLang ws (hsub hu) with ⟨e, he⟩
      refine ⟨(M.minTurnsWord u, e), mem_minSlice_iff.2 ⟨?_, ?_⟩, ?_⟩
      · rw [hS₀_mem]
        rcases M.minTurnsWord_spec hu with ⟨r, hr⟩
        exact ⟨he ▸ r, (acceptingRun_numTurns_cast he r).trans hr⟩
      · intro k' hk'
        rcases (hS₀_mem k' e).1 hk' with ⟨r', hr'⟩
        have hnum : (he.symm ▸ r' : M.AcceptingRun u).numTurns = k' :=
          (acceptingRun_numTurns_cast he.symm r').trans hr'
        exact hnum ▸ M.minTurnsWord_le (he.symm ▸ r')
      · ext
        · rfl
        · dsimp only
          rw [he, length_homWord_finRangeWord]
  have hfun_eq : semilinearFun Tmax = M.weakTurnComplexity := by
    funext n
    by_cases hne : ∃ u : List α, u.length = n ∧ u ∈ M.language
    · rcases M.exists_word_weakTurnComplexity hne with ⟨u, hlen, hu, hval⟩
      have hmem : (M.weakTurnComplexity n, n) ∈ Tmax := by
        refine ⟨(hT_mem _ _).2 ⟨u, hu, hlen, hval.symm⟩, fun k hk ↦ ?_⟩
        rcases (hT_mem k n).1 hk with ⟨u', hu', hlen', rfl⟩
        rw [← hlen']
        exact M.minTurnsWord_le_weakTurnComplexity hu'
      exact semilinearFun_eq_of_mem hTmax_func hmem
    · push Not at hne
      have hno : ∀ k : ℕ, (k, n) ∉ Tmax := by
        intro k hk
        rcases (hT_mem k n).1 hk.1 with ⟨u, hu, hlen, _⟩
        exact hne u hlen hu
      rw [semilinearFun_eq_zero_of_forall_notMem hno,
        M.weakTurnComplexity_eq_zero_of_no_word hne]
  rw [← hfun_eq] at hunb ⊢
  exact lemma_linearGrow hTmax_semi hTmax_func hunb

end LowerBound

/-! ### `Theorem \ref{th:accept}` (`main.tex:831–839`) and `Corollary` (`main.tex:886–889`) -/

section AcceptMeasure

private lemma accept_semilinear_aux {Q α Γ : Type} [Finite Q] [Finite α] [Finite Γ]
    (M : PDA Q α Γ) :
    let S : Set (ℕ × ℕ) :=
      {p : ℕ × ℕ | ∃ u : List α, u.length = p.2 ∧ ∃ r : M.AcceptingRun u, r.numTurns = p.1}
    let Smax : Set (ℕ × ℕ) := {p : ℕ × ℕ | p ∈ S ∧ ∀ k : ℕ, (k, p.2) ∈ S → k ≤ p.1}
    IsSemilinearSet Smax ∧ IsFunctionalInSnd Smax ∧
      ∀ n : ℕ, M.acceptTurnComplexity n ≠ ⊤ →
        M.acceptTurnComplexity n = (semilinearFun Smax n : ℕ∞) := by
  classical
  have hFQ : Fintype Q := Fintype.ofFinite Q
  have hFα : Fintype α := Fintype.ofFinite α
  have hFΓ : Fintype Γ := Fintype.ofFinite Γ
  let S : Set (ℕ × ℕ) :=
    {p : ℕ × ℕ | ∃ u : List α, u.length = p.2 ∧ ∃ r : M.AcceptingRun u, r.numTurns = p.1}
  let Smax : Set (ℕ × ℕ) := {p : ℕ × ℕ | p ∈ S ∧ ∀ k : ℕ, (k, p.2) ∈ S → k ≤ p.1}
  let Mu := collapseToUnary (countTurnsPDA M)
  have hPar : IsSemilinearSet (parikhImage Mu.language) := pda_parikhImage_isSemilinearSet Mu
  let e₂ : (Fin 2 → ℕ) ≃+ ℕ × ℕ :=
    { toFun := fun v ↦ (v 0, v 1)
      invFun := fun p ↦ ![p.1, p.2]
      left_inv := fun v ↦ by funext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  have hS_eq : S = e₂ '' parikhImage Mu.language := by
    ext ⟨t, n⟩
    simp only [Set.mem_image, S, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨u, rfl, r, rfl⟩
      rcases ((lemma_countTurns M).1 u r.numTurns).2 ⟨r, rfl⟩ with ⟨w, hw, hproj, hcnt⟩
      refine ⟨parikhWord (w.map collapseSym), ?_, ?_⟩
      · rw [mem_parikhImage_iff]
        exact ⟨w.map collapseSym, (collapseToUnary_language _ _).2 ⟨w, hw, rfl⟩, rfl⟩
      · change (parikhWord (w.map collapseSym) 0, parikhWord (w.map collapseSym) 1) =
          (r.numTurns, u.length)
        rw [parikhWord_apply, parikhWord_apply, count_collapseSym_zero, count_collapseSym_one,
          hcnt, hproj]
    · rintro ⟨v, hv, hEq⟩
      rw [mem_parikhImage_iff] at hv
      rcases hv with ⟨w₂, hw₂, rfl⟩
      rcases (collapseToUnary_language _ _).1 hw₂ with ⟨w, hw, rfl⟩
      have hEq' : (parikhWord (w.map collapseSym) 0, parikhWord (w.map collapseSym) 1) = (t, n) :=
        hEq
      have ht : w.count none = t := by
        have h0 : parikhWord (w.map collapseSym) 0 = t := congrArg Prod.fst hEq'
        rw [parikhWord_apply, count_collapseSym_zero] at h0
        exact h0
      have hn : (projSigma w).length = n := by
        have h1 : parikhWord (w.map collapseSym) 1 = n := congrArg Prod.snd hEq'
        rw [parikhWord_apply, count_collapseSym_one] at h1
        exact h1
      rcases ((lemma_countTurns M).1 (projSigma w) t).1 ⟨w, hw, rfl, ht⟩ with ⟨r, hr⟩
      exact ⟨projSigma w, hn, r, hr⟩
  have hS_semi : IsSemilinearSet S := hS_eq ▸ hPar.image e₂.toAddMonoidHom
  have hSmax_semi : IsSemilinearSet Smax := isSemilinearSet_maxSlice_pair hS_semi
  have hSmax_func : IsFunctionalInSnd Smax := isFunctionalInSnd_iff.2 fun n i₁ i₂ h₁ h₂ ↦
    le_antisymm (h₂.2 i₁ h₁.1) (h₁.2 i₂ h₂.1)
  refine ⟨hSmax_semi, hSmax_func, fun n hne ↦ ?_⟩
  rcases ENat.ne_top_iff_exists.1 hne with ⟨m, hm⟩
  rw [← hm]
  have hle_m : ∀ k : ℕ, (k, n) ∈ S → k ≤ m := by
    rintro k ⟨u, hlen, r, rfl⟩
    have h1 : (r.numTurns : ℕ∞) ≤ M.acceptTurnComplexity n := by
      rw [PDA.acceptTurnComplexity_eq]
      exact le_iSup_of_le ⟨u, hlen⟩ (le_iSup_of_le r le_rfl)
    rw [← hm] at h1
    exact Nat.cast_le.1 h1
  by_cases hm0 : m = 0
  · subst hm0
    by_cases hex : ∃ k : ℕ, (k, n) ∈ S
    · rcases hex with ⟨k, hk⟩
      have hk0 : k = 0 := Nat.eq_zero_of_le_zero (hle_m k hk)
      subst hk0
      have hmem : (0, n) ∈ Smax := ⟨hk, hle_m⟩
      rw [semilinearFun_eq_of_mem hSmax_func hmem]
    · have hno : ∀ k : ℕ, (k, n) ∉ Smax := fun k hk ↦ hex ⟨k, hk.1⟩
      rw [semilinearFun_eq_zero_of_forall_notMem hno]
  · have hmemS : (m, n) ∈ S := by
      by_contra hnot
      have hle_pred : M.acceptTurnComplexity n ≤ ((m - 1 : ℕ) : ℕ∞) := by
        rw [PDA.acceptTurnComplexity_eq]
        refine iSup_le fun ⟨u, hlen⟩ ↦ iSup_le fun r ↦ ?_
        have h1 : r.numTurns ≤ m := hle_m r.numTurns ⟨u, hlen, r, rfl⟩
        have hne_m : r.numTurns ≠ m := fun heq ↦ hnot ⟨u, hlen, r, heq⟩
        exact Nat.cast_le.2 (by omega)
      rw [← hm] at hle_pred
      have : m ≤ m - 1 := Nat.cast_le.1 hle_pred
      omega
    have hmem : (m, n) ∈ Smax := ⟨hmemS, hle_m⟩
    rw [semilinearFun_eq_of_mem hSmax_func hmem]

/-- **`Theorem \ref{th:accept}` (part 1, `main.tex:831–836`)**:
for any PDA `M`, if its `accept` turn complexity `t(n)` is not `O(1)`, then `t(n) ∉ o(n)`. -/
theorem theorem_accept_lowerBound {Q α Γ : Type} [Finite Q] [Finite α] [Finite Γ]
    (M : PDA Q α Γ) (hunb : ¬ IsBigOConstENat M.acceptTurnComplexity) :
    ¬ IsLittleOLinearENat M.acceptTurnComplexity := by
  let S : Set (ℕ × ℕ) :=
    {p : ℕ × ℕ | ∃ u : List α, u.length = p.2 ∧ ∃ r : M.AcceptingRun u, r.numTurns = p.1}
  let Smax : Set (ℕ × ℕ) := {p : ℕ × ℕ | p ∈ S ∧ ∀ k : ℕ, (k, p.2) ∈ S → k ≤ p.1}
  rcases accept_semilinear_aux M with ⟨hSmax_semi, hSmax_func, hagree⟩
  intro hlo
  rcases (isLittleOLinearENat_iff M.acceptTurnComplexity).1 hlo 1 zero_lt_one with ⟨N₀, hN₀⟩
  have hfin : ∀ n ≥ N₀, M.acceptTurnComplexity n = (semilinearFun Smax n : ℕ∞) := by
    intro n hn
    rcases hN₀ n hn with ⟨m, hm, _⟩
    exact hagree n (by rw [hm]; exact ENat.natCast_ne_top m)
  have hnot_O1 :
      ¬ ((fun n : ℕ ↦ (semilinearFun Smax n : ℝ)) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ))) := by
    intro hO1
    rcases (isBigO_one_iff_bounded _).1 hO1 with ⟨C, hC⟩
    apply hunb
    rw [isBigOConstENat_iff]
    refine ⟨C, N₀, fun n hn ↦ ?_⟩
    rw [hfin n hn]
    exact Nat.cast_le.2 (hC n)
  have hnot_lo := (lemma_linearGrow hSmax_semi hSmax_func hnot_O1).2
  apply hnot_lo
  rw [← isLittleOLinearENat_coe_iff, isLittleOLinearENat_iff]
  intro ε hε
  rcases (isLittleOLinearENat_iff M.acceptTurnComplexity).1 hlo ε hε with ⟨N₁, hN₁⟩
  refine ⟨max N₀ N₁, fun n hn ↦ ?_⟩
  rcases hN₁ n ((le_max_right N₀ N₁).trans hn) with ⟨m, hm, hle⟩
  refine ⟨m, ?_, hle⟩
  rw [← hfin n ((le_max_left N₀ N₁).trans hn), hm]

/-- **`Theorem \ref{th:accept}` (part 2, `main.tex:837–838`)**:
if for every `w ∈ L(M)` the set of accepting computations on `w` is finite, then the `accept` turn
complexity of `M` is `O(n)`. -/
theorem theorem_accept_upperBound {Q α Γ : Type} [Finite Q] [Finite α] [Finite Γ]
    (M : PDA Q α Γ) (hfin : ∀ w ∈ M.language, Finite (M.AcceptingRun w)) :
    IsBigOLinearENat M.acceptTurnComplexity := by
  classical
  have hFα : Fintype α := Fintype.ofFinite α
  let S : Set (ℕ × ℕ) :=
    {p : ℕ × ℕ | ∃ u : List α, u.length = p.2 ∧ ∃ r : M.AcceptingRun u, r.numTurns = p.1}
  let Smax : Set (ℕ × ℕ) := {p : ℕ × ℕ | p ∈ S ∧ ∀ k : ℕ, (k, p.2) ∈ S → k ≤ p.1}
  rcases accept_semilinear_aux M with ⟨hSmax_semi, hSmax_func, hagree⟩
  have hne_top : ∀ n : ℕ, M.acceptTurnComplexity n ≠ ⊤ := by
    intro n
    have hfinW : Finite {w : List α // w.length = n} := by
      let e : {w : List α // w.length = n} ≃ (Fin n → α) :=
        { toFun := fun ⟨w, hlen⟩ i ↦ w.get (i.cast hlen.symm)
          invFun := fun f ↦ ⟨List.ofFn f, List.length_ofFn⟩
          left_inv := fun ⟨w, hlen⟩ ↦ by
            ext1
            refine List.ext_get (by simp [hlen]) fun i hi₁ hi₂ ↦ by simp
          right_inv := fun f ↦ by funext i; simp }
      exact Finite.of_equiv (Fin n → α) e.symm
    have hfinR : ∀ w : {w : List α // w.length = n}, Finite (M.AcceptingRun w.1) := by
      intro ⟨w, _⟩
      by_cases hw : w ∈ M.language
      · exact hfin w hw
      · have hEmp : IsEmpty (M.AcceptingRun w) := ⟨fun r ↦ hw ((PDA.mem_language_iff M w).2 ⟨r⟩)⟩
        exact @Finite.of_fintype _ (@Fintype.ofIsEmpty _ hEmp)
    let _ : Finite {w : List α // w.length = n} := hfinW
    let _ : ∀ w : {w : List α // w.length = n}, Finite (M.AcceptingRun w.1) := hfinR
    have hF_sig : Fintype ((w : {w : List α // w.length = n}) × M.AcceptingRun w.1) :=
      Fintype.ofFinite _
    let B : ℕ := (@Finset.univ _ hF_sig).sup fun p : (w : {w : List α // w.length = n}) ×
        M.AcceptingRun w.1 ↦ p.2.numTurns
    have hle : M.acceptTurnComplexity n ≤ (B : ℕ∞) := by
      rw [PDA.acceptTurnComplexity_eq]
      refine iSup_le fun w ↦ iSup_le fun r ↦ ?_
      exact Nat.cast_le.2 (Finset.le_sup (f := fun p : (w : {w : List α // w.length = n}) ×
        M.AcceptingRun w.1 ↦ p.2.numTurns) (@Finset.mem_univ _ hF_sig ⟨w, r⟩))
    exact ne_top_of_le_ne_top (ENat.natCast_ne_top B) hle
  have hfun : M.acceptTurnComplexity = fun n ↦ (semilinearFun Smax n : ℕ∞) :=
    funext fun n ↦ hagree n (hne_top n)
  rw [hfun, isBigOLinearENat_coe_iff]
  exact semilinearFun_isBigO_linear hSmax_semi hSmax_func

/-- **`Corollary` (`main.tex:886–889`)**:
for any deterministic PDA `M`, if its weak turn complexity `t(n)` is not `O(1)`, then
`t(n) ∈ O(n) \ o(n)`. -/
theorem corollary_dpda_lowerBound {Q α Γ : Type} [Finite Q] [Fintype α] [Finite Γ]
    (M : PDA Q α Γ) (hM : M.IsDeterministic)
    (hunb : ¬ ((fun n : ℕ ↦ (M.weakTurnComplexity n : ℝ)) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)))) :
    ((fun n : ℕ ↦ (M.weakTurnComplexity n : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ))) ∧
    ¬ ((fun n : ℕ ↦ (M.weakTurnComplexity n : ℝ)) =o[atTop] (fun n : ℕ ↦ (n : ℝ))) := by
  have heq : M.acceptTurnComplexity = fun n ↦ (M.weakTurnComplexity n : ℕ∞) :=
    funext hM.acceptTurnComplexity_eq_weak
  have hunb' : ¬ IsBigOConstENat M.acceptTurnComplexity := by
    rwa [heq, isBigOConstENat_coe_iff]
  have hfin : ∀ w ∈ M.language, Finite (M.AcceptingRun w) := fun w _ ↦ by
    let _ : Subsingleton (M.AcceptingRun w) := hM.subsingleton_acceptingRun w
    exact Finite.of_subsingleton
  refine ⟨?_, ?_⟩
  · rw [← isBigOLinearENat_coe_iff, ← heq]
    exact theorem_accept_upperBound M hfin
  · rw [← isLittleOLinearENat_coe_iff, ← heq]
    exact theorem_accept_lowerBound M hunb'

end AcceptMeasure

/-! ### Non-degenerate intended-domain joint-hypothesis witnesses -/

section Witnesses

/-- A 2-state deterministic 1-turn PDA over `Bool` accepting `{falseⁿ ++ trueⁿ | n ≥ 1}`:
each `false` pushes `1` onto the stack (non-decreasing phase), each `true` pops `1` (at most one
turn on the first `true`), and finally `0` is popped on `ε`. -/
def oneTurnPDA : PDA (Fin 2) Bool (Fin 2) where
  start := 0
  bottom := 0
  transition q a? A :=
    match q, a?, A with
    | 0, some false, 0 => {(0, [1, 0])}
    | 0, some false, 1 => {(0, [1, 1])}
    | 0, some true, 1 => {(1, [])}
    | 1, some true, 1 => {(1, [])}
    | 1, none, 0 => {(1, [])}
    | _, _, _ => ∅

/-- Joint-hypothesis non-vacuity witness for `Theorem \ref{th:lowerBound}`,
`Theorem \ref{th:accept}`, and `Corollary` using the 3-state deterministic PDA `counterexPDA`
accepting `{falseⁿ ++ trueⁿ | n ≥ 1}` in `n` turns (`t(2n) = n ∉ O(1)`). -/
theorem witness_counterexPDA_joint :
    counterexPDA.IsDeterministic ∧
    IsStrictlyLetterBounded counterexPDA.language ∧
    IsWordBounded counterexPDA.language ∧
    ¬ ((fun n : ℕ ↦ (counterexPDA.weakTurnComplexity n : ℝ)) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ))) ∧
    ((fun n : ℕ ↦ (counterexPDA.weakTurnComplexity n : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ))) ∧
    ¬ ((fun n : ℕ ↦ (counterexPDA.weakTurnComplexity n : ℝ)) =o[atTop] (fun n : ℕ ↦ (n : ℝ))) := by
  have hslb : IsStrictlyLetterBounded counterexPDA.language := by
    rw [isStrictlyLetterBounded_iff_exists_perm]
    refine ⟨[false, true], by decide, fun a ↦ by cases a <;> simp, fun w hw ↦ ?_⟩
    change w ∈ counterexPDA.language at hw
    rw [PDA.mem_language_iff] at hw
    rcases hw with ⟨r⟩
    rcases counterexPDA_acceptingRun_spec w r with ⟨n, _, rfl, _⟩
    exact (mem_letterBoundedLang_iff [false, true] _).2
      ⟨fun _ ↦ n, by simp [letterWord_cons, letterWord_nil]⟩
  have hwb : IsWordBounded counterexPDA.language := by
    rw [isWordBounded_iff]
    exact ⟨[[false], [true]], by
      intro w hw
      change w ∈ counterexPDA.language at hw
      rw [PDA.mem_language_iff] at hw
      rcases hw with ⟨r⟩
      rcases counterexPDA_acceptingRun_spec w r with ⟨n, _, rfl, _⟩
      exact (mem_letterBoundedLang_iff [false, true] _).2
        ⟨fun _ ↦ n, by simp [letterWord_cons, letterWord_nil]⟩⟩
  have hunb :
      ¬ ((fun n : ℕ ↦ (counterexPDA.weakTurnComplexity n : ℝ)) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)))
        := by
    intro hO1
    rcases (isBigO_one_iff_bounded _).1 hO1 with ⟨C, hC⟩
    let n := C + 1
    rcases counterexPDA_accepts_ab n (by omega) with ⟨r, hr⟩
    let w := List.replicate n false ++ List.replicate n true
    have hw_mem : w ∈ counterexPDA.language := (PDA.mem_language_iff counterexPDA w).2 ⟨r⟩
    have hmin : counterexPDA.minTurnsWord w = n := by
      rcases counterexPDA.minTurnsWord_spec hw_mem with ⟨r', hr'⟩
      have heq : r' = r :=
        Subsingleton.elim (h := counterexPDA_isDeterministic.subsingleton_acceptingRun w) r' r
      rw [← hr', heq, hr]
    have hle := counterexPDA.minTurnsWord_le_weakTurnComplexity hw_mem
    rw [hmin] at hle
    have hC' := hC w.length
    omega
  have hres := theorem_lowerBound counterexPDA hwb hunb
  exact ⟨counterexPDA_isDeterministic, hslb, hwb, hunb, hres.1, hres.2⟩

/-- Non-degenerate positive witness for `Theorem \ref{theorem:decLetterBounded}` and
`Theorem \ref{theorem:decWordBounded}`: `oneTurnPDA` accepts `[false, true]` in `1` turn. -/
theorem witness_oneTurnPDA_accepts :
    ∃ r : oneTurnPDA.AcceptingRun [false, true], r.numTurns = 1 := by
  let cs : List (PDA.Config (Fin 2) Bool (Fin 2)) :=
    [⟨0, [false, true], [0]⟩, ⟨0, [true], [1, 0]⟩, ⟨1, [], [0]⟩, ⟨1, [], []⟩]
  have hch : cs.IsChain oneTurnPDA.Step := by
    simp only [cs, List.isChain_cons_cons]
    refine ⟨?_, ?_, ?_, List.isChain_singleton _⟩
    · exact PDA.Step.sym (M := oneTurnPDA) (input := [true]) (rest := [])
        (by decide : (0, ([1, 0] : List (Fin 2))) ∈ oneTurnPDA.transition 0 (some false) 0)
    · exact PDA.Step.sym (M := oneTurnPDA) (input := []) (rest := [0])
        (by decide : (1, ([] : List (Fin 2))) ∈ oneTurnPDA.transition 0 (some true) 1)
    · exact PDA.Step.eps (M := oneTurnPDA) (input := []) (rest := [])
        (by decide : (1, ([] : List (Fin 2))) ∈ oneTurnPDA.transition 1 none 0)
  refine ⟨⟨1, ⟨cs, List.cons_ne_nil _ _, rfl, rfl, hch⟩⟩, ?_⟩
  rw [PDA.AcceptingRun.numTurns_eq, PDA.Run.numTurns_eq, PDA.Run.heights_eq,
    ← countTurnsPhase_eq_countTurns, countTurnsPhase_eq]
  rfl

private lemma oneTurnPDA_phase1_only :
    ∀ (l : List (PDA.Config (Fin 2) Bool (Fin 2))) (hne : l ≠ [])
      (w : List Bool) (r : ℕ) (q_end : Fin 2),
      l.head hne = ⟨1, w, List.replicate r 1 ++ [0]⟩ →
      l.getLast hne = ⟨q_end, [], []⟩ →
      l.IsChain oneTurnPDA.Step →
      w = List.replicate r true ∧
        (phaseCountAux .dec (r + 1) (l.tail.map fun c ↦ c.stack.length)).2 = 0 := by
  intro l
  induction l with
  | nil => intro hne; exact absurd rfl hne
  | cons c₀ rest ih =>
    intro hne w r q_end hhd hlt hch
    simp only [List.head_cons] at hhd
    subst hhd
    cases rest with
    | nil =>
      simp only [List.getLast_singleton] at hlt
      have := congrArg PDA.Config.stack hlt
      simp at this
    | cons c₁ rest' =>
      rw [List.isChain_cons_cons] at hch
      have hne1 : c₁ :: rest' ≠ [] := List.cons_ne_nil _ _
      have hlt1 : (c₁ :: rest').getLast hne1 = ⟨q_end, [], []⟩ := by
        simpa [List.getLast_cons hne1] using hlt
      cases r with
      | zero =>
        simp only [List.replicate_zero, List.nil_append] at hch
        cases hstep : hch.1 with
        | sym htr => simp [oneTurnPDA] at htr
        | @eps _ q' _ _ _ γ htr =>
          simp only [oneTurnPDA, Finset.mem_singleton, Prod.mk.injEq] at htr
          rcases htr with ⟨rfl, rfl⟩
          cases rest' with
          | nil =>
            simp only [List.getLast_singleton] at hlt1
            exact ⟨congrArg PDA.Config.input hlt1, rfl⟩
          | cons c₂ rest'' =>
            have h2 := hch.2; rw [List.isChain_cons_cons] at h2; cases h2.1
      | succ r =>
        simp only [List.replicate_succ, List.cons_append] at hch
        cases hstep : hch.1 with
        | eps htr => simp [oneTurnPDA] at htr
        | @sym _ q' a w' _ _ γ htr =>
          cases a with
          | false => simp [oneTurnPDA] at htr
          | true =>
            simp only [oneTurnPDA, Finset.mem_singleton, Prod.mk.injEq] at htr
            rcases htr with ⟨rfl, rfl⟩
            rcases ih hne1 w' r q_end (by simp) hlt1 hch.2 with ⟨hw', hph'⟩
            refine ⟨by simp [hw', List.replicate_succ], ?_⟩
            simp only [List.tail_cons, List.map_cons, List.nil_append, List.length_append,
              List.length_replicate, List.length_singleton, phaseCountAux_cons]
            have h1 : isTurnStep .dec (r + 1 + 1) (r + 1) = false := isTurnStep_dec _ _
            have h2 : updatePhase .dec (r + 1 + 1) (r + 1) = .dec :=
              updatePhase_of_gt_dec (by omega)
            rw [h1, h2]
            simpa using hph'

private lemma oneTurnPDA_phase0_only :
    ∀ (l : List (PDA.Config (Fin 2) Bool (Fin 2))) (hne : l ≠ [])
      (w : List Bool) (r : ℕ) (q_end : Fin 2),
      1 ≤ r →
      l.head hne = ⟨0, w, List.replicate r 1 ++ [0]⟩ →
      l.getLast hne = ⟨q_end, [], []⟩ →
      l.IsChain oneTurnPDA.Step →
      (∃ k : ℕ, w = List.replicate k false ++ List.replicate (r + k) true) ∧
        (phaseCountAux .inc (r + 1) (l.tail.map fun c ↦ c.stack.length)).2 = 1 := by
  intro l
  induction l with
  | nil => intro hne; exact absurd rfl hne
  | cons c₀ rest ih =>
    intro hne w r q_end hr hhd hlt hch
    simp only [List.head_cons] at hhd
    subst hhd
    cases rest with
    | nil =>
      simp only [List.getLast_singleton] at hlt
      have := congrArg PDA.Config.stack hlt
      simp at this
    | cons c₁ rest' =>
      rw [List.isChain_cons_cons] at hch
      have hne1 : c₁ :: rest' ≠ [] := List.cons_ne_nil _ _
      have hlt1 : (c₁ :: rest').getLast hne1 = ⟨q_end, [], []⟩ := by
        simpa [List.getLast_cons hne1] using hlt
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0) with ⟨r', rfl⟩
      simp only [List.replicate_succ, List.cons_append] at hch
      cases hstep : hch.1 with
      | eps htr => simp [oneTurnPDA] at htr
      | @sym _ q' a w' _ _ γ htr =>
        cases a with
        | true =>
          simp only [oneTurnPDA, Finset.mem_singleton, Prod.mk.injEq] at htr
          rcases htr with ⟨rfl, rfl⟩
          rcases oneTurnPDA_phase1_only _ hne1 w' r' q_end (by simp) hlt1 hch.2 with ⟨hw', hph'⟩
          refine ⟨⟨0, by simp [hw', List.replicate_succ]⟩, ?_⟩
          simp only [List.tail_cons, List.map_cons, List.nil_append, List.length_append,
            List.length_replicate, List.length_singleton, phaseCountAux_cons]
          have h1 : isTurnStep .inc (r' + 1 + 1) (r' + 1) = true :=
            isTurnStep_inc_of_gt (by omega)
          have h2 : updatePhase .inc (r' + 1 + 1) (r' + 1) = .dec :=
            updatePhase_of_gt_inc (by omega)
          rw [h1, h2]
          simpa using hph'
        | false =>
          simp only [oneTurnPDA, Finset.mem_singleton, Prod.mk.injEq] at htr
          rcases htr with ⟨rfl, rfl⟩
          have hhd1 : (⟨0, w', [1, 1] ++ (List.replicate r' 1 ++ [0])⟩ :: rest').head hne1 =
              ⟨0, w', List.replicate (r' + 2) 1 ++ [0]⟩ := by
            simp [List.replicate_succ]
          rcases ih hne1 w' (r' + 2) q_end (by omega) hhd1 hlt1 hch.2 with ⟨⟨k, hk⟩, hph'⟩
          refine ⟨⟨k + 1, ?_⟩, ?_⟩
          · rw [hk, List.replicate_succ, List.cons_append,
              show r' + 2 + k = r' + 1 + (k + 1) by omega]
          · simp only [List.tail_cons, List.map_cons, List.cons_append, List.nil_append,
              List.length_cons, List.length_append, List.length_replicate, List.length_nil,
              phaseCountAux_cons]
            have h1 : isTurnStep .inc (r' + 1 + 1) (r' + 1 + 1 + 1) = false :=
              isTurnStep_of_le .inc (by omega)
            have h2 : updatePhase .inc (r' + 1 + 1) (r' + 1 + 1 + 1) = .inc :=
              updatePhase_of_lt .inc (by omega)
            change ((phaseCountAux (updatePhase .inc (r' + 1 + 1) (r' + 1 + 1 + 1))
              (r' + 1 + 1 + 1) (rest'.map fun c ↦ c.stack.length)).2 +
              if isTurnStep .inc (r' + 1 + 1) (r' + 1 + 1 + 1) = true then 1 else 0) = 1
            rw [h1, h2]
            simpa [Nat.add_assoc] using hph'

/-- Joint-hypothesis positive witness for `Theorem \ref{theorem:decLetterBounded}` and
`Theorem \ref{theorem:decWordBounded}`: `oneTurnPDA` accepts a non-empty strictly letter-bounded
(hence word-bounded) language in `1` turn, and all four decision procedures return `true`. -/
theorem witness_oneTurnPDA_joint :
    IsStrictlyLetterBounded oneTurnPDA.language ∧
    IsWordBounded oneTurnPDA.language ∧
    oneTurnPDA.AcceptsInTurnBound (fun _ ↦ 1) ∧
    oneTurnPDA.AcceptsInFiniteTurns ∧
    decideStrictlyLetterBoundedInTurns oneTurnPDA 1 = true ∧
    decideStrictlyLetterBoundedFiniteTurns oneTurnPDA = true ∧
    decideWordBoundedInTurns oneTurnPDA 1 = true ∧
    decideWordBoundedFiniteTurns oneTurnPDA = true := by
  have hspec : ∀ w (r : oneTurnPDA.AcceptingRun w),
      (∃ n : ℕ, 1 ≤ n ∧ w = List.replicate n false ++ List.replicate n true) ∧
        r.numTurns = 1 := by
    intro w r
    have hch := r.run.chain_step
    have hhd := r.run.head_eq
    have hlt := r.run.last_eq
    cases hc : r.run.configs with
    | nil => exact absurd hc r.run.ne_nil
    | cons c₀ rest =>
      have hc0 : c₀ = ⟨0, w, [0]⟩ := by simpa [hc, PDA.initial_eq, oneTurnPDA] using hhd
      subst hc0
      cases rest with
      | nil => simp [hc] at hlt
      | cons c₁ rest' =>
        rw [hc, List.isChain_cons_cons] at hch
        have hne1 : c₁ :: rest' ≠ [] := List.cons_ne_nil _ _
        have hlt1 : (c₁ :: rest').getLast hne1 = ⟨r.endState, [], []⟩ := by
          simpa [hc, List.getLast_cons hne1] using hlt
        cases hstep : hch.1 with
        | eps htr => simp [oneTurnPDA] at htr
        | @sym _ q' a w' _ _ γ htr =>
          cases a with
          | true => simp [oneTurnPDA] at htr
          | false =>
            simp only [oneTurnPDA, Finset.mem_singleton, Prod.mk.injEq] at htr
            rcases htr with ⟨rfl, rfl⟩
            rcases oneTurnPDA_phase0_only _ hne1 w' 1 r.endState le_rfl (by simp) hlt1 hch.2 with
              ⟨⟨k, hk⟩, hph⟩
            refine ⟨⟨k + 1, by omega, ?_⟩, ?_⟩
            · rw [hk, List.replicate_succ, List.cons_append, Nat.add_comm 1 k]
            · rw [PDA.AcceptingRun.numTurns_eq, PDA.Run.numTurns_eq, PDA.Run.heights_eq,
                ← countTurnsPhase_eq_countTurns, countTurnsPhase_eq, hc]
              simp only [List.map_cons, phaseCount_cons, phaseCountAux_cons]
              have hlen0 : ([0] : List (Fin 2)).length = 1 := rfl
              have hlen1 : ([1, 0] ++ ([] : List (Fin 2))).length = 2 := rfl
              rw [hlen0, hlen1]
              change (phaseCountAux .inc 2 (rest'.map fun c ↦ c.stack.length)).2 + 0 = 1
              simpa using hph
  have hslb : IsStrictlyLetterBounded oneTurnPDA.language := by
    rw [isStrictlyLetterBounded_iff_exists_perm]
    refine ⟨[false, true], by decide, fun a ↦ by cases a <;> simp, fun w hw ↦ ?_⟩
    change w ∈ oneTurnPDA.language at hw
    rw [PDA.mem_language_iff] at hw
    rcases hw with ⟨r⟩
    rcases (hspec w r).1 with ⟨n, _, rfl⟩
    exact (mem_letterBoundedLang_iff [false, true] _).2
      ⟨fun _ ↦ n, by simp [letterWord_cons, letterWord_nil]⟩
  have hwb : IsWordBounded oneTurnPDA.language := by
    rw [isWordBounded_iff]
    exact ⟨[[false], [true]], by
      intro w hw
      change w ∈ oneTurnPDA.language at hw
      rw [PDA.mem_language_iff] at hw
      rcases hw with ⟨r⟩
      rcases (hspec w r).1 with ⟨n, _, rfl⟩
      exact (mem_letterBoundedLang_iff [false, true] _).2
        ⟨fun _ ↦ n, by simp [letterWord_cons, letterWord_nil]⟩⟩
  have h1t : oneTurnPDA.AcceptsInTurnBound (fun _ ↦ 1) := by
    rw [PDA.acceptsInTurnBound_iff]
    intro w hw
    rw [PDA.mem_language_iff] at hw
    rcases hw with ⟨r⟩
    rw [PDA.acceptsInTurns_iff]
    exact ⟨r, le_of_eq (hspec w r).2⟩
  have hft : oneTurnPDA.AcceptsInFiniteTurns := (PDA.acceptsInFiniteTurns_iff _).2 ⟨1, h1t⟩
  exact ⟨hslb, hwb, h1t, hft,
    (theorem_decLetterBounded_inTurns oneTurnPDA 1).2 ⟨hslb, h1t⟩,
    (theorem_decLetterBounded_finiteTurns oneTurnPDA).2 ⟨hslb, hft⟩,
    (theorem_decWordBounded_inTurns oneTurnPDA 1).2 ⟨hwb, h1t⟩,
    (theorem_decWordBounded_finiteTurns oneTurnPDA).2 ⟨hwb, hft⟩⟩

end Witnesses

end Papers.arxiv_2608_24259
