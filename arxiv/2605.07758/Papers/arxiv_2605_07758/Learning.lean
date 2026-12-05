module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiago Ferreira, Kevin Batz, Alexandra
   Silva, "SMT-Based Active Learning of Weighted Automata", arXiv:2605.07758,
   https://arxiv.org/abs/2605.07758. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.PFun
public import Papers.arxiv_2605_07758.Witness

/-!
# Active Learning Algorithm, Partial Correctness, and Termination

This module formalizes Section 3 (`sec:learning`) of Ferreira, Batz, and Silva,
"SMT-Based Active Learning of Weighted Automata" (`arXiv:2605.07758`):

* `Teacher`: minimally adequate teacher `𝒯 = ⟨out, eq⟩` (`def:teacher`, lines 506–521).
* `GetAutomaton`, `GetAutomaton.IsSound`, `GetAutomaton.IsComplete` (`def:getaut`, lines 567–583).
* `learn`: Algorithm 1 (`alg:learn`, lines 537–561), formalized as a genuine partial fixed-point
  loop via `PFun.fix`.
* `learn_partial_correct`: Theorem `thm:flearn_correct` (lines 590–602).
* `learn_terminate`: Theorem `thm:flearn_terminate` (lines 606–622), with the "increasingly
  `O`-correct" condition from its proof (`main.tex:618`) made explicit, alongside the literal
  corollary `learn_terminate_literal` and the counterexample
  `literal_termination_cond_false_of_nonempty` showing why that condition is necessary for
  Corollary 1 (`main.tex:624–630`) over nonempty alphabets.
* `learn_terminate_of_finite` and `learn_correct_and_terminates_of_finite`: Corollary on
  termination for all finite semirings (lines 624–630).
* `getAutomatonBruteForce` and `learn_minimal_nfa`: brute-force `getAutomaton` for finite
  semirings (Remark 1, line 632) and minimal NFA learning (Section 1, item 2).
-/

public section

namespace Papers.arxiv_2605_07758

universe u v

/-! ### The Teacher (`def:teacher`, lines 506–521) -/

/-- A teacher `𝒯 = ⟨out, eq⟩` for a weighted language `ℒ : α* → S` (`def:teacher`,
lines 506–521). Here `eq H = none` represents `true` (equivalence) and `eq H = some w`
represents returning a counterexample word `w ∈ α*`. -/
structure Teacher (S : Type u) (α : Type v) [Semiring S] (L : List α → S) where
  /-- Output query oracle `out : α* → S`. -/
  out : List α → S
  /-- Equivalence query oracle `eq(𝒜) ∈ {true} + α*` (`none` = `true`, `some w` = `w`). -/
  eq : SizedWFA S α → Option (List α)
  /-- Output query soundness (`def:teacher1`): `out(w) = ℒ(w)`. -/
  out_eq : ∀ w, out w = L w
  /-- Equivalence query characterization (`def:teacher2`(a)): `eq(𝒜) = true ↔ ⟦𝒜⟧ = ℒ`. -/
  eq_none_iff : ∀ A, eq A = none ↔ A.semantics = L
  /-- Counterexample soundness (`def:teacher2`(b)): `eq(𝒜) = w → ⟦𝒜⟧(w) ≠ ℒ(w)`. -/
  eq_some : ∀ A w, eq A = some w → A.semantics w ≠ L w

/-! ### Specification of `getAutomaton` (`def:getaut`, lines 567–583) -/

/-- A (possibly partial) `getAutomaton` procedure mapping `(out, O, n)` to `none` (`false`) or
`some H` (an `n`-state WFA). -/
abbrev GetAutomaton (S : Type u) (α : Type v) :=
  (List α → S) → Finset (List α) → (n : ℕ) → Part (Option (WFA S α (Fin n)))

namespace GetAutomaton

/-- Soundness of `getAutomaton` (`def:getaut`, lines 575–580): whenever `getAutomaton(out, O, n)`
terminates on a finite nonempty observation set `O` and `n ≥ 1`, it returns `none` iff no
`n`-state `O`-correct WFA exists, and any returned WFA `H` is `O`-correct. -/
def IsSound {S : Type u} {α : Type v} [Semiring S]
    (L : List α → S) (getAut : GetAutomaton S α) : Prop :=
  ∀ (out : List α → S), (∀ w, out w = L w) →
    ∀ (O : Finset (List α)), O.Nonempty → ∀ (n : ℕ), 0 < n →
      ∀ r ∈ getAut out O n,
        (r = none ↔ ¬ ∃ A : WFA S α (Fin n), IsOCorrect L (O : Set (List α)) A) ∧
        (∀ H, r = some H → IsOCorrect L (O : Set (List α)) H)

/-- Soundness characterization lemma for cross-module callers. -/
theorem isSound_iff {S : Type u} {α : Type v} [Semiring S]
    {L : List α → S} {getAut : GetAutomaton S α} :
    getAut.IsSound L ↔
      ∀ (out : List α → S), (∀ w, out w = L w) →
        ∀ (O : Finset (List α)), O.Nonempty → ∀ (n : ℕ), 0 < n →
          ∀ r ∈ getAut out O n,
            (r = none ↔ ¬ ∃ A : WFA S α (Fin n), IsOCorrect L (O : Set (List α)) A) ∧
            (∀ H, r = some H → IsOCorrect L (O : Set (List α)) H) := by rfl

/-- Completeness of `getAutomaton` (`def:getaut`, line 582): `getAutomaton(out, O, n)` terminates
for every finite nonempty observation set `O` and `n ≥ 1`. -/
def IsComplete {S : Type u} {α : Type v}
    (out : List α → S) (getAut : GetAutomaton S α) : Prop :=
  ∀ (O : Finset (List α)), O.Nonempty → ∀ (n : ℕ), 0 < n → (getAut out O n).Dom

/-- Completeness characterization lemma for cross-module callers. -/
theorem isComplete_iff {S : Type u} {α : Type v}
    {out : List α → S} {getAut : GetAutomaton S α} :
    getAut.IsComplete out ↔
      ∀ (O : Finset (List α)), O.Nonempty → ∀ (n : ℕ), 0 < n → (getAut out O n).Dom := by rfl

end GetAutomaton

/-! ### Algorithm 1: Main Loop (`alg:learn`, lines 537–561) -/

/-- Loop state `(O, n)` of Algorithm 1 (`alg:learn`), maintaining the loop invariants that `O` is
a finite nonempty observation set and `n ≥ 1`. -/
@[ext]
structure LearnState (α : Type v) where
  /-- Current finite observation set `O`. -/
  obs : Finset (List α)
  /-- `O` is nonempty. -/
  obs_nonempty : obs.Nonempty
  /-- Current candidate state count `n ≥ 1`. -/
  numStates : ℕ
  /-- Positivity `n ≥ 1`. -/
  numStates_pos : 0 < numStates

namespace LearnState

/-- Initial state of Algorithm 1 (line 543): `O ← {ε}`, `n ← 1`. -/
def init (α : Type v) : LearnState α where
  obs := {[]}
  obs_nonempty := Finset.singleton_nonempty []
  numStates := 1
  numStates_pos := Nat.one_pos

end LearnState

/-- One iteration of the `while true` loop in Algorithm 1 (`alg:learn`, lines 545–560):
returns `Sum.inl H` upon termination in line 556, or `Sum.inr s'` for the next loop state. -/
def learnStep {S : Type u} {α : Type v} [Semiring S] [DecidableEq α]
    {L : List α → S} (T : Teacher S α L) (getAut : GetAutomaton S α)
    (s : LearnState α) : Part (SizedWFA S α ⊕ LearnState α) :=
  (getAut T.out s.obs s.numStates).map fun
    | none =>
      Sum.inr ⟨s.obs, s.obs_nonempty, s.numStates + 1, Nat.succ_pos _⟩
    | some H =>
      let sized : SizedWFA S α := ⟨s.numStates, s.numStates_pos, H⟩
      match T.eq sized with
      | none => Sum.inl sized
      | some cex =>
        Sum.inr ⟨insert cex s.obs, Finset.insert_nonempty cex s.obs, s.numStates, s.numStates_pos⟩

/-- **Algorithm 1 (`alg:learn`, `learn[𝒯]`, lines 537–561)**: active learning loop modeled via
`PFun.fix`, returning a minimal WFA recognizing `ℒ` whenever it terminates. -/
def learn {S : Type u} {α : Type v} [Semiring S] [DecidableEq α]
    {L : List α → S} (T : Teacher S α L) (getAut : GetAutomaton S α) :
    Part (SizedWFA S α) :=
  PFun.fix (learnStep T getAut) (LearnState.init α)

/-! ### Partial Correctness (`thm:flearn_correct`, lines 590–602) -/

/-- **Theorem (`thm:flearn_correct`, Partial Correctness of Algorithm 1, lines 590–602)**:
assuming `getAutomaton` is sound, if `learn[𝒯]` terminates and outputs `ℋ`, then `ℋ` is a minimal
WFA recognizing `ℒ`. -/
theorem learn_partial_correct {S : Type u} {α : Type v} [Semiring S] [DecidableEq α]
    {L : List α → S} (T : Teacher S α L)
    {getAut : GetAutomaton S α} (hsound : getAut.IsSound L)
    {H : SizedWFA S α} (hmem : H ∈ learn T getAut) :
    H.semantics = L ∧ H.IsMinimal := by
  have hsemH : H.semantics = L := by
    refine PFun.fixInduction' hmem (C := fun _ ↦ H.semantics = L) ?_ fun _ _ _ _ ih ↦ ih
    intro sf hstop
    rw [learnStep, Part.mem_map_iff] at hstop
    obtain ⟨r, _, hmap⟩ := hstop
    cases r with
    | none => simp at hmap
    | some A =>
      dsimp only at hmap
      cases heq : T.eq ⟨sf.numStates, sf.numStates_pos, A⟩ with
      | some cex => simp [heq] at hmap
      | none =>
        simp only [heq, Sum.inl.injEq] at hmap
        subst hmap
        exact (T.eq_none_iff _).mp heq
  have hrec : IsRecognizable L := by
    have _ : Nonempty (Fin H.numStates) := ⟨⟨0, H.numStates_pos⟩⟩
    rw [← hsemH]
    simpa using isRecognizable_of_wfa H.aut
  have hinv :
      ∀ s : LearnState α, H ∈ PFun.fix (learnStep T getAut) s →
        s.numStates ≤ langDim L hrec → H.semantics = L ∧ H.IsMinimal := by
    intro s hs
    refine PFun.fixInduction' hs (C := fun s ↦ s.numStates ≤ langDim L hrec →
        H.semantics = L ∧ H.IsMinimal) ?hbase ?hind
    · intro sf hstop hle
      rw [learnStep, Part.mem_map_iff] at hstop
      obtain ⟨r, hr, hmap⟩ := hstop
      cases r with
      | none => simp at hmap
      | some A =>
        dsimp only at hmap
        cases heq : T.eq ⟨sf.numStates, sf.numStates_pos, A⟩ with
        | some cex => simp [heq] at hmap
        | none =>
          simp only [heq, Sum.inl.injEq] at hmap
          subst hmap
          have hsem : (⟨sf.numStates, sf.numStates_pos, A⟩ : SizedWFA S α).semantics = L :=
            (T.eq_none_iff _).mp heq
          have hge : langDim L hrec ≤ sf.numStates := by
            have _ : Nonempty (Fin sf.numStates) := ⟨⟨0, sf.numStates_pos⟩⟩
            simpa [Fintype.card_fin] using
              langDim_le_of_wfa (Q := Fin sf.numStates) hrec A (by simpa using hsem)
          refine ⟨hsem, ?_⟩
          rw [sizedWFA_isMinimal_iff_numStates_eq_langDim hrec hsem]
          dsimp only
          omega
    · intro s₀ s₁ _ hstep ih hle
      rw [learnStep, Part.mem_map_iff] at hstep
      obtain ⟨r, hr, hmap⟩ := hstep
      cases r with
      | none =>
        simp only [Sum.inr.injEq] at hmap
        subst hmap
        have hnone := (hsound T.out T.out_eq s₀.obs s₀.obs_nonempty
          s₀.numStates s₀.numStates_pos none hr).1.mp rfl
        have hlt : s₀.numStates < langDim L hrec := by
          by_contra hnot
          have heq : s₀.numStates = langDim L hrec := by omega
          obtain ⟨B, hB⟩ := exists_wfa_langDim hrec
          rw [heq] at hnone
          exact hnone ⟨B, isOCorrect_of_semantics_eq hB _⟩
        exact ih (by dsimp only; omega)
      | some A =>
        dsimp only at hmap
        cases heq : T.eq ⟨s₀.numStates, s₀.numStates_pos, A⟩ with
        | none => simp [heq] at hmap
        | some cex =>
          simp only [heq, Sum.inr.injEq] at hmap
          subst hmap
          exact ih hle
  exact hinv (LearnState.init α) hmem (langDim_pos hrec)

/-! ### Sufficient Termination Condition (`thm:flearn_terminate`, lines 606–622) -/

/-- Helper extracting the deterministic next loop state when `PFun.fix` does not terminate from `s`
and `getAut` is sound and complete with `s.numStates ≤ langDim L hrec`. -/
private theorem nonterm_step_cex {S : Type u} {α : Type v} [Semiring S] [DecidableEq α]
    {L : List α → S} (hrec : IsRecognizable L) (T : Teacher S α L)
    {getAut : GetAutomaton S α} (hsound : getAut.IsSound L) (hcomp : getAut.IsComplete T.out)
    {s : LearnState α} (hle : s.numStates ≤ langDim L hrec)
    (hnext : ∀ s' : LearnState α, s'.numStates = s.numStates + 1 →
      s'.numStates ≤ langDim L hrec → (PFun.fix (learnStep T getAut) s').Dom)
    (hndom : ¬ (PFun.fix (learnStep T getAut) s).Dom) :
    ∃ (H : WFA S α (Fin s.numStates)) (w : List α),
      IsOCorrect L (s.obs : Set (List α)) H ∧
      H.semantics w ≠ L w ∧
      let s' : LearnState α :=
        ⟨insert w s.obs, Finset.insert_nonempty w s.obs, s.numStates, s.numStates_pos⟩
      Sum.inr s' ∈ learnStep T getAut s ∧
      ¬ (PFun.fix (learnStep T getAut) s').Dom := by
  have hdom : (getAut T.out s.obs s.numStates).Dom :=
    hcomp s.obs s.obs_nonempty s.numStates s.numStates_pos
  set r := (getAut T.out s.obs s.numStates).get hdom
  have hr : r ∈ getAut T.out s.obs s.numStates := Part.get_mem hdom
  cases hr_eq : r with
  | none =>
    rw [hr_eq] at hr
    have hnone := (hsound T.out T.out_eq s.obs s.obs_nonempty
      s.numStates s.numStates_pos none hr).1.mp rfl
    have hlt : s.numStates < langDim L hrec := by
      by_contra hnot
      have heq : s.numStates = langDim L hrec := by omega
      obtain ⟨B, hB⟩ := exists_wfa_langDim hrec
      rw [heq] at hnone
      exact hnone ⟨B, isOCorrect_of_semantics_eq hB _⟩
    let s' : LearnState α := ⟨s.obs, s.obs_nonempty, s.numStates + 1, Nat.succ_pos _⟩
    have hstep : Sum.inr s' ∈ learnStep T getAut s :=
      (Part.mem_map_iff _).mpr ⟨none, hr, rfl⟩
    have hs'_dom : (PFun.fix (learnStep T getAut) s').Dom := hnext s' rfl (by dsimp [s']; omega)
    rw [← PFun.fix_fwd_eq hstep] at hs'_dom
    exact absurd hs'_dom hndom
  | some H =>
    rw [hr_eq] at hr
    have hH : IsOCorrect L (s.obs : Set (List α)) H :=
      (hsound T.out T.out_eq s.obs s.obs_nonempty
        s.numStates s.numStates_pos (some H) hr).2 H rfl
    cases heq : T.eq ⟨s.numStates, s.numStates_pos, H⟩ with
    | none =>
      have hstop : Sum.inl ⟨s.numStates, s.numStates_pos, H⟩ ∈ learnStep T getAut s :=
        (Part.mem_map_iff _).mpr ⟨some H, hr, by simp [heq]⟩
      exact absurd (Part.dom_iff_mem.mpr ⟨_, PFun.fix_stop hstop⟩) hndom
    | some w =>
      have hw : H.semantics w ≠ L w := by
        simpa using T.eq_some ⟨s.numStates, s.numStates_pos, H⟩ w heq
      let s' : LearnState α :=
        ⟨insert w s.obs, Finset.insert_nonempty w s.obs, s.numStates, s.numStates_pos⟩
      have hstep : Sum.inr s' ∈ learnStep T getAut s :=
        (Part.mem_map_iff _).mpr ⟨some H, hr, by simp [heq, s']⟩
      have hndom' : ¬ (PFun.fix (learnStep T getAut) s').Dom := by
        rwa [← PFun.fix_fwd_eq hstep]
      exact ⟨H, w, hH, hw, hstep, hndom'⟩

/-- Helper building an infinite strictly increasing chain of `s.numStates`-state hypotheses
whenever `learn` does not terminate from `s`, assuming all states at `s.numStates + 1` terminate. -/
private theorem exists_nonterm_chain {S : Type u} {α : Type v} [Semiring S] [DecidableEq α]
    {L : List α → S} (hrec : IsRecognizable L) (T : Teacher S α L)
    {getAut : GetAutomaton S α} (hsound : getAut.IsSound L) (hcomp : getAut.IsComplete T.out)
    {s : LearnState α} (hle : s.numStates ≤ langDim L hrec)
    (hnext : ∀ s' : LearnState α, s'.numStates = s.numStates + 1 →
      s'.numStates ≤ langDim L hrec → (PFun.fix (learnStep T getAut) s').Dom)
    (hndom : ¬ (PFun.fix (learnStep T getAut) s).Dom) :
    ∃ (O : ℕ → Finset (List α)) (H : ℕ → WFA S α (Fin s.numStates)),
      (∀ i, (O i).Nonempty) ∧
      (∀ i, O i ⊂ O (i + 1)) ∧
      (∀ i, IsOCorrect L (O i : Set (List α)) (H i)) ∧
      (∀ i, ¬ IsOCorrect L (O (i + 1) : Set (List α)) (H i)) := by
  classical
  let P (st : LearnState α) : Prop :=
    st.numStates = s.numStates ∧ ¬ (PFun.fix (learnStep T getAut) st).Dom
  have hstep_ex : ∀ st : Subtype P,
      ∃ (H : WFA S α (Fin s.numStates)) (w : List α) (st' : Subtype P),
        IsOCorrect L (st.1.obs : Set (List α)) H ∧
        H.semantics w ≠ L w ∧
        st'.1.obs = insert w st.1.obs := by
    rintro ⟨⟨obs, hobs, m, hm⟩, hnum, hnd⟩
    dsimp only at hnum
    subst hnum
    let st0 : LearnState α := ⟨obs, hobs, s.numStates, hm⟩
    obtain ⟨H, w, hH, hw, _, hnd'⟩ :=
      nonterm_step_cex hrec T hsound hcomp (s := st0) hle hnext hnd
    let st' : LearnState α :=
      ⟨insert w obs, Finset.insert_nonempty w obs, s.numStates, hm⟩
    exact ⟨H, w, ⟨st', rfl, hnd'⟩, hH, hw, rfl⟩
  let chain : ℕ → Subtype P :=
    Nat.rec ⟨s, rfl, hndom⟩ fun _ cur ↦ (hstep_ex cur).choose_spec.choose_spec.choose
  let O : ℕ → Finset (List α) := fun i ↦ (chain i).1.obs
  let H : ℕ → WFA S α (Fin s.numStates) := fun i ↦ (hstep_ex (chain i)).choose
  have hspec : ∀ i,
      let w := (hstep_ex (chain i)).choose_spec.choose
      IsOCorrect L (O i : Set (List α)) (H i) ∧
      (H i).semantics w ≠ L w ∧
      O (i + 1) = insert w (O i) :=
    fun i ↦ (hstep_ex (chain i)).choose_spec.choose_spec.choose_spec
  refine ⟨O, H, fun i ↦ (chain i).1.obs_nonempty, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨hHi, hne, hnextO⟩ := hspec i
    set w := (hstep_ex (chain i)).choose_spec.choose
    have hw_not_mem : w ∉ O i := fun hwmem ↦ hne (hHi.apply hwmem)
    rw [hnextO]
    exact Finset.ssubset_insert hw_not_mem
  · intro i; exact (hspec i).1
  · intro i hcorr
    obtain ⟨_, hne, hnextO⟩ := hspec i
    set w := (hstep_ex (chain i)).choose_spec.choose
    have hwmem : w ∈ (O (i + 1) : Set (List α)) := by
      rw [hnextO]; exact Finset.mem_insert_self w (O i)
    exact hne (hcorr.apply hwmem)

/-- **Theorem (`thm:flearn_terminate`, Sufficient Termination Condition for Algorithm 1,
lines 606–622)**:
Let `getAutomaton` be sound and complete. If, for every `n ≥ 1`, there does not exist an infinite
sequence `(O_i, ℋ_i)_{i ∈ ℕ}` of finite nonempty observation sets and `n`-state WFAs such that
`O_i ⊂ O_{i+1}`, `ℋ_i` is `O_i`-correct, and `ℋ_i` is not `O_{i+1}`-correct (making explicit the
"increasingly `O`-correct" condition from `main.tex:618`), then `learn[𝒯]` terminates. -/
theorem learn_terminate {S : Type u} {α : Type v} [Semiring S] [DecidableEq α]
    {L : List α → S} (hrec : IsRecognizable L) (T : Teacher S α L)
    {getAut : GetAutomaton S α} (hsound : getAut.IsSound L) (hcomp : getAut.IsComplete T.out)
    (hterm : ∀ n : ℕ, 0 < n →
      ¬ ∃ (O : ℕ → Finset (List α)) (H : ℕ → WFA S α (Fin n)),
        (∀ i, (O i).Nonempty) ∧
        (∀ i, O i ⊂ O (i + 1)) ∧
        (∀ i, IsOCorrect L (O i : Set (List α)) (H i)) ∧
        (∀ i, ¬ IsOCorrect L (O (i + 1) : Set (List α)) (H i))) :
    (learn T getAut).Dom := by
  have hdown :
      ∀ d : ℕ, ∀ s : LearnState α,
        s.numStates + d = langDim L hrec → (PFun.fix (learnStep T getAut) s).Dom := by
    intro d
    induction d with
    | zero =>
      intro s hs
      by_contra hndom
      exact hterm s.numStates s.numStates_pos <|
        exists_nonterm_chain hrec T hsound hcomp (by omega) (fun _ h1 h2 ↦ by omega) hndom
    | succ d ih =>
      intro s hs
      by_contra hndom
      exact hterm s.numStates s.numStates_pos <|
        exists_nonterm_chain hrec T hsound hcomp (by omega) (fun s' h1 _ ↦ ih s' (by omega)) hndom
  exact hdown (langDim L hrec - 1) (LearnState.init α) (by
    have hpos := langDim_pos hrec
    change 1 + (langDim L hrec - 1) = langDim L hrec
    omega)

/-- Set-valued version of `learn_terminate` quantifying over arbitrary (possibly infinite)
observation sets `O_i : Set (List α)`. -/
theorem learn_terminate_set {S : Type u} {α : Type v} [Semiring S] [DecidableEq α]
    {L : List α → S} (hrec : IsRecognizable L) (T : Teacher S α L)
    {getAut : GetAutomaton S α} (hsound : getAut.IsSound L) (hcomp : getAut.IsComplete T.out)
    (hterm : ∀ n : ℕ, 0 < n →
      ¬ ∃ (O : ℕ → Set (List α)) (H : ℕ → WFA S α (Fin n)),
        (∀ i, (O i).Nonempty) ∧
        (∀ i, O i ⊂ O (i + 1)) ∧
        (∀ i, IsOCorrect L (O i) (H i)) ∧
        (∀ i, ¬ IsOCorrect L (O (i + 1)) (H i))) :
    (learn T getAut).Dom := by
  refine learn_terminate hrec T hsound hcomp fun n hn ⟨O, H, hne, hinc, hcorr, hncorr⟩ ↦ ?_
  refine hterm n hn ⟨fun i ↦ (O i : Set (List α)), H, fun i ↦ hne i, ?_, hcorr, hncorr⟩
  intro i
  exact Finset.coe_ssubset.mpr (hinc i)

/-- Literal implication of `main.tex:608–614` (without the "increasingly `O`-correct" clause),
deduced immediately from `learn_terminate`. See `literal_termination_cond_false_of_nonempty`
for why the literal hypothesis is unsatisfiable over any nonempty alphabet. -/
theorem learn_terminate_literal {S : Type u} {α : Type v} [Semiring S] [DecidableEq α]
    {L : List α → S} (hrec : IsRecognizable L) (T : Teacher S α L)
    {getAut : GetAutomaton S α} (hsound : getAut.IsSound L) (hcomp : getAut.IsComplete T.out)
    (hterm : ∀ n : ℕ, 0 < n →
      ¬ ∃ (O : ℕ → Finset (List α)) (H : ℕ → WFA S α (Fin n)),
        (∀ i, (O i).Nonempty) ∧
        (∀ i, O i ⊂ O (i + 1)) ∧
        (∀ i, IsOCorrect L (O i : Set (List α)) (H i))) :
    (learn T getAut).Dom :=
  learn_terminate hrec T hsound hcomp fun n hn ⟨O, H, hne, hinc, hcorr, _⟩ ↦
    hterm n hn ⟨O, H, hne, hinc, hcorr⟩

/-- **Formalization Note Counterexample (`main.tex:608–612`, `629`)**:
Whenever the alphabet `α` is nonempty and `ℒ` is recognizable (even over a finite semiring such
as `BoolSemiring`), the literal hypothesis of Theorem `thm:flearn_terminate` without the
"increasingly `O`-correct" / distinctness condition from `main.tex:618` fails: repeating a single
`|ℒ|`-state WFA recognizing `ℒ` along the strictly increasing chain `O_i = {a^0, ..., a^i}`
yields an infinite sequence of `|ℒ|`-state `O_i`-correct WFAs. -/
theorem literal_termination_cond_false_of_nonempty {S : Type u} {α : Type v}
    [Semiring S] [Nonempty α]
    {L : List α → S} (hrec : IsRecognizable L) :
    ¬ (∀ n : ℕ, 0 < n →
      ¬ ∃ (O : ℕ → Finset (List α)) (H : ℕ → WFA S α (Fin n)),
        (∀ i, (O i).Nonempty) ∧
        (∀ i, O i ⊂ O (i + 1)) ∧
        (∀ i, IsOCorrect L (O i : Set (List α)) (H i))) := by
  classical
  intro h
  obtain ⟨a⟩ := ‹Nonempty α›
  obtain ⟨A, hA⟩ := exists_wfa_langDim hrec
  refine h (langDim L hrec) (langDim_pos hrec)
    ⟨fun i ↦ (Finset.range (i + 1)).image (fun k ↦ List.replicate k a),
     fun _ ↦ A, ?_, ?_, ?_⟩
  · intro i
    exact ⟨[], Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ i), rfl⟩⟩
  · intro i
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.image_subset_image (Finset.range_mono (Nat.le_succ (i + 1))), ?_⟩
    intro heq
    dsimp only at heq
    have hmem : List.replicate (i + 1) a ∈
        (Finset.range (i + 1)).image (fun k ↦ List.replicate k a) := by
      rw [heq]
      exact Finset.mem_image.mpr ⟨i + 1, Finset.mem_range.mpr (Nat.lt_succ_self _), rfl⟩
    obtain ⟨k, hk, hrep⟩ := Finset.mem_image.mp hmem
    have hlen : k = i + 1 := by
      simpa using congrArg List.length hrep
    have hlt := Finset.mem_range.mp hk
    omega
  · intro i
    exact isOCorrect_of_semantics_eq hA _

/-! ### Corollary: Termination for Finite Semirings (lines 624–630) -/

/-- **Corollary (Termination for Finite Semirings, lines 624–630)**:
If `S` (and the fixed alphabet `α`) is finite and `getAutomaton` is sound and complete, then
`learn[𝒯]` terminates on every recognizable weighted language `ℒ`. -/
theorem learn_terminate_of_finite {S : Type u} {α : Type v}
    [Semiring S] [Finite S] [Finite α] [DecidableEq α]
    {L : List α → S} (hrec : IsRecognizable L) (T : Teacher S α L)
    {getAut : GetAutomaton S α} (hsound : getAut.IsSound L) (hcomp : getAut.IsComplete T.out) :
    (learn T getAut).Dom := by
  refine learn_terminate hrec T hsound hcomp fun n _ ⟨O, H, _, hinc, hcorr, hncorr⟩ ↦ ?_
  have hmono : ∀ i j, i ≤ j → O i ⊆ O j := by
    intro i j hij
    induction hij with
    | refl => exact Finset.Subset.refl _
    | step _ ih => exact ih.trans (hinc _).subset
  have hinj : Function.Injective H := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hsub : (O (i + 1) : Set (List α)) ⊆ (O j : Set (List α)) :=
        Finset.coe_subset.mpr (hmono (i + 1) j hlt)
      have hHi : IsOCorrect L (O (i + 1) : Set (List α)) (H i) := by
        rw [hij]
        exact (hcorr j).mono hsub
      exact hncorr i hHi
    · have hsub : (O (j + 1) : Set (List α)) ⊆ (O i : Set (List α)) :=
        Finset.coe_subset.mpr (hmono (j + 1) i hgt)
      have hHj : IsOCorrect L (O (j + 1) : Set (List α)) (H j) := by
        rw [← hij]
        exact (hcorr i).mono hsub
      exact hncorr j hHj
  exact not_injective_infinite_finite H hinj

/-- Combined total correctness and minimality for finite semirings: `learn[𝒯]` terminates and
returns a minimal WFA recognizing `ℒ`. -/
theorem learn_correct_and_terminates_of_finite {S : Type u} {α : Type v}
    [Semiring S] [Finite S] [Finite α] [DecidableEq α]
    {L : List α → S} (hrec : IsRecognizable L) (T : Teacher S α L)
    {getAut : GetAutomaton S α} (hsound : getAut.IsSound L) (hcomp : getAut.IsComplete T.out) :
    ∃ H ∈ learn T getAut, H.semantics = L ∧ H.IsMinimal := by
  have hdom := learn_terminate_of_finite hrec T hsound hcomp
  refine ⟨(learn T getAut).get hdom, Part.get_mem hdom, ?_⟩
  exact learn_partial_correct T hsound (Part.get_mem hdom)

/-! ### Brute-Force `getAutomaton` for Finite Semirings (Remark 1, line 632) -/

/-- Brute-force `getAutomaton` implementation for any finite semiring (Remark 1, line 632),
searching all `n`-state WFAs for an `O`-correct candidate. -/
noncomputable def getAutomatonBruteForce (S : Type u) (α : Type v)
    [Semiring S] [Fintype S] [DecidableEq S] [Fintype α] [DecidableEq α] :
    GetAutomaton S α :=
  fun out O n ↦ by
    classical
    exact Part.some <|
      if h : ∃ A : WFA S α (Fin n), ∀ w ∈ O, A.semantics w = out w then
        some h.choose
      else
        none

/-- `getAutomatonBruteForce` is sound for every finite semiring and finite alphabet. -/
theorem getAutomatonBruteForce_sound {S : Type u} {α : Type v}
    [Semiring S] [Fintype S] [DecidableEq S] [Fintype α] [DecidableEq α]
    (L : List α → S) :
    (getAutomatonBruteForce S α).IsSound L := by
  classical
  intro out hout O _ n _ r hr
  simp only [getAutomatonBruteForce, Part.mem_some_iff] at hr
  subst hr
  have heq : (∃ A : WFA S α (Fin n), ∀ w ∈ O, A.semantics w = out w) ↔
      ∃ A : WFA S α (Fin n), IsOCorrect L (O : Set (List α)) A := by
    constructor
    · rintro ⟨A, hA⟩
      refine ⟨A, isOCorrect_iff.mpr fun w hw ↦ ?_⟩
      rw [← hout w]; exact hA w hw
    · rintro ⟨A, hA⟩
      refine ⟨A, fun w hw ↦ ?_⟩
      rw [hout w]; exact hA.apply hw
  split_ifs with h
  · refine ⟨?_, ?_⟩
    · simp [heq.mp h]
    · intro H hH
      injection hH with hHA
      subst hHA
      refine isOCorrect_iff.mpr fun w hw ↦ ?_
      rw [← hout w]
      exact h.choose_spec w hw
  · refine ⟨?_, ?_⟩
    · simp [mt heq.mpr h]
    · intro H hH; cases hH

/-- `getAutomatonBruteForce` is complete (always terminates). -/
theorem getAutomatonBruteForce_complete {S : Type u} {α : Type v}
    [Semiring S] [Fintype S] [DecidableEq S] [Fintype α] [DecidableEq α]
    (out : List α → S) :
    (getAutomatonBruteForce S α).IsComplete out :=
  fun _ _ _ _ ↦ Part.some_dom _

/-- **Corollary (Minimal NFA Learning, Section 1, item 2)**:
For any finite alphabet `α` and any regular language recognized by a finite nonempty-state NFA
(equivalently a `BoolSemiring`-WFA), Algorithm 1 with any sound and complete `getAutomaton`
(e.g. `getAutomatonBruteForce`) terminates and returns a minimal NFA recognizing that language. -/
theorem learn_minimal_nfa {α : Type v} {Q : Type*}
    [Finite α] [DecidableEq α] [Fintype Q] [Nonempty Q]
    (M : NFA α Q)
    (T : Teacher BoolSemiring α (WFA.ofNFA M).semantics)
    {getAut : GetAutomaton BoolSemiring α}
    (hsound : getAut.IsSound (WFA.ofNFA M).semantics)
    (hcomp : getAut.IsComplete T.out) :
    ∃ H ∈ learn T getAut,
      H.aut.toNFA.accepts = M.accepts ∧ H.IsMinimal := by
  have hrec : IsRecognizable (WFA.ofNFA M).semantics := isRecognizable_of_wfa (WFA.ofNFA M)
  obtain ⟨H, hHmem, hHsem, hHmin⟩ :=
    learn_correct_and_terminates_of_finite hrec T hsound hcomp
  refine ⟨H, hHmem, ?_, hHmin⟩
  ext w
  rw [WFA.toNFA_mem_accepts_iff, ← WFA.ofNFA_semantics_eq_one_iff]
  have hw : H.aut.semantics w = (WFA.ofNFA M).semantics w := by
    simpa using congrFun hHsem w
  rw [hw]

end Papers.arxiv_2605_07758
