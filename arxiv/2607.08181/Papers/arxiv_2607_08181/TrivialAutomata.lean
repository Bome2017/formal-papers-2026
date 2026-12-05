module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabian Lehr, Florian Bruse, "Finite
   Convergence of the Modal Mu-Calculus on Almost-Periodic Words", arXiv:2607.08181,
   https://arxiv.org/abs/2607.08181. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.OmegaSequence.Defs
public import Cslib.Foundations.Data.OmegaSequence.Init
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Computability.Language
public import Papers.arxiv_2607_08181.Words

import Mathlib.Computability.RegularExpressions
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Infix
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.InformationTheory.Coding.PrefixFree
import Mathlib.Logic.Relation
import Papers.arxiv_2607_08181.NFAreg

/-!
# Trivial Automata, Theorem `thm:finite-convergence`, and Lemma `lem:tra-almost`

Formalizes Trivial Automata (`main.tex:213-227`), Lemma `lem:tra-almost` (`main.tex:348-357`),
and Theorem `thm:finite-convergence` (`main.tex:565-592`) of Lehr and Bruse,
*Finite Convergence of the Modal μ-Calculus on Almost-Periodic Words* (`arXiv:2607.08181`),
together with DFA-run preservation on almost-periodic words.

## Main definitions

* `TrivialAutomaton`: a deterministic trivial automaton `(Q, α, step, init, final, acceptBit)`
  whose runs stop immediately upon visiting a final state.
* `TrivialAutomaton.StopsAt`, `TrivialAutomaton.HasFiniteRun`, `TrivialAutomaton.Accepts`,
  `TrivialAutomaton.HasBoundedRuns`: run semantics and uniform run-length boundedness.
* `WordHasBoundedRuns`: property that every finite-state trivial automaton has bounded runs on `w`.
* `dfaRun`: state sequence of a deterministic finite automaton reading an infinite word `w`.

## Main results

* `trivialAutomaton_hasBoundedRuns_of_isAlmostPeriodic` (**Theorem `thm:finite-convergence`**):
  every finite-state trivial automaton has bounded runs on every almost-periodic word.
* `isAlmostPeriodic_of_wordHasBoundedRuns` (**Lemma `lem:tra-almost`**): every infinite word on
  which all finite-state trivial automata have bounded runs is almost periodic.
* `wordHasBoundedRuns_iff_isAlmostPeriodic`: equivalence of bounded TrA runs and
  almost-periodicity over a finite alphabet.
* `dfaRun_isAlmostPeriodic`: running any finite DFA on an almost-periodic word produces an
  almost-periodic letter-state sequence.
-/

public section

namespace Papers.arxiv_2607_08181

open Cslib Cslib.ωSequence InformationTheory
open scoped Computability

universe u v

variable {Q : Type u} {α : Type v}

/-! ### Trivial Automata (`main.tex:213-227`) -/

/-- A Trivial Automaton (TrA, `main.tex:213-223`) over state type `Q` and alphabet `α`.
Transitions are deterministic on `Q \ final` via `step`; runs stop immediately upon visiting
a state in `final`. `acceptBit = false` corresponds to `b = 0` (accepting infinite runs) and
`acceptBit = true` corresponds to `b = 1` (accepting finite runs). -/
@[ext]
structure TrivialAutomaton (Q : Type u) (α : Type v) where
  /-- Deterministic transition function (used on non-final states). -/
  step : Q → α → Q
  /-- Unique initial state `q_I`. -/
  init : Q
  /-- Set of final (halting) states `F`. -/
  final : Set Q
  /-- Acceptance bit `b` (`false` = 0 accepts infinite runs; `true` = 1 accepts finite runs). -/
  acceptBit : Bool

namespace TrivialAutomaton

/-- Underlying deterministic state trajectory from state `q` along word `w` (before halting). -/
def stateAt (A : TrivialAutomaton Q α) (q : Q) (w : ωSequence α) : ℕ → Q
  | 0 => q
  | n + 1 => A.step (stateAt A q w n) (w n)

@[simp]
theorem stateAt_zero (A : TrivialAutomaton Q α) (q : Q) (w : ωSequence α) :
    A.stateAt q w 0 = q := by
  rw [stateAt]

@[simp]
theorem stateAt_succ (A : TrivialAutomaton Q α) (q : Q) (w : ωSequence α) (n : ℕ) :
    A.stateAt q w (n + 1) = A.step (A.stateAt q w n) (w n) := by
  rw [stateAt]

theorem stateAt_add (A : TrivialAutomaton Q α) (q : Q) (w : ωSequence α) (m n : ℕ) :
    A.stateAt q w (m + n) = A.stateAt (A.stateAt q w m) (w.drop m) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← Nat.add_assoc, stateAt_succ, stateAt_succ, ih, ωSequence.get_drop]

/-- The run of `A` from state `q` on `w` stops in exactly `j` steps, i.e., `j` is the first
index where `stateAt` enters `A.final`. -/
def StopsAtFrom (A : TrivialAutomaton Q α) (q : Q) (w : ωSequence α) (j : ℕ) : Prop :=
  (∀ i < j, A.stateAt q w i ∉ A.final) ∧ A.stateAt q w j ∈ A.final

theorem stopsAtFrom_iff {A : TrivialAutomaton Q α} {q : Q} {w : ωSequence α} {j : ℕ} :
    A.StopsAtFrom q w j ↔ (∀ i < j, A.stateAt q w i ∉ A.final) ∧ A.stateAt q w j ∈ A.final :=
  Iff.rfl

/-- The run of `A` from `q` on `w` is finite (eventually reaches `A.final`). -/
def HasFiniteRunFrom (A : TrivialAutomaton Q α) (q : Q) (w : ωSequence α) : Prop :=
  ∃ j : ℕ, A.StopsAtFrom q w j

theorem hasFiniteRunFrom_iff {A : TrivialAutomaton Q α} {q : Q} {w : ωSequence α} :
    A.HasFiniteRunFrom q w ↔ ∃ j : ℕ, A.StopsAtFrom q w j :=
  Iff.rfl

/-- The run of `A` from `A.init` on `w` stops in exactly `j` steps. -/
def StopsAt (A : TrivialAutomaton Q α) (w : ωSequence α) (j : ℕ) : Prop :=
  A.StopsAtFrom A.init w j

theorem stopsAt_iff {A : TrivialAutomaton Q α} {w : ωSequence α} {j : ℕ} :
    A.StopsAt w j ↔ A.StopsAtFrom A.init w j :=
  Iff.rfl

/-- The run of `A` from `A.init` on `w` is finite. -/
def HasFiniteRun (A : TrivialAutomaton Q α) (w : ωSequence α) : Prop :=
  A.HasFiniteRunFrom A.init w

/-- Acceptance of an infinite word `w` by `A` (`main.tex:220`). -/
def Accepts (A : TrivialAutomaton Q α) (w : ωSequence α) : Prop :=
  if A.acceptBit then A.HasFiniteRun w else ¬ A.HasFiniteRun w

/-- `A` has bounded runs on `w` (`main.tex:225-227`): there is a uniform bound `k` such that
every finite run of `A` on any suffix `w.drop i` of `w` stops in at most `k` steps. -/
def HasBoundedRuns (A : TrivialAutomaton Q α) (w : ωSequence α) : Prop :=
  ∃ k : ℕ, ∀ i j : ℕ, A.StopsAt (w.drop i) j → j ≤ k

theorem hasBoundedRuns_iff {A : TrivialAutomaton Q α} {w : ωSequence α} :
    A.HasBoundedRuns w ↔ ∃ k : ℕ, ∀ i j : ℕ, A.StopsAt (w.drop i) j → j ≤ k :=
  Iff.rfl

theorem StopsAtFrom.unique {A : TrivialAutomaton Q α} {q : Q} {w : ωSequence α} {j₁ j₂ : ℕ}
    (h₁ : A.StopsAtFrom q w j₁) (h₂ : A.StopsAtFrom q w j₂) : j₁ = j₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact h₂.1 j₁ hlt h₁.2
  · exact h₁.1 j₂ hgt h₂.2

theorem hasFiniteRunFrom_iff_exists_final {A : TrivialAutomaton Q α} {q : Q} {w : ωSequence α} :
    A.HasFiniteRunFrom q w ↔ ∃ j : ℕ, A.stateAt q w j ∈ A.final := by
  classical
  constructor
  · rintro ⟨j, _, hj⟩
    exact ⟨j, hj⟩
  · intro h
    exact ⟨Nat.find h, fun i hi ↦ Nat.find_min h hi, Nat.find_spec h⟩

/-- Finite-word halting predicate: reading `u` from `q` enters `A.final` for the first time
precisely at the end of `u`. -/
def StopsOnList (A : TrivialAutomaton Q α) : Q → List α → Prop
  | q, [] => q ∈ A.final
  | q, a :: u => q ∉ A.final ∧ StopsOnList A (A.step q a) u

/-- Finite-word language `L(A_q)` of words on which `A` halts starting from `q`. -/
def finLangFrom (A : TrivialAutomaton Q α) (q : Q) : Language α :=
  {u : List α | A.StopsOnList q u}

theorem mem_finLangFrom_iff {A : TrivialAutomaton Q α} {q : Q} {u : List α} :
    u ∈ A.finLangFrom q ↔ A.StopsOnList q u :=
  Iff.rfl

theorem stopsAtFrom_iff_stopsOnList_take {A : TrivialAutomaton Q α} {q : Q} {w : ωSequence α}
    {j : ℕ} :
    A.StopsAtFrom q w j ↔ A.StopsOnList q (w.take j) := by
  induction j generalizing q w with
  | zero =>
    simp [StopsAtFrom, StopsOnList]
  | succ j ih =>
    have htake : w.take (j + 1) = w 0 :: (w.drop 1).take j := by
      refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
      cases i with
      | zero => simp
      | succ k => simp [Nat.add_comm]
    rw [htake, StopsOnList]
    constructor
    · rintro ⟨hpre, hfin⟩
      refine ⟨hpre 0 (Nat.zero_lt_succ j), (ih (q := A.step q (w 0)) (w := w.drop 1)).mp ?_⟩
      refine ⟨fun i hi ↦ ?_, ?_⟩
      · have hst := A.stateAt_add q w 1 i
        simp only [stateAt_succ, stateAt_zero] at hst
        rw [Nat.add_comm] at hst
        rw [← hst]
        exact hpre (i + 1) (Nat.succ_lt_succ hi)
      · have hst := A.stateAt_add q w 1 j
        simp only [stateAt_succ, stateAt_zero] at hst
        rw [Nat.add_comm] at hst
        rw [← hst]
        exact hfin
    · rintro ⟨hq, hrest⟩
      obtain ⟨hpre, hfin⟩ := (ih (q := A.step q (w 0)) (w := w.drop 1)).mpr hrest
      refine ⟨fun i hi ↦ ?_, ?_⟩
      · cases i with
        | zero => exact hq
        | succ k =>
          have hst := A.stateAt_add q w 1 k
          simp only [stateAt_succ, stateAt_zero] at hst
          rw [Nat.add_comm] at hst
          rw [hst]
          exact hpre k (Nat.lt_of_succ_lt_succ hi)
      · have hst := A.stateAt_add q w 1 j
        simp only [stateAt_succ, stateAt_zero] at hst
        rw [Nat.add_comm] at hst
        rw [hst]
        exact hfin

end TrivialAutomaton

/-- An infinite word `w` has bounded runs (`main.tex:226-227`) if every finite-state trivial
automaton has bounded runs on `w`. -/
def WordHasBoundedRuns (w : ωSequence α) : Prop :=
  ∀ (n : ℕ) (A : TrivialAutomaton (Fin n) α), A.HasBoundedRuns w

theorem wordHasBoundedRuns_iff {w : ωSequence α} :
    WordHasBoundedRuns w ↔ ∀ (n : ℕ) (A : TrivialAutomaton (Fin n) α), A.HasBoundedRuns w :=
  Iff.rfl

theorem WordHasBoundedRuns.of_finite [Finite Q] {w : ωSequence α} (hw : WordHasBoundedRuns w)
    (A : TrivialAutomaton Q α) : A.HasBoundedRuns w := by
  classical
  have : Fintype Q := Fintype.ofFinite Q
  let e : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
  let B : TrivialAutomaton (Fin (Fintype.card Q)) α :=
    { step := fun s a ↦ e (A.step (e.symm s) a)
      init := e A.init
      final := e.symm ⁻¹' A.final
      acceptBit := A.acceptBit }
  have hst : ∀ (u : ωSequence α) (t : ℕ), B.stateAt B.init u t = e (A.stateAt A.init u t) := by
    intro u t
    induction t with
    | zero => rfl
    | succ t ih => simp [B, ih]
  obtain ⟨k, hk⟩ := hw (Fintype.card Q) B
  refine ⟨k, fun i j hstop ↦ hk i j ⟨fun t ht ↦ ?_, ?_⟩⟩
  · simp only [B, hst, Set.mem_preimage, Equiv.symm_apply_apply]
    exact hstop.1 t ht
  · simp only [B, hst, Set.mem_preimage, Equiv.symm_apply_apply]
    exact hstop.2

/-! ### Theorem `thm:finite-convergence` (`main.tex:565-592`) -/

private def traStateSetoid (A : TrivialAutomaton Q α) : Setoid Q where
  r q₁ q₂ := A.finLangFrom q₁ = A.finLangFrom q₂
  iseqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h1 h2 ↦ h1.trans h2⟩

private lemma finLangFrom_eq_singleton_nil_of_final {A : TrivialAutomaton Q α} {q : Q}
    (hq : q ∈ A.final) : A.finLangFrom q = {[]} := by
  ext u
  cases u with
  | nil =>
    change A.StopsOnList q [] ↔ [] = []
    simp [TrivialAutomaton.StopsOnList, hq]
  | cons a u =>
    change A.StopsOnList q (a :: u) ↔ a :: u = []
    simp [TrivialAutomaton.StopsOnList, hq]

private lemma nil_mem_finLangFrom_iff {A : TrivialAutomaton Q α} {q : Q} :
    [] ∈ A.finLangFrom q ↔ q ∈ A.final :=
  Iff.rfl

private lemma cons_mem_finLangFrom_iff {A : TrivialAutomaton Q α} {q : Q} {a : α} {u : List α} :
    a :: u ∈ A.finLangFrom q ↔ q ∉ A.final ∧ u ∈ A.finLangFrom (A.step q a) :=
  Iff.rfl

/-- Helper for two-state minimal `NFAreg`: every path from `qI` to `qF` in an automaton with
states `⊆ {qI, qF}` (`qI ≠ qF`), `qF` having no outgoing edges, and `NoParallel` lies in
either `0`, `s.matches'`, or `r.matches'∗ * s.matches'`. -/
private lemma two_state_nfareg_lang_inter_factors_finite {Q' : Type u} {A' : NFAreg Q' α}
    {w : ωSequence α} (hw : IsAlmostPeriodic w) (hgood : A'.IsGood) (hsimp : A'.IsSimple w)
    (hnp : A'.NoParallel) (hsub : A'.states ⊆ A'.init ∪ A'.final)
    {qI qF : Q'} (hne : qI ≠ qF) (hinit : A'.init = {qI}) (hfin : A'.final = {qF})
    (hqF_out : ∀ r q, (qF, r, q) ∉ A'.trans) :
    Set.Finite (A'.lang ⊓ factors w) := by
  classical
  have hnp' := NFAreg.noParallel_iff.mp hnp
  have hgood' := NFAreg.isGood_iff.mp hgood
  have hsimp' := NFAreg.isSimple_iff.mp hsimp
  have hqI_st : qI ∈ A'.states := A'.init_subset (hinit ▸ Set.mem_singleton qI)
  by_cases hs : ∃ s : RegularExpression α, (qI, s, qF) ∈ A'.trans
  · obtain ⟨s, hts⟩ := hs
    by_cases hr : ∃ r : RegularExpression α, (qI, r, qI) ∈ A'.trans
    · obtain ⟨r, htr⟩ := hr
      have hpath_sub : ∀ {p y : Q'} {u : List α}, A'.Path p u y → y = qF →
          (p = qF ∧ u = []) ∨ (p = qI ∧ u ∈ r.matches'∗ * s.matches') := by
        intro p y u hpath
        induction hpath with
        | refl _ => intro hy; exact Or.inl ⟨hy, rfl⟩
        | @step pa qa y' ra ua va ht hua _ ih =>
          intro hy
          have hpa_mem : pa ∈ A'.init ∪ A'.final := hsub (A'.trans_src_mem ht)
          rw [hinit, hfin] at hpa_mem
          have hpa : pa = qI := by
            rcases hpa_mem with h1 | h2
            · exact Set.mem_singleton_iff.mp h1
            · exact False.elim (hqF_out ra qa (Set.mem_singleton_iff.mp h2 ▸ ht))
          subst hpa
          rcases ih hy with ⟨rfl, rfl⟩ | ⟨rfl, hva⟩
          · obtain rfl : ra = s := hnp' _ _ ra s ht hts
            exact Or.inr ⟨rfl, by simpa using (Language.mem_mul.mpr
              ⟨[], Language.nil_mem_kstar _, ua, hua, rfl⟩)⟩
          · obtain rfl : ra = r := hnp' _ _ ra r ht htr
            obtain ⟨x, hx, y, hy, rfl⟩ := Language.mem_mul.mp hva
            obtain ⟨S, rfl, hS⟩ := Language.mem_kstar.mp hx
            exact Or.inr ⟨rfl, by
              rw [← List.append_assoc]
              exact Language.mem_mul.mpr ⟨ua ++ S.flatten,
                Language.mem_kstar.mpr ⟨ua :: S, rfl, fun z hz ↦ by
                  rcases List.mem_cons.mp hz with rfl | hz
                  · exact hua
                  · exact hS z hz⟩, y, hy, rfl⟩⟩
      have hlang_sub : (A'.lang ⊓ factors w : Set (List α)) ⊆
          (r.matches'∗ * s.matches' ⊓ factors w : Set (List α)) := by
        rintro u ⟨hu_lang, hfac⟩
        obtain ⟨p, hp, f, hf, hpath⟩ := NFAreg.mem_lang_iff.mp hu_lang
        rw [hinit] at hp; obtain rfl : p = qI := hp
        rw [hfin] at hf; obtain rfl : f = qF := hf
        rcases hpath_sub hpath rfl with ⟨hcontra, _⟩ | ⟨_, hu⟩
        · exact False.elim (hne hcontra)
        · exact ⟨hu, hfac⟩
      have hr_fin : Set.Finite (r.matches' ⊓ factors w) := hsimp' qI r qI htr
      have hs_fin : Set.Finite (s.matches' ⊓ factors w) := hsimp' qI s qF hts
      have hpf_rs : IsPrefixFree (r.matches' + s.matches') := by
        refine (hgood'.2.1 qI hqI_st).anti ?_
        rintro x (hx | hx)
        · exact NFAreg.mem_outLang_iff.mpr ⟨r, qI, htr, hx⟩
        · exact NFAreg.mem_outLang_iff.mpr ⟨s, qF, hts, hx⟩
      have hd_rs : ∀ x, x ∈ r.matches' → x ∈ s.matches' → False :=
        hgood'.2.2.2 qI r qI s qF htr hts (fun h ↦ hne (Prod.mk.inj h).2)
      have hpf_k : IsPrefixFree ((r.matches' ⊓ factors w)∗ * (s.matches' ⊓ factors w)) := by
        refine (isPrefixFree_kstar_mul hpf_rs hd_rs).anti ?_
        intro x hx
        obtain ⟨a, ha, b, hb, rfl⟩ := Language.mem_mul.mp hx
        obtain ⟨S, rfl, hS⟩ := Language.mem_kstar.mp ha
        exact Language.mem_mul.mpr ⟨S.flatten,
          Language.mem_kstar.mpr ⟨S, rfl, fun y hy ↦ (hS y hy).1⟩, b, hb.1, rfl⟩
      have hfin_rs : Set.Finite (r.matches'∗ * s.matches' ⊓ factors w) := by
        have hEq := kstar_mul_inter_factors r.matches' s.matches' w
        change Set.Finite ((r.matches'∗ * s.matches' ⊓ factors w : Language α) : Set (List α))
        rw [← hEq]
        exact lemma_fac_finite hw hr_fin hs_fin hpf_k
      exact hfin_rs.subset hlang_sub
    · push Not at hr
      have hlang_sub : (A'.lang ⊓ factors w : Set (List α)) ⊆
          (s.matches' ⊓ factors w : Set (List α)) := by
        rintro u ⟨hu_lang, hfac⟩
        obtain ⟨p, hp, f, hf, hpath⟩ := NFAreg.mem_lang_iff.mp hu_lang
        rw [hinit] at hp; have hp_eq : p = qI := hp; rw [hp_eq] at hpath
        rw [hfin] at hf; have hf_eq : f = qF := hf; rw [hf_eq] at hpath
        generalize hsrc : qI = x at hpath
        generalize hdst : qF = y at hpath
        cases hpath with
        | refl _ => exact False.elim (hne (hsrc.trans hdst.symm))
        | @step _ qa _ ra ua va ht hua hrest =>
          rw [← hsrc] at ht; rw [← hdst] at hrest
          have hqa_mem : qa ∈ A'.init ∪ A'.final := hsub (A'.trans_dst_mem ht)
          rw [hinit, hfin] at hqa_mem
          rcases hqa_mem with h1 | h2
          · exact False.elim (hr ra (Set.mem_singleton_iff.mp h1 ▸ ht))
          · have hqa_eq : qa = qF := Set.mem_singleton_iff.mp h2
            rw [hqa_eq] at ht hrest
            have hra_eq : ra = s := hnp' qI qF ra s ht hts
            rw [hra_eq] at hua
            generalize hdst1 : qF = y1 at hrest
            generalize hdst2 : qF = y2 at hrest
            cases hrest with
            | refl _ =>
              simp only [List.append_nil] at hfac ⊢
              exact ⟨hua, hfac⟩
            | @step _ _ _ rb _ _ htb _ _ =>
              exact False.elim (hqF_out rb _ (hdst1 ▸ htb))
      exact (hsimp' qI s qF hts).subset hlang_sub
  · push Not at hs
    have hempty : (A'.lang ⊓ factors w : Set (List α)) = ∅ := by
      ext u
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨hu_lang, _⟩
      obtain ⟨p, hp, f, hf, hpath⟩ := NFAreg.mem_lang_iff.mp hu_lang
      rw [hinit] at hp; have hp_eq : p = qI := hp; rw [hp_eq] at hpath
      rw [hfin] at hf; have hf_eq : f = qF := hf; rw [hf_eq] at hpath
      have hstay : ∀ {x y : Q'} {v : List α}, A'.Path x v y → x = qI → y = qI := by
        intro x y v h
        induction h with
        | refl _ => intro hx; exact hx
        | @step pa qa _ ra _ _ ht _ _ ih =>
          intro hpa; subst hpa
          have hqa_mem : qa ∈ A'.init ∪ A'.final := hsub (A'.trans_dst_mem ht)
          rw [hinit, hfin] at hqa_mem
          rcases hqa_mem with h1 | h2
          · exact ih (Set.mem_singleton_iff.mp h1)
          · exact False.elim (hs ra (Set.mem_singleton_iff.mp h2 ▸ ht))
      exact hne (hstay hpath rfl).symm
    rw [hempty]
    exact Set.finite_empty

/-- **Theorem `thm:finite-convergence`** (`main.tex:565-592`): every finite-state trivial automaton
has bounded runs on every almost-periodic word. -/
theorem trivialAutomaton_hasBoundedRuns_of_isAlmostPeriodic [Finite Q] [Finite α]
    {w : ωSequence α} (hw : IsAlmostPeriodic w) (A : TrivialAutomaton Q α) :
    A.HasBoundedRuns w := by
  classical
  by_cases hinit_fin : A.init ∈ A.final
  · refine ⟨0, fun i j hstop ↦ ?_⟩
    have h0 : A.StopsAt (w.drop i) 0 := ⟨fun t ht ↦ False.elim (Nat.not_lt_zero t ht), hinit_fin⟩
    exact (hstop.unique h0).le
  by_cases hhas_fin : ∃ qF : Q, qF ∈ A.final
  · obtain ⟨qF, hqF⟩ := hhas_fin
    let : Setoid Q := traStateSetoid A
    let Qm := Quotient (traStateSetoid A)
    let qI_bar : Qm := ⟦A.init⟧
    let qF_bar : Qm := ⟦qF⟧
    have hqF_iff : ∀ q : Q, (⟦q⟧ : Qm) = qF_bar ↔ q ∈ A.final := by
      intro q
      constructor
      · intro heq
        have hlang : A.finLangFrom q = A.finLangFrom qF := Quotient.exact heq
        exact nil_mem_finLangFrom_iff.mp (hlang.symm ▸ nil_mem_finLangFrom_iff.mpr hqF)
      · intro hqf
        exact Quotient.sound ((finLangFrom_eq_singleton_nil_of_final hqf).trans
          (finLangFrom_eq_singleton_nil_of_final hqF).symm)
    have hne_IF : qI_bar ≠ qF_bar := fun heq ↦ hinit_fin ((hqF_iff A.init).mp heq)
    let stepBar : Qm → α → Qm := fun p a ↦
      Quotient.liftOn p (fun q ↦ if q ∈ A.final then qF_bar else ⟦A.step q a⟧) fun q₁ q₂ hq ↦ by
        have hfin_iff : q₁ ∈ A.final ↔ q₂ ∈ A.final := by
          rw [← nil_mem_finLangFrom_iff, ← nil_mem_finLangFrom_iff, hq]
        by_cases h1 : q₁ ∈ A.final
        · simp [h1, hfin_iff.mp h1]
        · have h2 : q₂ ∉ A.final := fun h ↦ h1 (hfin_iff.mpr h)
          simp only [h1, h2, ↓reduceIte]
          apply Quotient.sound
          ext u
          have hcons : a :: u ∈ A.finLangFrom q₁ ↔ a :: u ∈ A.finLangFrom q₂ := by rw [hq]
          simpa [cons_mem_finLangFrom_iff, h1, h2] using hcons
    have hstepBar_eq : ∀ {q : Q} (hq : q ∉ A.final) (a : α),
        stepBar ⟦q⟧ a = ⟦A.step q a⟧ := by
      intro q hq a
      change (if q ∈ A.final then qF_bar else ⟦A.step q a⟧) = ⟦A.step q a⟧
      simp [hq]
    have : Finite Qm := Quotient.finite (traStateSetoid A)
    have : Fintype Qm := Fintype.ofFinite Qm
    have : Fintype α := Fintype.ofFinite α
    let N : NFAreg Qm α :=
      { states := Set.univ
        states_finite := Set.finite_univ
        init := {qI_bar}
        final := {qF_bar}
        init_subset := Set.subset_univ _
        final_subset := Set.subset_univ _
        trans := {e | ∃ (p : Qm) (a : α), p ≠ qF_bar ∧
          e = (p, RegularExpression.char a, stepBar p a)}
        trans_finite := by
          have hsub : {e : Qm × RegularExpression α × Qm | ∃ (p : Qm) (a : α), p ≠ qF_bar ∧
              e = (p, RegularExpression.char a, stepBar p a)} ⊆
              (fun pa : Qm × α ↦ (pa.1, RegularExpression.char pa.2, stepBar pa.1 pa.2)) ''
                Set.univ := by
            rintro e ⟨p, a, _, rfl⟩
            exact ⟨(p, a), Set.mem_univ _, rfl⟩
          exact (Set.finite_univ.image _).subset hsub
        trans_src_mem := fun _ ↦ Set.mem_univ _
        trans_dst_mem := fun _ ↦ Set.mem_univ _ }
    have hpath_iff : ∀ (u : List α) (q : Q), N.Path ⟦q⟧ u qF_bar ↔ A.StopsOnList q u := by
      intro u
      induction u with
      | nil =>
        intro q
        constructor
        · intro hpath
          generalize hsrc : (⟦q⟧ : Qm) = src at hpath
          generalize hdst : qF_bar = dst at hpath
          generalize hw_eq : ([] : List α) = w₀ at hpath
          cases hpath with
          | refl _ => exact (hqF_iff q).mp (hsrc.trans hdst.symm)
          | @step _ _ _ r u₁ v₁ ht hu₁ _ =>
            obtain ⟨p, a, _, heq⟩ := ht
            simp only [Prod.mk.injEq] at heq
            obtain ⟨_, rfl, _⟩ := heq
            have : u₁ = [a] := Set.mem_singleton_iff.mp hu₁
            rw [this] at hw_eq
            exact False.elim (List.cons_ne_nil _ _ hw_eq.symm)
        · intro hqf
          rw [(hqF_iff q).mpr hqf]
          exact NFAreg.Path.refl (Set.mem_univ _)
      | cons a u ih =>
        intro q
        constructor
        · intro hpath
          generalize hsrc : (⟦q⟧ : Qm) = src at hpath
          generalize hdst : qF_bar = dst at hpath
          generalize hw_eq : (a :: u) = w₀ at hpath
          cases hpath with
          | refl _ => exact False.elim (List.cons_ne_nil _ _ hw_eq)
          | @step _ qb _ r u₁ v₁ ht hu₁ hrest =>
            subst hsrc hdst
            obtain ⟨p, b, hpne, heq⟩ := ht
            simp only [Prod.mk.injEq] at heq
            obtain ⟨hpeq, rfl, hqbeq⟩ := heq
            have hu1_eq : u₁ = [b] := Set.mem_singleton_iff.mp hu₁
            subst hu1_eq
            simp only [List.singleton_append, List.cons.injEq] at hw_eq
            obtain ⟨rfl, rfl⟩ := hw_eq
            have hqnf : q ∉ A.final := fun hqf ↦ hpne (hpeq.symm.trans ((hqF_iff q).mpr hqf))
            refine ⟨hqnf, (ih (A.step q a)).mp ?_⟩
            have hqb : qb = ⟦A.step q a⟧ := by
              rw [hqbeq, ← hpeq, hstepBar_eq hqnf]
            exact hqb ▸ hrest
        · rintro ⟨hqnf, hrest⟩
          have hpne : (⟦q⟧ : Qm) ≠ qF_bar := fun heq ↦ hqnf ((hqF_iff q).mp heq)
          have ht : ((⟦q⟧ : Qm), RegularExpression.char a, ⟦A.step q a⟧) ∈ N.trans :=
            ⟨⟦q⟧, a, hpne, by rw [hstepBar_eq hqnf]⟩
          exact NFAreg.Path.step ht (Set.mem_singleton [a]) ((ih (A.step q a)).mpr hrest)
    have hlangFrom_eq : ∀ q : Q, N.langFrom ⟦q⟧ = A.finLangFrom q := by
      intro q
      ext u
      simp only [NFAreg.mem_langFrom_iff, N, Set.mem_singleton_iff, exists_eq_left]
      exact hpath_iff u q
    have hmin : N.IsMinimal := NFAreg.isMinimal_iff.mpr <| by
      refine ⟨⟨qI_bar, Set.mem_univ _, rfl⟩, ⟨qF_bar, Set.mem_univ _, rfl, ?_⟩, ?_⟩
      · rintro r q ⟨p, a, hpne, heq⟩
        exact hpne (Prod.mk.inj heq).1.symm
      · intro p _ q _ hpq hleq
        refine Quotient.inductionOn₂ p q (fun q₁ q₂ hpq hleq ↦ ?_) hpq hleq
        rw [hlangFrom_eq q₁, hlangFrom_eq q₂] at hleq
        exact hpq (Quotient.sound hleq)
    have hgood : N.IsGood := NFAreg.isGood_iff.mpr <| by
      refine ⟨hmin, ?_, ?_, ?_⟩
      · intro p _ x hx y hy hxy
        obtain ⟨r₁, q₁, ⟨p₁, a₁, _, heq1⟩, hx⟩ := NFAreg.mem_outLang_iff.mp hx
        obtain ⟨r₂, q₂, ⟨p₂, a₂, _, heq2⟩, hy⟩ := NFAreg.mem_outLang_iff.mp hy
        simp only [Prod.mk.injEq] at heq1 heq2
        obtain ⟨_, rfl, _⟩ := heq1
        obtain ⟨_, rfl, _⟩ := heq2
        have hx' : x = [a₁] := Set.mem_singleton_iff.mp hx
        have hy' : y = [a₂] := Set.mem_singleton_iff.mp hy
        rw [hx', hy'] at hxy ⊢
        obtain ⟨t, ht⟩ := hxy
        have hlen := congrArg List.length ht
        simp only [List.length_append, List.length_singleton] at hlen
        have ht_nil : t = [] := List.eq_nil_of_length_eq_zero (by omega)
        simpa [ht_nil] using ht
      · intro p _ hnil
        obtain ⟨r, q, ⟨_, a, _, heq⟩, hnil⟩ := NFAreg.mem_outLang_iff.mp hnil
        simp only [Prod.mk.injEq] at heq
        obtain ⟨_, rfl, _⟩ := heq
        exact List.cons_ne_nil _ _ (Set.mem_singleton_iff.mp hnil).symm
      · intro p r₁ q₁ r₂ q₂ ht₁ ht₂ hne u hu₁ hu₂
        obtain ⟨p₁, a₁, _, heq1⟩ := ht₁
        obtain ⟨p₂, a₂, _, heq2⟩ := ht₂
        simp only [Prod.mk.injEq] at heq1 heq2
        obtain ⟨hp1, rfl, hq1⟩ := heq1
        obtain ⟨hp2, rfl, hq2⟩ := heq2
        have ha : a₁ = a₂ := List.singleton_inj.mp
          ((Set.mem_singleton_iff.mp hu₁).symm.trans (Set.mem_singleton_iff.mp hu₂))
        subst ha
        exact hne (Prod.ext rfl (by rw [hq1, hq2, ← hp1, ← hp2]))
    have hsimp : N.IsSimple w := NFAreg.isSimple_iff.mpr <| by
      rintro p r q ⟨_, a, _, heq⟩
      simp only [Prod.mk.injEq] at heq
      obtain ⟨_, rfl, _⟩ := heq
      exact (Set.finite_singleton [a]).subset Set.inter_subset_left
    obtain ⟨N', hsteps, hsub', hnp'⟩ := exists_conv_to_init_final N
    have hinv_all : ∀ {B : NFAreg Qm α}, Relation.ReflTransGen ConvStep N B →
        B.lang = N.lang ∧ B.init = N.init ∧ B.final = N.final ∧
        B.IsGood ∧ B.IsSimple w := by
      intro B hB
      induction hB with
      | refl => exact ⟨rfl, rfl, rfl, hgood, hsimp⟩
      | @tail C D _ hstep ih =>
        obtain ⟨hl, hi, hf, hg, hs⟩ := ih
        have ⟨hg', hs'⟩ := lemma_keep_simple hw hstep hg hs
        exact ⟨(convStep_lang_eq hstep).trans hl, (convStep_init_eq hstep).trans hi,
          (convStep_final_eq hstep).trans hf, hg', hs'⟩
    obtain ⟨hlang', hinit', hfin', hgood', hsimp'⟩ := hinv_all hsteps
    have hqF_out' : ∀ r q, (qF_bar, r, q) ∉ N'.trans := by
      obtain ⟨_, ⟨f, _, hfeq, hfout⟩, _⟩ := NFAreg.isMinimal_iff.mp (NFAreg.isGood_iff.mp hgood').1
      have : f = qF_bar := Set.singleton_eq_singleton_iff.mp (hfeq.symm.trans hfin')
      exact this ▸ hfout
    have hfin_lang : Set.Finite (N'.lang ⊓ factors w) :=
      two_state_nfareg_lang_inter_factors_finite hw hgood' hsimp' hnp' hsub' hne_IF hinit' hfin'
        hqF_out'
    have hN_lang : N.lang = A.finLangFrom A.init := by
      ext u
      simp only [NFAreg.mem_lang_iff, N, Set.mem_singleton_iff, exists_eq_left]
      exact hpath_iff u A.init
    rw [hlang', hN_lang] at hfin_lang
    refine ⟨hfin_lang.toFinset.sup List.length, fun i j hstop ↦ ?_⟩
    have hu_lang : (w.drop i).take j ∈ A.finLangFrom A.init :=
      TrivialAutomaton.stopsAtFrom_iff_stopsOnList_take.mp hstop
    have hu_fac : (w.drop i).take j ∈ factors w := by
      have htake_eq : (w.drop i).take j = w.extract i (i + j) := by
        rw [← ωSequence.extract_eq_take, ωSequence.extract_drop, Nat.add_zero]
      rw [htake_eq]
      exact extract_mem_factors w i (i + j)
    have hmem : (w.drop i).take j ∈ hfin_lang.toFinset :=
      hfin_lang.mem_toFinset.mpr ⟨hu_lang, hu_fac⟩
    have hle := Finset.le_sup (f := List.length) hmem
    simpa using hle
  · push Not at hhas_fin
    exact ⟨0, fun i j hstop ↦ False.elim (hhas_fin _ hstop.2)⟩

/-- **Theorem `thm:finite-convergence` (word-level form)**: every almost-periodic word over a
finite alphabet has bounded runs for all finite-state trivial automata. -/
theorem wordHasBoundedRuns_of_isAlmostPeriodic [Finite α] {w : ωSequence α}
    (hw : IsAlmostPeriodic w) : WordHasBoundedRuns w :=
  fun _ A ↦ trivialAutomaton_hasBoundedRuns_of_isAlmostPeriodic hw A

/-! ### Lemma `lem:tra-almost` (`main.tex:348-357`) -/

private lemma isSuffix_append_singleton {l₁ l₂ : List α} {a : α} (h : l₁ <:+ l₂) :
    l₁ ++ [a] <:+ l₂ ++ [a] := by
  obtain ⟨p, rfl⟩ := h
  exact ⟨p, by simp [List.append_assoc]⟩

private noncomputable def kmpCandidates (v : List α) (s : Fin (v.length + 1)) (a : α) :
    Finset ℕ := by
  classical
  exact (Finset.range (min v.length (s.1 + 1) + 1)).filter
    fun r ↦ v.take r <:+ (v.take s.1 ++ [a])

private lemma mem_kmpCandidates_iff {v : List α} {s : Fin (v.length + 1)} {a : α} {r : ℕ} :
    r ∈ kmpCandidates v s a ↔ r ≤ min v.length (s.1 + 1) ∧ v.take r <:+ (v.take s.1 ++ [a]) := by
  classical
  unfold kmpCandidates
  simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]

private lemma zero_mem_kmpCandidates (v : List α) (s : Fin (v.length + 1)) (a : α) :
    0 ∈ kmpCandidates v s a :=
  mem_kmpCandidates_iff.mpr ⟨Nat.zero_le _, by simp⟩

/-- Transition function of the KMP-style pattern-matching trivial automaton searching for `v`:
given matched prefix length `s ≤ v.length` and next letter `a`, returns the largest
`r ≤ min v.length (s + 1)` such that `v.take r` is a suffix of `v.take s ++ [a]`. -/
noncomputable def kmpStep (v : List α) (s : Fin (v.length + 1)) (a : α) : Fin (v.length + 1) :=
  ⟨(kmpCandidates v s a).max' ⟨0, zero_mem_kmpCandidates v s a⟩, by
    have hmem := mem_kmpCandidates_iff.mp
      ((kmpCandidates v s a).max'_mem ⟨0, zero_mem_kmpCandidates v s a⟩)
    omega⟩

private lemma kmpStep_spec (v : List α) (s : Fin (v.length + 1)) (a : α) :
    (kmpStep v s a).1 ≤ min v.length (s.1 + 1) ∧
    v.take (kmpStep v s a).1 <:+ (v.take s.1 ++ [a]) ∧
    ∀ r ≤ min v.length (s.1 + 1), v.take r <:+ (v.take s.1 ++ [a]) → r ≤ (kmpStep v s a).1 := by
  have hmem := mem_kmpCandidates_iff.mp
    ((kmpCandidates v s a).max'_mem ⟨0, zero_mem_kmpCandidates v s a⟩)
  exact ⟨hmem.1, hmem.2, fun r hr hsuf ↦
    Finset.le_max' (kmpCandidates v s a) r (mem_kmpCandidates_iff.mpr ⟨hr, hsuf⟩)⟩

/-- Pattern-matching trivial automaton searching for a finite word `v` (`main.tex:353-354`). -/
noncomputable def kmpTrA (v : List α) : TrivialAutomaton (Fin (v.length + 1)) α where
  step := kmpStep v
  init := ⟨0, Nat.zero_lt_succ _⟩
  final := {⟨v.length, Nat.lt_succ_self _⟩}
  acceptBit := true

@[simp]
theorem kmpTrA_step (v : List α) : (kmpTrA v).step = kmpStep v := by rw [kmpTrA]

@[simp]
theorem kmpTrA_init (v : List α) : (kmpTrA v).init = ⟨0, Nat.zero_lt_succ _⟩ := by rw [kmpTrA]

@[simp]
theorem kmpTrA_final (v : List α) : (kmpTrA v).final = {⟨v.length, Nat.lt_succ_self _⟩} := by
  rw [kmpTrA]

private lemma suffix_of_suffix_of_length_le {l₁ l₂ u : List α}
    (h1 : l₁ <:+ u) (h2 : l₂ <:+ u) (hlen : l₁.length ≤ l₂.length) : l₁ <:+ l₂ := by
  obtain ⟨p₁, hp₁⟩ := h1
  obtain ⟨p₂, hp₂⟩ := h2
  have hcat : p₁ ++ l₁ = p₂ ++ l₂ := hp₁.trans hp₂.symm
  have hplen : p₂.length ≤ p₁.length := by
    have := congrArg List.length hcat
    simp only [List.length_append] at this
    omega
  rcases List.append_eq_append_iff.mp hcat with ⟨s, hs1, hs2⟩ | ⟨s, hs1, hs2⟩
  · have hslen : s.length = 0 := by
      have := congrArg List.length hs1
      simp only [List.length_append] at this
      omega
    have hsnil : s = [] := List.eq_nil_of_length_eq_zero hslen
    rw [hsnil, List.nil_append] at hs2
    exact ⟨[], by simpa using hs2⟩
  · exact ⟨s, hs2.symm⟩

private lemma kmpTrA_invariant (v : List α) (w : ωSequence α) (n : ℕ) :
    (∀ i < n, (kmpTrA v).stateAt (kmpTrA v).init w i ∉ (kmpTrA v).final) →
    v.take ((kmpTrA v).stateAt (kmpTrA v).init w n).1 <:+ w.take n ∧
    ∀ r ≤ min v.length n, v.take r <:+ w.take n →
      r ≤ ((kmpTrA v).stateAt (kmpTrA v).init w n).1 := by
  induction n with
  | zero =>
    intro _
    refine ⟨by simp [kmpTrA], fun r hr _ ↦ by omega⟩
  | succ n ih =>
    intro hpre
    have hpre_n : ∀ i < n, (kmpTrA v).stateAt (kmpTrA v).init w i ∉ (kmpTrA v).final :=
      fun i hi ↦ hpre i (Nat.lt_succ_of_lt hi)
    obtain ⟨hsuf_n, hmax_n⟩ := ih hpre_n
    set s := (kmpTrA v).stateAt (kmpTrA v).init w n
    set a := w n
    obtain ⟨hstep_le, hstep_suf, hstep_max⟩ := kmpStep_spec v s a
    have htake_succ : w.take (n + 1) = w.take n ++ [a] := by
      refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
      by_cases hin : i < n
      · rw [List.getElem_append_left (by simp [hin])]
        simp
      · have hieq : i = n := by simp at hi; omega
        subst hieq
        rw [List.getElem_append_right (by simp)]
        simp [a]
    rw [TrivialAutomaton.stateAt_succ, htake_succ]
    refine ⟨?_, ?_⟩
    · exact hstep_suf.trans (isSuffix_append_singleton hsuf_n)
    · intro r hr hvsuf
      cases r with
      | zero => exact Nat.zero_le _
      | succ r' =>
        have hr'_lt : r' < v.length := by omega
        have hv_take : v.take (r' + 1) = v.take r' ++ [v[r']] :=
          List.take_succ_eq_append_getElem hr'_lt
        rw [hv_take] at hvsuf
        obtain ⟨p, hp⟩ := hvsuf
        rw [← List.append_assoc] at hp
        have hlast := List.append_inj_right' hp rfl
        have hinit := List.append_inj_left' hp rfl
        have hchar : v[r'] = a := List.singleton_inj.mp hlast
        have hr'_suf : v.take r' <:+ w.take n := ⟨p, hinit⟩
        have hr'_le_s : r' ≤ s.1 := hmax_n r' (by omega) hr'_suf
        have hr'_suf_s : v.take r' <:+ v.take s.1 :=
          suffix_of_suffix_of_length_le hr'_suf hsuf_n (by simp; omega)
        have hr_suf_step : v.take (r' + 1) <:+ v.take s.1 ++ [a] := by
          rw [hv_take, hchar]
          exact isSuffix_append_singleton hr'_suf_s
        exact hstep_max (r' + 1) (by omega) hr_suf_step

/-- If a finite word `v` occurs inside `u.take K`, then `kmpTrA v` halts on `u` at some step
`d` with `v.length ≤ d ≤ K` such that `u.extract (d - v.length) d = v`. -/
theorem kmpTrA_stopsAt_of_infix {v : List α} {u : ωSequence α} {K : ℕ}
    (hinf : v <:+: u.take K) :
    ∃ d : ℕ, v.length ≤ d ∧ d ≤ K ∧
      (∀ r < d, ((kmpTrA v).stateAt (kmpTrA v).init u r).1 < v.length) ∧
      ((kmpTrA v).stateAt (kmpTrA v).init u d).1 = v.length ∧
      u.extract (d - v.length) d = v := by
  classical
  rw [← ωSequence.extract_eq_take] at hinf
  obtain ⟨p, _, hpK, hpeq⟩ := exists_extract_of_infix_extract (Nat.zero_le K) hinf
  have hex : ∃ j ≤ p + v.length, (kmpTrA v).stateAt (kmpTrA v).init u j ∈ (kmpTrA v).final := by
    by_contra hnone
    push Not at hnone
    have hpre : ∀ i < p + v.length,
        (kmpTrA v).stateAt (kmpTrA v).init u i ∉ (kmpTrA v).final :=
      fun i hi ↦ hnone i (le_of_lt hi)
    have hinv := kmpTrA_invariant v u (p + v.length) hpre
    have hvsuf : v.take v.length <:+ u.take (p + v.length) := by
      rw [List.take_length]
      refine ⟨u.take p, ?_⟩
      conv_lhs => rw [← hpeq]
      rw [← ωSequence.extract_eq_take, ← ωSequence.extract_eq_take]
      exact ωSequence.append_extract_extract (Nat.zero_le p) (Nat.le_add_right p v.length)
    have hle := hinv.2 v.length (by omega) hvsuf
    have hlt := ((kmpTrA v).stateAt (kmpTrA v).init u (p + v.length)).2
    have hfin : (kmpTrA v).stateAt (kmpTrA v).init u (p + v.length) =
        ⟨v.length, Nat.lt_succ_self _⟩ := Fin.ext (by dsimp only; omega)
    exact hnone (p + v.length) le_rfl (by rw [kmpTrA_final]; exact hfin)
  have hex' : ∃ j, (kmpTrA v).stateAt (kmpTrA v).init u j ∈ (kmpTrA v).final :=
    let ⟨j, _, hj⟩ := hex; ⟨j, hj⟩
  let d := Nat.find hex'
  have hd_le_p : d ≤ p + v.length := by
    obtain ⟨j, hjle, hj⟩ := hex
    exact (Nat.find_min' hex' hj).trans hjle
  have hd_pre : ∀ r < d, (kmpTrA v).stateAt (kmpTrA v).init u r ∉ (kmpTrA v).final :=
    fun r hr ↦ Nat.find_min hex' hr
  have hd_fin : (kmpTrA v).stateAt (kmpTrA v).init u d ∈ (kmpTrA v).final := Nat.find_spec hex'
  rw [kmpTrA_final, Set.mem_singleton_iff] at hd_fin
  have hinv := kmpTrA_invariant v u d hd_pre
  have hsuf : v <:+ u.take d := by
    have h1 := hinv.1
    rw [hd_fin] at h1
    simpa [List.take_length] using h1
  have hvd : v.length ≤ d := by
    simpa using List.IsSuffix.length_le hsuf
  have hextr : u.extract (d - v.length) d = v := by
    obtain ⟨pre, hpre_eq⟩ := hsuf
    have hpre_len : pre.length = d - v.length := by
      have := congrArg List.length hpre_eq
      simp only [List.length_append, ωSequence.length_take] at this
      omega
    refine List.ext_getElem (by simp; omega) fun i hi _ ↦ ?_
    rw [ωSequence.get_extract (by simp at hi; omega)]
    have hi_v : i < v.length := by simp at hi; omega
    have hget : (pre ++ v)[pre.length + i]'(by simp; omega) = (u.take d)[pre.length + i]'(by
        simp; omega) := by simp [hpre_eq]
    rw [List.getElem_append_right (by omega)] at hget
    simp [hpre_len] at hget
    exact hget.symm
  refine ⟨d, hvd, hd_le_p.trans hpK, fun r hr ↦ ?_, by rw [hd_fin], hextr⟩
  have hne := hd_pre r hr
  rw [kmpTrA_final, Set.mem_singleton_iff] at hne
  have hlt := ((kmpTrA v).stateAt (kmpTrA v).init u r).2
  have hval_ne : ((kmpTrA v).stateAt (kmpTrA v).init u r).1 ≠ v.length :=
    fun h ↦ hne (Fin.ext h)
  omega

/-- **Lemma `lem:tra-almost`** (`main.tex:348-357`): if all finite-state trivial automata have
bounded runs on `w`, then `w` is almost periodic. -/
theorem isAlmostPeriodic_of_wordHasBoundedRuns {w : ωSequence α} (hw : WordHasBoundedRuns w) :
    IsAlmostPeriodic w := by
  classical
  rw [isAlmostPeriodic_iff_infFactors]
  intro v hv
  obtain ⟨k, hk⟩ := hw (v.length + 1) (kmpTrA v)
  rw [isUniformlyRecurrentFactor_iff]
  refine ⟨k, fun i ↦ ?_⟩
  obtain ⟨p, hpi, hp⟩ := mem_infFactors_iff.mp hv i
  have hfin : (kmpTrA v).HasFiniteRun (w.drop i) := by
    rw [TrivialAutomaton.HasFiniteRun, TrivialAutomaton.hasFiniteRunFrom_iff_exists_final]
    by_contra hnone
    push Not at hnone
    set m := (p - i) + v.length
    have hinv := kmpTrA_invariant v (w.drop i) m (fun t _ ↦ hnone t)
    have hvsuf : v.take v.length <:+ (w.drop i).take m := by
      rw [List.take_length]
      refine ⟨(w.drop i).take (p - i), ?_⟩
      have h1 : (w.drop i).take (p - i) ++ w.extract p (p + v.length) = (w.drop i).take m := by
        have hdrop : w.extract p (p + v.length) = (w.drop i).extract (p - i) m := by
          rw [ωSequence.extract_drop]
          congr 1 <;> omega
        rw [hdrop, ← ωSequence.extract_eq_take, ← ωSequence.extract_eq_take]
        exact ωSequence.append_extract_extract (Nat.zero_le _) (Nat.le_add_right _ _)
      rwa [hp] at h1
    have hle := hinv.2 v.length (by omega) hvsuf
    have hlt : ((kmpTrA v).stateAt (kmpTrA v).init (w.drop i) m).1 < v.length + 1 :=
      ((kmpTrA v).stateAt (kmpTrA v).init (w.drop i) m).2
    have heq : (kmpTrA v).stateAt (kmpTrA v).init (w.drop i) m = ⟨v.length, Nat.lt_succ_self _⟩ :=
      Fin.ext (by dsimp only; omega)
    exact hnone m heq
  obtain ⟨j, hj⟩ := hfin
  have hjk : j ≤ k := hk i j hj
  have hinv := kmpTrA_invariant v (w.drop i) j hj.1
  have hst_eq : (kmpTrA v).stateAt (kmpTrA v).init (w.drop i) j = ⟨v.length, Nat.lt_succ_self _⟩ :=
    hj.2
  have hvsuf : v <:+ (w.drop i).take j := by
    have h := hinv.1
    rw [hst_eq] at h
    simpa [List.take_length] using h
  have hpref : (w.drop i).take j <+: (w.drop i).take k := by
    refine ⟨(w.drop i).extract j k, ?_⟩
    rw [← ωSequence.extract_eq_take, ← ωSequence.extract_eq_take]
    exact ωSequence.append_extract_extract (Nat.zero_le j) hjk
  have htake_k : (w.drop i).take k = w.extract i (i + k) := by
    rw [← ωSequence.extract_eq_take, ωSequence.extract_drop, Nat.add_zero]
  rw [← htake_k]
  exact hvsuf.isInfix.trans hpref.isInfix

/-- Equivalence of bounded TrA runs and almost-periodicity over a finite alphabet
(`main.tex:348-359, 565-592`). -/
theorem wordHasBoundedRuns_iff_isAlmostPeriodic [Finite α] {w : ωSequence α} :
    WordHasBoundedRuns w ↔ IsAlmostPeriodic w :=
  ⟨isAlmostPeriodic_of_wordHasBoundedRuns, wordHasBoundedRuns_of_isAlmostPeriodic⟩

/-! ### DFA Run Preservation on Almost-Periodic Words -/

/-- State trajectory of a deterministic finite automaton `(Q, δ, q₀)` reading an infinite word. -/
def dfaRun (δ : Q → α → Q) (q₀ : Q) (w : ωSequence α) : ωSequence Q :=
  ωSequence.mk (fun n ↦ Nat.rec (motive := fun _ ↦ Q) q₀ (fun k q ↦ δ q (w k)) n)

@[simp]
theorem dfaRun_zero (δ : Q → α → Q) (q₀ : Q) (w : ωSequence α) :
    dfaRun δ q₀ w 0 = q₀ := by
  rw [dfaRun, ωSequence.get_fun]
  rfl

@[simp]
theorem dfaRun_succ (δ : Q → α → Q) (q₀ : Q) (w : ωSequence α) (n : ℕ) :
    dfaRun δ q₀ w (n + 1) = δ (dfaRun δ q₀ w n) (w n) := by
  rw [dfaRun, ωSequence.get_fun]
  rfl

theorem dfaRun_add (δ : Q → α → Q) (q₀ : Q) (w : ωSequence α) (m n : ℕ) :
    dfaRun δ q₀ w (m + n) = dfaRun δ (dfaRun δ q₀ w m) (w.drop m) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, dfaRun_succ, dfaRun_succ, ih, ωSequence.get_drop]

/-- Running any finite-state deterministic finite automaton on an almost-periodic word `w`
produces an almost-periodic paired word `n ↦ (w n, dfaRun δ q₀ w n)`. -/
theorem dfaRun_isAlmostPeriodic [Finite Q] [Finite α] {w : ωSequence α}
    (hw : IsAlmostPeriodic w) (δ : Q → α → Q) (q₀ : Q) :
    IsAlmostPeriodic (ωSequence.mk (fun n ↦ (w n, dfaRun δ q₀ w n))) := by
  classical
  have : Fintype Q := Fintype.ofFinite Q
  let wρ : ωSequence (α × Q) := ωSequence.mk (fun n ↦ (w n, dfaRun δ q₀ w n))
  apply isAlmostPeriodic_of_wordHasBoundedRuns
  intro n B
  let P : Q → TrivialAutomaton (Fin n × Q) α := fun q ↦
    { step := fun sr a ↦ (B.step sr.1 (a, sr.2), δ sr.2 a)
      init := (B.init, q)
      final := {sr | sr.1 ∈ B.final}
      acceptBit := B.acceptBit }
  have hP_bdd : ∀ q : Q, ∃ k : ℕ, ∀ i j : ℕ, (P q).StopsAt (w.drop i) j → j ≤ k :=
    fun q ↦ trivialAutomaton_hasBoundedRuns_of_isAlmostPeriodic hw (P q)
  choose k_of hk_of using hP_bdd
  refine ⟨Finset.univ.sup k_of, fun i j hstop ↦ ?_⟩
  have hstate : ∀ t : ℕ, (P (dfaRun δ q₀ w i)).stateAt (B.init, dfaRun δ q₀ w i) (w.drop i) t =
      (B.stateAt B.init (wρ.drop i) t, dfaRun δ q₀ w (i + t)) := by
    intro t
    induction t with
    | zero => simp [P]
    | succ t ih =>
      rw [TrivialAutomaton.stateAt_succ, ih]
      simp only [P, ωSequence.get_drop, TrivialAutomaton.stateAt_succ]
      refine Prod.ext ?_ ?_
      · simp [wρ]
      · rw [← Nat.add_assoc, dfaRun_succ]
  have hstopP : (P (dfaRun δ q₀ w i)).StopsAt (w.drop i) j := by
    refine ⟨fun t ht ↦ ?_, ?_⟩
    · change ((P (dfaRun δ q₀ w i)).stateAt (B.init, dfaRun δ q₀ w i) (w.drop i) t).1 ∉ B.final
      rw [hstate t]
      exact hstop.1 t ht
    · change ((P (dfaRun δ q₀ w i)).stateAt (B.init, dfaRun δ q₀ w i) (w.drop i) j).1 ∈ B.final
      rw [hstate j]
      exact hstop.2
  exact (hk_of (dfaRun δ q₀ w i) i j hstopP).trans
    (Finset.le_sup (f := k_of) (Finset.mem_univ (dfaRun δ q₀ w i)))

end Papers.arxiv_2607_08181
