module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prince Mathew, Saina Sunny, "Edit Distance
   of Finite-Valued Transducers", arXiv:2605.06269, https://arxiv.org/abs/2605.06269. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_06269.RelativeDist
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Powerset

/-!
# Edit Distance of Multi-Sequential and Finite-Valued Transducers (Lemma 6 and Theorem 7)

This module completes the formalization of Section 3 (`main.tex:307-467`) and Section 5
(`main.tex:752`):

* Computable edit-distance algorithm `computeMultiSeqDist` for multi-sequential transducers
  combining `computeRelDist` (**Theorem 8**) with **Lemma 7** (`prop:multusingreldis`).
* **Lemma 6 (`finitetomulti`, `main.tex:312-314`)**: computable synchronous-run product
  construction `finitetomultiPair` reducing any pair of finite-valued transducers (given as
  `UnambigUnion`) with equal domains to a pair of multi-sequential transducers with equal domains
  and identical edit distance under every metric `d` in Table 1 (`d ∈ {lcs, lev, dl}`).
* **Theorem 7 (`th:finitevalued`, `main.tex:463-466`)**: computable exact edit distance for
  finite-valued rational relations given either as `UnambigUnion` (`computeFiniteValuedDist`) or
  as `FunctionalUnion` (`computeFunctionalUnionDist`, via Eilenberg's theorem).
* Unconditional non-degenerate witnesses on genuine 2-valued transducers.

## Main definitions

* `Papers.arxiv_2605_06269.computeMultiSeqDist`: computable edit distance between two
  multi-sequential transducers.
* `Papers.arxiv_2605_06269.finitetomultiPair`: computable reduction from `UnambigUnion` pairs
  to `MultiSeqTransducer` pairs (Lemma `finitetomulti`).
* `Papers.arxiv_2605_06269.computeFiniteValuedDist`,
  `Papers.arxiv_2605_06269.computeFunctionalUnionDist`: computable edit distance between
  finite-valued transducers (Theorem `th:finitevalued`).

## Main results

* `Papers.arxiv_2605_06269.optionToENat_computeMultiSeqDist`: exactness of multi-sequential
  edit distance computation.
* `Papers.arxiv_2605_06269.finitetomulti_dom_eq`,
  `Papers.arxiv_2605_06269.finitetomulti_dist_eq`: Lemma `finitetomulti` (`main.tex:312-314`).
* `Papers.arxiv_2605_06269.optionToENat_computeFiniteValuedDist`,
  `Papers.arxiv_2605_06269.optionToENat_computeFunctionalUnionDist`: Theorem `th:finitevalued`
  (`main.tex:463-466`, `main.tex:752`).
-/

public section

namespace Papers.arxiv_2605_06269

/-! ### Computable edit distance for multi-sequential transducers -/

section MultiSeqDist

variable {Q₁ Q₂ A B : Type*}

/-- Computable domain equality test `dom(T) = dom(S)` for two multi-sequential transducers. -/
def multiSeqDomEqDecide [Fintype Q₁] [DecidableEq Q₁] [Fintype Q₂] [DecidableEq Q₂] [Fintype A]
    (T : MultiSeqTransducer Q₁ A B) (S : MultiSeqTransducer Q₂ A B) : Bool :=
  decide (∀ i : Fin T.components.length, seqSubsetMultiDecide T.components[i] S = true) &&
  decide (∀ j : Fin S.components.length, seqSubsetMultiDecide S.components[j] T = true)

theorem multiSeqDomEqDecide_eq_true_iff [Fintype Q₁] [DecidableEq Q₁] [Fintype Q₂] [DecidableEq Q₂]
    [Fintype A] (T : MultiSeqTransducer Q₁ A B) (S : MultiSeqTransducer Q₂ A B) :
    multiSeqDomEqDecide T S = true ↔ relDom T.rel = relDom S.rel := by
  rw [multiSeqDomEqDecide, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  simp only [seqSubsetMultiDecide_eq_true_iff]
  rw [Set.Subset.antisymm_iff]
  constructor
  · rintro ⟨hTS, hST⟩
    refine ⟨?_, ?_⟩
    · rintro w ⟨v, C, hCm, hCv⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hCm
      exact hTS ⟨i, hi⟩ ⟨v, hCv⟩
    · rintro w ⟨v, C, hCm, hCv⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hCm
      exact hST ⟨j, hj⟩ ⟨v, hCv⟩
  · rintro ⟨hTS, hST⟩
    refine ⟨fun i w ⟨v, hv⟩ ↦ hTS ⟨v, T.components[i], List.getElem_mem i.2, hv⟩,
      fun j w ⟨v, hv⟩ ↦ hST ⟨v, S.components[j], List.getElem_mem j.2, hv⟩⟩

/-- Maximum in `Option ℕ` where `none` represents `⊤`. -/
@[expose] def optionMax : Option ℕ → Option ℕ → Option ℕ
  | none, _ => none
  | _, none => none
  | some a, some b => some (max a b)

theorem optionToENat_optionMax (x y : Option ℕ) :
    optionToENat (optionMax x y) = max (optionToENat x) (optionToENat y) := by
  cases x with
  | none => cases y <;> rfl
  | some a =>
    cases y with
    | none => rfl
    | some b =>
      simp only [optionMax, optionToENat_some]
      rcases le_total a b with h | h
      · rw [max_eq_right h, max_eq_right (Nat.cast_le.mpr h)]
      · rw [max_eq_left h, max_eq_left (Nat.cast_le.mpr h)]

/-- Maximum of a list of `Option ℕ` values (`none` = `⊤`, empty list = `some 0`). -/
@[expose] def optionListMax : List (Option ℕ) → Option ℕ
  | [] => some 0
  | x :: xs => optionMax x (optionListMax xs)

theorem optionToENat_optionListMax {m : ℕ} (f : Fin m → Option ℕ) :
    optionToENat (optionListMax (List.ofFn f)) = ⨆ i : Fin m, optionToENat (f i) := by
  induction m with
  | zero =>
    simp [optionListMax]
  | succ m ih =>
    rw [List.ofFn_succ, optionListMax, optionToENat_optionMax, ih (fun i ↦ f i.succ)]
    apply le_antisymm
    · refine max_le (le_iSup (fun i ↦ optionToENat (f i)) 0) ?_
      exact iSup_le fun i ↦ le_iSup (fun j ↦ optionToENat (f j)) i.succ
    · refine iSup_le fun i ↦ ?_
      cases i using Fin.cases with
      | zero => exact le_max_left _ _
      | succ j => exact (le_iSup (fun r ↦ optionToENat (f r.succ)) j).trans (le_max_right _ _)

/-- Computable exact edit distance between two multi-sequential transducers for any metric
`d ∈ {d_lcs, d_l, d_dl}`, combining Lemma `prop:multusingreldis` and Theorem `th:relativeDist`. -/
def computeMultiSeqDist [Fintype Q₁] [DecidableEq Q₁] [Fintype Q₂] [DecidableEq Q₂]
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (d : EditMetric) (T : MultiSeqTransducer Q₁ A B) (S : MultiSeqTransducer Q₂ A B) :
    Option ℕ :=
  if multiSeqDomEqDecide T S then
    optionMax
      (optionListMax (List.ofFn fun i : Fin T.components.length ↦
        computeRelDist d T.components[i] S))
      (optionListMax (List.ofFn fun j : Fin S.components.length ↦
        computeRelDist d S.components[j] T))
  else none

theorem optionToENat_computeMultiSeqDist [Fintype Q₁] [DecidableEq Q₁] [Fintype Q₂] [DecidableEq Q₂]
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (d : EditMetric) (T : MultiSeqTransducer Q₁ A B) (S : MultiSeqTransducer Q₂ A B) :
    optionToENat (computeMultiSeqDist d T S) = relDistance (wordDist d) T.rel S.rel := by
  have hTrel : T.rel = ⋃ i : Fin T.components.length, partialFunRel (T.components[i]).eval := by
    ext ⟨w, v⟩
    simp only [MultiSeqTransducer.mem_rel_iff, Set.mem_iUnion]
    constructor
    · rintro ⟨C, hCm, hCv⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hCm
      exact ⟨⟨i, hi⟩, hCv⟩
    · rintro ⟨i, hi⟩
      exact ⟨T.components[i], List.getElem_mem i.2, hi⟩
  have hSrel : S.rel = ⋃ j : Fin S.components.length, partialFunRel (S.components[j]).eval := by
    ext ⟨w, v⟩
    simp only [MultiSeqTransducer.mem_rel_iff, Set.mem_iUnion]
    constructor
    · rintro ⟨C, hCm, hCv⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hCm
      exact ⟨⟨j, hj⟩, hCv⟩
    · rintro ⟨j, hj⟩
      exact ⟨S.components[j], List.getElem_mem j.2, hj⟩
  have hunion := relDistance_union_eq_relDist (wordDist d)
    (fun i : Fin T.components.length ↦ (T.components[i]).eval)
    (fun j : Fin S.components.length ↦ (S.components[j]).eval)
  dsimp only at hunion
  rw [← hTrel, ← hSrel] at hunion
  rw [hunion, computeMultiSeqDist]
  by_cases hdom : relDom T.rel = relDom S.rel
  · have hdec : multiSeqDomEqDecide T S = true := (multiSeqDomEqDecide_eq_true_iff T S).mpr hdom
    simp only [hdec, hdom, ↓reduceIte, optionToENat_optionMax, optionToENat_optionListMax]
    congr 1
    · congr 1; funext i; exact optionToENat_computeRelDist d T.components[i] S
    · congr 1; funext j; exact optionToENat_computeRelDist d S.components[j] T
  · have hdec : multiSeqDomEqDecide T S = false := by
      cases h : multiSeqDomEqDecide T S with
      | false => rfl
      | true => exact absurd ((multiSeqDomEqDecide_eq_true_iff T S).mp h) hdom
    simp [hdec, hdom]

end MultiSeqDist

/-! ### Lemma `finitetomulti`: synchronous-run product construction (`main.tex:312-426`) -/

section FiniteToMulti

variable {Q Q₁ Q₂ A B : Type*}

/-- Computably evaluate `f` on the unique element of a singleton `Finset`, returning `default`
otherwise (avoids `Classical.choice` and `[LinearOrder]`). -/
private def finsetUniqueEval {α β : Type*} (s : Finset α) (default : β) (f : α → β) : β :=
  Quot.liftOn s.val (fun l ↦ match l with | [a] => f a | _ => default) fun l₁ l₂ hperm ↦ by
    cases l₁ with
    | nil => rw [hperm.nil_eq]
    | cons a t =>
      cases t with
      | nil => rw [List.perm_singleton.mp hperm.symm]
      | cons b t' =>
        have hlen : l₂.length = t'.length + 2 := by simpa using hperm.length_eq.symm
        cases l₂ with
        | nil => simp at hlen
        | cons _ l₂' =>
          cases l₂' with
          | nil => simp at hlen
          | cons _ _ => rfl

private theorem finsetUniqueEval_singleton {α β : Type*} (a : α) (default : β) (f : α → β) :
    finsetUniqueEval ({a} : Finset α) default f = f a := rfl

/-- Complete a real-time transducer with a dead sink state `none` so that it is both complete and
has a nonempty initial state set (`none` is marked initial iff `T` has no initial states at all),
preserving `rel` and `IsUnambiguous`. -/
@[expose] def RealTimeTransducer.completeNonemptyInit [Fintype Q] (T : RealTimeTransducer Q A B) :
    RealTimeTransducer (Option Q) A B where
  init oq := match oq with
    | none => decide (∀ q : Q, T.init q = false)
    | some q => T.init q
  step op a oq := match op, oq with
    | some p, some q => T.step p a q
    | _, none => true
    | none, some _ => false
  accept oq := match oq with | none => false | some q => T.accept q
  out op a oq := match op, oq with
    | some p, some q => T.out p a q
    | _, _ => []
  finalOut oq := match oq with | none => [] | some q => T.finalOut q

private theorem completeNonemptyInit_isComplete [Fintype Q] (T : RealTimeTransducer Q A B) :
    T.completeNonemptyInit.IsComplete := fun op _ ↦ ⟨none, by cases op <;> rfl⟩

private theorem completeNonemptyInit_init_nonempty [Fintype Q] (T : RealTimeTransducer Q A B) :
    ∃ oq : Option Q, T.completeNonemptyInit.init oq = true := by
  by_cases h : ∀ q : Q, T.init q = false
  · exact ⟨none, by simp [RealTimeTransducer.completeNonemptyInit, h]⟩
  · push Not at h
    obtain ⟨q, hq⟩ := h
    refine ⟨some q, ?_⟩
    cases hi : T.init q with
    | false => exact absurd hi hq
    | true => simp [RealTimeTransducer.completeNonemptyInit, hi]

private theorem completeNonemptyInit_none_stays [Fintype Q] (T : RealTimeTransducer Q A B)
    (w : List A) (oqs : List (Option Q))
    (hrun : T.completeNonemptyInit.underlying.IsRunFrom none w oqs) :
    pathEnd none oqs = none := by
  induction w generalizing oqs with
  | nil => cases oqs with | nil => rfl | cons _ _ => exact hrun.elim
  | cons a w ih =>
    cases oqs with
    | nil => exact hrun.elim
    | cons oq oqs =>
      cases oq with
      | none => exact ih oqs hrun.2
      | some _ =>
        simp [RealTimeTransducer.completeNonemptyInit, RealTimeNFA.isRunFrom_cons_cons] at hrun

private theorem completeNonemptyInit_run_some_of_end_some [Fintype Q]
    (T : RealTimeTransducer Q A B) {p : Q} {w : List A} {oqs : List (Option Q)}
    (hrun : T.completeNonemptyInit.underlying.IsRunFrom (some p) w oqs)
    (hend : ∃ q, pathEnd (some p) oqs = some q) :
    ∃ qs : List Q, oqs = qs.map some ∧ T.underlying.IsRunFrom p w qs := by
  induction w generalizing p oqs with
  | nil =>
    cases oqs with
    | nil => exact ⟨[], rfl, trivial⟩
    | cons _ _ => exact hrun.elim
  | cons a w ih =>
    cases oqs with
    | nil => exact hrun.elim
    | cons oq oqs =>
      cases oq with
      | none =>
        obtain ⟨q, hq⟩ := hend
        rw [pathEnd_cons, completeNonemptyInit_none_stays T w oqs hrun.2] at hq
        cases hq
      | some q =>
        obtain ⟨qs, rfl, hrun'⟩ := ih hrun.2 hend
        exact ⟨q :: qs, rfl, hrun.1, hrun'⟩

private theorem completeNonemptyInit_pathEnd_map_some (p : Q) (qs : List Q) :
    pathEnd (some p) (qs.map some) = some (pathEnd p qs) := by
  induction qs generalizing p with
  | nil => rfl
  | cons q qs ih => exact ih q

private theorem completeNonemptyInit_isRunFrom_map_some [Fintype Q]
    (T : RealTimeTransducer Q A B) (p : Q) (w : List A) (qs : List Q) :
    T.completeNonemptyInit.underlying.IsRunFrom (some p) w (qs.map some) ↔
      T.underlying.IsRunFrom p w qs := by
  induction w generalizing p qs with
  | nil => cases qs <;> simp
  | cons a w ih =>
    cases qs with
    | nil => simp
    | cons q qs =>
      simp only [List.map_cons, RealTimeNFA.isRunFrom_cons_cons, ih q qs]
      rfl

private theorem completeNonemptyInit_runOut_map_some [Fintype Q]
    (T : RealTimeTransducer Q A B) (p : Q) (w : List A) (qs : List Q) :
    T.completeNonemptyInit.runOut (some p) w (qs.map some) = T.runOut p w qs := by
  induction w generalizing p qs with
  | nil => cases qs <;> rfl
  | cons a w ih =>
    cases qs with
    | nil => rfl
    | cons q qs =>
      simp only [List.map_cons, RealTimeTransducer.runOut_cons_cons, ih q qs]
      rfl

private theorem completeNonemptyInit_rel [Fintype Q] (T : RealTimeTransducer Q A B) :
    T.completeNonemptyInit.rel = T.rel := by
  ext ⟨w, v⟩
  simp only [RealTimeTransducer.mem_rel_iff]
  constructor
  · rintro ⟨oq₀, oqs, ⟨hinit, hrun, hacc⟩, hv⟩
    cases oq₀ with
    | none =>
      rw [completeNonemptyInit_none_stays T w oqs hrun] at hacc
      simp [RealTimeTransducer.completeNonemptyInit] at hacc
    | some q₀ =>
      have hend : ∃ q, pathEnd (some q₀) oqs = some q := by
        cases h : pathEnd (some q₀) oqs with
        | none =>
          rw [h] at hacc
          simp [RealTimeTransducer.completeNonemptyInit] at hacc
        | some q => exact ⟨q, rfl⟩
      obtain ⟨qs, rfl, hrun'⟩ := completeNonemptyInit_run_some_of_end_some T hrun hend
      refine ⟨q₀, qs, ⟨hinit, hrun', ?_⟩, ?_⟩
      · rw [completeNonemptyInit_pathEnd_map_some] at hacc; exact hacc
      · rw [hv, RealTimeTransducer.acceptingOutput_eq_append,
          RealTimeTransducer.acceptingOutput_eq_append,
          completeNonemptyInit_runOut_map_some, completeNonemptyInit_pathEnd_map_some]
        rfl
  · rintro ⟨q₀, qs, ⟨hinit, hrun, hacc⟩, hv⟩
    refine ⟨some q₀, qs.map some,
      ⟨hinit, (completeNonemptyInit_isRunFrom_map_some T q₀ w qs).mpr hrun, ?_⟩, ?_⟩
    · rw [completeNonemptyInit_pathEnd_map_some]; exact hacc
    · rw [hv, RealTimeTransducer.acceptingOutput_eq_append,
        RealTimeTransducer.acceptingOutput_eq_append,
        completeNonemptyInit_runOut_map_some, completeNonemptyInit_pathEnd_map_some]
      rfl

private theorem completeNonemptyInit_isUnambiguous [Fintype Q] {T : RealTimeTransducer Q A B}
    (hu : T.IsUnambiguous) : T.completeNonemptyInit.IsUnambiguous := by
  intro w oq₁ oqs₁ oq₂ oqs₂ ⟨hi1, hr1, ha1⟩ ⟨hi2, hr2, ha2⟩
  cases oq₁ with
  | none =>
    rw [completeNonemptyInit_none_stays T w oqs₁ hr1] at ha1
    simp [RealTimeTransducer.completeNonemptyInit] at ha1
  | some q₁ =>
    cases oq₂ with
    | none =>
      rw [completeNonemptyInit_none_stays T w oqs₂ hr2] at ha2
      simp [RealTimeTransducer.completeNonemptyInit] at ha2
    | some q₂ =>
      have he1 : ∃ q, pathEnd (some q₁) oqs₁ = some q := by
        cases h : pathEnd (some q₁) oqs₁ with
        | none =>
          rw [h] at ha1
          simp [RealTimeTransducer.completeNonemptyInit] at ha1
        | some q => exact ⟨q, rfl⟩
      have he2 : ∃ q, pathEnd (some q₂) oqs₂ = some q := by
        cases h : pathEnd (some q₂) oqs₂ with
        | none =>
          rw [h] at ha2
          simp [RealTimeTransducer.completeNonemptyInit] at ha2
        | some q => exact ⟨q, rfl⟩
      obtain ⟨qs₁, rfl, hr1'⟩ := completeNonemptyInit_run_some_of_end_some T hr1 he1
      obtain ⟨qs₂, rfl, hr2'⟩ := completeNonemptyInit_run_some_of_end_some T hr2 he2
      rw [completeNonemptyInit_pathEnd_map_some] at ha1 ha2
      obtain ⟨rfl, rfl⟩ := hu w q₁ qs₁ q₂ qs₂ ⟨hi1, hr1', ha1⟩ ⟨hi2, hr2', ha2⟩
      exact ⟨rfl, rfl⟩

/-- Synchronous product state space for Lemma `finitetomulti` (`main.tex:366`): tracks for each
component `(currentState?, reachableSet)`, where `none` marks the initial pre-input position. -/
abbrev SyncState (Q₁ Q₂ : Type*) (m n : ℕ) : Type _ :=
  (Fin m → Option (Option Q₁) × Finset (Option Q₁)) ×
  (Fin n → Option (Option Q₂) × Finset (Option Q₂))

/-- Synchronous product alphabet for Lemma `finitetomulti` (`main.tex:369`): a shared input letter
`a : A` together with one source-target transition pair per component of `U` and `V`. -/
abbrev SyncAlpha (Q₁ Q₂ A : Type*) (m n : ℕ) : Type _ :=
  A × (Fin m → Option Q₁ × Option Q₁) × (Fin n → Option Q₂ × Option Q₂)

/-- Initial state set of a `RealTimeTransducer`. -/
private def rtInitSet [Fintype Q] (T : RealTimeTransducer Q A B) : Finset Q :=
  Finset.univ.filter fun q ↦ T.init q = true

/-- One-step reachable state set from `M` on letter `a` in a `RealTimeTransducer`. -/
private def rtStepSet [Fintype Q] (T : RealTimeTransducer Q A B) (M : Finset Q) (a : A) :
    Finset Q :=
  Finset.univ.filter fun q' ↦ ∃ q ∈ M, T.step q a q' = true

/-- Component acceptance predicate in `SyncState`: at the pre-input position (`none`), checks
whether the initial set contains an accepting state; after `≥ 1` steps (`some q`), checks
`T.accept q`. -/
private def compAccept (T : RealTimeTransducer Q A B) (st : Option Q × Finset Q) : Bool :=
  match st.1 with
  | none => decide (∃ q ∈ st.2, T.accept q = true)
  | some q => T.accept q

/-- Global acceptance condition $F$ of the synchronous product automaton $\mathcal{A}$
(`main.tex:391-396`). -/
private def syncAccept [Fintype Q₁] [Fintype Q₂]
    (U : UnambigUnion Q₁ A B) (V : UnambigUnion Q₂ A B)
    (st : SyncState Q₁ Q₂ U.components.length V.components.length) : Bool :=
  let T (i : Fin U.components.length) := (U.components[i]).completeNonemptyInit
  let S (j : Fin V.components.length) := (V.components[j]).completeNonemptyInit
  decide (∃ i : Fin U.components.length, compAccept (T i) (st.1 i) = true) &&
  decide (∃ j : Fin V.components.length, compAccept (S j) (st.2 j) = true) &&
  decide (∀ i : Fin U.components.length,
    (∃ r ∈ (st.1 i).2, (T i).accept r = true) → compAccept (T i) (st.1 i) = true) &&
  decide (∀ j : Fin V.components.length,
    (∃ r ∈ (st.2 j).2, (S j).accept r = true) → compAccept (S j) (st.2 j) = true)

/-- Synchronous product deterministic automaton $\mathcal{A}$ (`main.tex:363-398`). -/
def syncProductAuto [Fintype Q₁] [DecidableEq Q₁] [Fintype Q₂] [DecidableEq Q₂]
    (U : UnambigUnion Q₁ A B) (V : UnambigUnion Q₂ A B) :
    SeqAutomaton (SyncState Q₁ Q₂ U.components.length V.components.length)
      (SyncAlpha Q₁ Q₂ A U.components.length V.components.length) where
  start :=
    (fun i ↦ (none, rtInitSet (U.components[i]).completeNonemptyInit),
     fun j ↦ (none, rtInitSet (V.components[j]).completeNonemptyInit))
  step st σ :=
    let a := σ.1
    let tTr := σ.2.1
    let sTr := σ.2.2
    let T (i : Fin U.components.length) := (U.components[i]).completeNonemptyInit
    let S (j : Fin V.components.length) := (V.components[j]).completeNonemptyInit
    let okT := decide (∀ i : Fin U.components.length,
      (match (st.1 i).1 with
        | none => (T i).init (tTr i).1
        | some q => decide ((tTr i).1 = q)) = true ∧
      (T i).step (tTr i).1 a (tTr i).2 = true)
    let okS := decide (∀ j : Fin V.components.length,
      (match (st.2 j).1 with
        | none => (S j).init (sTr j).1
        | some p => decide ((sTr j).1 = p)) = true ∧
      (S j).step (sTr j).1 a (sTr j).2 = true)
    if okT && okS then
      some (fun i ↦ (some (tTr i).2, rtStepSet (T i) (st.1 i).2 a),
            fun j ↦ (some (sTr j).2, rtStepSet (S j) (st.2 j).2 a))
    else none
  accept := syncAccept U V

/-- Component sequential transducer $\mathcal{T}'_i$ constructed in Lemma `finitetomulti`
(`main.tex:410-418`), with acceptance restricted to states where both $\mathcal{A}$ and
component `i` accept. -/
def finitetomultiLeftComp [Fintype Q₁] [DecidableEq Q₁] [Fintype Q₂] [DecidableEq Q₂]
    (U : UnambigUnion Q₁ A B) (V : UnambigUnion Q₂ A B) (i : Fin U.components.length) :
    SeqTransducer (SyncState Q₁ Q₂ U.components.length V.components.length)
      (SyncAlpha Q₁ Q₂ A U.components.length V.components.length) B :=
  let A_sync := syncProductAuto U V
  let Ti := (U.components[i]).completeNonemptyInit
  let emptyAcc := Finset.univ.filter fun q ↦ Ti.init q = true ∧ Ti.accept q = true
  { start := A_sync.start
    step := fun st σ ↦ (A_sync.step st σ).map fun st' ↦ (st', Ti.out (σ.2.1 i).1 σ.1 (σ.2.1 i).2)
    accept := fun st ↦ syncAccept U V st && compAccept Ti (st.1 i)
    finalOut := fun st ↦
      match (st.1 i).1 with
      | none => finsetUniqueEval emptyAcc [] Ti.finalOut
      | some q => Ti.finalOut q }

/-- Component sequential transducer $\mathcal{S}'_j$ constructed in Lemma `finitetomulti`
(`main.tex:410-418`), with acceptance restricted to states where both $\mathcal{A}$ and
component `j` accept. -/
def finitetomultiRightComp [Fintype Q₁] [DecidableEq Q₁] [Fintype Q₂] [DecidableEq Q₂]
    (U : UnambigUnion Q₁ A B) (V : UnambigUnion Q₂ A B) (j : Fin V.components.length) :
    SeqTransducer (SyncState Q₁ Q₂ U.components.length V.components.length)
      (SyncAlpha Q₁ Q₂ A U.components.length V.components.length) B :=
  let A_sync := syncProductAuto U V
  let Sj := (V.components[j]).completeNonemptyInit
  let emptyAcc := Finset.univ.filter fun q ↦ Sj.init q = true ∧ Sj.accept q = true
  { start := A_sync.start
    step := fun st σ ↦ (A_sync.step st σ).map fun st' ↦ (st', Sj.out (σ.2.2 j).1 σ.1 (σ.2.2 j).2)
    accept := fun st ↦ syncAccept U V st && compAccept Sj (st.2 j)
    finalOut := fun st ↦
      match (st.2 j).1 with
      | none => finsetUniqueEval emptyAcc [] Sj.finalOut
      | some p => Sj.finalOut p }

/-- Effective multi-sequential transducer pair `(T', S')` constructed from `(U, V)` in
**Lemma `finitetomulti`** (`main.tex:312-426`). -/
def finitetomultiPair [Fintype Q₁] [DecidableEq Q₁] [Fintype Q₂] [DecidableEq Q₂]
    (U : UnambigUnion Q₁ A B) (V : UnambigUnion Q₂ A B) :
    MultiSeqTransducer (SyncState Q₁ Q₂ U.components.length V.components.length)
      (SyncAlpha Q₁ Q₂ A U.components.length V.components.length) B ×
    MultiSeqTransducer (SyncState Q₁ Q₂ U.components.length V.components.length)
      (SyncAlpha Q₁ Q₂ A U.components.length V.components.length) B :=
  (⟨List.ofFn (finitetomultiLeftComp U V)⟩, ⟨List.ofFn (finitetomultiRightComp U V)⟩)

/-- Helper tracking the exact reachable set along a word in `rtStepSet`. -/
private theorem mem_rtStepSet_foldl_iff [Fintype Q] (T : RealTimeTransducer Q A B)
    (M : Finset Q) (w : List A) (q : Q) :
    q ∈ w.foldl (rtStepSet T) M ↔
      ∃ p ∈ M, ∃ qs, T.underlying.IsRunFrom p w qs ∧ pathEnd p qs = q := by
  induction w generalizing M with
  | nil =>
    simp only [List.foldl_nil]
    constructor
    · intro hq; exact ⟨q, hq, [], trivial, rfl⟩
    · rintro ⟨p, hp, qs, hr, he⟩
      cases qs with | nil => cases he; exact hp | cons _ _ => exact hr.elim
  | cons a w ih =>
    rw [List.foldl_cons, ih]
    constructor
    · rintro ⟨r, hr, qs, hrun, hend⟩
      simp only [rtStepSet, Finset.mem_filter, Finset.mem_univ, true_and] at hr
      obtain ⟨p, hp, hstep⟩ := hr
      exact ⟨p, hp, r :: qs, ⟨hstep, hrun⟩, hend⟩
    · rintro ⟨p, hp, qs, hrun, hend⟩
      cases qs with
      | nil => exact hrun.elim
      | cons r qs =>
        exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, p, hp, hrun.1⟩, qs, hrun.2, hend⟩

/-- Extract the run and transition output of a single component from a run of `syncProductAuto`. -/
private theorem syncProduct_runFrom_spec [Fintype Q₁] [DecidableEq Q₁] [Fintype Q₂] [DecidableEq Q₂]
    (U : UnambigUnion Q₁ A B) (V : UnambigUnion Q₂ A B)
    (ρ : List (SyncAlpha Q₁ Q₂ A U.components.length V.components.length))
    (st : SyncState Q₁ Q₂ U.components.length V.components.length)
    (hrun : (syncProductAuto U V).runFrom (syncProductAuto U V).start ρ = some st) :
    let w := ρ.map Prod.fst
    (∀ i : Fin U.components.length,
      let Ti := (U.components[i]).completeNonemptyInit
      (st.1 i).2 = w.foldl (rtStepSet Ti) (rtInitSet Ti) ∧
      (∀ (hρ : ρ ≠ []),
        let q₀ := ((ρ.head hρ).2.1 i).1
        let qs := ρ.map fun σ ↦ (σ.2.1 i).2
        Ti.init q₀ = true ∧ Ti.underlying.IsRunFrom q₀ w qs ∧
          (st.1 i).1 = some (pathEnd q₀ qs) ∧
          (finitetomultiLeftComp U V i).runFrom (syncProductAuto U V).start ρ =
            some (st, Ti.runOut q₀ w qs))) ∧
    (∀ j : Fin V.components.length,
      let Sj := (V.components[j]).completeNonemptyInit
      (st.2 j).2 = w.foldl (rtStepSet Sj) (rtInitSet Sj) ∧
      (∀ (hρ : ρ ≠ []),
        let p₀ := ((ρ.head hρ).2.2 j).1
        let ps := ρ.map fun σ ↦ (σ.2.2 j).2
        Sj.init p₀ = true ∧ Sj.underlying.IsRunFrom p₀ w ps ∧
          (st.2 j).1 = some (pathEnd p₀ ps) ∧
          (finitetomultiRightComp U V j).runFrom (syncProductAuto U V).start ρ =
            some (st, Sj.runOut p₀ w ps))) := by
  -- Prove a generalized invariant from any state `st0` with explicit component states
  have hgen : ∀ (ρ : List (SyncAlpha Q₁ Q₂ A U.components.length V.components.length))
      (st0 st1 : SyncState Q₁ Q₂ U.components.length V.components.length),
      (syncProductAuto U V).runFrom st0 ρ = some st1 →
      (∀ i : Fin U.components.length,
        let Ti := (U.components[i]).completeNonemptyInit
        (st1.1 i).2 = (ρ.map Prod.fst).foldl (rtStepSet Ti) (st0.1 i).2 ∧
        (∀ (hρ : ρ ≠ []),
          let q₀ := ((ρ.head hρ).2.1 i).1
          let qs := ρ.map fun σ ↦ (σ.2.1 i).2
          (match (st0.1 i).1 with | none => Ti.init q₀ | some q => decide (q₀ = q)) = true ∧
          Ti.underlying.IsRunFrom q₀ (ρ.map Prod.fst) qs ∧
          (st1.1 i).1 = some (pathEnd q₀ qs) ∧
          (finitetomultiLeftComp U V i).runFrom st0 ρ =
            some (st1, Ti.runOut q₀ (ρ.map Prod.fst) qs))) ∧
      (∀ j : Fin V.components.length,
        let Sj := (V.components[j]).completeNonemptyInit
        (st1.2 j).2 = (ρ.map Prod.fst).foldl (rtStepSet Sj) (st0.2 j).2 ∧
        (∀ (hρ : ρ ≠ []),
          let p₀ := ((ρ.head hρ).2.2 j).1
          let ps := ρ.map fun σ ↦ (σ.2.2 j).2
          (match (st0.2 j).1 with | none => Sj.init p₀ | some p => decide (p₀ = p)) = true ∧
          Sj.underlying.IsRunFrom p₀ (ρ.map Prod.fst) ps ∧
          (st1.2 j).1 = some (pathEnd p₀ ps) ∧
          (finitetomultiRightComp U V j).runFrom st0 ρ =
            some (st1, Sj.runOut p₀ (ρ.map Prod.fst) ps))) := by
    intro ρ
    induction ρ with
    | nil =>
      intro st0 st1 h
      simp only [SeqAutomaton.runFrom_nil, Option.some.injEq] at h; subst h
      exact ⟨fun _ ↦ ⟨rfl, fun h ↦ absurd rfl h⟩, fun _ ↦ ⟨rfl, fun h ↦ absurd rfl h⟩⟩
    | cons σ ρ' ih =>
      intro st0 st1 h
      rw [SeqAutomaton.runFrom_cons] at h
      cases hstep : (syncProductAuto U V).step st0 σ with
      | none => rw [hstep] at h; cases h
      | some st_mid =>
        rw [hstep] at h
        have hst_mid := hstep
        simp only [syncProductAuto] at hst_mid
        split_ifs at hst_mid with hok
        rw [Option.some.injEq] at hst_mid
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
        obtain ⟨ihL, ihR⟩ := ih st_mid st1 h
        refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
        · obtain ⟨hM, hne⟩ := ihL i
          have hok_i := hok.1 i
          have hmid_i : st_mid.1 i =
              (some (σ.2.1 i).2,
                rtStepSet (U.components[i]).completeNonemptyInit (st0.1 i).2 σ.1) := by
            rw [← hst_mid]
          refine ⟨by rw [List.map_cons, List.foldl_cons, hM, hmid_i], fun _ ↦ ?_⟩
          cases ρ' with
          | nil =>
            simp only [SeqAutomaton.runFrom_nil, Option.some.injEq] at h; subst h
            refine ⟨hok_i.1, ⟨hok_i.2, trivial⟩, by rw [hmid_i]; rfl, ?_⟩
            rw [SeqTransducer.runFrom_cons]
            have hsL : (finitetomultiLeftComp U V i).step st0 σ =
                ((syncProductAuto U V).step st0 σ).map fun s ↦
                  (s, (U.components[i]).completeNonemptyInit.out (σ.2.1 i).1 σ.1 (σ.2.1 i).2) :=
              rfl
            rw [hsL, hstep, Option.map_some]; dsimp only
            simp
          | cons σ' ρ'' =>
            obtain ⟨hmatch', hrun', hend', hcomp'⟩ := hne (List.cons_ne_nil _ _)
            rw [hmid_i] at hmatch'
            replace hmatch' : (((σ' :: ρ'').head (List.cons_ne_nil _ _)).2.1 i).1 = (σ.2.1 i).2 :=
              of_decide_eq_true hmatch'
            simp only [List.head_cons] at hmatch' hrun' hend' hcomp'
            refine ⟨hok_i.1, ⟨hok_i.2, by dsimp only; rw [← hmatch']; exact hrun'⟩,
              by simpa [hmatch'] using hend', ?_⟩
            rw [SeqTransducer.runFrom_cons]
            have hsL : (finitetomultiLeftComp U V i).step st0 σ =
                ((syncProductAuto U V).step st0 σ).map fun s ↦
                  (s, (U.components[i]).completeNonemptyInit.out (σ.2.1 i).1 σ.1 (σ.2.1 i).2) :=
              rfl
            rw [hsL, hstep, Option.map_some]; dsimp only
            rw [hcomp', Option.map_some]
            simp only [List.map_cons, List.head_cons, RealTimeTransducer.runOut_cons_cons, hmatch']
        · obtain ⟨hN, hne⟩ := ihR j
          have hok_j := hok.2 j
          have hmid_j : st_mid.2 j =
              (some (σ.2.2 j).2,
                rtStepSet (V.components[j]).completeNonemptyInit (st0.2 j).2 σ.1) := by
            rw [← hst_mid]
          refine ⟨by rw [List.map_cons, List.foldl_cons, hN, hmid_j], fun _ ↦ ?_⟩
          cases ρ' with
          | nil =>
            simp only [SeqAutomaton.runFrom_nil, Option.some.injEq] at h; subst h
            refine ⟨hok_j.1, ⟨hok_j.2, trivial⟩, by rw [hmid_j]; rfl, ?_⟩
            rw [SeqTransducer.runFrom_cons]
            have hsR : (finitetomultiRightComp U V j).step st0 σ =
                ((syncProductAuto U V).step st0 σ).map fun s ↦
                  (s, (V.components[j]).completeNonemptyInit.out (σ.2.2 j).1 σ.1 (σ.2.2 j).2) :=
              rfl
            rw [hsR, hstep, Option.map_some]; dsimp only
            simp
          | cons σ' ρ'' =>
            obtain ⟨hmatch', hrun', hend', hcomp'⟩ := hne (List.cons_ne_nil _ _)
            rw [hmid_j] at hmatch'
            replace hmatch' : (((σ' :: ρ'').head (List.cons_ne_nil _ _)).2.2 j).1 = (σ.2.2 j).2 :=
              of_decide_eq_true hmatch'
            simp only [List.head_cons] at hmatch' hrun' hend' hcomp'
            refine ⟨hok_j.1, ⟨hok_j.2, by dsimp only; rw [← hmatch']; exact hrun'⟩,
              by simpa [hmatch'] using hend', ?_⟩
            rw [SeqTransducer.runFrom_cons]
            have hsR : (finitetomultiRightComp U V j).step st0 σ =
                ((syncProductAuto U V).step st0 σ).map fun s ↦
                  (s, (V.components[j]).completeNonemptyInit.out (σ.2.2 j).1 σ.1 (σ.2.2 j).2) :=
              rfl
            rw [hsR, hstep, Option.map_some]; dsimp only
            rw [hcomp', Option.map_some]
            simp only [List.map_cons, List.head_cons, RealTimeTransducer.runOut_cons_cons, hmatch']
  exact hgen ρ (syncProductAuto U V).start st hrun

/-- Helper: every complete real-time transducer with a nonempty initial set admits a valid run
on every word `w`. -/
private theorem exists_valid_run_of_complete {Q A B : Type*} (T : RealTimeTransducer Q A B)
    (hcomp : T.IsComplete) (q₀ : Q) (w : List A) :
    ∃ qs : List Q, T.underlying.IsRunFrom q₀ w qs := by
  induction w generalizing q₀ with
  | nil => exact ⟨[], trivial⟩
  | cons a w ih =>
    obtain ⟨q₁, hstep⟩ := hcomp q₀ a
    obtain ⟨qs, hrun⟩ := ih q₁
    exact ⟨q₁ :: qs, hstep, hrun⟩

/-- Zip a word `w` and component runs `(q₀, qs)_i`, `(p₀, ps)_j` into a synchronous run word `ρ`. -/
private def zipSyncWord {m n : ℕ} :
    (w : List A) → (Fin m → Option Q₁) → (Fin m → List (Option Q₁)) →
    (Fin n → Option Q₂) → (Fin n → List (Option Q₂)) →
    List (SyncAlpha Q₁ Q₂ A m n)
  | [], _, _, _, _ => []
  | a :: w, q0, qs, p0, ps =>
    let q1 : Fin m → Option Q₁ := fun i ↦ (qs i).headD (q0 i)
    let p1 : Fin n → Option Q₂ := fun j ↦ (ps j).headD (p0 j)
    (a, fun i ↦ (q0 i, q1 i), fun j ↦ (p0 j, p1 j)) ::
      zipSyncWord w q1 (fun i ↦ (qs i).tail) p1 (fun j ↦ (ps j).tail)

private theorem zipSyncWord_map_fst {m n : ℕ} (w : List A)
    (q0 : Fin m → Option Q₁) (qs : Fin m → List (Option Q₁))
    (p0 : Fin n → Option Q₂) (ps : Fin n → List (Option Q₂)) :
    (zipSyncWord w q0 qs p0 ps).map Prod.fst = w := by
  induction w generalizing q0 qs p0 ps with
  | nil => rfl
  | cons a w ih => simp only [zipSyncWord, List.map_cons, ih]

private theorem syncProduct_runFrom_zipSyncWord [Fintype Q₁] [DecidableEq Q₁]
    [Fintype Q₂] [DecidableEq Q₂]
    (U : UnambigUnion Q₁ A B) (V : UnambigUnion Q₂ A B) (w : List A)
    (q0 : Fin U.components.length → Option Q₁) (qs : Fin U.components.length → List (Option Q₁))
    (p0 : Fin V.components.length → Option Q₂) (ps : Fin V.components.length → List (Option Q₂))
    (hq_init : ∀ i : Fin U.components.length,
      (U.components[i]).completeNonemptyInit.init (q0 i) = true)
    (hq_run : ∀ i : Fin U.components.length,
      (U.components[i]).completeNonemptyInit.underlying.IsRunFrom (q0 i) w (qs i))
    (hp_init : ∀ j : Fin V.components.length,
      (V.components[j]).completeNonemptyInit.init (p0 j) = true)
    (hp_run : ∀ j : Fin V.components.length,
      (V.components[j]).completeNonemptyInit.underlying.IsRunFrom (p0 j) w (ps j)) :
    ∃ st : SyncState Q₁ Q₂ U.components.length V.components.length,
      (syncProductAuto U V).runFrom (syncProductAuto U V).start (zipSyncWord w q0 qs p0 ps) =
        some st ∧
      (w ≠ [] →
        (∀ i, (st.1 i).1 = some (pathEnd (q0 i) (qs i))) ∧
        (∀ j, (st.2 j).1 = some (pathEnd (p0 j) (ps j)))) := by
  -- Generalize from arbitrary `st0` matching `q0, p0`
  have hgen : ∀ (w : List A)
      (st0 : SyncState Q₁ Q₂ U.components.length V.components.length)
      (q0 : Fin U.components.length → Option Q₁) (qs : Fin U.components.length → List (Option Q₁))
      (p0 : Fin V.components.length → Option Q₂) (ps : Fin V.components.length → List (Option Q₂)),
      (∀ i : Fin U.components.length, (match (st0.1 i).1 with
        | none => (U.components[i]).completeNonemptyInit.init (q0 i)
        | some q => decide (q0 i = q)) = true) →
      (∀ i : Fin U.components.length,
        (U.components[i]).completeNonemptyInit.underlying.IsRunFrom (q0 i) w (qs i)) →
      (∀ j : Fin V.components.length, (match (st0.2 j).1 with
        | none => (V.components[j]).completeNonemptyInit.init (p0 j)
        | some p => decide (p0 j = p)) = true) →
      (∀ j : Fin V.components.length,
        (V.components[j]).completeNonemptyInit.underlying.IsRunFrom (p0 j) w (ps j)) →
      ∃ st1,
        (syncProductAuto U V).runFrom st0 (zipSyncWord w q0 qs p0 ps) = some st1 ∧
        (w ≠ [] →
          (∀ i, (st1.1 i).1 = some (pathEnd (q0 i) (qs i))) ∧
          (∀ j, (st1.2 j).1 = some (pathEnd (p0 j) (ps j)))) := by
    intro w
    induction w with
    | nil =>
      intro st0 q0 qs p0 ps _ _ _ _
      exact ⟨st0, rfl, fun h ↦ absurd rfl h⟩
    | cons a w ih =>
      intro st0 q0 qs p0 ps hq0 hqr hp0 hpr
      let q1 : Fin U.components.length → Option Q₁ := fun i ↦ (qs i).headD (q0 i)
      let p1 : Fin V.components.length → Option Q₂ := fun j ↦ (ps j).headD (p0 j)
      have hqs_cons : ∀ i, qs i = q1 i :: (qs i).tail := fun i ↦ by
        have h := hqr i
        cases hq : qs i with
        | nil => rw [hq] at h; exact h.elim
        | cons r rs => simp [q1, hq]
      have hps_cons : ∀ j, ps j = p1 j :: (ps j).tail := fun j ↦ by
        have h := hpr j
        cases hp : ps j with
        | nil => rw [hp] at h; exact h.elim
        | cons r rs => simp [p1, hp]
      have hq_step : ∀ i : Fin U.components.length,
          (U.components[i]).completeNonemptyInit.step (q0 i) a (q1 i) = true ∧
          (U.components[i]).completeNonemptyInit.underlying.IsRunFrom (q1 i) w (qs i).tail := by
        intro i
        have h := hqr i
        rw [hqs_cons i] at h
        exact h
      have hp_step : ∀ j : Fin V.components.length,
          (V.components[j]).completeNonemptyInit.step (p0 j) a (p1 j) = true ∧
          (V.components[j]).completeNonemptyInit.underlying.IsRunFrom (p1 j) w (ps j).tail := by
        intro j
        have h := hpr j
        rw [hps_cons j] at h
        exact h
      let σ : SyncAlpha Q₁ Q₂ A U.components.length V.components.length :=
        (a, fun i ↦ (q0 i, q1 i), fun j ↦ (p0 j, p1 j))
      let st_mid : SyncState Q₁ Q₂ U.components.length V.components.length :=
        (fun i ↦ (some (q1 i), rtStepSet (U.components[i]).completeNonemptyInit (st0.1 i).2 a),
         fun j ↦ (some (p1 j), rtStepSet (V.components[j]).completeNonemptyInit (st0.2 j).2 a))
      have hstep : (syncProductAuto U V).step st0 σ = some st_mid := by
        simp only [syncProductAuto, σ, st_mid]
        split_ifs with hok
        · rfl
        · exfalso; apply hok
          rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
          exact ⟨fun i ↦ ⟨hq0 i, (hq_step i).1⟩, fun j ↦ ⟨hp0 j, (hp_step j).1⟩⟩
      obtain ⟨st1, hrun1, hend1⟩ := ih st_mid q1 (fun i ↦ (qs i).tail) p1 (fun j ↦ (ps j).tail)
        (fun i ↦ by simp [st_mid]) (fun i ↦ (hq_step i).2)
        (fun j ↦ by simp [st_mid]) (fun j ↦ (hp_step j).2)
      refine ⟨st1, ?_, fun _ ↦ ?_⟩
      · rw [zipSyncWord, SeqAutomaton.runFrom_cons]
        have hstep' : (syncProductAuto U V).step st0
            (a, fun i ↦ (q0 i, (qs i).headD (q0 i)),
              fun j ↦ (p0 j, (ps j).headD (p0 j))) = some st_mid := hstep
        dsimp only
        rw [hstep']
        exact hrun1
      · cases w with
        | nil =>
          simp only [zipSyncWord, SeqAutomaton.runFrom_nil, Option.some.injEq] at hrun1
          subst hrun1
          refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
          · have htail : (qs i).tail = [] := by
              have hr := (hq_step i).2
              cases ht : (qs i).tail with | nil => rfl | cons _ _ => rw [ht] at hr; exact hr.elim
            rw [hqs_cons i, htail]; rfl
          · have htail : (ps j).tail = [] := by
              have hr := (hp_step j).2
              cases ht : (ps j).tail with | nil => rfl | cons _ _ => rw [ht] at hr; exact hr.elim
            rw [hps_cons j, htail]; rfl
        | cons b w' =>
          obtain ⟨hL, hR⟩ := hend1 (List.cons_ne_nil _ _)
          refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
          · rw [hqs_cons i, pathEnd_cons]; exact hL i
          · rw [hps_cons j, pathEnd_cons]; exact hR j
  exact hgen w (syncProductAuto U V).start q0 qs p0 ps hq_init hq_run hp_init hp_run

private theorem finitetomultiLeftComp_underlying_runFrom [Fintype Q₁] [DecidableEq Q₁]
    [Fintype Q₂] [DecidableEq Q₂] (U : UnambigUnion Q₁ A B) (V : UnambigUnion Q₂ A B)
    (i : Fin U.components.length)
    (s0 : SyncState Q₁ Q₂ U.components.length V.components.length)
    (r : List (SyncAlpha Q₁ Q₂ A U.components.length V.components.length)) :
    (finitetomultiLeftComp U V i).underlying.runFrom s0 r = (syncProductAuto U V).runFrom s0 r := by
  induction r generalizing s0 with
  | nil => rfl
  | cons σ r ih =>
    rw [SeqAutomaton.runFrom_cons, SeqAutomaton.runFrom_cons]
    have hs : (finitetomultiLeftComp U V i).underlying.step s0 σ =
        (syncProductAuto U V).step s0 σ := by
      simp only [SeqTransducer.underlying_step, finitetomultiLeftComp]
      cases (syncProductAuto U V).step s0 σ <;> rfl
    rw [hs]; cases (syncProductAuto U V).step s0 σ with | none => rfl | some s1 => exact ih s1

private theorem finitetomultiRightComp_underlying_runFrom [Fintype Q₁] [DecidableEq Q₁]
    [Fintype Q₂] [DecidableEq Q₂] (U : UnambigUnion Q₁ A B) (V : UnambigUnion Q₂ A B)
    (j : Fin V.components.length)
    (s0 : SyncState Q₁ Q₂ U.components.length V.components.length)
    (r : List (SyncAlpha Q₁ Q₂ A U.components.length V.components.length)) :
    (finitetomultiRightComp U V j).underlying.runFrom s0 r =
      (syncProductAuto U V).runFrom s0 r := by
  induction r generalizing s0 with
  | nil => rfl
  | cons σ r ih =>
    rw [SeqAutomaton.runFrom_cons, SeqAutomaton.runFrom_cons]
    have hs : (finitetomultiRightComp U V j).underlying.step s0 σ =
        (syncProductAuto U V).step s0 σ := by
      simp only [SeqTransducer.underlying_step, finitetomultiRightComp]
      cases (syncProductAuto U V).step s0 σ <;> rfl
    rw [hs]
    cases (syncProductAuto U V).step s0 σ with | none => rfl | some s1 => exact ih s1

private theorem empty_comp_rel_iff [Fintype Q] (T : RealTimeTransducer Q A B)
    (hT : T.IsUnambiguous) (v : List B) :
    (if compAccept T (none, rtInitSet T) = true then
      some (finsetUniqueEval (Finset.univ.filter fun q ↦ T.init q = true ∧ T.accept q = true)
        [] T.finalOut) else none) = some v ↔ ([], v) ∈ T.rel := by
  have hsing : ∀ q₀, T.init q₀ = true → T.accept q₀ = true →
      (Finset.univ.filter fun q ↦ T.init q = true ∧ T.accept q = true) = {q₀} := by
    intro q₀ hi ha
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun ⟨hi', ha'⟩ ↦ (hT [] q [] q₀ [] ⟨hi', trivial, ha'⟩ ⟨hi, trivial, ha⟩).1,
      fun h ↦ h ▸ ⟨hi, ha⟩⟩
  constructor
  · intro hv
    split_ifs at hv with hca
    rw [Option.some.injEq] at hv; subst hv
    simp only [compAccept, decide_eq_true_eq] at hca
    obtain ⟨q₀, hq₀M, hq₀a⟩ := hca
    simp only [rtInitSet, Finset.mem_filter, Finset.mem_univ, true_and] at hq₀M
    rw [hsing q₀ hq₀M hq₀a, finsetUniqueEval_singleton]
    exact ⟨q₀, [], ⟨hq₀M, trivial, hq₀a⟩, rfl⟩
  · rintro ⟨q₀, qs, ⟨hi, hr, ha⟩, hv⟩
    cases qs with
    | cons _ _ => exact hr.elim
    | nil =>
      have hca : compAccept T (none, rtInitSet T) = true := by
        simp only [compAccept, decide_eq_true_eq]
        exact ⟨q₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, ha⟩
      simp only [hca, ↓reduceIte, Option.some.injEq]
      rw [hsing q₀ hi ha, finsetUniqueEval_singleton]
      exact hv.symm

/-- Exact image preservation on any accepting synchronous run `ρ ∈ (syncProductAuto U V).lang`. -/
private theorem finitetomulti_images_eq [Fintype Q₁] [DecidableEq Q₁] [Fintype Q₂] [DecidableEq Q₂]
    (U : UnambigUnion Q₁ A B) (V : UnambigUnion Q₂ A B)
    (ρ : List (SyncAlpha Q₁ Q₂ A U.components.length V.components.length))
    (hρ : ρ ∈ (syncProductAuto U V).lang) :
    let P := finitetomultiPair U V
    let w := ρ.map Prod.fst
    w ∈ relDom U.rel ∧ w ∈ relDom V.rel ∧
      relImage P.1.rel ρ = relImage U.rel w ∧
      relImage P.2.rel ρ = relImage V.rel w := by
  obtain ⟨st, hrun, hacc⟩ := hρ
  have hsync : syncAccept U V st = true := hacc
  have hacc_parts := hsync
  simp only [syncAccept, Bool.and_eq_true, decide_eq_true_eq] at hacc_parts
  obtain ⟨⟨⟨hExL, hExR⟩, hAllL⟩, hAllR⟩ := hacc_parts
  obtain ⟨hSpecL, hSpecR⟩ := syncProduct_runFrom_spec U V ρ st hrun
  -- Component-wise image equality on left
  have hCompL : ∀ (i : Fin U.components.length) (v : List B),
      (ρ, v) ∈ (finitetomultiLeftComp U V i).rel ↔ (ρ.map Prod.fst, v) ∈ (U.components[i]).rel := by
    intro i v
    let Ti := (U.components[i]).completeNonemptyInit
    have hTi_unamb : Ti.IsUnambiguous :=
      completeNonemptyInit_isUnambiguous (U.unambig U.components[i] (List.getElem_mem i.2))
    rw [← completeNonemptyInit_rel U.components[i]]
    obtain ⟨hM, hne⟩ := hSpecL i
    cases ρ with
    | nil =>
      simp only [SeqAutomaton.runFrom_nil, Option.some.injEq] at hrun; subst hrun
      simp only [List.map_nil, SeqTransducer.mem_rel_iff, SeqTransducer.eval_nil,
        finitetomultiLeftComp, hsync, Bool.true_and]
      exact empty_comp_rel_iff Ti hTi_unamb v
    | cons σ ρ' =>
      obtain ⟨hq₀i, hqrun, hst1, hcomp_run⟩ := hne (List.cons_ne_nil _ _)
      simp only [List.head_cons] at hq₀i hqrun hst1 hcomp_run
      let q₀ := (σ.2.1 i).1
      let qs := (σ :: ρ').map fun x ↦ (x.2.1 i).2
      change (finitetomultiLeftComp U V i).eval (σ :: ρ') = some v ↔ _
      have hcomp_run' : (finitetomultiLeftComp U V i).runFrom (finitetomultiLeftComp U V i).start
          (σ :: ρ') = some (st, Ti.runOut q₀ ((σ :: ρ').map Prod.fst) qs) := hcomp_run
      rw [(finitetomultiLeftComp U V i).eval_of_runFrom_some hcomp_run']
      have haccL : (finitetomultiLeftComp U V i).accept st = Ti.accept (pathEnd q₀ qs) := by
        simp only [finitetomultiLeftComp, hsync, Bool.true_and, compAccept, hst1]
        rfl
      have hfinL : (finitetomultiLeftComp U V i).finalOut st = Ti.finalOut (pathEnd q₀ qs) := by
        simp only [finitetomultiLeftComp, hst1]
        rfl
      rw [haccL, hfinL]
      constructor
      · intro hv
        split_ifs at hv with ha
        rw [Option.some.injEq] at hv; subst hv
        exact ⟨q₀, qs, ⟨hq₀i, hqrun, ha⟩, rfl⟩
      · rintro ⟨p₀, ps, ⟨hp₀i, hprun, hpa⟩, hv⟩
        have hrend : pathEnd p₀ ps ∈ (st.1 i).2 := by
          rw [hM, mem_rtStepSet_foldl_iff]
          exact ⟨p₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₀i⟩, ps, hprun, rfl⟩
        have hca : Ti.accept (pathEnd q₀ qs) = true := by
          have := hAllL i ⟨pathEnd p₀ ps, hrend, hpa⟩
          simp only [compAccept, hst1] at this
          exact this
        obtain ⟨rfl, rfl⟩ := hTi_unamb ((σ :: ρ').map Prod.fst) q₀ qs p₀ ps
          ⟨hq₀i, hqrun, hca⟩ ⟨hp₀i, hprun, hpa⟩
        simp only [hca, ↓reduceIte, Option.some.injEq]
        exact hv.symm
  -- Component-wise image equality on right (symmetric)
  have hCompR : ∀ (j : Fin V.components.length) (v : List B),
      (ρ, v) ∈ (finitetomultiRightComp U V j).rel ↔
        (ρ.map Prod.fst, v) ∈ (V.components[j]).rel := by
    intro j v
    let Sj := (V.components[j]).completeNonemptyInit
    have hSj_unamb : Sj.IsUnambiguous :=
      completeNonemptyInit_isUnambiguous (V.unambig V.components[j] (List.getElem_mem j.2))
    rw [← completeNonemptyInit_rel V.components[j]]
    obtain ⟨hN, hne⟩ := hSpecR j
    cases ρ with
    | nil =>
      simp only [SeqAutomaton.runFrom_nil, Option.some.injEq] at hrun; subst hrun
      simp only [List.map_nil, SeqTransducer.mem_rel_iff, SeqTransducer.eval_nil,
        finitetomultiRightComp, hsync, Bool.true_and]
      exact empty_comp_rel_iff Sj hSj_unamb v
    | cons σ ρ' =>
      obtain ⟨hp₀i, hprun, hst2, hcomp_run⟩ := hne (List.cons_ne_nil _ _)
      simp only [List.head_cons] at hp₀i hprun hst2 hcomp_run
      let p₀ := (σ.2.2 j).1
      let ps := (σ :: ρ').map fun x ↦ (x.2.2 j).2
      change (finitetomultiRightComp U V j).eval (σ :: ρ') = some v ↔ _
      have hcomp_run' : (finitetomultiRightComp U V j).runFrom (finitetomultiRightComp U V j).start
          (σ :: ρ') = some (st, Sj.runOut p₀ ((σ :: ρ').map Prod.fst) ps) := hcomp_run
      rw [(finitetomultiRightComp U V j).eval_of_runFrom_some hcomp_run']
      have haccR : (finitetomultiRightComp U V j).accept st = Sj.accept (pathEnd p₀ ps) := by
        simp only [finitetomultiRightComp, hsync, Bool.true_and, compAccept, hst2]
        rfl
      have hfinR : (finitetomultiRightComp U V j).finalOut st = Sj.finalOut (pathEnd p₀ ps) := by
        simp only [finitetomultiRightComp, hst2]
        rfl
      rw [haccR, hfinR]
      constructor
      · intro hv
        split_ifs at hv with ha
        rw [Option.some.injEq] at hv; subst hv
        exact ⟨p₀, ps, ⟨hp₀i, hprun, ha⟩, rfl⟩
      · rintro ⟨r₀, rs, ⟨hr₀i, hrrun, hra⟩, hv⟩
        have hrend : pathEnd r₀ rs ∈ (st.2 j).2 := by
          rw [hN, mem_rtStepSet_foldl_iff]
          exact ⟨r₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr₀i⟩, rs, hrrun, rfl⟩
        have hca : Sj.accept (pathEnd p₀ ps) = true := by
          have := hAllR j ⟨pathEnd r₀ rs, hrend, hra⟩
          simp only [compAccept, hst2] at this
          exact this
        obtain ⟨rfl, rfl⟩ := hSj_unamb ((σ :: ρ').map Prod.fst) p₀ ps r₀ rs
          ⟨hp₀i, hprun, hca⟩ ⟨hr₀i, hrrun, hra⟩
        simp only [hca, ↓reduceIte, Option.some.injEq]
        exact hv.symm
  have himgL : relImage (finitetomultiPair U V).1.rel ρ = relImage U.rel (ρ.map Prod.fst) := by
    ext v
    simp only [mem_relImage_iff, MultiSeqTransducer.mem_rel_iff, UnambigUnion.mem_rel_iff,
      finitetomultiPair, List.mem_ofFn]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, hvi⟩
      exact ⟨U.components[i], List.getElem_mem i.2, (hCompL i v).mp hvi⟩
    · rintro ⟨C, hCm, hCv⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hCm
      exact ⟨finitetomultiLeftComp U V ⟨i, hi⟩, ⟨⟨i, hi⟩, rfl⟩, (hCompL ⟨i, hi⟩ v).mpr hCv⟩
  have himgR : relImage (finitetomultiPair U V).2.rel ρ = relImage V.rel (ρ.map Prod.fst) := by
    ext v
    simp only [mem_relImage_iff, MultiSeqTransducer.mem_rel_iff, UnambigUnion.mem_rel_iff,
      finitetomultiPair, List.mem_ofFn]
    constructor
    · rintro ⟨_, ⟨j, rfl⟩, hvj⟩
      exact ⟨V.components[j], List.getElem_mem j.2, (hCompR j v).mp hvj⟩
    · rintro ⟨C, hCm, hCv⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hCm
      exact ⟨finitetomultiRightComp U V ⟨j, hj⟩, ⟨⟨j, hj⟩, rfl⟩, (hCompR ⟨j, hj⟩ v).mpr hCv⟩
  -- Deduce `w ∈ relDom U.rel` and `w ∈ relDom V.rel` from `hExL, hExR`
  have hwU : ρ.map Prod.fst ∈ relDom U.rel := by
    obtain ⟨i, hi⟩ := hExL
    have hmem : ρ ∈ (finitetomultiLeftComp U V i).underlying.lang :=
      ⟨st, (finitetomultiLeftComp_underlying_runFrom U V i _ _).trans hrun, by
        simp only [SeqTransducer.underlying_accept, finitetomultiLeftComp, hsync, Bool.true_and]
        exact hi⟩
    have hvL : ρ ∈ relDom (finitetomultiLeftComp U V i).rel :=
      (finitetomultiLeftComp U V i).dom_eq_underlying_lang.symm ▸ hmem
    obtain ⟨v, hv⟩ := hvL
    exact ⟨v, U.components[i], List.getElem_mem i.2, (hCompL i v).mp hv⟩
  have hwV : ρ.map Prod.fst ∈ relDom V.rel := by
    obtain ⟨j, hj⟩ := hExR
    have hmem : ρ ∈ (finitetomultiRightComp U V j).underlying.lang :=
      ⟨st, (finitetomultiRightComp_underlying_runFrom U V j _ _).trans hrun, by
        simp only [SeqTransducer.underlying_accept, finitetomultiRightComp, hsync, Bool.true_and]
        exact hj⟩
    have hvR : ρ ∈ relDom (finitetomultiRightComp U V j).rel :=
      (finitetomultiRightComp U V j).dom_eq_underlying_lang.symm ▸ hmem
    obtain ⟨v, hv⟩ := hvR
    exact ⟨v, V.components[j], List.getElem_mem j.2, (hCompR j v).mp hv⟩
  exact ⟨hwU, hwV, himgL, himgR⟩

/-- **Lemma `finitetomulti` (domain equality, `main.tex:312-314`)**: both constructed
multi-sequential transducers `T'` and `S'` have domain equal to `(syncProductAuto U V).lang`. -/
theorem finitetomulti_dom_eq [Fintype Q₁] [DecidableEq Q₁] [Fintype Q₂] [DecidableEq Q₂]
    (U : UnambigUnion Q₁ A B) (V : UnambigUnion Q₂ A B) :
    relDom (finitetomultiPair U V).1.rel = (syncProductAuto U V).lang ∧
    relDom (finitetomultiPair U V).2.rel = (syncProductAuto U V).lang := by
  constructor <;> ext ρ
  · constructor
    · rintro ⟨v, C, hCm, hCv⟩
      rw [finitetomultiPair, List.mem_ofFn] at hCm
      obtain ⟨i, rfl⟩ := hCm
      have hmem : ρ ∈ (finitetomultiLeftComp U V i).underlying.lang :=
        (finitetomultiLeftComp U V i).dom_eq_underlying_lang ▸ ⟨v, hCv⟩
      obtain ⟨st, hr, ha⟩ := hmem
      simp only [SeqTransducer.underlying_start, SeqTransducer.underlying_accept,
        finitetomultiLeftComp, Bool.and_eq_true] at hr ha
      exact ⟨st, (finitetomultiLeftComp_underlying_runFrom U V i _ _).symm.trans hr, ha.1⟩
    · rintro ⟨st, hr, ha⟩
      have hsync : syncAccept U V st = true := ha
      have hacc := hsync
      simp only [syncAccept, Bool.and_eq_true, decide_eq_true_eq] at hacc
      obtain ⟨i, hi⟩ := hacc.1.1.1
      have hmem : ρ ∈ (finitetomultiLeftComp U V i).underlying.lang :=
        ⟨st, (finitetomultiLeftComp_underlying_runFrom U V i _ _).trans hr, by
          simp only [SeqTransducer.underlying_accept, finitetomultiLeftComp, hsync, Bool.true_and]
          exact hi⟩
      obtain ⟨v, hv⟩ := (finitetomultiLeftComp U V i).dom_eq_underlying_lang.symm ▸ hmem
      exact ⟨v, finitetomultiLeftComp U V i, by simp [finitetomultiPair], hv⟩
  · constructor
    · rintro ⟨v, C, hCm, hCv⟩
      rw [finitetomultiPair, List.mem_ofFn] at hCm
      obtain ⟨j, rfl⟩ := hCm
      have hmem : ρ ∈ (finitetomultiRightComp U V j).underlying.lang :=
        (finitetomultiRightComp U V j).dom_eq_underlying_lang ▸ ⟨v, hCv⟩
      obtain ⟨st, hr, ha⟩ := hmem
      simp only [SeqTransducer.underlying_start, SeqTransducer.underlying_accept,
        finitetomultiRightComp, Bool.and_eq_true] at hr ha
      exact ⟨st, (finitetomultiRightComp_underlying_runFrom U V j _ _).symm.trans hr, ha.1⟩
    · rintro ⟨st, hr, ha⟩
      have hsync : syncAccept U V st = true := ha
      have hacc := hsync
      simp only [syncAccept, Bool.and_eq_true, decide_eq_true_eq] at hacc
      obtain ⟨j, hj⟩ := hacc.1.1.2
      have hmem : ρ ∈ (finitetomultiRightComp U V j).underlying.lang :=
        ⟨st, (finitetomultiRightComp_underlying_runFrom U V j _ _).trans hr, by
          simp only [SeqTransducer.underlying_accept, finitetomultiRightComp, hsync, Bool.true_and]
          exact hj⟩
      obtain ⟨v, hv⟩ := (finitetomultiRightComp U V j).dom_eq_underlying_lang.symm ▸ hmem
      exact ⟨v, finitetomultiRightComp U V j, by simp [finitetomultiPair], hv⟩

/-- Backward lifting: every word `w ∈ relDom U.rel = relDom V.rel` lifts to some synchronous run
`ρ ∈ (syncProductAuto U V).lang` projecting to `w`. -/
private theorem finitetomulti_exists_sync_word [Fintype Q₁] [DecidableEq Q₁]
    [Fintype Q₂] [DecidableEq Q₂]
    (U : UnambigUnion Q₁ A B) (V : UnambigUnion Q₂ A B)
    (hdom : relDom U.rel = relDom V.rel) {w : List A} (hw : w ∈ relDom U.rel) :
    ∃ ρ ∈ (syncProductAuto U V).lang, ρ.map Prod.fst = w := by
  classical
  have hwV : w ∈ relDom V.rel := hdom ▸ hw
  cases w with
  | nil =>
    refine ⟨[], ⟨(syncProductAuto U V).start, rfl, ?_⟩, rfl⟩
    simp only [syncProductAuto, syncAccept, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨?_, ?_⟩, fun i ⟨r, hr, hra⟩ ↦ ?_⟩, fun j ⟨r, hr, hra⟩ ↦ ?_⟩
    · obtain ⟨v, C, hCm, hv⟩ := hw
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hCm
      rw [← completeNonemptyInit_rel U.components[i]] at hv
      obtain ⟨q₀, qs, ⟨hq₀i, hqr, hqa⟩, _⟩ := hv
      cases qs with | cons _ _ => exact hqr.elim | nil =>
      exact ⟨⟨i, hi⟩, by
        simp only [compAccept, decide_eq_true_eq]
        exact ⟨q₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq₀i⟩, hqa⟩⟩
    · obtain ⟨v, C, hCm, hv⟩ := hwV
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hCm
      rw [← completeNonemptyInit_rel V.components[j]] at hv
      obtain ⟨p₀, ps, ⟨hp₀i, hpr, hpa⟩, _⟩ := hv
      cases ps with | cons _ _ => exact hpr.elim | nil =>
      exact ⟨⟨j, hj⟩, by
        simp only [compAccept, decide_eq_true_eq]
        exact ⟨p₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₀i⟩, hpa⟩⟩
    · simp only [compAccept, decide_eq_true_eq]; exact ⟨r, hr, hra⟩
    · simp only [compAccept, decide_eq_true_eq]; exact ⟨r, hr, hra⟩
  | cons a w' =>
    let w := a :: w'
    -- Choose an accepting run on `w` for each component that accepts `w`, else any valid run
    have hrunL : ∀ i : Fin U.components.length,
        ∃ (q₀ : Option Q₁) (qs : List (Option Q₁)),
          (U.components[i]).completeNonemptyInit.init q₀ = true ∧
          (U.components[i]).completeNonemptyInit.underlying.IsRunFrom q₀ w qs ∧
          (w ∈ relDom (U.components[i]).completeNonemptyInit.rel →
            (U.components[i]).completeNonemptyInit.accept (pathEnd q₀ qs) = true) := by
      intro i
      let Ti := (U.components[i]).completeNonemptyInit
      by_cases hacc : w ∈ relDom Ti.rel
      · obtain ⟨v, q₀, qs, ⟨hi, hr, ha⟩, _⟩ := hacc
        exact ⟨q₀, qs, hi, hr, fun _ ↦ ha⟩
      · obtain ⟨q₀, hq₀⟩ := completeNonemptyInit_init_nonempty U.components[i]
        obtain ⟨qs, hqs⟩ := exists_valid_run_of_complete Ti
          (completeNonemptyInit_isComplete U.components[i]) q₀ w
        exact ⟨q₀, qs, hq₀, hqs, fun h ↦ absurd h hacc⟩
    have hrunR : ∀ j : Fin V.components.length,
        ∃ (p₀ : Option Q₂) (ps : List (Option Q₂)),
          (V.components[j]).completeNonemptyInit.init p₀ = true ∧
          (V.components[j]).completeNonemptyInit.underlying.IsRunFrom p₀ w ps ∧
          (w ∈ relDom (V.components[j]).completeNonemptyInit.rel →
            (V.components[j]).completeNonemptyInit.accept (pathEnd p₀ ps) = true) := by
      intro j
      let Sj := (V.components[j]).completeNonemptyInit
      by_cases hacc : w ∈ relDom Sj.rel
      · obtain ⟨v, p₀, ps, ⟨hi, hr, ha⟩, _⟩ := hacc
        exact ⟨p₀, ps, hi, hr, fun _ ↦ ha⟩
      · obtain ⟨p₀, hp₀⟩ := completeNonemptyInit_init_nonempty V.components[j]
        obtain ⟨ps, hps⟩ := exists_valid_run_of_complete Sj
          (completeNonemptyInit_isComplete V.components[j]) p₀ w
        exact ⟨p₀, ps, hp₀, hps, fun h ↦ absurd h hacc⟩
    let q0 (i : Fin U.components.length) := (hrunL i).choose
    let qs (i : Fin U.components.length) := (hrunL i).choose_spec.choose
    let p0 (j : Fin V.components.length) := (hrunR j).choose
    let ps (j : Fin V.components.length) := (hrunR j).choose_spec.choose
    have hq_spec : ∀ i : Fin U.components.length,
        (U.components[i]).completeNonemptyInit.init (q0 i) = true ∧
        (U.components[i]).completeNonemptyInit.underlying.IsRunFrom (q0 i) w (qs i) ∧
        (w ∈ relDom (U.components[i]).completeNonemptyInit.rel →
          (U.components[i]).completeNonemptyInit.accept (pathEnd (q0 i) (qs i)) = true) :=
      fun i ↦ (hrunL i).choose_spec.choose_spec
    have hp_spec : ∀ j : Fin V.components.length,
        (V.components[j]).completeNonemptyInit.init (p0 j) = true ∧
        (V.components[j]).completeNonemptyInit.underlying.IsRunFrom (p0 j) w (ps j) ∧
        (w ∈ relDom (V.components[j]).completeNonemptyInit.rel →
          (V.components[j]).completeNonemptyInit.accept (pathEnd (p0 j) (ps j)) = true) :=
      fun j ↦ (hrunR j).choose_spec.choose_spec
    let ρ := zipSyncWord w q0 qs p0 ps
    obtain ⟨st, hrun, hend⟩ := syncProduct_runFrom_zipSyncWord U V w q0 qs p0 ps
      (fun i ↦ (hq_spec i).1) (fun i ↦ (hq_spec i).2.1)
      (fun j ↦ (hp_spec j).1) (fun j ↦ (hp_spec j).2.1)
    obtain ⟨hendL, hendR⟩ := hend (List.cons_ne_nil _ _)
    obtain ⟨hSpecL, hSpecR⟩ := syncProduct_runFrom_spec U V ρ st hrun
    have hmap : ρ.map Prod.fst = w := zipSyncWord_map_fst w q0 qs p0 ps
    refine ⟨ρ, ⟨st, hrun, ?_⟩, hmap⟩
    simp only [syncProductAuto, syncAccept, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨?_, ?_⟩, fun i ⟨r, hr, hra⟩ ↦ ?_⟩, fun j ⟨r, hr, hra⟩ ↦ ?_⟩
    · obtain ⟨v, C, hCm, hv⟩ := hw
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hCm
      have hw_i : w ∈ relDom (U.components[i]).completeNonemptyInit.rel := by
        rw [completeNonemptyInit_rel]; exact ⟨v, hv⟩
      refine ⟨⟨i, hi⟩, ?_⟩
      simp only [compAccept, hendL ⟨i, hi⟩]
      exact (hq_spec ⟨i, hi⟩).2.2 hw_i
    · obtain ⟨v, C, hCm, hv⟩ := hwV
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hCm
      have hw_j : w ∈ relDom (V.components[j]).completeNonemptyInit.rel := by
        rw [completeNonemptyInit_rel]; exact ⟨v, hv⟩
      refine ⟨⟨j, hj⟩, ?_⟩
      simp only [compAccept, hendR ⟨j, hj⟩]
      exact (hp_spec ⟨j, hj⟩).2.2 hw_j
    · rw [(hSpecL i).1, hmap, mem_rtStepSet_foldl_iff] at hr
      obtain ⟨r₀, hr₀, rs, hrrun, rfl⟩ := hr
      simp only [rtInitSet, Finset.mem_filter, Finset.mem_univ, true_and] at hr₀
      have hw_i : w ∈ relDom (U.components[i]).completeNonemptyInit.rel :=
        ⟨(U.components[i]).completeNonemptyInit.acceptingOutput r₀ w rs,
          r₀, rs, ⟨hr₀, hrrun, hra⟩, rfl⟩
      simp only [compAccept, hendL i]
      exact (hq_spec i).2.2 hw_i
    · rw [(hSpecR j).1, hmap, mem_rtStepSet_foldl_iff] at hr
      obtain ⟨r₀, hr₀, rs, hrrun, rfl⟩ := hr
      simp only [rtInitSet, Finset.mem_filter, Finset.mem_univ, true_and] at hr₀
      have hw_j : w ∈ relDom (V.components[j]).completeNonemptyInit.rel :=
        ⟨(V.components[j]).completeNonemptyInit.acceptingOutput r₀ w rs,
          r₀, rs, ⟨hr₀, hrrun, hra⟩, rfl⟩
      simp only [compAccept, hendR j]
      exact (hp_spec j).2.2 hw_j

/-- **Lemma `finitetomulti` (`main.tex:312-314`)**: given two finite-valued transducers `U` and `V`
(as `UnambigUnion`) with `dom(U) = dom(V)`, the effectively constructible multi-sequential
transducers `(T', S') = finitetomultiPair U V` satisfy `dom(T') = dom(S')` and
`d(U, V) = d(T', S')` for every metric `d` in Table 1 (`d ∈ {lcs, lev, dl}`, and indeed any
word distance `d`). -/
theorem finitetomulti_dist_eq [Fintype Q₁] [DecidableEq Q₁] [Fintype Q₂] [DecidableEq Q₂]
    (d : List B → List B → ℕ) (U : UnambigUnion Q₁ A B) (V : UnambigUnion Q₂ A B)
    (hdom : relDom U.rel = relDom V.rel) :
    let P := finitetomultiPair U V
    relDom P.1.rel = relDom P.2.rel ∧
      relDistance d U.rel V.rel = relDistance d P.1.rel P.2.rel := by
  let P := finitetomultiPair U V
  obtain ⟨hdom1, hdom2⟩ := finitetomulti_dom_eq U V
  have hdomP : relDom P.1.rel = relDom P.2.rel := hdom1.trans hdom2.symm
  refine ⟨hdomP, ?_⟩
  have hle_iff : ∀ k : ℕ, relDistance d U.rel V.rel ≤ k ↔ relDistance d P.1.rel P.2.rel ≤ k := by
    intro k
    rw [relDistance_le_nat_iff, relDistance_le_nat_iff]
    refine ⟨fun ⟨_, h1, h2⟩ ↦ ⟨hdomP, ?_, ?_⟩, fun ⟨_, h1, h2⟩ ↦ ⟨hdom, ?_, ?_⟩⟩
    · intro ρ v₁ hv₁
      have hρA : ρ ∈ (syncProductAuto U V).lang := hdom1 ▸ ⟨v₁, hv₁⟩
      obtain ⟨_, _, himgL, himgR⟩ := finitetomulti_images_eq U V ρ hρA
      have hv₁' : (ρ.map Prod.fst, v₁) ∈ U.rel := (Set.ext_iff.mp himgL v₁).mp hv₁
      obtain ⟨v₂, hv₂, hd⟩ := h1 (ρ.map Prod.fst) v₁ hv₁'
      exact ⟨v₂, (Set.ext_iff.mp himgR v₂).mpr hv₂, hd⟩
    · intro ρ v₂ hv₂
      have hρA : ρ ∈ (syncProductAuto U V).lang := hdom2 ▸ ⟨v₂, hv₂⟩
      obtain ⟨_, _, himgL, himgR⟩ := finitetomulti_images_eq U V ρ hρA
      have hv₂' : (ρ.map Prod.fst, v₂) ∈ V.rel := (Set.ext_iff.mp himgR v₂).mp hv₂
      obtain ⟨v₁, hv₁, hd⟩ := h2 (ρ.map Prod.fst) v₂ hv₂'
      exact ⟨v₁, (Set.ext_iff.mp himgL v₁).mpr hv₁, hd⟩
    · intro w v₁ hv₁
      obtain ⟨ρ, hρ, hmap⟩ := finitetomulti_exists_sync_word U V hdom ⟨v₁, hv₁⟩
      obtain ⟨_, _, himgL, himgR⟩ := finitetomulti_images_eq U V ρ hρ
      rw [hmap] at himgL himgR
      have hv₁' : (ρ, v₁) ∈ P.1.rel := (Set.ext_iff.mp himgL v₁).mpr hv₁
      obtain ⟨v₂, hv₂, hd⟩ := h1 ρ v₁ hv₁'
      exact ⟨v₂, (Set.ext_iff.mp himgR v₂).mp hv₂, hd⟩
    · intro w v₂ hv₂
      have hwU : w ∈ relDom U.rel := hdom.symm ▸ (⟨v₂, hv₂⟩ : w ∈ relDom V.rel)
      obtain ⟨ρ, hρ, hmap⟩ := finitetomulti_exists_sync_word U V hdom hwU
      obtain ⟨_, _, himgL, himgR⟩ := finitetomulti_images_eq U V ρ hρ
      rw [hmap] at himgL himgR
      have hv₂' : (ρ, v₂) ∈ P.2.rel := (Set.ext_iff.mp himgR v₂).mpr hv₂
      obtain ⟨v₁, hv₁, hd⟩ := h2 ρ v₂ hv₂'
      exact ⟨v₁, (Set.ext_iff.mp himgL v₁).mp hv₁, hd⟩
  cases hx : relDistance d U.rel V.rel <;> cases hy : relDistance d P.1.rel P.2.rel
  · rfl
  · exact absurd ((hle_iff _).mpr (le_of_eq hy))
      (by rw [hx]; exact not_le_of_gt (ENat.natCast_lt_top _))
  · exact absurd ((hle_iff _).mp (le_of_eq hx))
      (by rw [hy]; exact not_le_of_gt (ENat.natCast_lt_top _))
  · exact le_antisymm (hx ▸ (hle_iff _).mpr (le_of_eq hy)) (hy ▸ (hle_iff _).mp (le_of_eq hx))

end FiniteToMulti

/-! ### Theorem `th:finitevalued` (`main.tex:463-466`, `main.tex:752`) -/

section FiniteValuedMain

variable {Q₁ Q₂ A B : Type*}

/-- **Theorem `th:finitevalued`** (`main.tex:463-466`): computable exact edit distance between two
finite-valued transducers given as finite unions of unambiguous real-time transducers
(`main.tex:310`), returning `Option ℕ` (`none` = `∞`), for any metric `d ∈ {d_lcs, d_l, d_dl}`. -/
def computeFiniteValuedDist [Fintype Q₁] [DecidableEq Q₁] [Fintype Q₂] [DecidableEq Q₂]
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (d : EditMetric) (U : UnambigUnion Q₁ A B) (V : UnambigUnion Q₂ A B) : Option ℕ :=
  if U.underlying.equivDecide V.underlying then
    let P := finitetomultiPair U V
    let _ : DecidableEq (Option (Option Q₁) × Finset (Option Q₁)) := inferInstance
    let _ : DecidableEq (Option (Option Q₂) × Finset (Option Q₂)) := inferInstance
    let _ : DecidableEq (Fin U.components.length → Option (Option Q₁) × Finset (Option Q₁)) :=
      inferInstance
    let _ : DecidableEq (Fin V.components.length → Option (Option Q₂) × Finset (Option Q₂)) :=
      inferInstance
    let _ : DecidableEq (Option Q₁ × Option Q₁) := inferInstance
    let _ : DecidableEq (Option Q₂ × Option Q₂) := inferInstance
    let _ : DecidableEq (Fin U.components.length → Option Q₁ × Option Q₁) := inferInstance
    let _ : DecidableEq (Fin V.components.length → Option Q₂ × Option Q₂) := inferInstance
    computeMultiSeqDist d P.1 P.2
  else none

/-- Exactness of `computeFiniteValuedDist` (**Theorem `th:finitevalued`**, `main.tex:463-466`). -/
theorem optionToENat_computeFiniteValuedDist [Fintype Q₁] [DecidableEq Q₁]
    [Fintype Q₂] [DecidableEq Q₂] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (d : EditMetric) (U : UnambigUnion Q₁ A B) (V : UnambigUnion Q₂ A B) :
    optionToENat (computeFiniteValuedDist d U V) = relDistance (wordDist d) U.rel V.rel := by
  unfold computeFiniteValuedDist
  by_cases hdom : relDom U.rel = relDom V.rel
  · have heq : U.underlying.equivDecide V.underlying = true := by
      rw [RealTimeNFA.equivDecide_eq_true_iff, ← U.dom_eq_underlying_lang,
        ← V.dom_eq_underlying_lang]
      exact hdom
    simp only [heq, ↓reduceIte]
    let _ : DecidableEq (Option (Option Q₁) × Finset (Option Q₁)) := inferInstance
    let _ : DecidableEq (Option (Option Q₂) × Finset (Option Q₂)) := inferInstance
    let _ : DecidableEq (Fin U.components.length → Option (Option Q₁) × Finset (Option Q₁)) :=
      inferInstance
    let _ : DecidableEq (Fin V.components.length → Option (Option Q₂) × Finset (Option Q₂)) :=
      inferInstance
    let _ : DecidableEq (Option Q₁ × Option Q₁) := inferInstance
    let _ : DecidableEq (Option Q₂ × Option Q₂) := inferInstance
    let _ : DecidableEq (Fin U.components.length → Option Q₁ × Option Q₁) := inferInstance
    let _ : DecidableEq (Fin V.components.length → Option Q₂ × Option Q₂) := inferInstance
    rw [optionToENat_computeMultiSeqDist d (finitetomultiPair U V).1 (finitetomultiPair U V).2,
      ← (finitetomulti_dist_eq (wordDist d) U V hdom).2]
  · have hne : U.underlying.equivDecide V.underlying = false := by
      cases h : U.underlying.equivDecide V.underlying with
      | false => rfl
      | true =>
        rw [RealTimeNFA.equivDecide_eq_true_iff, ← U.dom_eq_underlying_lang,
          ← V.dom_eq_underlying_lang] at h
        exact absurd h hdom
    simp only [hne, Bool.false_eq_true, ↓reduceIte, optionToENat_none]
    cases hx : relDistance (wordDist d) U.rel V.rel with
    | top => rfl
    | coe k => exact absurd (relDistance_le_nat_iff.mp (le_of_eq hx)).1 hdom

/-- **Theorem `th:finitevalued` (functional-union form, `main.tex:752`)**: computable exact edit
distance between two finite-valued transducers given as finite unions of functional real-time
transducers, via Eilenberg's theorem (`FunctionalUnion.toUnambigUnion`). -/
def computeFunctionalUnionDist [Fintype Q₁] [DecidableEq Q₁] [LinearOrder Q₁]
    [Fintype Q₂] [DecidableEq Q₂] [LinearOrder Q₂]
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (d : EditMetric) (U : FunctionalUnion Q₁ A B) (V : FunctionalUnion Q₂ A B) : Option ℕ :=
  computeFiniteValuedDist d U.toUnambigUnion V.toUnambigUnion

theorem optionToENat_computeFunctionalUnionDist [Fintype Q₁] [DecidableEq Q₁] [LinearOrder Q₁]
    [Fintype Q₂] [DecidableEq Q₂] [LinearOrder Q₂]
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (d : EditMetric) (U : FunctionalUnion Q₁ A B) (V : FunctionalUnion Q₂ A B) :
    optionToENat (computeFunctionalUnionDist d U V) = relDistance (wordDist d) U.rel V.rel := by
  rw [computeFunctionalUnionDist, optionToENat_computeFiniteValuedDist,
    U.toUnambigUnion_rel, V.toUnambigUnion_rel]

end FiniteValuedMain

/-! ### Non-degenerate intended-domain witnesses for headline theorems -/

section Witnesses

/-- Concrete 1-state unambiguous real-time transducer outputting `b^{|w|} ++ [c]`. -/
private def constAppendRT (b : Bool) (suf : List Bool) : RealTimeTransducer Unit Bool Bool where
  init _ := true
  step _ _ _ := true
  accept _ := true
  out _ _ _ := [b]
  finalOut _ := suf

private theorem constAppendRT_isUnambiguous (b : Bool) (suf : List Bool) :
    (constAppendRT b suf).IsUnambiguous := by
  intro w q₁ qs₁ q₂ qs₂ h1 h2
  refine ⟨Subsingleton.elim q₁ q₂, ?_⟩
  have hlen1 := RealTimeNFA.isRunFrom_length h1.2.1
  have hlen2 := RealTimeNFA.isRunFrom_length h2.2.1
  exact List.ext_getElem (hlen1.trans hlen2.symm) fun _ _ _ ↦ Subsingleton.elim _ _

private theorem constAppendRT_rel (b : Bool) (suf : List Bool) :
    (constAppendRT b suf).rel = {p | p.2 = List.replicate p.1.length b ++ suf} := by
  ext ⟨w, v⟩
  simp only [RealTimeTransducer.mem_rel_iff, Set.mem_ofPred_eq]
  have hrun : ∀ w' : List Bool, (constAppendRT b suf).underlying.IsRunFrom () w'
      (List.replicate w'.length ()) ∧
      (constAppendRT b suf).runOut () w' (List.replicate w'.length ()) =
        List.replicate w'.length b := by
    intro w'
    induction w' with
    | nil => exact ⟨trivial, rfl⟩
    | cons a w' ih =>
      refine ⟨⟨rfl, ih.1⟩, ?_⟩
      change (constAppendRT b suf).out () a () ++
        (constAppendRT b suf).runOut () w' (List.replicate w'.length ()) =
        b :: List.replicate w'.length b
      rw [ih.2]; rfl
  constructor
  · rintro ⟨q₀, qs, ⟨_, hr, _⟩, rfl⟩
    have hlen := RealTimeNFA.isRunFrom_length hr
    have hqs : qs = List.replicate w.length () :=
      List.ext_getElem (by simp [hlen]) fun _ _ _ ↦ Subsingleton.elim _ _
    have hq₀ : q₀ = () := Subsingleton.elim _ _
    subst hq₀; subst hqs
    rw [RealTimeTransducer.acceptingOutput_eq_append, (hrun w).2]; rfl
  · rintro rfl
    refine ⟨(), List.replicate w.length (), ⟨rfl, (hrun w).1, rfl⟩, ?_⟩
    rw [RealTimeTransducer.acceptingOutput_eq_append, (hrun w).2]; rfl

/-- Concrete non-degenerate 2-valued `UnambigUnion` witness: `U(w) = {false^{|w|}, true^{|w|}}`
and `V(w) = {false^{|w|+1}, true^{|w|+1}}` have equal domain `Set.univ`, are genuinely 2-valued
(output cardinality 2 on every nonempty word), and have exact finite nonzero edit distance `1`
for all `d ∈ {lcs, lev, dl}`, computed exactly by `computeFiniteValuedDist`. -/
theorem witness_finiteValued_twoValued_dist_one (d : EditMetric) :
    ∃ (U V : UnambigUnion Unit Bool Bool),
      IsKValued 2 U.rel ∧
      (∃ w v₁ v₂, v₁ ≠ v₂ ∧ (w, v₁) ∈ U.rel ∧ (w, v₂) ∈ U.rel) ∧
      relDom U.rel = relDom V.rel ∧
      relDistance (wordDist d) U.rel V.rel = 1 ∧
      computeFiniteValuedDist d U V = some 1 := by
  let U : UnambigUnion Unit Bool Bool :=
    ⟨[constAppendRT false [], constAppendRT true []], fun T hT ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
      rcases hT with rfl | rfl <;> exact constAppendRT_isUnambiguous _ _⟩
  let V : UnambigUnion Unit Bool Bool :=
    ⟨[constAppendRT false [false], constAppendRT true [true]], fun T hT ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
      rcases hT with rfl | rfl <;> exact constAppendRT_isUnambiguous _ _⟩
  refine ⟨U, V, ?_⟩
  have hUrel : ∀ w v, (w, v) ∈ U.rel ↔
      v = List.replicate w.length false ∨ v = List.replicate w.length true := by
    intro w v
    simp only [U, UnambigUnion.mem_rel_iff, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left, constAppendRT_rel, Set.mem_ofPred_eq, List.append_nil]
  have hVrel : ∀ w v, (w, v) ∈ V.rel ↔
      v = List.replicate w.length false ++ [false] ∨
      v = List.replicate w.length true ++ [true] := by
    intro w v
    simp only [V, UnambigUnion.mem_rel_iff, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left, constAppendRT_rel, Set.mem_ofPred_eq]
  have hdomU : relDom U.rel = Set.univ := Set.eq_univ_of_forall fun w ↦
    ⟨List.replicate w.length false, (hUrel w _).mpr (Or.inl rfl)⟩
  have hdomV : relDom V.rel = Set.univ := Set.eq_univ_of_forall fun w ↦
    ⟨List.replicate w.length false ++ [false], (hVrel w _).mpr (Or.inl rfl)⟩
  have hdomEq : relDom U.rel = relDom V.rel := hdomU.trans hdomV.symm
  have h2val : IsKValued 2 U.rel := fun w ↦
    ⟨{List.replicate w.length false, List.replicate w.length true},
      Finset.card_le_two, fun v hv ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact (hUrel w v).mp hv⟩
  have hdist1 : relDistance (wordDist d) U.rel V.rel = 1 := by
    apply le_antisymm
    · rw [show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl, relDistance_le_nat_iff]
      refine ⟨hdomEq, ?_, ?_⟩
      · intro w v hv
        rcases (hUrel w v).mp hv with rfl | rfl
        · refine ⟨List.replicate w.length false ++ [false], (hVrel w _).mpr (Or.inl rfl), ?_⟩
          exact (isLeast_wordDist d _ _).2 (EditSteps.step
            (by simpa using OneStepEdit.ins d (List.replicate w.length false) [] false)
            (EditSteps.refl _))
        · refine ⟨List.replicate w.length true ++ [true], (hVrel w _).mpr (Or.inr rfl), ?_⟩
          exact (isLeast_wordDist d _ _).2 (EditSteps.step
            (by simpa using OneStepEdit.ins d (List.replicate w.length true) [] true)
            (EditSteps.refl _))
      · intro w v hv
        rcases (hVrel w v).mp hv with rfl | rfl
        · refine ⟨List.replicate w.length false, (hUrel w _).mpr (Or.inl rfl), ?_⟩
          exact (isLeast_wordDist d _ _).2 (EditSteps.step
            (by simpa using OneStepEdit.del d (List.replicate w.length false) [] false)
            (EditSteps.refl _))
        · refine ⟨List.replicate w.length true, (hUrel w _).mpr (Or.inr rfl), ?_⟩
          exact (isLeast_wordDist d _ _).2 (EditSteps.step
            (by simpa using OneStepEdit.del d (List.replicate w.length true) [] true)
            (EditSteps.refl _))
    · by_contra hlt
      have hle0 : relDistance (wordDist d) U.rel V.rel ≤ 0 := by
        cases hx : relDistance (wordDist d) U.rel V.rel with
        | top => rw [hx] at hlt; exact absurd le_top hlt
        | coe k =>
          rw [hx] at hlt
          have hk : k < 1 := by exact_mod_cast lt_of_not_ge hlt
          have : k = 0 := by omega
          subst this; exact le_rfl
      have hzero := (relDistance_le_nat_iff (k := 0)).mp hle0
      obtain ⟨v', hv', hd0⟩ := hzero.2.1 [] [] ((hUrel [] []).mpr (Or.inl rfl))
      have heq : [] = v' := (wordDist_eq_zero_iff d [] v').mp (Nat.le_zero.mp hd0)
      subst heq
      rcases (hVrel [] []).mp hv' with h | h <;> cases h
  have hcomp : computeFiniteValuedDist d U V = some 1 := by
    have := optionToENat_computeFiniteValuedDist d U V
    rw [hdist1] at this
    cases h : computeFiniteValuedDist d U V with
    | none => rw [h] at this; cases this
    | some k =>
      rw [h, optionToENat_some] at this
      have hk : k = 1 := by exact_mod_cast this
      rw [hk]
  exact ⟨h2val, ⟨[false], [false], [true], by decide,
    (hUrel [false] [false]).mpr (Or.inl rfl), (hUrel [false] [true]).mpr (Or.inr rfl)⟩,
    hdomEq, hdist1, hcomp⟩

end Witnesses

end Papers.arxiv_2605_06269
