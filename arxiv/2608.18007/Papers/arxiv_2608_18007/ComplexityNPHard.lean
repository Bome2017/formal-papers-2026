module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Grätz, "A Denotational Semantics for
   Synchronized Regular Expressions (extended version)", arXiv:2608.18007,
   https://arxiv.org/abs/2608.18007. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_18007.Defs
public import Papers.arxiv_2608_18007.Undecidability
public import CslibFrontier.Computability.Complexity.Reduction
public import CslibFrontier.Computability.Complexity.Problems.SAT

import Papers.arxiv_2608_18007.Concretizations
import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Computability.Complexity.NatCodec
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# NP-Hardness of the Word Problem (Section 5, Lemma `lem:NPhard`)

This module defines the canonical bitstring encodings and word-problem decision sets for pure and
full synchronized regular expressions over `Bool` with `ℕ` labels, and proves Lemma `lem:NPhard`
(`main.tex:728-746`): deciding `w ∈ s.lang` is `NP`-hard (`Cslib.Complexity.NPHard`) for both pure
and full sregexes via a polynomial-time reduction from `SAT` (`CookLevin.SAT_npHard`).

## Main definitions

* `Papers.arxiv_2608_18007.encPureSRegex`, `Papers.arxiv_2608_18007.encFullSRegex`: canonical
  bitstring encodings via `pureToRPN` and `fullToRPN`.
* `Papers.arxiv_2608_18007.encPureWordInstance`, `Papers.arxiv_2608_18007.encFullWordInstance`:
  bitstring encodings of `(s, w)` word-problem instances.
* `Papers.arxiv_2608_18007.pureWordProblem`, `Papers.arxiv_2608_18007.fullWordProblem`: the
  word-problem decision sets `{(s, w) | w ∈ s.lang}`.
* `Papers.arxiv_2608_18007.satToPure`: polynomial-time reduction from `SAT` to `pureWordProblem`.

## Main results

* `Papers.arxiv_2608_18007.polyTimeReducible_SAT_pureWordProblem`: `SAT` reduces in polynomial
  time to `pureWordProblem`.
* `Papers.arxiv_2608_18007.polyTimeReducible_pureWordProblem_fullWordProblem`: `pureWordProblem`
  reduces in polynomial time to `fullWordProblem`.
* `Papers.arxiv_2608_18007.pureWordProblem_npHard`,
  `Papers.arxiv_2608_18007.fullWordProblem_npHard`: Lemma `lem:NPhard` for pure and full
  sregexes.

## References

* Lukas Grätz, *A Denotational Semantics for Synchronized Regular Expressions (extended version)*,
  arXiv:2608.18007, Section 5 (Lemma `lem:NPhard`).
-/

public section

namespace Papers.arxiv_2608_18007

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

/-! ### Canonical Encodings and Word-Problem Decision Sets -/

section Encodings

/-- Canonical bitstring encoding of a pure sregex over `Bool` with `ℕ` labels via `pureToRPN`. -/
@[expose] def encPureSRegex : PureSRegex Bool ℕ ↪ List Bool :=
  ⟨fun s => encList encNat (pureToRPN s), (encList encNat).injective.comp pureToRPN_injective⟩

/-- Canonical bitstring encoding of a full sregex over `Bool` with `ℕ` labels via `fullToRPN`. -/
@[expose] def encFullSRegex : FullSRegex Bool ℕ ↪ List Bool :=
  ⟨fun s => encList encNat (fullToRPN s), (encList encNat).injective.comp fullToRPN_injective⟩

/-- Canonical bitstring encoding of a pure sregex word-problem instance `(s, w)`. -/
@[expose] def encPureWordInstance : PureSRegex Bool ℕ × List Bool ↪ List Bool :=
  encPair encPureSRegex encBits

/-- Canonical bitstring encoding of a full sregex word-problem instance `(s, w)`. -/
@[expose] def encFullWordInstance : FullSRegex Bool ℕ × List Bool ↪ List Bool :=
  encPair encFullSRegex encBits

/-- The word problem for pure sregexes: `{(s, w) | w ∈ s.lang}`. -/
@[expose] def pureWordProblem : Set (PureSRegex Bool ℕ × List Bool) :=
  { p | p.2 ∈ p.1.lang }

/-- The word problem for full sregexes: `{(s, w) | w ∈ s.lang}`. -/
@[expose] def fullWordProblem : Set (FullSRegex Bool ℕ × List Bool) :=
  { p | p.2 ∈ p.1.lang }

/-- Extracting the RPN token list from `encPureSRegex` is polynomial-time (identity on bits). -/
theorem computableInPolyTime_pureToRPN :
    ComputableInPolyTime pureToRPN encPureSRegex (encList encNat) :=
  ComputableInPolyTime.of_eq fun _ => rfl

/-- Extracting the RPN token list from `encFullSRegex` is polynomial-time (identity on bits). -/
theorem computableInPolyTime_fullToRPN :
    ComputableInPolyTime fullToRPN encFullSRegex (encList encNat) :=
  ComputableInPolyTime.of_eq fun _ => rfl

/-- Embedding pure word-problem instances into full word-problem instances is polynomial-time. -/
theorem polyTimeReducible_pureWordProblem_fullWordProblem :
    PolyTimeReducible encPureWordInstance encFullWordInstance pureWordProblem fullWordProblem :=
  ⟨fun p => (FullSRegex.ofPure p.1, p.2),
    ComputableInPolyTime.of_eq fun p => by
      simp [encPureWordInstance, encFullWordInstance, encPureSRegex, encFullSRegex,
        fullToRPN_ofPure],
    fun p => by
      simp only [pureWordProblem, fullWordProblem, Set.mem_ofPred_eq,
        PureSRegex.lang_eq_ofPure_lang]⟩

end Encodings

/-! ### Polynomial-Time Reduction from `SAT` (`lem:NPhard`, `main.tex:728-746`) -/

section SATReduction

/-- Target word `(ab)^n` with `a = false`, `b = true` for a CNF formula with `n` clauses. -/
@[expose] def satWord (φ : CNF ℕ) : List Bool :=
  (φ.map fun _ => [false, true]).flatten

/-- Literal gadget: positive literal `(v, true)` maps to `a |_{2v} ε`, negative literal
`(v, false)` maps to `ε |_{2v} a`, using even label `2 * v`. -/
@[expose] def litRegex (l : Literal ℕ) : PureSRegex Bool ℕ :=
  if l.2 then .alt (2 * l.1) (.char false) .epsilon
  else .alt (2 * l.1) .epsilon (.char false)

/-- Clause gadget using fresh odd labels `2 * Nat.pair ci rem + 1` disjoint from even variable
labels `2 * v` and from every other clause index `ci' ≠ ci`. -/
@[expose] def clauseRegex (ci : ℕ) : Clause ℕ → PureSRegex Bool ℕ
  | [] => .empty
  | [l] => litRegex l
  | l₁ :: l₂ :: rest =>
      .alt (2 * Nat.pair ci rest.length + 1) (litRegex l₁) (clauseRegex ci (l₂ :: rest))

/-- Formula gadget concatenating `(clauseRegex i c_i) · b` starting at clause index `start`. -/
@[expose] def satRegexFrom (start : ℕ) : CNF ℕ → PureSRegex Bool ℕ
  | [] => .epsilon
  | c :: rest =>
      .concat (.concat (clauseRegex start c) (.char true)) (satRegexFrom (start + 1) rest)

/-- Formula gadget for `φ : CNF ℕ`. -/
@[expose] def satRegex (φ : CNF ℕ) : PureSRegex Bool ℕ :=
  satRegexFrom 0 φ

/-- The reduction `φ ↦ (satRegex φ, satWord φ)` from `SAT` to `pureWordProblem`. -/
@[expose] def satToPure (φ : CNF ℕ) : PureSRegex Bool ℕ × List Bool :=
  (satRegex φ, satWord φ)

private theorem evalPure_litRegex {I : Type*} (C : Concretization I ℕ) (i : I) (l : Literal ℕ) :
    let σ : ℕ → Bool := fun v => decide (C.alt (2 * v) i = .left)
    C.evalPure (litRegex l) i = some (if l.eval σ then [false] else []) := by
  intro σ
  obtain ⟨v, pol⟩ := l
  cases pol <;> cases h : C.alt (2 * v) i <;>
    simp [litRegex, Concretization.evalPure_alt_eq, Literal.eval, σ, h]

private theorem evalPure_clauseRegex_sound {I : Type*} (C : Concretization I ℕ) (i : I) (ci : ℕ)
    (c : Clause ℕ) {u : List Bool} (hu : C.evalPure (clauseRegex ci c) i = some u) :
    let σ : ℕ → Bool := fun v => decide (C.alt (2 * v) i = .left)
    (u = [false] ∧ c.eval σ = true) ∨ u = [] := by
  intro σ
  induction c generalizing u with
  | nil => simp [clauseRegex] at hu
  | cons l rest ih =>
    cases rest with
    | nil =>
      rw [clauseRegex, evalPure_litRegex] at hu
      have hu' := Option.some.inj hu
      subst hu'
      cases hl : l.eval σ
      · exact Or.inr (by simp)
      · exact Or.inl ⟨by simp, by simp [Clause.eval, hl]⟩
    | cons l₂ rest' =>
      simp only [clauseRegex, Concretization.evalPure_alt_eq] at hu
      cases hch : C.alt (2 * Nat.pair ci rest'.length + 1) i with
      | left =>
        simp only [hch, Choice.apply_left, evalPure_litRegex, Option.some.injEq] at hu
        subst hu
        cases hl : l.eval σ
        · exact Or.inr (by simp)
        · exact Or.inl ⟨by simp, by simp [Clause.eval, hl]⟩
      | right =>
        simp only [hch, Choice.apply_right] at hu
        rcases ih hu with ⟨rfl, hrest⟩ | rfl
        · exact Or.inl ⟨rfl, by simp [Clause.eval_cons, hrest]⟩
        · exact Or.inr rfl

private theorem evalPure_satRegexFrom_len_le {I : Type*} (C : Concretization I ℕ) (i : I) :
    ∀ (start : ℕ) (φ : CNF ℕ) {w : List Bool},
      C.evalPure (satRegexFrom start φ) i = some w → w.length ≤ 2 * φ.length
  | _, [], _, h => by
    simp only [satRegexFrom, Concretization.evalPure, Option.some.injEq] at h
    subst h; simp
  | start, c :: rest, w, h => by
    rw [satRegexFrom, Concretization.evalPure_concat_eq_some] at h
    rcases h with ⟨w₁, w₂, hw₁, hw₂, rfl⟩
    rw [Concretization.evalPure_concat_eq_some] at hw₁
    rcases hw₁ with ⟨u, b, hu, hb, rfl⟩
    have hb' : b = [true] := by simpa using hb.symm
    subst hb'
    have hu_len : u.length ≤ 1 := by
      rcases evalPure_clauseRegex_sound C i start c hu with ⟨rfl, _⟩ | rfl <;> simp
    have hrest := evalPure_satRegexFrom_len_le C i (start + 1) rest hw₂
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

private theorem evalPure_satRegexFrom_sound {I : Type*} (C : Concretization I ℕ) (i : I) :
    ∀ (start : ℕ) (φ : CNF ℕ) {w : List Bool},
      C.evalPure (satRegexFrom start φ) i = some w →
      w.length = 2 * φ.length →
      φ.eval (fun v => decide (C.alt (2 * v) i = .left)) = true
  | _, [], _, _, _ => rfl
  | start, c :: rest, w, h, hlen => by
    rw [satRegexFrom, Concretization.evalPure_concat_eq_some] at h
    rcases h with ⟨w₁, w₂, hw₁, hw₂, rfl⟩
    rw [Concretization.evalPure_concat_eq_some] at hw₁
    rcases hw₁ with ⟨u, b, hu, hb, rfl⟩
    have hb' : b = [true] := by simpa using hb.symm
    subst hb'
    have hrest_le := evalPure_satRegexFrom_len_le C i (start + 1) rest hw₂
    have hsound := evalPure_clauseRegex_sound C i start c hu
    have hu_eq : u = [false] ∧ c.eval (fun v => decide (C.alt (2 * v) i = .left)) = true := by
      rcases hsound with h1 | rfl
      · exact h1
      · simp only [List.length_append, List.length_nil, List.length_cons] at hlen
        omega
    have hrest_len : w₂.length = 2 * rest.length := by
      rw [hu_eq.1] at hlen
      simp only [List.length_append, List.length_cons, List.length_nil] at hlen
      omega
    have hrest_eval := evalPure_satRegexFrom_sound C i (start + 1) rest hw₂ hrest_len
    simp [CNF.eval_cons, hu_eq.2, hrest_eval]

private theorem evalPure_clauseRegex_complete (σ : ℕ → Bool) (ci : ℕ) (c : Clause ℕ)
    (hc : c.eval σ = true) :
    ∃ f : ℕ → Choice,
      ∀ {I : Type*} (C : Concretization I ℕ) (i : I),
        (∀ v, C.alt (2 * v) i = if σ v then .left else .right) →
        (∀ rem, C.alt (2 * Nat.pair ci rem + 1) i = f rem) →
        C.evalPure (clauseRegex ci c) i = some [false] := by
  induction c with
  | nil => simp at hc
  | cons l rest ih =>
    cases rest with
    | nil =>
      refine ⟨fun _ => .left, fun C i hvar _ => ?_⟩
      rw [clauseRegex, evalPure_litRegex]
      have hσ : (fun v => decide (C.alt (2 * v) i = .left)) = σ := by
        funext v; rw [hvar v]; cases σ v <;> rfl
      rw [hσ]
      have hl : l.eval σ = true := by simpa [Clause.eval] using hc
      simp [hl]
    | cons l₂ rest' =>
      by_cases hl : l.eval σ = true
      · refine ⟨fun rem => if rem = rest'.length then .left else .right, fun C i hvar hcl => ?_⟩
        simp only [clauseRegex, Concretization.evalPure_alt_eq, hcl rest'.length, ↓reduceIte,
          Choice.apply_left]
        rw [evalPure_litRegex]
        have hσ : (fun v => decide (C.alt (2 * v) i = .left)) = σ := by
          funext v; rw [hvar v]; cases σ v <;> rfl
        rw [hσ, hl]; rfl
      · have hrest : Clause.eval σ (l₂ :: rest') = true := by
          rw [Clause.eval_cons, Bool.or_eq_true] at hc
          exact hc.resolve_left hl
        obtain ⟨f, hf⟩ := ih hrest
        refine ⟨fun rem => if rem = rest'.length then .right else f rem,
          fun {I} C i hvar hcl => ?_⟩
        simp only [clauseRegex, Concretization.evalPure_alt_eq, hcl rest'.length, ↓reduceIte,
          Choice.apply_right]
        -- Note: `clauseRegex ci (l₂ :: rest')` only inspects `rem < rest'.length`.
        have hsub : ∀ {c' : Clause ℕ}, c'.length ≤ rest'.length + 1 →
            ∀ (C₁ C₂ : Concretization I ℕ) (j : I),
              (∀ v, C₁.alt (2 * v) j = C₂.alt (2 * v) j) →
              (∀ rem < rest'.length,
                C₁.alt (2 * Nat.pair ci rem + 1) j = C₂.alt (2 * Nat.pair ci rem + 1) j) →
              C₁.evalPure (clauseRegex ci c') j = C₂.evalPure (clauseRegex ci c') j := by
          intro c'
          induction c' with
          | nil => intro _ _ _ _ _ _; rfl
          | cons a bs ihb =>
            intro hlen C₁ C₂ j hv hc'
            cases bs with
            | nil =>
              simp only [clauseRegex, litRegex]
              cases a.2 <;> simp [Concretization.evalPure_alt_eq, hv a.1]
            | cons b cs =>
              have hlt : cs.length < rest'.length := by simp at hlen; omega
              simp only [clauseRegex, Concretization.evalPure_alt_eq, hc' cs.length hlt]
              cases C₂.alt (2 * Nat.pair ci cs.length + 1) j
              · simp only [Choice.apply_left, litRegex]
                cases a.2 <;> simp [Concretization.evalPure_alt_eq, hv a.1]
              · simp only [Choice.apply_right]
                exact ihb (by simp at hlen ⊢; omega) C₁ C₂ j hv hc'
        let C' : Concretization I ℕ :=
          { init := i
            alt := fun lbl x =>
              if lbl % 2 = 0 then C.alt lbl x
              else
                let p := Nat.unpair ((lbl - 1) / 2)
                if p.1 = ci then f p.2 else C.alt lbl x
            star := C.star }
        have heq := hsub (c' := l₂ :: rest') (by simp) C C' i
          (fun v => by simp [C'])
          (fun rem hrem => by
            have hne : rem ≠ rest'.length := by omega
            simp [C', Nat.unpair_pair, hcl rem, hne])
        rw [heq]
        exact hf C' i (fun v => by simp [C', hvar v]) (fun rem => by
          simp [C', Nat.unpair_pair])

/-- Correctness of the SAT reduction: `φ ∈ SAT` iff `satWord φ ∈ (satRegex φ).lang`. -/
theorem mem_SAT_iff_satToPure_mem_pureWordProblem (φ : CNF ℕ) :
    φ ∈ SAT ↔ satToPure φ ∈ pureWordProblem := by
  simp only [mem_SAT, satToPure, pureWordProblem, Set.mem_ofPred_eq, PureSRegex.mem_lang_iff]
  constructor
  · rintro ⟨σ, hσ⟩
    have hclauses : ∀ (ci : ℕ), ∃ f : ℕ → Choice,
        ∀ (c : Clause ℕ), φ[ci]? = some c →
          ∀ {I : Type} (C : Concretization I ℕ) (i : I),
            (∀ v, C.alt (2 * v) i = if σ v then .left else .right) →
            (∀ rem, C.alt (2 * Nat.pair ci rem + 1) i = f rem) →
            C.evalPure (clauseRegex ci c) i = some [false] := by
      intro ci
      cases hget : φ[ci]? with
      | none => exact ⟨fun _ => .left, fun _ h => by cases h⟩
      | some c =>
        have hc : c.eval σ = true :=
          (CNF.eval_eq_true_iff σ φ).mp hσ c (List.mem_of_getElem? hget)
        obtain ⟨f, hf⟩ := evalPure_clauseRegex_complete σ ci c hc
        exact ⟨f, fun c' hc' {_} C i hv hcl => by
          have : c' = c := Option.some.inj hc'.symm
          subst this
          exact hf C i hv hcl⟩
    choose fs hfs using hclauses
    let C : Concretization Unit ℕ :=
      { init := ()
        alt := fun lbl _ =>
          if lbl % 2 = 0 then if σ (lbl / 2) then .left else .right
          else
            let p := Nat.unpair ((lbl - 1) / 2)
            fs p.1 p.2
        star := fun _ _ => [] }
    refine ⟨Unit, C, ?_⟩
    have hvar : ∀ v, C.alt (2 * v) () = if σ v then .left else .right := by
      intro v; simp [C]
    have hcl : ∀ ci rem, C.alt (2 * Nat.pair ci rem + 1) () = fs ci rem := by
      intro ci rem
      simp [C, Nat.unpair_pair]
    suffices ∀ (start : ℕ) (ψ : CNF ℕ),
        (∀ j (hj : j < ψ.length), φ[start + j]? = some (ψ[j]'hj)) →
        C.evalPure (satRegexFrom start ψ) () = some (satWord ψ) by
      exact this 0 φ (fun j hj => by simp [hj])
    intro start ψ
    induction ψ generalizing start with
    | nil => intro _; rfl
    | cons c rest ih =>
      intro hmatch
      have hhead : C.evalPure (clauseRegex start c) () = some [false] :=
        hfs start c (by simpa using hmatch 0 (Nat.zero_lt_succ _)) C () hvar (hcl start)
      have htail : C.evalPure (satRegexFrom (start + 1) rest) () = some (satWord rest) :=
        ih (start + 1) fun j hj => by
          have := hmatch (j + 1) (Nat.succ_lt_succ hj)
          simpa [Nat.add_assoc, Nat.add_comm 1 j] using this
      rw [satRegexFrom, Concretization.evalPure_concat_eq_some]
      refine ⟨[false, true], satWord rest, ?_, htail, rfl⟩
      rw [Concretization.evalPure_concat_eq_some]
      exact ⟨[false], [true], hhead, rfl, rfl⟩
  · rintro ⟨I, C, hC⟩
    have hlen : (satWord φ).length = 2 * φ.length := by
      induction φ with
      | nil => rfl
      | cons _ rest ih => simp [satWord] at ih ⊢; omega
    exact ⟨fun v => decide (C.alt (2 * v) C.init = .left),
      evalPure_satRegexFrom_sound C C.init 0 φ hC hlen⟩

/-! ### Polynomial-Time Computability of `satToPure` -/

private def litRPN (l : Literal ℕ) : List ℕ :=
  if l.2 then [2, 1, 2 * (2 * l.1) + 6] else [1, 2, 2 * (2 * l.1) + 6]

private theorem pureToRPN_litRegex (l : Literal ℕ) : pureToRPN (litRegex l) = litRPN l := by
  obtain ⟨v, pol⟩ := l
  cases pol <;> rfl

private def clauseRPNStep (ci : ℕ) (acc : List ℕ) (item : Literal ℕ × ℕ) : List ℕ :=
  if item.2 == 0 then litRPN item.1
  else litRPN item.1 ++ acc ++ [2 * (2 * Nat.pair ci (item.2 - 1) + 1) + 6]

private def clauseRPN (ci : ℕ) (c : Clause ℕ) : List ℕ :=
  c.reverse.zipIdx.foldl (clauseRPNStep ci) [0]

private theorem clauseRPN_eq_pureToRPN (ci : ℕ) (c : Clause ℕ) :
    clauseRPN ci c = pureToRPN (clauseRegex ci c) := by
  induction c with
  | nil => rfl
  | cons l rest ih =>
    cases rest with
    | nil =>
      simp [clauseRPN, clauseRPNStep, clauseRegex, pureToRPN_litRegex]
    | cons l₂ rest' =>
      have hzip : (l :: l₂ :: rest').reverse.zipIdx =
          (l₂ :: rest').reverse.zipIdx ++ [(l, (l₂ :: rest').length)] := by
        simp [List.zipIdx_append]
      rw [clauseRPN, hzip, List.foldl_append, List.foldl_cons, List.foldl_nil]
      change clauseRPNStep ci (clauseRPN ci (l₂ :: rest')) (l, rest'.length + 1) = _
      rw [ih]
      simp [clauseRPNStep, clauseRegex, pureToRPN_litRegex]

private def satRPNStep (acc : List ℕ) (item : Clause ℕ × ℕ) : List ℕ :=
  clauseRPN item.2 item.1 ++ [3, 4] ++ acc ++ [4]

private def satRPN (φ : CNF ℕ) : List ℕ :=
  φ.zipIdx.reverse.foldl satRPNStep [1]

private theorem satRPN_eq_pureToRPN (φ : CNF ℕ) : satRPN φ = pureToRPN (satRegex φ) := by
  suffices ∀ (start : ℕ) (ψ : CNF ℕ),
      (ψ.zipIdx start).reverse.foldl satRPNStep [1] = pureToRPN (satRegexFrom start ψ) by
    exact this 0 φ
  intro start ψ
  induction ψ generalizing start with
  | nil => rfl
  | cons c rest ih =>
    rw [List.zipIdx_cons, List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil,
      ih (start + 1)]
    simp [satRPNStep, satRegexFrom, clauseRPN_eq_pureToRPN, List.append_assoc]

private theorem computableInPolyTime_satWord :
    ComputableInPolyTime satWord encCNF encBits := by
  have hfold_eq : ∀ (φ : CNF ℕ) (acc : List Bool),
      φ.foldl (fun acc _ => acc ++ [false, true]) acc = acc ++ satWord φ := by
    intro φ
    induction φ with
    | nil => intro acc; simp [satWord]
    | cons _ rest ih =>
      intro acc
      simp only [List.foldl_cons, ih, satWord, List.map_cons, List.flatten_cons, List.append_assoc]
  have hstep : ComputableInPolyTime (fun p : List Bool × Clause ℕ => p.1 ++ [false, true])
      (encPair encBits (encList (encPair encNat encBool))) encBits := by
    exact ComputableInPolyTime.bitsAppend (ComputableInPolyTime.fst encBits _)
      (ComputableInPolyTime.const [false, true])
  have hfold : ComputableInPolyTime (fun φ : CNF ℕ =>
      φ.foldl (fun acc _ => acc ++ [false, true]) [])
      (encList (encList (encPair encNat encBool))) encBits :=
    ComputableInPolyTime.foldl_of_bounded_growth
      (encA := encList (encPair encNat encBool))
      (encL := encList (encList (encPair encNat encBool))) (encB := encBits)
      ComputableInPolyTime.id' (ComputableInPolyTime.const []) hstep (growth := 2)
      (fun acc _ => by simp)
  change ComputableInPolyTime satWord (encList (encList (encPair encNat encBool))) encBits
  simpa only [hfold_eq, List.nil_append] using hfold

private theorem computableInPolyTime_fourMulAddSix :
    ComputableInPolyTime (fun v : ℕ => 2 * (2 * v) + 6) encNat encNat := by
  have h2 : ComputableInPolyTime (fun v : ℕ => v + v) encNat encNat :=
    ComputableInPolyTime.binary_add' ComputableInPolyTime.id' ComputableInPolyTime.id'
  have h4 : ComputableInPolyTime (fun v : ℕ => (v + v) + (v + v)) encNat encNat :=
    ComputableInPolyTime.binary_add' h2 h2
  have h6 : ComputableInPolyTime (fun v : ℕ => ((v + v) + (v + v)) + 6) encNat encNat :=
    ComputableInPolyTime.binary_add' h4 (ComputableInPolyTime.const 6)
  have heq : (fun v : ℕ => ((v + v) + (v + v)) + 6) = (fun v : ℕ => 2 * (2 * v) + 6) := by
    funext v; omega
  rwa [heq] at h6

private theorem computableInPolyTime_litRPN :
    ComputableInPolyTime litRPN (encPair encNat encBool) (encList encNat) := by
  unfold litRPN
  have htok : ComputableInPolyTime (fun l : Literal ℕ => 2 * (2 * l.1) + 6)
      (encPair encNat encBool) encNat :=
    computableInPolyTime_fourMulAddSix.comp (ComputableInPolyTime.fst encNat encBool)
  have h1 : ComputableInPolyTime (fun l : Literal ℕ => [2, 1, 2 * (2 * l.1) + 6])
      (encPair encNat encBool) (encList encNat) := by
    refine (ComputableInPolyTime.cons encNat).comp
      ((ComputableInPolyTime.const 2).prod ((ComputableInPolyTime.cons encNat).comp
        ((ComputableInPolyTime.const 1).prod ((ComputableInPolyTime.cons encNat).comp
          (htok.prod (ComputableInPolyTime.const []))))))
  have h2 : ComputableInPolyTime (fun l : Literal ℕ => [1, 2, 2 * (2 * l.1) + 6])
      (encPair encNat encBool) (encList encNat) := by
    refine (ComputableInPolyTime.cons encNat).comp
      ((ComputableInPolyTime.const 1).prod ((ComputableInPolyTime.cons encNat).comp
        ((ComputableInPolyTime.const 2).prod ((ComputableInPolyTime.cons encNat).comp
          (htok.prod (ComputableInPolyTime.const []))))))
  exact ComputableInPolyTime.ite (ComputableInPolyTime.snd encNat encBool) h1 h2

private theorem length_encNat_eq_size (n : ℕ) : (encNat n).length = n.size := by
  simpa [NatCodec.nat_apply] using NatCodec.length_encNat NatCodec.nat n

private theorem length_encNat_fourMulAddSix (v : ℕ) :
    (encNat (2 * (2 * v) + 6)).length ≤ (encNat v).length + 4 := by
  rw [length_encNat_eq_size, length_encNat_eq_size]
  have hv : v < 2 ^ v.size := Nat.lt_size_self v
  have hpow : 1 ≤ 2 ^ v.size := Nat.one_le_two_pow
  have hlt : 2 * (2 * v) + 6 < 2 ^ (v.size + 4) := by
    have : 2 ^ (v.size + 4) = 16 * 2 ^ v.size := by rw [Nat.pow_add]; ring
    omega
  exact Nat.size_le.mpr hlt

private theorem length_encNat_le_self (n : ℕ) : (encNat n).length ≤ n := by
  rw [length_encNat_eq_size]
  exact Nat.size_le_self n

private theorem natPair_le_sq (a b : ℕ) : Nat.pair a b ≤ (a + b + 1) ^ 2 := by
  unfold Nat.pair
  split_ifs <;> nlinarith

private theorem computableInPolyTime_clauseRPN :
    ComputableInPolyTime (fun p : ℕ × Clause ℕ => clauseRPN p.1 p.2)
      (encPair encUnary (encList (encPair encNat encBool))) (encList encNat) := by
  let encL := encPair encNat encBool
  let encIn := encPair encUnary (encList encL)
  let encItem := encPair encL encUnary
  have htokPair : ComputableInPolyTime
      (fun q : (ℕ × List ℕ) × (Literal ℕ × ℕ) =>
        2 * (2 * Nat.pair q.1.1 (q.2.2 - 1) + 1) + 6)
      (encPair (encPair encUnary (encList encNat)) encItem) encNat := by
    have hci : ComputableInPolyTime
        (fun q : (ℕ × List ℕ) × (Literal ℕ × ℕ) => q.1.1)
        (encPair (encPair encUnary (encList encNat)) encItem) encUnary :=
      (ComputableInPolyTime.fst encUnary (encList encNat)).comp
        (ComputableInPolyTime.fst _ _)
    have hrem : ComputableInPolyTime
        (fun q : (ℕ × List ℕ) × (Literal ℕ × ℕ) => q.2.2 - 1)
        (encPair (encPair encUnary (encList encNat)) encItem) encUnary :=
      ComputableInPolyTime.unary_sub'
        ((ComputableInPolyTime.snd encL encUnary).comp (ComputableInPolyTime.snd _ _))
        (ComputableInPolyTime.const 1)
    have hpair : ComputableInPolyTime
        (fun q : (ℕ × List ℕ) × (Literal ℕ × ℕ) => Nat.pair q.1.1 (q.2.2 - 1))
        (encPair (encPair encUnary (encList encNat)) encItem) encUnary :=
      ComputableInPolyTime.unary_pair.comp (hci.prod hrem)
    have hbin : ComputableInPolyTime
        (fun q : (ℕ × List ℕ) × (Literal ℕ × ℕ) => Nat.pair q.1.1 (q.2.2 - 1))
        (encPair (encPair encUnary (encList encNat)) encItem) encNat :=
      ComputableInPolyTime.unary_to_binary.comp hpair
    have h2 : ComputableInPolyTime
        (fun q : (ℕ × List ℕ) × (Literal ℕ × ℕ) =>
          (Nat.pair q.1.1 (q.2.2 - 1) + Nat.pair q.1.1 (q.2.2 - 1)) + 1)
        (encPair (encPair encUnary (encList encNat)) encItem) encNat :=
      ComputableInPolyTime.binary_add' (ComputableInPolyTime.binary_add' hbin hbin)
        (ComputableInPolyTime.const 1)
    have hfin : ComputableInPolyTime
        (fun q : (ℕ × List ℕ) × (Literal ℕ × ℕ) =>
          (((Nat.pair q.1.1 (q.2.2 - 1) + Nat.pair q.1.1 (q.2.2 - 1)) + 1) +
            ((Nat.pair q.1.1 (q.2.2 - 1) + Nat.pair q.1.1 (q.2.2 - 1)) + 1)) + 6)
        (encPair (encPair encUnary (encList encNat)) encItem) encNat :=
      ComputableInPolyTime.binary_add' (ComputableInPolyTime.binary_add' h2 h2)
        (ComputableInPolyTime.const 6)
    have heq :
        (fun q : (ℕ × List ℕ) × (Literal ℕ × ℕ) =>
          (((Nat.pair q.1.1 (q.2.2 - 1) + Nat.pair q.1.1 (q.2.2 - 1)) + 1) +
            ((Nat.pair q.1.1 (q.2.2 - 1) + Nat.pair q.1.1 (q.2.2 - 1)) + 1)) + 6) =
        (fun q => 2 * (2 * Nat.pair q.1.1 (q.2.2 - 1) + 1) + 6) := by
      funext q; omega
    rwa [heq] at hfin
  have hlit : ComputableInPolyTime
      (fun q : (ℕ × List ℕ) × (Literal ℕ × ℕ) => litRPN q.2.1)
      (encPair (encPair encUnary (encList encNat)) encItem) (encList encNat) :=
    computableInPolyTime_litRPN.comp
      ((ComputableInPolyTime.fst encL encUnary).comp (ComputableInPolyTime.snd _ _))
  have hacc : ComputableInPolyTime
      (fun q : (ℕ × List ℕ) × (Literal ℕ × ℕ) => q.1.2)
      (encPair (encPair encUnary (encList encNat)) encItem) (encList encNat) :=
    (ComputableInPolyTime.snd encUnary (encList encNat)).comp
      (ComputableInPolyTime.fst _ _)
  have hstep : ComputableInPolyTime
      (fun q : (ℕ × List ℕ) × (Literal ℕ × ℕ) => clauseRPNStep q.1.1 q.1.2 q.2)
      (encPair (encPair encUnary (encList encNat)) encItem) (encList encNat) := by
    unfold clauseRPNStep
    have hcond : ComputableInPolyTime
        (fun q : (ℕ × List ℕ) × (Literal ℕ × ℕ) => q.2.2 == 0)
        (encPair (encPair encUnary (encList encNat)) encItem) encBool :=
      ComputableInPolyTime.unary_beq
        ((ComputableInPolyTime.snd encL encUnary).comp (ComputableInPolyTime.snd _ _))
        (ComputableInPolyTime.const 0)
    have helse : ComputableInPolyTime
        (fun q : (ℕ × List ℕ) × (Literal ℕ × ℕ) =>
          litRPN q.2.1 ++ q.1.2 ++ [2 * (2 * Nat.pair q.1.1 (q.2.2 - 1) + 1) + 6])
        (encPair (encPair encUnary (encList encNat)) encItem) (encList encNat) :=
      (ComputableInPolyTime.listAppend encNat).comp
        (((ComputableInPolyTime.listAppend encNat).comp (hlit.prod hacc)).prod
          ((ComputableInPolyTime.cons encNat).comp
            (htokPair.prod (ComputableInPolyTime.const []))))
    exact ComputableInPolyTime.ite hcond hlit helse
  have hlist : ComputableInPolyTime (fun p : ℕ × Clause ℕ => p.2.reverse.zipIdx)
      encIn (encList encItem) :=
    (ComputableInPolyTime.zipIdx encL).comp
      ((ComputableInPolyTime.listReverse encL).comp (ComputableInPolyTime.snd encUnary _))
  let growth : ℕ × Clause ℕ → ℕ :=
    fun p => 40 * ((encIn p).length * (encIn p).length) + 40 * (encIn p).length + 80
  have hpoly : PolyBounded (fun p => (encIn p).length) growth :=
    (((PolyBounded.const 40).mul (PolyBounded.self.mul PolyBounded.self)).add
      ((PolyBounded.const 40).mul PolyBounded.self)).add (.const 80)
  refine ComputableInPolyTime.foldlWith_of_bounded_growth
    (encIn := encIn) (encP := encUnary) (encA := encItem) (encB := encList encNat)
    (encL := encList encItem)
    (ComputableInPolyTime.fst encUnary _) hlist (ComputableInPolyTime.const [0]) hstep
    hpoly fun p acc item hmem => ?_
  have hzip := List.mem_zipIdx hmem
  have hidx_le : item.2 < p.2.length := by
    have := hzip.2.1; simpa using this
  have hmem_c : item.1 ∈ p.2 := by
    have hrev : item.1 ∈ p.2.reverse := by
      rw [hzip.2.2]; exact List.getElem_mem _
    exact List.mem_reverse.mp hrev
  have hci_le : p.1 ≤ (encIn p).length := by
    have := length_le_encPair_left encUnary (encList encL) p
    simpa [encIn] using this
  have hc_le : p.2.length ≤ (encIn p).length :=
    (SizedListEncoding.length_le (encA := encL) (encL := encList encL) p.2).trans
      (length_le_encPair_right encUnary (encList encL) p)
  have hl1_le : (encNat item.1.1).length ≤ (encIn p).length :=
    ((length_le_encPair_left encNat encBool item.1).trans
      (SizedListEncoding.length_elem_le (encA := encL) (encL := encList encL)
        p.2 item.1 hmem_c)).trans
      (length_le_encPair_right encUnary (encList encL) p)
  have hlit_len : (encList encNat (litRPN item.1)).length ≤ 2 * (encIn p).length + 25 := by
    have htok_le : (encNat (2 * (2 * item.1.1) + 6)).length ≤ (encIn p).length + 4 :=
      (length_encNat_fourMulAddSix item.1.1).trans (by omega)
    unfold litRPN
    cases item.1.2 <;> simp only [Bool.false_eq_true, ↓reduceIte, encList_cons, encList_nil,
      List.length_append, List.length_nil, length_frame] <;>
    · have h1 : (encNat 1).length = 1 := by decide
      have h2 : (encNat 2).length = 2 := by decide
      omega
  have hpair_len :
      (encNat (2 * (2 * Nat.pair p.1 (item.2 - 1) + 1) + 6)).length ≤
        4 * (2 * (encIn p).length + 1) ^ 2 + 8 := by
    have h1 := length_encNat_le_self (2 * (2 * Nat.pair p.1 (item.2 - 1) + 1) + 6)
    have h2 := natPair_le_sq p.1 (item.2 - 1)
    have h3 : p.1 + (item.2 - 1) + 1 ≤ 2 * (encIn p).length + 1 := by omega
    have hsq : (p.1 + (item.2 - 1) + 1) ^ 2 ≤ (2 * (encIn p).length + 1) ^ 2 :=
      Nat.pow_le_pow_left h3 2
    omega
  unfold clauseRPNStep
  split_ifs with hz
  · have hlen := hlit_len
    dsimp only [growth]
    nlinarith
  · have happ : (encList encNat (litRPN item.1 ++ acc ++
        [2 * (2 * Nat.pair p.1 (item.2 - 1) + 1) + 6])).length =
        (encList encNat (litRPN item.1)).length + (encList encNat acc).length +
          (2 * (encNat (2 * (2 * Nat.pair p.1 (item.2 - 1) + 1) + 6)).length + 1) := by
      simp only [encList_append, encList_cons, encList_nil, List.length_append, List.length_nil,
        length_frame]
    rw [happ]
    dsimp only [growth]
    nlinarith

private abbrev encClause : Clause ℕ ↪ List Bool :=
  encList (encPair encNat encBool)

private abbrev encClauseItem : (Clause ℕ × ℕ) ↪ List Bool :=
  encPair encClause encUnary

private theorem computableInPolyTime_satRPNStep_of (f : ℕ × Clause ℕ → List ℕ)
    (hf : ComputableInPolyTime f (encPair encUnary encClause) (encList encNat)) :
    ComputableInPolyTime
      (fun q : (Bool × List ℕ) × (Clause ℕ × ℕ) =>
        ((f (q.2.2, q.2.1) ++ [3, 4]) ++ q.1.2) ++ [4])
      (encPair (encPair encBool (encList encNat)) encClauseItem) (encList encNat) := by
  have hacc : ComputableInPolyTime
      (fun q : (Bool × List ℕ) × (Clause ℕ × ℕ) => q.1.2)
      (encPair (encPair encBool (encList encNat)) encClauseItem) (encList encNat) :=
    (ComputableInPolyTime.snd encBool (encList encNat)).comp'
      (ComputableInPolyTime.fst (encPair encBool (encList encNat)) encClauseItem)
  have hitem : ComputableInPolyTime
      (fun q : (Bool × List ℕ) × (Clause ℕ × ℕ) => q.2)
      (encPair (encPair encBool (encList encNat)) encClauseItem) encClauseItem :=
    ComputableInPolyTime.snd (encPair encBool (encList encNat)) encClauseItem
  have hswap : ComputableInPolyTime
      (fun q : (Bool × List ℕ) × (Clause ℕ × ℕ) => (q.2.2, q.2.1))
      (encPair (encPair encBool (encList encNat)) encClauseItem)
      (encPair encUnary encClause) :=
    ((ComputableInPolyTime.snd encClause encUnary).comp' hitem).prod
      ((ComputableInPolyTime.fst encClause encUnary).comp' hitem)
  have hf' : ComputableInPolyTime
      (fun q : (Bool × List ℕ) × (Clause ℕ × ℕ) => f (q.2.2, q.2.1))
      (encPair (encPair encBool (encList encNat)) encClauseItem) (encList encNat) :=
    hf.comp' hswap
  exact ((hf'.listAppend' (ComputableInPolyTime.const [3, 4])).listAppend' hacc).listAppend'
    (ComputableInPolyTime.const [4])

private theorem computableInPolyTime_satRPNStep :
    ComputableInPolyTime
      (fun q : (Bool × List ℕ) × (Clause ℕ × ℕ) => satRPNStep q.1.2 q.2)
      (encPair (encPair encBool (encList encNat)) encClauseItem) (encList encNat) := by
  have h := computableInPolyTime_satRPNStep_of (fun p => clauseRPN p.1 p.2)
    computableInPolyTime_clauseRPN
  have heq :
      (fun q : (Bool × List ℕ) × (Clause ℕ × ℕ) =>
        ((clauseRPN q.2.2 q.2.1 ++ [3, 4]) ++ q.1.2) ++ [4]) =
      (fun q => satRPNStep q.1.2 q.2) := by
    funext q; simp [satRPNStep, List.append_assoc]
  rwa [heq] at h

private theorem computableInPolyTime_satRPN :
    ComputableInPolyTime satRPN encCNF (encList encNat) := by
  have hlist : ComputableInPolyTime (fun φ : CNF ℕ => φ.zipIdx.reverse)
      (encList encClause) (encList encClauseItem) :=
    (ComputableInPolyTime.listReverse encClauseItem).comp
      (ComputableInPolyTime.zipIdx encClause)
  obtain ⟨cB, dB, hcB⟩ := computableInPolyTime_clauseRPN.polyBounded_length.exists_le
  have hpoly : PolyBounded (fun φ : CNF ℕ => (encList encClause φ).length)
      (fun φ => cB * (3 * (encList encClause φ).length + 2) ^ dB + 40) :=
    ((PolyBounded.const cB).mul
      ((((PolyBounded.const 3).mul PolyBounded.self).add (.const 2)).pow dB)).add (.const 40)
  have hfold : ComputableInPolyTime
      (fun φ : CNF ℕ => φ.zipIdx.reverse.foldl satRPNStep [1])
      (encList encClause) (encList encNat) := by
    refine ComputableInPolyTime.foldlWith_of_bounded_growth
      (encIn := encList encClause) (encP := encBool) (encA := encClauseItem)
      (encB := encList encNat) (encL := encList encClauseItem)
      (step := fun (_ : Bool) acc item => satRPNStep acc item)
      (ComputableInPolyTime.const false) hlist (ComputableInPolyTime.const [1])
      computableInPolyTime_satRPNStep hpoly fun φ acc item hmem => ?_
    have hmem_zip : item ∈ φ.zipIdx := List.mem_reverse.mp hmem
    have hzip := List.mem_zipIdx hmem_zip
    have hidx_le : item.2 < φ.length := by simpa using hzip.2.1
    have hmem_φ : item.1 ∈ φ := by rw [hzip.2.2]; exact List.getElem_mem _
    have harg_le : (encPair encUnary encClause (item.2, item.1)).length + 1 ≤
        3 * (encList encClause φ).length + 2 := by
      have h1 : (encUnary item.2).length ≤ (encList encClause φ).length := by
        have hlen := SizedListEncoding.length_le (encA := encClause)
          (encL := encList encClause) φ
        simp only [encUnary_apply, List.length_replicate]; omega
      have h2 : (encClause item.1).length ≤ (encList encClause φ).length :=
        SizedListEncoding.length_elem_le (encA := encClause)
          (encL := encList encClause) φ item.1 hmem_φ
      simp only [length_encPair]
      omega
    have hcl_le : (encList encNat (clauseRPN item.2 item.1)).length ≤
        cB * (3 * (encList encClause φ).length + 2) ^ dB :=
      (hcB (item.2, item.1)).trans
        (Nat.mul_le_mul_left cB (Nat.pow_le_pow_left harg_le dB))
    have h34 : (encList encNat [3, 4]).length ≤ 25 := by decide
    have h4 : (encList encNat [4]).length ≤ 15 := by decide
    unfold satRPNStep
    have happ : (encList encNat (clauseRPN item.2 item.1 ++ [3, 4] ++ acc ++ [4])).length =
        (encList encNat (clauseRPN item.2 item.1)).length + (encList encNat [3, 4]).length +
          (encList encNat acc).length + (encList encNat [4]).length := by
      simp only [encList_append, List.length_append]
    omega
  change ComputableInPolyTime satRPN (encList encClause) (encList encNat)
  exact hfold

/-- `satToPure` is computable in polynomial time under `encCNF` and `encPureWordInstance`. -/
theorem computableInPolyTime_satToPure :
    ComputableInPolyTime satToPure encCNF encPureWordInstance := by
  have hreg : ComputableInPolyTime satRegex encCNF encPureSRegex :=
    ComputableInPolyTime.of_enc_eq (g := satRegex) computableInPolyTime_satRPN fun φ => by
      simp [encPureSRegex, satRPN_eq_pureToRPN]
  exact hreg.prod computableInPolyTime_satWord

/-- `SAT` reduces in polynomial time to the pure sregex word problem. -/
theorem polyTimeReducible_SAT_pureWordProblem :
    PolyTimeReducible encCNF encPureWordInstance SAT pureWordProblem :=
  ⟨satToPure, computableInPolyTime_satToPure, mem_SAT_iff_satToPure_mem_pureWordProblem⟩

/-- **Section 5, Lemma `lem:NPhard` (`main.tex:728-746`, pure case)**: deciding `w ∈ s.lang` for a
pure sregex `s` and word `w` is `NP`-hard. -/
theorem pureWordProblem_npHard : NPHard encPureWordInstance pureWordProblem :=
  CookLevin.SAT_npHard.trans polyTimeReducible_SAT_pureWordProblem

/-- **Section 5, Lemma `lem:NPhard` (`main.tex:728-746`, full case)**: deciding `w ∈ s.lang` for a
full sregex `s` and word `w` is `NP`-hard. -/
theorem fullWordProblem_npHard : NPHard encFullWordInstance fullWordProblem :=
  pureWordProblem_npHard.trans polyTimeReducible_pureWordProblem_fullWordProblem

end SATReduction

end Papers.arxiv_2608_18007

end
