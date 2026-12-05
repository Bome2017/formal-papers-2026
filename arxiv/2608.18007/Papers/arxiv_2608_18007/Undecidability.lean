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
public import Mathlib.Computability.Halting
public import CslibFrontier.Computability.PostCorrespondence.Basic

import Papers.arxiv_2608_18007.Concretizations
import CslibFrontier.Computability.PostCorrespondence.Undecidable

/-!
# Undecidability of Intersection Non-Emptiness (Section 6, Theorem `thm:undec`)

This module formalizes Theorem `thm:undec` (`main.tex:820-826`): given two pure or full
synchronized regular expressions `s` and `r`, deciding whether `s.lang ∩ r.lang ≠ ∅` (equivalently
`s.lang ∩ r.lang = ∅`) is undecidable.

We establish canonical primitive-recursive postfix (RPN) encodings for `PureSRegex Bool ℕ` and
`FullSRegex Bool ℕ` (providing `Primcodable` instances reused by the complexity modules), and give
a direct primitive-recursive many-one reduction from Post's Correspondence Problem over `Bool`
(`Cslib.PostCorrespondence.not_computablePred_solvable_bool`).

## Main definitions

* `Papers.arxiv_2608_18007.pureToRPN`, `Papers.arxiv_2608_18007.fullToRPN`: canonical
  reverse-Polish token encodings of `PureSRegex Bool ℕ` and `FullSRegex Bool ℕ`.
* `Papers.arxiv_2608_18007.instPrimcodablePureSRegexBoolNat`,
  `Papers.arxiv_2608_18007.instPrimcodableFullSRegexBoolNat`: `Primcodable` instances.
* `Papers.arxiv_2608_18007.pcpToPurePair`: primitive-recursive reduction from binary PCP to
  pure sregex intersection non-emptiness.

## Main results

* `Papers.arxiv_2608_18007.not_computablePred_pure_inter_nonempty`,
  `Papers.arxiv_2608_18007.not_computablePred_pure_inter_empty`: Theorem `thm:undec` for pure
  sregexes.
* `Papers.arxiv_2608_18007.not_computablePred_full_inter_nonempty`,
  `Papers.arxiv_2608_18007.not_computablePred_full_inter_empty`: Theorem `thm:undec` for full
  sregexes.

## References

* Lukas Grätz, *A Denotational Semantics for Synchronized Regular Expressions (extended version)*,
  arXiv:2608.18007, Section 6 (Theorem `thm:undec`).
-/

public section

namespace Papers.arxiv_2608_18007

open Cslib.PostCorrespondence

/-! ### Canonical Reverse-Polish (RPN) Encodings and `Primcodable` Instances -/

section RPNEncoding

/-- Postfix (reverse-Polish) token encoding of a pure sregex over `Bool` with `ℕ` labels:
`0 = ∅`, `1 = ε`, `2 = char false`, `3 = char true`, `4 = concat`,
`2 * l + 6 = alt l`, `2 * l + 7 = star l`. -/
@[expose] def pureToRPN : PureSRegex Bool ℕ → List ℕ
  | .empty => [0]
  | .epsilon => [1]
  | .char false => [2]
  | .char true => [3]
  | .concat r s => pureToRPN r ++ pureToRPN s ++ [4]
  | .alt l r s => pureToRPN r ++ pureToRPN s ++ [2 * l + 6]
  | .star l r => pureToRPN r ++ [2 * l + 7]

@[simp] theorem pureToRPN_empty : pureToRPN .empty = [0] := rfl
@[simp] theorem pureToRPN_epsilon : pureToRPN .epsilon = [1] := rfl
@[simp] theorem pureToRPN_char_false : pureToRPN (.char false) = [2] := rfl
@[simp] theorem pureToRPN_char_true : pureToRPN (.char true) = [3] := rfl
@[simp] theorem pureToRPN_concat (r s : PureSRegex Bool ℕ) :
    pureToRPN (r.concat s) = pureToRPN r ++ pureToRPN s ++ [4] := rfl
@[simp] theorem pureToRPN_alt (l : ℕ) (r s : PureSRegex Bool ℕ) :
    pureToRPN (.alt l r s) = pureToRPN r ++ pureToRPN s ++ [2 * l + 6] := rfl
@[simp] theorem pureToRPN_star (l : ℕ) (r : PureSRegex Bool ℕ) :
    pureToRPN (.star l r) = pureToRPN r ++ [2 * l + 7] := rfl

/-- Postfix (reverse-Polish) token encoding of a full sregex over `Bool` with `ℕ` labels:
extends `pureToRPN` with token `5 = up`. -/
@[expose] def fullToRPN : FullSRegex Bool ℕ → List ℕ
  | .empty => [0]
  | .epsilon => [1]
  | .char false => [2]
  | .char true => [3]
  | .concat r s => fullToRPN r ++ fullToRPN s ++ [4]
  | .up r => fullToRPN r ++ [5]
  | .alt l r s => fullToRPN r ++ fullToRPN s ++ [2 * l + 6]
  | .star l r => fullToRPN r ++ [2 * l + 7]

@[simp] theorem fullToRPN_empty : fullToRPN .empty = [0] := rfl
@[simp] theorem fullToRPN_epsilon : fullToRPN .epsilon = [1] := rfl
@[simp] theorem fullToRPN_char_false : fullToRPN (.char false) = [2] := rfl
@[simp] theorem fullToRPN_char_true : fullToRPN (.char true) = [3] := rfl
@[simp] theorem fullToRPN_concat (r s : FullSRegex Bool ℕ) :
    fullToRPN (r.concat s) = fullToRPN r ++ fullToRPN s ++ [4] := rfl
@[simp] theorem fullToRPN_up (r : FullSRegex Bool ℕ) :
    fullToRPN r.up = fullToRPN r ++ [5] := rfl
@[simp] theorem fullToRPN_alt (l : ℕ) (r s : FullSRegex Bool ℕ) :
    fullToRPN (.alt l r s) = fullToRPN r ++ fullToRPN s ++ [2 * l + 6] := rfl
@[simp] theorem fullToRPN_star (l : ℕ) (r : FullSRegex Bool ℕ) :
    fullToRPN (.star l r) = fullToRPN r ++ [2 * l + 7] := rfl

/-- Embedding a pure sregex as a full sregex preserves its RPN token stream verbatim. -/
theorem fullToRPN_ofPure (s : PureSRegex Bool ℕ) :
    fullToRPN (FullSRegex.ofPure s) = pureToRPN s := by
  induction s with
  | empty | epsilon => rfl
  | char a => cases a <;> rfl
  | concat r t ihr iht => simp [ihr, iht]
  | alt l r t ihr iht => simp [ihr, iht]
  | star l r ihr => simp [ihr]

/-- Length of `pureToRPN s` equals `s.size`. -/
theorem length_pureToRPN (s : PureSRegex Bool ℕ) : (pureToRPN s).length = s.size := by
  induction s with
  | empty | epsilon => rfl
  | char a => cases a <;> rfl
  | concat r t ihr iht => simp [pureToRPN, ihr, iht]; omega
  | alt l r t ihr iht => simp [pureToRPN, ihr, iht]; omega
  | star l r ihr => simp [pureToRPN, ihr]

/-- Length of `fullToRPN s` equals `s.size`. -/
theorem length_fullToRPN (s : FullSRegex Bool ℕ) : (fullToRPN s).length = s.size := by
  induction s with
  | empty | epsilon => rfl
  | char a => cases a <;> rfl
  | concat r t ihr iht => simp [fullToRPN, ihr, iht]; omega
  | up r ihr => simp [fullToRPN, ihr]
  | alt l r t ihr iht => simp [fullToRPN, ihr, iht]; omega
  | star l r ihr => simp [fullToRPN, ihr]

/-- Single-token stack-depth transition for validating pure RPN streams (`0` = invalid,
`k + 1` = valid stack of height `k`). -/
@[expose] def rpnDepthStepPure (d tok : ℕ) : ℕ :=
  if d = 0 then 0
  else if tok < 4 then d + 1
  else if tok = 4 then if 3 ≤ d then d - 1 else 0
  else if tok = 5 then 0
  else if tok % 2 = 0 then if 3 ≤ d then d - 1 else 0
  else if 2 ≤ d then d else 0

/-- Single-token stack-depth transition for validating full RPN streams (`0` = invalid,
`k + 1` = valid stack of height `k`). -/
@[expose] def rpnDepthStepFull (d tok : ℕ) : ℕ :=
  if d = 0 then 0
  else if tok < 4 then d + 1
  else if tok = 4 then if 3 ≤ d then d - 1 else 0
  else if tok = 5 then if 2 ≤ d then d else 0
  else if tok % 2 = 0 then if 3 ≤ d then d - 1 else 0
  else if 2 ≤ d then d else 0

/-- Boolean validity predicate for pure RPN token lists. -/
@[expose] def isValidPureRPN (ts : List ℕ) : Prop :=
  ts.foldl rpnDepthStepPure 1 = 2

/-- Boolean validity predicate for full RPN token lists. -/
@[expose] def isValidFullRPN (ts : List ℕ) : Prop :=
  ts.foldl rpnDepthStepFull 1 = 2

instance instDecidablePredIsValidPureRPN : DecidablePred isValidPureRPN :=
  fun ts => inferInstanceAs (Decidable (ts.foldl rpnDepthStepPure 1 = 2))

instance instDecidablePredIsValidFullRPN : DecidablePred isValidFullRPN :=
  fun ts => inferInstanceAs (Decidable (ts.foldl rpnDepthStepFull 1 = 2))

private def rpnExecStepPure (stk : List (PureSRegex Bool ℕ)) (tok : ℕ) :
    Option (List (PureSRegex Bool ℕ)) :=
  if tok = 0 then some (.empty :: stk)
  else if tok = 1 then some (.epsilon :: stk)
  else if tok = 2 then some (.char false :: stk)
  else if tok = 3 then some (.char true :: stk)
  else if tok = 4 then
    match stk with
    | s₂ :: s₁ :: rest => some (.concat s₁ s₂ :: rest)
    | _ => none
  else if tok = 5 then none
  else if tok % 2 = 0 then
    match stk with
    | s₂ :: s₁ :: rest => some (.alt ((tok - 6) / 2) s₁ s₂ :: rest)
    | _ => none
  else
    match stk with
    | s₁ :: rest => some (.star ((tok - 7) / 2) s₁ :: rest)
    | _ => none

private def rpnExecStepFull (stk : List (FullSRegex Bool ℕ)) (tok : ℕ) :
    Option (List (FullSRegex Bool ℕ)) :=
  if tok = 0 then some (.empty :: stk)
  else if tok = 1 then some (.epsilon :: stk)
  else if tok = 2 then some (.char false :: stk)
  else if tok = 3 then some (.char true :: stk)
  else if tok = 4 then
    match stk with
    | s₂ :: s₁ :: rest => some (.concat s₁ s₂ :: rest)
    | _ => none
  else if tok = 5 then
    match stk with
    | s₁ :: rest => some (.up s₁ :: rest)
    | _ => none
  else if tok % 2 = 0 then
    match stk with
    | s₂ :: s₁ :: rest => some (.alt ((tok - 6) / 2) s₁ s₂ :: rest)
    | _ => none
  else
    match stk with
    | s₁ :: rest => some (.star ((tok - 7) / 2) s₁ :: rest)
    | _ => none

private theorem foldl_rpnDepthStepPure_zero (ts : List ℕ) :
    ts.foldl rpnDepthStepPure 0 = 0 := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [rpnDepthStepPure, ih]

private theorem foldl_rpnDepthStepFull_zero (ts : List ℕ) :
    ts.foldl rpnDepthStepFull 0 = 0 := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [rpnDepthStepFull, ih]

private theorem rpnExecStepPure_depth (stk : List (PureSRegex Bool ℕ)) (tok : ℕ) :
    ((rpnExecStepPure stk tok).map (fun l => l.length + 1)).getD 0 =
      rpnDepthStepPure (stk.length + 1) tok := by
  unfold rpnExecStepPure rpnDepthStepPure
  by_cases h0 : tok = 0
  · subst h0; simp
  by_cases h1 : tok = 1
  · subst h1; simp
  by_cases h2 : tok = 2
  · subst h2; simp
  by_cases h3 : tok = 3
  · subst h3; simp
  have hge4 : ¬ tok < 4 := by omega
  by_cases h4 : tok = 4
  · subst h4
    cases stk with
    | nil => simp
    | cons a stk' =>
      cases stk' with
      | nil => simp
      | cons b rest => simp
  by_cases h5 : tok = 5
  · subst h5; simp
  by_cases hev : tok % 2 = 0
  · simp only [h0, h1, h2, h3, h4, h5, hge4, hev, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero,
      and_false]
    cases stk with
    | nil => simp
    | cons a stk' =>
      cases stk' with
      | nil => simp
      | cons b rest => simp
  · simp only [h0, h1, h2, h3, h4, h5, hge4, hev, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero,
      and_false]
    cases stk with
    | nil => simp
    | cons a rest => simp

private theorem rpnExecStepFull_depth (stk : List (FullSRegex Bool ℕ)) (tok : ℕ) :
    ((rpnExecStepFull stk tok).map (fun l => l.length + 1)).getD 0 =
      rpnDepthStepFull (stk.length + 1) tok := by
  unfold rpnExecStepFull rpnDepthStepFull
  by_cases h0 : tok = 0
  · subst h0; simp
  by_cases h1 : tok = 1
  · subst h1; simp
  by_cases h2 : tok = 2
  · subst h2; simp
  by_cases h3 : tok = 3
  · subst h3; simp
  have hge4 : ¬ tok < 4 := by omega
  by_cases h4 : tok = 4
  · subst h4
    cases stk with
    | nil => simp
    | cons a stk' =>
      cases stk' with
      | nil => simp
      | cons b rest => simp
  by_cases h5 : tok = 5
  · subst h5
    cases stk with
    | nil => simp
    | cons a rest => simp
  by_cases hev : tok % 2 = 0
  · simp only [h0, h1, h2, h3, h4, h5, hge4, hev, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero,
      and_false]
    cases stk with
    | nil => simp
    | cons a stk' =>
      cases stk' with
      | nil => simp
      | cons b rest => simp
  · simp only [h0, h1, h2, h3, h4, h5, hge4, hev, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero,
      and_false]
    cases stk with
    | nil => simp
    | cons a rest => simp

private theorem foldlM_rpnExecStepPure_depth (ts : List ℕ) (stk : List (PureSRegex Bool ℕ)) :
    ((ts.foldlM rpnExecStepPure stk).map (fun l => l.length + 1)).getD 0 =
      ts.foldl rpnDepthStepPure (stk.length + 1) := by
  induction ts generalizing stk with
  | nil => rfl
  | cons tok ts ih =>
    simp only [List.foldlM_cons, List.foldl_cons]
    have hstep := rpnExecStepPure_depth stk tok
    cases h : rpnExecStepPure stk tok with
    | none =>
      rw [h] at hstep
      simp only [Option.map_none, Option.getD_none] at hstep
      rw [← hstep, foldl_rpnDepthStepPure_zero]
      rfl
    | some stk' =>
      rw [h] at hstep
      simp only [Option.map_some, Option.getD_some] at hstep
      rw [← hstep]
      exact ih stk'

private theorem foldlM_rpnExecStepFull_depth (ts : List ℕ) (stk : List (FullSRegex Bool ℕ)) :
    ((ts.foldlM rpnExecStepFull stk).map (fun l => l.length + 1)).getD 0 =
      ts.foldl rpnDepthStepFull (stk.length + 1) := by
  induction ts generalizing stk with
  | nil => rfl
  | cons tok ts ih =>
    simp only [List.foldlM_cons, List.foldl_cons]
    have hstep := rpnExecStepFull_depth stk tok
    cases h : rpnExecStepFull stk tok with
    | none =>
      rw [h] at hstep
      simp only [Option.map_none, Option.getD_none] at hstep
      rw [← hstep, foldl_rpnDepthStepFull_zero]
      rfl
    | some stk' =>
      rw [h] at hstep
      simp only [Option.map_some, Option.getD_some] at hstep
      rw [← hstep]
      exact ih stk'

private theorem foldlM_rpnExecStepPure_pureToRPN (s : PureSRegex Bool ℕ)
    (stk : List (PureSRegex Bool ℕ)) :
    (pureToRPN s).foldlM rpnExecStepPure stk = some (s :: stk) := by
  induction s generalizing stk with
  | empty => rfl
  | epsilon => rfl
  | char a => cases a <;> rfl
  | concat r t ihr iht =>
    simp only [pureToRPN, List.foldlM_append, ihr, iht]
    rfl
  | alt l r t ihr iht =>
    simp only [pureToRPN, List.foldlM_append, ihr, iht]
    simp only [List.foldlM_cons, List.foldlM_nil, rpnExecStepPure]
    have h1 : ¬ 2 * l + 6 = 1 := by omega
    have h2 : ¬ 2 * l + 6 = 2 := by omega
    have h3 : ¬ 2 * l + 6 = 3 := by omega
    have h4 : ¬ 2 * l + 6 = 4 := by omega
    have h5 : ¬ 2 * l + 6 = 5 := by omega
    have hev : (2 * l + 6) % 2 = 0 := by omega
    simp [h1, h2, h3, h4, h5, hev]
  | star l r ihr =>
    simp only [pureToRPN, List.foldlM_append, ihr]
    simp only [List.foldlM_cons, List.foldlM_nil, rpnExecStepPure]
    have h1 : ¬ 2 * l + 7 = 1 := by omega
    have h2 : ¬ 2 * l + 7 = 2 := by omega
    have h3 : ¬ 2 * l + 7 = 3 := by omega
    have h4 : ¬ 2 * l + 7 = 4 := by omega
    have h5 : ¬ 2 * l + 7 = 5 := by omega
    simp [h1, h2, h3, h4, h5]

private theorem foldlM_rpnExecStepFull_fullToRPN (s : FullSRegex Bool ℕ)
    (stk : List (FullSRegex Bool ℕ)) :
    (fullToRPN s).foldlM rpnExecStepFull stk = some (s :: stk) := by
  induction s generalizing stk with
  | empty => rfl
  | epsilon => rfl
  | char a => cases a <;> rfl
  | concat r t ihr iht =>
    simp only [fullToRPN, List.foldlM_append, ihr, iht]
    rfl
  | up r ihr =>
    simp only [fullToRPN, List.foldlM_append, ihr]
    rfl
  | alt l r t ihr iht =>
    simp only [fullToRPN, List.foldlM_append, ihr, iht]
    simp only [List.foldlM_cons, List.foldlM_nil, rpnExecStepFull]
    have h1 : ¬ 2 * l + 6 = 1 := by omega
    have h2 : ¬ 2 * l + 6 = 2 := by omega
    have h3 : ¬ 2 * l + 6 = 3 := by omega
    have h4 : ¬ 2 * l + 6 = 4 := by omega
    have h5 : ¬ 2 * l + 6 = 5 := by omega
    have hev : (2 * l + 6) % 2 = 0 := by omega
    simp [h1, h2, h3, h4, h5, hev]
  | star l r ihr =>
    simp only [fullToRPN, List.foldlM_append, ihr]
    simp only [List.foldlM_cons, List.foldlM_nil, rpnExecStepFull]
    have h1 : ¬ 2 * l + 7 = 1 := by omega
    have h2 : ¬ 2 * l + 7 = 2 := by omega
    have h3 : ¬ 2 * l + 7 = 3 := by omega
    have h4 : ¬ 2 * l + 7 = 4 := by omega
    have h5 : ¬ 2 * l + 7 = 5 := by omega
    simp [h1, h2, h3, h4, h5]

private theorem rpnExecStepPure_tokens {stk stk' : List (PureSRegex Bool ℕ)} {tok : ℕ}
    (h : rpnExecStepPure stk tok = some stk') :
    stk'.reverse.flatMap pureToRPN = stk.reverse.flatMap pureToRPN ++ [tok] := by
  unfold rpnExecStepPure at h
  by_cases h0 : tok = 0
  · subst h0; simp only [↓reduceIte, Option.some.injEq] at h; subst h; simp [pureToRPN]
  by_cases h1 : tok = 1
  · subst h1; simp only [h0, ↓reduceIte, Option.some.injEq] at h; subst h; simp [pureToRPN]
  by_cases h2 : tok = 2
  · subst h2; simp only [h0, h1, ↓reduceIte, Option.some.injEq] at h; subst h; simp [pureToRPN]
  by_cases h3 : tok = 3
  · subst h3; simp only [h0, h1, h2, ↓reduceIte, Option.some.injEq] at h; subst h; simp [pureToRPN]
  by_cases h4 : tok = 4
  · subst h4
    simp only [h0, h1, h2, h3, ↓reduceIte] at h
    cases stk with
    | nil => cases h
    | cons s₂ rest₁ =>
      cases rest₁ with
      | nil => cases h
      | cons s₁ rest =>
        simp only [Option.some.injEq] at h; subst h
        simp [pureToRPN, List.append_assoc]
  by_cases h5 : tok = 5
  · subst h5; simp [h0, h1, h2, h3, h4] at h
  by_cases hev : tok % 2 = 0
  · simp only [h0, h1, h2, h3, h4, h5, hev, ↓reduceIte] at h
    cases stk with
    | nil => cases h
    | cons s₂ rest₁ =>
      cases rest₁ with
      | nil => cases h
      | cons s₁ rest =>
        simp only [Option.some.injEq] at h; subst h
        have htok : 2 * ((tok - 6) / 2) + 6 = tok := by omega
        simp [pureToRPN, htok, List.append_assoc]
  · simp only [h0, h1, h2, h3, h4, h5, hev, ↓reduceIte] at h
    cases stk with
    | nil => cases h
    | cons s₁ rest =>
      simp only [Option.some.injEq] at h; subst h
      have htok : 2 * ((tok - 7) / 2) + 7 = tok := by omega
      simp [pureToRPN, htok, List.append_assoc]

private theorem rpnExecStepFull_tokens {stk stk' : List (FullSRegex Bool ℕ)} {tok : ℕ}
    (h : rpnExecStepFull stk tok = some stk') :
    stk'.reverse.flatMap fullToRPN = stk.reverse.flatMap fullToRPN ++ [tok] := by
  unfold rpnExecStepFull at h
  by_cases h0 : tok = 0
  · subst h0; simp only [↓reduceIte, Option.some.injEq] at h; subst h; simp [fullToRPN]
  by_cases h1 : tok = 1
  · subst h1; simp only [h0, ↓reduceIte, Option.some.injEq] at h; subst h; simp [fullToRPN]
  by_cases h2 : tok = 2
  · subst h2; simp only [h0, h1, ↓reduceIte, Option.some.injEq] at h; subst h; simp [fullToRPN]
  by_cases h3 : tok = 3
  · subst h3; simp only [h0, h1, h2, ↓reduceIte, Option.some.injEq] at h; subst h; simp [fullToRPN]
  by_cases h4 : tok = 4
  · subst h4
    simp only [h0, h1, h2, h3, ↓reduceIte] at h
    cases stk with
    | nil => cases h
    | cons s₂ rest₁ =>
      cases rest₁ with
      | nil => cases h
      | cons s₁ rest =>
        simp only [Option.some.injEq] at h; subst h
        simp [fullToRPN, List.append_assoc]
  by_cases h5 : tok = 5
  · subst h5
    simp only [h0, h1, h2, h3, h4, ↓reduceIte] at h
    cases stk with
    | nil => cases h
    | cons s₁ rest =>
      simp only [Option.some.injEq] at h; subst h
      simp [fullToRPN, List.append_assoc]
  by_cases hev : tok % 2 = 0
  · simp only [h0, h1, h2, h3, h4, h5, hev, ↓reduceIte] at h
    cases stk with
    | nil => cases h
    | cons s₂ rest₁ =>
      cases rest₁ with
      | nil => cases h
      | cons s₁ rest =>
        simp only [Option.some.injEq] at h; subst h
        have htok : 2 * ((tok - 6) / 2) + 6 = tok := by omega
        simp [fullToRPN, htok, List.append_assoc]
  · simp only [h0, h1, h2, h3, h4, h5, hev, ↓reduceIte] at h
    cases stk with
    | nil => cases h
    | cons s₁ rest =>
      simp only [Option.some.injEq] at h; subst h
      have htok : 2 * ((tok - 7) / 2) + 7 = tok := by omega
      simp [fullToRPN, htok, List.append_assoc]

private theorem foldlM_rpnExecStepPure_tokens {ts : List ℕ}
    {stk stk' : List (PureSRegex Bool ℕ)}
    (h : ts.foldlM rpnExecStepPure stk = some stk') :
    stk'.reverse.flatMap pureToRPN = stk.reverse.flatMap pureToRPN ++ ts := by
  induction ts generalizing stk with
  | nil =>
    simp only [List.foldlM_nil] at h
    cases h; simp
  | cons tok ts ih =>
    simp only [List.foldlM_cons] at h
    cases h1 : rpnExecStepPure stk tok with
    | none => rw [h1] at h; cases h
    | some stk₁ =>
      rw [h1] at h
      change ts.foldlM rpnExecStepPure stk₁ = some stk' at h
      rw [ih h, rpnExecStepPure_tokens h1, List.append_assoc]
      rfl

private theorem foldlM_rpnExecStepFull_tokens {ts : List ℕ}
    {stk stk' : List (FullSRegex Bool ℕ)}
    (h : ts.foldlM rpnExecStepFull stk = some stk') :
    stk'.reverse.flatMap fullToRPN = stk.reverse.flatMap fullToRPN ++ ts := by
  induction ts generalizing stk with
  | nil =>
    simp only [List.foldlM_nil] at h
    cases h; simp
  | cons tok ts ih =>
    simp only [List.foldlM_cons] at h
    cases h1 : rpnExecStepFull stk tok with
    | none => rw [h1] at h; cases h
    | some stk₁ =>
      rw [h1] at h
      change ts.foldlM rpnExecStepFull stk₁ = some stk' at h
      rw [ih h, rpnExecStepFull_tokens h1, List.append_assoc]
      rfl

/-- `pureToRPN` always produces a valid pure RPN token list. -/
theorem isValidPureRPN_pureToRPN (s : PureSRegex Bool ℕ) : isValidPureRPN (pureToRPN s) := by
  have h := foldlM_rpnExecStepPure_depth (pureToRPN s) []
  rw [foldlM_rpnExecStepPure_pureToRPN] at h
  exact h.symm

/-- `fullToRPN` always produces a valid full RPN token list. -/
theorem isValidFullRPN_fullToRPN (s : FullSRegex Bool ℕ) : isValidFullRPN (fullToRPN s) := by
  have h := foldlM_rpnExecStepFull_depth (fullToRPN s) []
  rw [foldlM_rpnExecStepFull_fullToRPN] at h
  exact h.symm

/-- `pureToRPN` is injective. -/
theorem pureToRPN_injective : Function.Injective pureToRPN := by
  intro s₁ s₂ h
  have h1 := foldlM_rpnExecStepPure_pureToRPN s₁ []
  have h2 := foldlM_rpnExecStepPure_pureToRPN s₂ []
  rw [h] at h1
  have h3 := h1.symm.trans h2
  simpa using h3

/-- `fullToRPN` is injective. -/
theorem fullToRPN_injective : Function.Injective fullToRPN := by
  intro s₁ s₂ h
  have h1 := foldlM_rpnExecStepFull_fullToRPN s₁ []
  have h2 := foldlM_rpnExecStepFull_fullToRPN s₂ []
  rw [h] at h1
  have h3 := h1.symm.trans h2
  simpa using h3

/-- Decode a valid pure RPN token stream into the unique `PureSRegex Bool ℕ` it encodes. -/
def pureOfValidRPN (t : { ts : List ℕ // isValidPureRPN ts }) : PureSRegex Bool ℕ :=
  match h : t.1.foldlM rpnExecStepPure [] with
  | some [s] => s
  | some [] =>
    absurd (show (1 : ℕ) = 2 by
      have hd := foldlM_rpnExecStepPure_depth t.1 []
      rw [h] at hd
      have ht : t.1.foldl rpnDepthStepPure 1 = 2 := t.2
      simpa using hd.trans ht) (by decide)
  | some (_ :: _ :: rest) =>
    absurd (show rest.length + 3 = 2 by
      have hd := foldlM_rpnExecStepPure_depth t.1 []
      rw [h] at hd
      have ht : t.1.foldl rpnDepthStepPure 1 = 2 := t.2
      have := hd.trans ht
      simp at this) (by omega)
  | none =>
    absurd (show (0 : ℕ) = 2 by
      have hd := foldlM_rpnExecStepPure_depth t.1 []
      rw [h] at hd
      have ht : t.1.foldl rpnDepthStepPure 1 = 2 := t.2
      simpa using hd.trans ht) (by decide)

/-- Decode a valid full RPN token stream into the unique `FullSRegex Bool ℕ` it encodes. -/
def fullOfValidRPN (t : { ts : List ℕ // isValidFullRPN ts }) : FullSRegex Bool ℕ :=
  match h : t.1.foldlM rpnExecStepFull [] with
  | some [s] => s
  | some [] =>
    absurd (show (1 : ℕ) = 2 by
      have hd := foldlM_rpnExecStepFull_depth t.1 []
      rw [h] at hd
      have ht : t.1.foldl rpnDepthStepFull 1 = 2 := t.2
      simpa using hd.trans ht) (by decide)
  | some (_ :: _ :: rest) =>
    absurd (show rest.length + 3 = 2 by
      have hd := foldlM_rpnExecStepFull_depth t.1 []
      rw [h] at hd
      have ht : t.1.foldl rpnDepthStepFull 1 = 2 := t.2
      have := hd.trans ht
      simp at this) (by omega)
  | none =>
    absurd (show (0 : ℕ) = 2 by
      have hd := foldlM_rpnExecStepFull_depth t.1 []
      rw [h] at hd
      have ht : t.1.foldl rpnDepthStepFull 1 = 2 := t.2
      simpa using hd.trans ht) (by decide)

/-- Exact equivalence between `PureSRegex Bool ℕ` and valid pure RPN token lists. -/
def pureEquivValidRPN : PureSRegex Bool ℕ ≃ { ts : List ℕ // isValidPureRPN ts } where
  toFun s := ⟨pureToRPN s, isValidPureRPN_pureToRPN s⟩
  invFun := pureOfValidRPN
  left_inv s := by
    unfold pureOfValidRPN
    split <;> rename_i h
    · rw [foldlM_rpnExecStepPure_pureToRPN] at h
      cases h; rfl
    · rw [foldlM_rpnExecStepPure_pureToRPN] at h; cases h
    · rw [foldlM_rpnExecStepPure_pureToRPN] at h; cases h
    · rw [foldlM_rpnExecStepPure_pureToRPN] at h; cases h
  right_inv t := by
    apply Subtype.ext
    dsimp only
    unfold pureOfValidRPN
    have ht : t.1.foldl rpnDepthStepPure 1 = 2 := t.2
    split <;> rename_i h
    · have htok := foldlM_rpnExecStepPure_tokens h
      simpa using htok
    · have hd := foldlM_rpnExecStepPure_depth t.1 []
      rw [h] at hd
      have hbad : (1 : ℕ) = 2 := by simpa using hd.trans ht
      exact absurd hbad (by decide)
    · have hd := foldlM_rpnExecStepPure_depth t.1 []
      rw [h] at hd
      have hbad := hd.trans ht
      simp only [Option.map_some, Option.getD_some, List.length_cons] at hbad
      omega
    · have hd := foldlM_rpnExecStepPure_depth t.1 []
      rw [h] at hd
      have hbad : (0 : ℕ) = 2 := by simpa using hd.trans ht
      exact absurd hbad (by decide)

/-- Exact equivalence between `FullSRegex Bool ℕ` and valid full RPN token lists. -/
def fullEquivValidRPN : FullSRegex Bool ℕ ≃ { ts : List ℕ // isValidFullRPN ts } where
  toFun s := ⟨fullToRPN s, isValidFullRPN_fullToRPN s⟩
  invFun := fullOfValidRPN
  left_inv s := by
    unfold fullOfValidRPN
    split <;> rename_i h
    · rw [foldlM_rpnExecStepFull_fullToRPN] at h
      cases h; rfl
    · rw [foldlM_rpnExecStepFull_fullToRPN] at h; cases h
    · rw [foldlM_rpnExecStepFull_fullToRPN] at h; cases h
    · rw [foldlM_rpnExecStepFull_fullToRPN] at h; cases h
  right_inv t := by
    apply Subtype.ext
    dsimp only
    unfold fullOfValidRPN
    have ht : t.1.foldl rpnDepthStepFull 1 = 2 := t.2
    split <;> rename_i h
    · have htok := foldlM_rpnExecStepFull_tokens h
      simpa using htok
    · have hd := foldlM_rpnExecStepFull_depth t.1 []
      rw [h] at hd
      have hbad : (1 : ℕ) = 2 := by simpa using hd.trans ht
      exact absurd hbad (by decide)
    · have hd := foldlM_rpnExecStepFull_depth t.1 []
      rw [h] at hd
      have hbad := hd.trans ht
      simp only [Option.map_some, Option.getD_some, List.length_cons] at hbad
      omega
    · have hd := foldlM_rpnExecStepFull_depth t.1 []
      rw [h] at hd
      have hbad : (0 : ℕ) = 2 := by simpa using hd.trans ht
      exact absurd hbad (by decide)

private theorem primrec₂_rpnDepthStepPure : Primrec₂ rpnDepthStepPure := by
  unfold rpnDepthStepPure
  have hd0 : PrimrecPred (fun p : ℕ × ℕ => p.1 = 0) :=
    Primrec.eq.comp Primrec.fst (Primrec.const 0)
  have hlt4 : PrimrecPred (fun p : ℕ × ℕ => p.2 < 4) :=
    Primrec.nat_lt.comp Primrec.snd (Primrec.const 4)
  have heq4 : PrimrecPred (fun p : ℕ × ℕ => p.2 = 4) :=
    Primrec.eq.comp Primrec.snd (Primrec.const 4)
  have heq5 : PrimrecPred (fun p : ℕ × ℕ => p.2 = 5) :=
    Primrec.eq.comp Primrec.snd (Primrec.const 5)
  have hev : PrimrecPred (fun p : ℕ × ℕ => p.2 % 2 = 0) :=
    Primrec.eq.comp (Primrec.nat_mod.comp Primrec.snd (Primrec.const 2)) (Primrec.const 0)
  have h3 : PrimrecPred (fun p : ℕ × ℕ => 3 ≤ p.1) :=
    Primrec.nat_le.comp (Primrec.const 3) Primrec.fst
  have h2 : PrimrecPred (fun p : ℕ × ℕ => 2 ≤ p.1) :=
    Primrec.nat_le.comp (Primrec.const 2) Primrec.fst
  have hdec : Primrec (fun p : ℕ × ℕ => p.1 - 1) :=
    Primrec.nat_sub.comp Primrec.fst (Primrec.const 1)
  have hinc : Primrec (fun p : ℕ × ℕ => p.1 + 1) :=
    Primrec.nat_add.comp Primrec.fst (Primrec.const 1)
  exact Primrec.ite hd0 (Primrec.const 0) <|
    Primrec.ite hlt4 hinc <|
    Primrec.ite heq4 (Primrec.ite h3 hdec (Primrec.const 0)) <|
    Primrec.ite heq5 (Primrec.const 0) <|
    Primrec.ite hev (Primrec.ite h3 hdec (Primrec.const 0)) <|
    Primrec.ite h2 Primrec.fst (Primrec.const 0)

private theorem primrec₂_rpnDepthStepFull : Primrec₂ rpnDepthStepFull := by
  unfold rpnDepthStepFull
  have hd0 : PrimrecPred (fun p : ℕ × ℕ => p.1 = 0) :=
    Primrec.eq.comp Primrec.fst (Primrec.const 0)
  have hlt4 : PrimrecPred (fun p : ℕ × ℕ => p.2 < 4) :=
    Primrec.nat_lt.comp Primrec.snd (Primrec.const 4)
  have heq4 : PrimrecPred (fun p : ℕ × ℕ => p.2 = 4) :=
    Primrec.eq.comp Primrec.snd (Primrec.const 4)
  have heq5 : PrimrecPred (fun p : ℕ × ℕ => p.2 = 5) :=
    Primrec.eq.comp Primrec.snd (Primrec.const 5)
  have hev : PrimrecPred (fun p : ℕ × ℕ => p.2 % 2 = 0) :=
    Primrec.eq.comp (Primrec.nat_mod.comp Primrec.snd (Primrec.const 2)) (Primrec.const 0)
  have h3 : PrimrecPred (fun p : ℕ × ℕ => 3 ≤ p.1) :=
    Primrec.nat_le.comp (Primrec.const 3) Primrec.fst
  have h2 : PrimrecPred (fun p : ℕ × ℕ => 2 ≤ p.1) :=
    Primrec.nat_le.comp (Primrec.const 2) Primrec.fst
  have hdec : Primrec (fun p : ℕ × ℕ => p.1 - 1) :=
    Primrec.nat_sub.comp Primrec.fst (Primrec.const 1)
  have hinc : Primrec (fun p : ℕ × ℕ => p.1 + 1) :=
    Primrec.nat_add.comp Primrec.fst (Primrec.const 1)
  exact Primrec.ite hd0 (Primrec.const 0) <|
    Primrec.ite hlt4 hinc <|
    Primrec.ite heq4 (Primrec.ite h3 hdec (Primrec.const 0)) <|
    Primrec.ite heq5 (Primrec.ite h2 Primrec.fst (Primrec.const 0)) <|
    Primrec.ite hev (Primrec.ite h3 hdec (Primrec.const 0)) <|
    Primrec.ite h2 Primrec.fst (Primrec.const 0)

/-- `isValidPureRPN` is primitive recursive. -/
theorem primrecPred_isValidPureRPN : PrimrecPred isValidPureRPN :=
  Primrec.eq.comp
    (Primrec.list_foldl Primrec.id (Primrec.const 1)
      (show Primrec₂ (fun (_ : List ℕ) (p : ℕ × ℕ) => rpnDepthStepPure p.1 p.2) from
        primrec₂_rpnDepthStepPure.comp (Primrec.fst.comp Primrec.snd)
          (Primrec.snd.comp Primrec.snd)))
    (Primrec.const 2)

/-- `isValidFullRPN` is primitive recursive. -/
theorem primrecPred_isValidFullRPN : PrimrecPred isValidFullRPN :=
  Primrec.eq.comp
    (Primrec.list_foldl Primrec.id (Primrec.const 1)
      (show Primrec₂ (fun (_ : List ℕ) (p : ℕ × ℕ) => rpnDepthStepFull p.1 p.2) from
        primrec₂_rpnDepthStepFull.comp (Primrec.fst.comp Primrec.snd)
          (Primrec.snd.comp Primrec.snd)))
    (Primrec.const 2)

/-- Canonical `Primcodable` instance on `PureSRegex Bool ℕ` via valid RPN token lists. -/
instance instPrimcodablePureSRegexBoolNat : Primcodable (PureSRegex Bool ℕ) :=
  let _ : Primcodable { ts : List ℕ // isValidPureRPN ts } :=
    Primcodable.subtype primrecPred_isValidPureRPN
  Primcodable.ofEquiv { ts : List ℕ // isValidPureRPN ts } pureEquivValidRPN

/-- Canonical `Primcodable` instance on `FullSRegex Bool ℕ` via valid RPN token lists. -/
instance instPrimcodableFullSRegexBoolNat : Primcodable (FullSRegex Bool ℕ) :=
  let _ : Primcodable { ts : List ℕ // isValidFullRPN ts } :=
    Primcodable.subtype primrecPred_isValidFullRPN
  Primcodable.ofEquiv { ts : List ℕ // isValidFullRPN ts } fullEquivValidRPN

/-- `pureToRPN` is primitive recursive. -/
theorem primrec_pureToRPN : Primrec pureToRPN := by
  let _ : Primcodable { ts : List ℕ // isValidPureRPN ts } :=
    Primcodable.subtype primrecPred_isValidPureRPN
  have h1 : Primrec (fun s : PureSRegex Bool ℕ => pureEquivValidRPN s) :=
    Primrec.of_equiv (e := pureEquivValidRPN)
  exact (Primrec.subtype_val (hp := primrecPred_isValidPureRPN)).comp h1

/-- A function into `PureSRegex Bool ℕ` is primitive recursive iff its composition with `pureToRPN`
is primitive recursive. -/
theorem primrec_of_pureToRPN {α : Type*} [Primcodable α] {f : α → PureSRegex Bool ℕ}
    (hf : Primrec (fun a => pureToRPN (f a))) : Primrec f := by
  let _ : Primcodable { ts : List ℕ // isValidPureRPN ts } :=
    Primcodable.subtype primrecPred_isValidPureRPN
  rw [← Primrec.of_equiv_iff pureEquivValidRPN]
  exact (Primrec.subtype_val_iff (hp := primrecPred_isValidPureRPN)).mp hf

/-- `FullSRegex.ofPure` is primitive recursive on `PureSRegex Bool ℕ`. -/
theorem primrec_ofPure : Primrec (FullSRegex.ofPure : PureSRegex Bool ℕ → FullSRegex Bool ℕ) := by
  let _ : Primcodable { ts : List ℕ // isValidFullRPN ts } :=
    Primcodable.subtype primrecPred_isValidFullRPN
  rw [← Primrec.of_equiv_iff fullEquivValidRPN]
  rw [← Primrec.subtype_val_iff (hp := primrecPred_isValidFullRPN)]
  exact primrec_pureToRPN.of_eq fun s => (fullToRPN_ofPure s).symm

end RPNEncoding

/-! ### Reduction from Binary Post's Correspondence Problem (Theorem `thm:undec`) -/

section PCPReduction

private def encBit : Bool → List Bool
  | false => [false, false]
  | true => [false, true]

private def encWord (w : List Bool) : List Bool :=
  w.flatMap encBit

private def encIdx : ℕ → List Bool
  | 0 => [true, false]
  | n + 1 => false :: false :: encIdx n

private def encIdxSeq (is : List ℕ) : List Bool :=
  (is.map encIdx).flatten

private def sepWord : List Bool := [true, true]

private theorem encWord_append (u v : List Bool) :
    encWord (u ++ v) = encWord u ++ encWord v :=
  List.flatMap_append

private theorem encWord_injective : Function.Injective encWord := by
  intro u
  induction u with
  | nil =>
    intro v h
    cases v with
    | nil => rfl
    | cons b vs => cases b <;> simp [encWord, encBit] at h
  | cons a us ih =>
    intro v h
    cases v with
    | nil => cases a <;> simp [encWord, encBit] at h
    | cons b vs =>
      cases a <;> cases b
      · simp only [encWord, List.flatMap_cons, encBit, List.cons_append, List.nil_append,
          List.cons.injEq, true_and] at h
        exact congrArg (false :: ·) (ih h)
      · simp [encWord, encBit] at h
      · simp [encWord, encBit] at h
      · simp only [encWord, List.flatMap_cons, encBit, List.cons_append, List.nil_append,
          List.cons.injEq, true_and] at h
        exact congrArg (true :: ·) (ih h)

private theorem encIdx_prefix_unique {i₁ i₂ : ℕ} {r₁ r₂ : List Bool}
    (h : encIdx i₁ ++ r₁ = encIdx i₂ ++ r₂) : i₁ = i₂ ∧ r₁ = r₂ := by
  induction i₁ generalizing i₂ with
  | zero =>
    cases i₂ with
    | zero =>
      simp only [encIdx, List.cons_append, List.nil_append, List.cons.injEq] at h
      exact ⟨rfl, h.2.2⟩
    | succ k => simp [encIdx] at h
  | succ k₁ ih =>
    cases i₂ with
    | zero => simp [encIdx] at h
    | succ k₂ =>
      simp only [encIdx, List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, rfl⟩ := ih h.2.2
      exact ⟨rfl, rfl⟩

private theorem encIdxSeq_sep_encWord_injective {is₁ is₂ : List ℕ} {w₁ w₂ : List Bool}
    (h : encIdxSeq is₁ ++ sepWord ++ encWord w₁ = encIdxSeq is₂ ++ sepWord ++ encWord w₂) :
    is₁ = is₂ ∧ w₁ = w₂ := by
  induction is₁ generalizing is₂ with
  | nil =>
    cases is₂ with
    | nil =>
      simp only [encIdxSeq, List.map_nil, List.flatten_nil, List.nil_append] at h
      exact ⟨rfl, encWord_injective (List.append_cancel_left h)⟩
    | cons i is₂' =>
      simp only [encIdxSeq, List.map_nil, List.map_cons, List.flatten_nil, List.flatten_cons,
        List.nil_append, List.append_assoc, sepWord] at h
      cases i <;> simp [encIdx] at h
  | cons i₁ is₁' ih =>
    cases is₂ with
    | nil =>
      simp only [encIdxSeq, List.map_nil, List.map_cons, List.flatten_nil, List.flatten_cons,
        List.nil_append, List.append_assoc, sepWord] at h
      cases i₁ <;> simp [encIdx] at h
    | cons i₂ is₂' =>
      simp only [encIdxSeq, List.map_cons, List.flatten_cons, List.append_assoc] at h
      obtain ⟨rfl, htail⟩ := encIdx_prefix_unique h
      have htail' : encIdxSeq is₁' ++ sepWord ++ encWord w₁ =
          encIdxSeq is₂' ++ sepWord ++ encWord w₂ := by
        simpa only [encIdxSeq, List.append_assoc] using htail
      obtain ⟨rfl, rfl⟩ := ih htail'
      exact ⟨rfl, rfl⟩

/-- Synchronized right-associated alternation chain over a list of concrete words, assigning
distinct labels `ws.length - 1, ..., 1` (all strictly positive, disjoint from star label `0`). -/
@[expose] def altChain : List (List Bool) → PureSRegex Bool ℕ
  | [] => .empty
  | [w] => PureSRegex.ofWord w
  | w :: w' :: ws => .alt (ws.length + 1) (PureSRegex.ofWord w) (altChain (w' :: ws))

private theorem evalPure_ofWord {I : Type*} (C : Concretization I ℕ) (w : List Bool) (i : I) :
    C.evalPure (PureSRegex.ofWord w) i = some w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp [Concretization.evalPure_concat, ih]

private def selectIndex {I : Type*} (C : Concretization I ℕ) (i : I) : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | n + 2 =>
    match C.alt (n + 1) i with
    | .left => 0
    | .right => selectIndex C i (n + 1) + 1

private theorem selectIndex_lt {I : Type*} (C : Concretization I ℕ) (i : I) :
    ∀ {n : ℕ}, 0 < n → selectIndex C i n < n
  | 0, h => absurd h (Nat.lt_irrefl 0)
  | 1, _ => by simp [selectIndex]
  | n + 2, _ => by
    simp only [selectIndex]
    cases C.alt (n + 1) i
    · exact Nat.zero_lt_succ _
    · exact Nat.succ_lt_succ (selectIndex_lt C i (Nat.zero_lt_succ n))

private theorem evalPure_altChain {I : Type*} (C : Concretization I ℕ) (i : I) :
    ∀ (ws : List (List Bool)) (hne : ws ≠ []),
      C.evalPure (altChain ws) i =
        some (ws[selectIndex C i ws.length]'(selectIndex_lt C i (List.length_pos_iff.mpr hne)))
  | [], hne => absurd rfl hne
  | [w], _ => by simp [altChain, selectIndex]
  | w :: w' :: ws, _ => by
    have hne' : w' :: ws ≠ [] := List.cons_ne_nil _ _
    cases h : C.alt (ws.length + 1) i with
    | left =>
      simp only [altChain, Concretization.evalPure_alt_eq, List.length_cons, selectIndex, h,
        Choice.apply_left, List.getElem_cons_zero]
      exact evalPure_ofWord C w i
    | right =>
      simp only [altChain, Concretization.evalPure_alt_eq, List.length_cons, selectIndex, h,
        Choice.apply_right, List.getElem_cons_succ]
      exact evalPure_altChain C i (w' :: ws) hne'

private def altForIdx (n k l : ℕ) : Choice :=
  if n - k ≤ l then .right else .left

private theorem selectIndex_altForIdx :
    ∀ {n k : ℕ}, k < n →
      ∀ {I : Type*} (C : Concretization I ℕ) (i : I),
        (∀ l, C.alt l i = altForIdx n k l) →
        selectIndex C i n = k
  | 0, _, hk, _, _, _, _ => absurd hk (Nat.not_lt_zero _)
  | 1, k, hk, _, _, _, _ => by simp [selectIndex]; omega
  | n + 2, k, hk, I, C, i, halt => by
    simp only [selectIndex, halt (n + 1), altForIdx]
    cases k with
    | zero => simp
    | succ k' =>
      have hle : n + 2 - (k' + 1) ≤ n + 1 := by omega
      simp only [hle, ↓reduceIte]
      have hsub : ∀ l, C.alt l i = altForIdx (n + 1) k' l := by
        intro l
        rw [halt l]
        simp only [altForIdx, show n + 2 - (k' + 1) = n + 1 - k' by omega]
      exact congrArg (· + 1) (selectIndex_altForIdx (by omega) C i hsub)

/-- Reduction mapping a binary PCP instance `ds` to a pair `(s₁, s₂)` of pure sregexes over `Bool`
with `ℕ` labels whose intersection is non-empty iff `ds` is solvable. -/
def pcpToPurePair (ds : List (Domino Bool)) :
    PureSRegex Bool ℕ × PureSRegex Bool ℕ :=
  let idxWords := (List.range ds.length).map encIdx
  let topWords := ds.map fun d => encWord d.top
  let botWords := ds.map fun d => encWord d.bottom
  let aIdx := altChain idxWords
  let aTop := altChain topWords
  let aBot := altChain botWords
  let sepR : PureSRegex Bool ℕ := PureSRegex.ofWord sepWord
  (.concat aIdx (.concat (.star 0 aIdx) (.concat sepR (.concat aTop (.star 0 aTop)))),
   .concat aIdx (.concat (.star 0 aIdx) (.concat sepR (.concat aBot (.star 0 aBot)))))

private theorem mapM_evalPure_altChain {I : Type*} (C : Concretization I ℕ) (ws : List (List Bool))
    (hne : ws ≠ []) (js : List I) :
    js.mapM (C.evalPure (altChain ws)) =
      some (js.map fun j =>
        ws[selectIndex C j ws.length]'(selectIndex_lt C j (List.length_pos_iff.mpr hne))) := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    rw [List.mapM_cons, evalPure_altChain C j ws hne, ih]
    rfl

private theorem tops_eq_flatten_map (ds : List (Domino Bool)) (is : List (Fin ds.length)) :
    encWord (tops (is.map ds.get)) =
      (is.map fun i => encWord (ds[i.val]'i.isLt).top).flatten := by
  induction is with
  | nil => simp [tops, encWord]
  | cons i is ih =>
    simp only [List.map_cons, tops_cons, encWord_append, ih, List.flatten_cons, List.get_eq_getElem]

private theorem bottoms_eq_flatten_map (ds : List (Domino Bool)) (is : List (Fin ds.length)) :
    encWord (bottoms (is.map ds.get)) =
      (is.map fun i => encWord (ds[i.val]'i.isLt).bottom).flatten := by
  induction is with
  | nil => simp [bottoms, encWord]
  | cons i is ih =>
    simp only [List.map_cons, bottoms_cons, encWord_append, ih, List.flatten_cons,
      List.get_eq_getElem]

/-- Correctness of the PCP reduction: `ds` is solvable iff `(pcpToPurePair ds).1` and
`(pcpToPurePair ds).2` have a non-empty language intersection. -/
theorem solvable_iff_pcpToPurePair_inter_nonempty (ds : List (Domino Bool)) :
    Solvable ds ↔
      (Set.inter (pcpToPurePair ds).1.lang (pcpToPurePair ds).2.lang).Nonempty := by
  by_cases hds : ds = []
  · subst hds
    constructor
    · intro h
      obtain ⟨is, hne, _⟩ := (solvable_iff_exists_indices []).mp h
      cases is with
      | nil => exact absurd rfl hne
      | cons i _ => exact Fin.elim0 i
    · rintro ⟨w, hw1, _⟩
      change w ∈ (pcpToPurePair []).1.lang at hw1
      rw [PureSRegex.mem_lang_iff] at hw1
      rcases hw1 with ⟨I, C, hC⟩
      simp [pcpToPurePair, altChain, Concretization.evalPure_concat] at hC
  have hpos : 0 < ds.length := List.length_pos_iff.mpr hds
  let idxWords := (List.range ds.length).map encIdx
  let topWords := ds.map fun d => encWord d.top
  let botWords := ds.map fun d => encWord d.bottom
  have hlenIdx : idxWords.length = ds.length := by simp [idxWords]
  have hlenTop : topWords.length = ds.length := by simp [topWords]
  have hlenBot : botWords.length = ds.length := by simp [botWords]
  have hneIdx : idxWords ≠ [] := List.length_pos_iff.mp (by omega)
  have hneTop : topWords ≠ [] := List.length_pos_iff.mp (by omega)
  have hneBot : botWords ≠ [] := List.length_pos_iff.mp (by omega)
  constructor
  · intro hsol
    obtain ⟨is, hne, hmatch⟩ := (solvable_iff_exists_indices ds).mp hsol
    cases is with
    | nil => exact absurd rfl hne
    | cons i₀ rest =>
      let C : Concretization (Option (Fin rest.length)) ℕ :=
        { init := none
          alt := fun l x =>
            match x with
            | none => altForIdx ds.length i₀.val l
            | some r => altForIdx ds.length (rest[r.val]'r.isLt).val l
          star := fun l x =>
            match l, x with
            | 0, none => (List.finRange rest.length).map some
            | _, _ => [] }
      have hsel_none : ∀ {m : ℕ}, m = ds.length → selectIndex C none m = i₀.val := by
        rintro _ rfl
        exact selectIndex_altForIdx i₀.isLt C none (fun _ => rfl)
      have hsel_some : ∀ (r : Fin rest.length) {m : ℕ}, m = ds.length →
          selectIndex C (some r) m = (rest[r.val]'r.isLt).val := by
        rintro r _ rfl
        exact selectIndex_altForIdx (rest[r.val]'r.isLt).isLt C (some r) (fun _ => rfl)
      have heval_chain : ∀ (ws : List (List Bool)) (hlen : ws.length = ds.length)
          (hneW : ws ≠ []),
          C.evalPure (.concat (altChain ws) (.star 0 (altChain ws))) C.init =
            some (((i₀ :: rest).map fun idx => ws[idx.val]'(by omega)).flatten) := by
        intro ws hlen hneW
        rw [Concretization.evalPure_concat_eq_some]
        refine ⟨ws[i₀.val]'(by omega),
          (rest.map fun idx => ws[idx.val]'(by omega)).flatten, ?_, ?_, rfl⟩
        · rw [evalPure_altChain C C.init ws hneW]
          congr 2
          exact hsel_none hlen
        · rw [Concretization.evalPure_star_eq_some]
          refine ⟨rest.map fun idx => ws[idx.val]'(by omega), ?_, rfl⟩
          have hst : C.star 0 C.init = (List.finRange rest.length).map some := rfl
          rw [hst, mapM_evalPure_altChain C ws hneW]
          congr 1
          refine List.ext_getElem (by simp) fun j hj₁ hj₂ => ?_
          simp only [List.getElem_map, List.getElem_finRange]
          congr 1
          exact hsel_some ⟨j, by simpa using hj₁⟩ hlen
      have heval_s1 : C.evalPure (pcpToPurePair ds).1 C.init =
          some (encIdxSeq ((i₀ :: rest).map Fin.val) ++ sepWord ++
            encWord (tops ((i₀ :: rest).map ds.get))) := by
        have h1 := heval_chain idxWords hlenIdx hneIdx
        have h2 := heval_chain topWords hlenTop hneTop
        rw [Concretization.evalPure_concat_eq_some] at h1
        rcases h1 with ⟨u₁, u₂, hu₁, hu₂, hu⟩
        rw [pcpToPurePair]
        rw [Concretization.evalPure_concat_eq_some]
        refine ⟨u₁, u₂ ++ sepWord ++
          (((i₀ :: rest).map fun idx => topWords[idx.val]'(by omega)).flatten), hu₁, ?_, ?_⟩
        · rw [Concretization.evalPure_concat_eq_some]
          refine ⟨u₂, sepWord ++
            (((i₀ :: rest).map fun idx => topWords[idx.val]'(by omega)).flatten), hu₂, ?_,
            List.append_assoc _ _ _⟩
          rw [Concretization.evalPure_concat_eq_some]
          refine ⟨sepWord,
            (((i₀ :: rest).map fun idx => topWords[idx.val]'(by omega)).flatten),
            evalPure_ofWord C sepWord C.init, h2, rfl⟩
        · have hidx_eq : (((i₀ :: rest).map fun idx => idxWords[idx.val]'(by omega)).flatten) =
              encIdxSeq ((i₀ :: rest).map Fin.val) := by
            simp only [encIdxSeq]
            congr 1
            refine List.ext_getElem (by simp) fun j hj₁ hj₂ => ?_
            simp [idxWords, Function.comp_def]
          have htop_eq : (((i₀ :: rest).map fun idx => topWords[idx.val]'(by omega)).flatten) =
              encWord (tops ((i₀ :: rest).map ds.get)) := by
            rw [tops_eq_flatten_map]
            congr 1
            refine List.ext_getElem (by simp) fun j hj₁ hj₂ => ?_
            simp [topWords]
          rw [← List.append_assoc, ← List.append_assoc, ← hu, hidx_eq, htop_eq]
      have heval_s2 : C.evalPure (pcpToPurePair ds).2 C.init =
          some (encIdxSeq ((i₀ :: rest).map Fin.val) ++ sepWord ++
            encWord (bottoms ((i₀ :: rest).map ds.get))) := by
        have h1 := heval_chain idxWords hlenIdx hneIdx
        have h2 := heval_chain botWords hlenBot hneBot
        rw [Concretization.evalPure_concat_eq_some] at h1
        rcases h1 with ⟨u₁, u₂, hu₁, hu₂, hu⟩
        rw [pcpToPurePair]
        rw [Concretization.evalPure_concat_eq_some]
        refine ⟨u₁, u₂ ++ sepWord ++
          (((i₀ :: rest).map fun idx => botWords[idx.val]'(by omega)).flatten), hu₁, ?_, ?_⟩
        · rw [Concretization.evalPure_concat_eq_some]
          refine ⟨u₂, sepWord ++
            (((i₀ :: rest).map fun idx => botWords[idx.val]'(by omega)).flatten), hu₂, ?_,
            List.append_assoc _ _ _⟩
          rw [Concretization.evalPure_concat_eq_some]
          refine ⟨sepWord,
            (((i₀ :: rest).map fun idx => botWords[idx.val]'(by omega)).flatten),
            evalPure_ofWord C sepWord C.init, h2, rfl⟩
        · have hidx_eq : (((i₀ :: rest).map fun idx => idxWords[idx.val]'(by omega)).flatten) =
              encIdxSeq ((i₀ :: rest).map Fin.val) := by
            simp only [encIdxSeq]
            congr 1
            refine List.ext_getElem (by simp) fun j hj₁ hj₂ => ?_
            simp [idxWords, Function.comp_def]
          have hbot_eq : (((i₀ :: rest).map fun idx => botWords[idx.val]'(by omega)).flatten) =
              encWord (bottoms ((i₀ :: rest).map ds.get)) := by
            rw [bottoms_eq_flatten_map]
            congr 1
            refine List.ext_getElem (by simp) fun j hj₁ hj₂ => ?_
            simp [botWords]
          rw [← List.append_assoc, ← List.append_assoc, ← hu, hidx_eq, hbot_eq]
      rw [← hmatch] at heval_s2
      refine ⟨_, evalPure_mem_lang C (pcpToPurePair ds).1 heval_s1,
        evalPure_mem_lang C (pcpToPurePair ds).2 heval_s2⟩
  · rintro ⟨w, hw1, hw2⟩
    change w ∈ (pcpToPurePair ds).1.lang at hw1
    change w ∈ (pcpToPurePair ds).2.lang at hw2
    rw [PureSRegex.mem_lang_iff] at hw1 hw2
    rcases hw1 with ⟨I₁, C₁, hC₁⟩
    rcases hw2 with ⟨I₂, C₂, hC₂⟩
    have hextract : ∀ {I : Type} (C : Concretization I ℕ) (ws : List (List Bool))
        (hlen : ws.length = ds.length) (hneW : ws ≠ []),
        C.evalPure (.concat (altChain idxWords) (.concat (.star 0 (altChain idxWords))
          (.concat (PureSRegex.ofWord sepWord) (.concat (altChain ws) (.star 0 (altChain ws))))))
          C.init = some w →
        ∃ is : List (Fin ds.length), is ≠ [] ∧
          w = encIdxSeq (is.map Fin.val) ++ sepWord ++
            (is.map fun idx => ws[idx.val]'(by omega)).flatten := by
      intro I C ws hlen hneW hC
      rw [Concretization.evalPure_concat_eq_some] at hC
      rcases hC with ⟨a₁, r₁, ha₁, hr₁, rfl⟩
      rw [Concretization.evalPure_concat_eq_some] at hr₁
      rcases hr₁ with ⟨a₂, r₂, ha₂, hr₂, rfl⟩
      rw [Concretization.evalPure_concat_eq_some] at hr₂
      rcases hr₂ with ⟨s₀, r₃, hs₀, hr₃, rfl⟩
      rw [Concretization.evalPure_concat_eq_some] at hr₃
      rcases hr₃ with ⟨b₁, b₂, hb₁, hb₂, rfl⟩
      rw [evalPure_altChain C C.init idxWords hneIdx] at ha₁; cases ha₁
      rw [Concretization.evalPure_star_eq_some] at ha₂
      rcases ha₂ with ⟨us₁, hus₁, rfl⟩
      rw [mapM_evalPure_altChain C idxWords hneIdx] at hus₁; cases hus₁
      rw [evalPure_ofWord C sepWord C.init] at hs₀; cases hs₀
      rw [evalPure_altChain C C.init ws hneW] at hb₁; cases hb₁
      rw [Concretization.evalPure_star_eq_some] at hb₂
      rcases hb₂ with ⟨us₂, hus₂, rfl⟩
      rw [mapM_evalPure_altChain C ws hneW] at hus₂; cases hus₂
      let i₀ : Fin ds.length := ⟨selectIndex C C.init ds.length, selectIndex_lt C C.init hpos⟩
      let rest : List (Fin ds.length) :=
        (C.star 0 C.init).map fun j => ⟨selectIndex C j ds.length, selectIndex_lt C j hpos⟩
      refine ⟨i₀ :: rest, List.cons_ne_nil _ _, ?_⟩
      have hleft :
          idxWords[selectIndex C C.init idxWords.length]'(selectIndex_lt C C.init (by omega)) ++
          ((C.star 0 C.init).map fun j =>
            idxWords[selectIndex C j idxWords.length]'(selectIndex_lt C j (by omega))).flatten =
          encIdxSeq ((i₀ :: rest).map Fin.val) := by
        simp only [encIdxSeq, List.map_cons, List.flatten_cons, i₀, rest]
        congr 1
        · simp [idxWords, hlenIdx]
        · congr 1
          refine List.ext_getElem (by simp) fun k hk₁ hk₂ => ?_
          simp [idxWords, hlenIdx]
      have hright : ws[selectIndex C C.init ws.length]'(selectIndex_lt C C.init (by omega)) ++
          ((C.star 0 C.init).map fun j =>
            ws[selectIndex C j ws.length]'(selectIndex_lt C j (by omega))).flatten =
          ((i₀ :: rest).map fun idx => ws[idx.val]'(by omega)).flatten := by
        simp only [List.map_cons, List.flatten_cons, List.map_map, Function.comp_def, i₀, rest]
        congr 1
        · congr 1; rw [hlen]
        · congr 1
          refine List.ext_getElem (by simp) fun k hk₁ hk₂ => ?_
          simp only [List.getElem_map]
          congr 1
          exact congrArg (selectIndex C _) hlen
      rw [← hleft, ← hright]
      simp [List.append_assoc]
    obtain ⟨is₁, hne₁, hw_top⟩ := hextract C₁ topWords hlenTop hneTop hC₁
    obtain ⟨is₂, _, hw_bot⟩ := hextract C₂ botWords hlenBot hneBot hC₂
    have htop_rw : (is₁.map fun idx => topWords[idx.val]'(by omega)).flatten =
        encWord (tops (is₁.map ds.get)) := by
      rw [tops_eq_flatten_map]
      congr 1
      refine List.ext_getElem (by simp) fun k hk₁ hk₂ => ?_
      simp [topWords]
    have hbot_rw : (is₂.map fun idx => botWords[idx.val]'(by omega)).flatten =
        encWord (bottoms (is₂.map ds.get)) := by
      rw [bottoms_eq_flatten_map]
      congr 1
      refine List.ext_getElem (by simp) fun k hk₁ hk₂ => ?_
      simp [botWords]
    rw [htop_rw] at hw_top
    rw [hbot_rw] at hw_bot
    obtain ⟨hvals, hwords⟩ := encIdxSeq_sep_encWord_injective (hw_top.symm.trans hw_bot)
    have his : is₁ = is₂ := by
      refine List.ext_getElem ?_ fun k hk₁ hk₂ => Fin.ext ?_
      · have := congrArg List.length hvals; simpa using this
      · have := congrArg (fun l => l[k]?) hvals
        simpa [List.getElem?_eq_getElem, hk₁, hk₂] using this
    subst his
    exact (solvable_iff_exists_indices ds).mpr ⟨is₁, hne₁, hwords⟩

private theorem primrec_encBit : Primrec encBit :=
  Primrec.dom_bool encBit

private theorem primrec_encWord : Primrec encWord :=
  Primrec.list_flatMap Primrec.id (primrec_encBit.comp Primrec.snd)

private theorem primrec_encIdx : Primrec encIdx := by
  have h : Primrec (fun n : ℕ =>
      ((List.range n).map fun _ => [false, false]).flatten ++ [true, false]) :=
    Primrec.list_append.comp
      (Primrec.list_flatten.comp
        (Primrec.list_map Primrec.list_range (Primrec.const [false, false])))
      (Primrec.const [true, false])
  have hrep : ∀ n : ℕ, ((List.range n).map fun _ => [false, false]).flatten ++ [true, false] =
      encIdx n := by
    intro n
    have hmap : ((List.range n).map fun _ => [false, false]) = List.replicate n [false, false] := by
      simp
    rw [hmap]
    clear hmap
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [List.replicate_succ, List.flatten_cons, List.cons_append, List.nil_append, encIdx]
      exact congrArg (fun l => false :: false :: l) ih
  exact h.of_eq hrep

private theorem primrec_ofWordToRPN :
    Primrec (fun w : List Bool => pureToRPN (PureSRegex.ofWord w)) := by
  let pHd : Primrec (fun p : List Bool × Bool × List Bool × List ℕ => p.2.1) :=
    Primrec.fst.comp Primrec.snd
  let pIH : Primrec (fun p : List Bool × Bool × List Bool × List ℕ => p.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hstep : Primrec₂ (fun (_ : List Bool) (p : Bool × List Bool × List ℕ) =>
      (bif p.1 then [3] else [2]) ++ p.2.2 ++ [4]) :=
    Primrec.list_append.comp
      (Primrec.list_append.comp
        (Primrec.cond pHd (Primrec.const [3]) (Primrec.const [2]))
        pIH)
      (Primrec.const [4])
  have h : Primrec (fun w : List Bool =>
      @List.recOn Bool (fun _ => List ℕ) w [1] fun a _ ih =>
        (bif a then [3] else [2]) ++ ih ++ [4]) :=
    Primrec.list_rec Primrec.id (Primrec.const [1]) hstep
  exact h.of_eq fun w => by
    induction w with
    | nil => rfl
    | cons a w ih =>
      cases a
      · exact congrArg (fun l => [2] ++ l ++ [4]) ih
      · exact congrArg (fun l => [3] ++ l ++ [4]) ih

private theorem primrec_altChainToRPN :
    Primrec (fun ws : List (List Bool) => pureToRPN (altChain ws)) := by
  let pHd : Primrec (fun p : List (List Bool) × List Bool × List (List Bool) × List ℕ => p.2.1) :=
    Primrec.fst.comp Primrec.snd
  let pTl :
      Primrec (fun p : List (List Bool) × List Bool × List (List Bool) × List ℕ => p.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  let pIH : Primrec (fun p : List (List Bool) × List Bool × List (List Bool) × List ℕ => p.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hstep : Primrec₂ (fun (_ : List (List Bool)) (p : List Bool × List (List Bool) × List ℕ) =>
      if p.2.1.length = 0 then pureToRPN (PureSRegex.ofWord p.1)
      else pureToRPN (PureSRegex.ofWord p.1) ++ p.2.2 ++ [2 * p.2.1.length + 6]) :=
    Primrec.ite
      (Primrec.eq.comp (Primrec.list_length.comp pTl) (Primrec.const 0))
      (primrec_ofWordToRPN.comp pHd)
      (Primrec.list_append.comp
        (Primrec.list_append.comp (primrec_ofWordToRPN.comp pHd) pIH)
        (Primrec.list_cons.comp
          (Primrec.nat_add.comp
            (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.list_length.comp pTl))
            (Primrec.const 6))
          (Primrec.const [])))
  have h : Primrec (fun ws : List (List Bool) =>
      @List.recOn (List Bool) (fun _ => List ℕ) ws [0] fun w tl ih =>
        if tl.length = 0 then pureToRPN (PureSRegex.ofWord w)
        else pureToRPN (PureSRegex.ofWord w) ++ ih ++ [2 * tl.length + 6]) :=
    Primrec.list_rec Primrec.id (Primrec.const [0]) hstep
  exact h.of_eq fun ws => by
    induction ws with
    | nil => rfl
    | cons w tl ih =>
      cases tl with
      | nil => simp [altChain]
      | cons w' tl' =>
        change (if (w' :: tl').length = 0 then pureToRPN (PureSRegex.ofWord w)
          else pureToRPN (PureSRegex.ofWord w) ++
            (@List.recOn (List Bool) (fun _ => List ℕ) (w' :: tl') [0] fun w tl ih =>
              if tl.length = 0 then pureToRPN (PureSRegex.ofWord w)
              else pureToRPN (PureSRegex.ofWord w) ++ ih ++ [2 * tl.length + 6]) ++
            [2 * (w' :: tl').length + 6]) =
          pureToRPN (altChain (w :: w' :: tl'))
        rw [ih]
        rfl

/-- `pcpToPurePair` is primitive recursive. -/
theorem primrec_pcpToPurePair : Primrec pcpToPurePair := by
  have hIdx : Primrec (fun ds : List (Domino Bool) =>
      pureToRPN (altChain ((List.range ds.length).map encIdx))) :=
    primrec_altChainToRPN.comp
      (Primrec.list_map (Primrec.list_range.comp Primrec.list_length)
        (primrec_encIdx.comp Primrec.snd))
  have hTop : Primrec (fun ds : List (Domino Bool) =>
      pureToRPN (altChain (ds.map fun d => encWord d.top))) :=
    primrec_altChainToRPN.comp
      (Primrec.list_map Primrec.id (primrec_encWord.comp (Domino.primrec_top.comp Primrec.snd)))
  have hBot : Primrec (fun ds : List (Domino Bool) =>
      pureToRPN (altChain (ds.map fun d => encWord d.bottom))) :=
    primrec_altChainToRPN.comp
      (Primrec.list_map Primrec.id (primrec_encWord.comp (Domino.primrec_bottom.comp Primrec.snd)))
  have hcomb : ∀ {f g : List (Domino Bool) → PureSRegex Bool ℕ},
      Primrec (fun ds => pureToRPN (f ds)) →
      Primrec (fun ds => pureToRPN (g ds)) →
      Primrec (fun ds =>
        PureSRegex.concat (f ds) (PureSRegex.concat (PureSRegex.star 0 (f ds))
          (PureSRegex.concat (PureSRegex.ofWord sepWord)
            (PureSRegex.concat (g ds) (PureSRegex.star 0 (g ds)))))) := by
    intro f g hf hg
    apply primrec_of_pureToRPN
    have hstar : ∀ {h : List (Domino Bool) → PureSRegex Bool ℕ},
        Primrec (fun ds => pureToRPN (h ds)) →
        Primrec (fun ds => pureToRPN (PureSRegex.star 0 (h ds))) := fun hh =>
      (Primrec.list_append.comp hh (Primrec.const [7])).of_eq fun _ => rfl
    have hcat : ∀ {h₁ h₂ : List (Domino Bool) → PureSRegex Bool ℕ},
        Primrec (fun ds => pureToRPN (h₁ ds)) →
        Primrec (fun ds => pureToRPN (h₂ ds)) →
        Primrec (fun ds => pureToRPN (PureSRegex.concat (h₁ ds) (h₂ ds))) := fun hh₁ hh₂ =>
      (Primrec.list_append.comp (Primrec.list_append.comp hh₁ hh₂) (Primrec.const [4])).of_eq
        fun _ => rfl
    exact hcat hf (hcat (hstar hf)
      (hcat (Primrec.const (pureToRPN (PureSRegex.ofWord sepWord))) (hcat hg (hstar hg))))
  exact Primrec.pair (hcomb hIdx hTop) (hcomb hIdx hBot)

/-- Binary Post's Correspondence Problem many-one reduces to pure sregex intersection
non-emptiness. -/
theorem solvable_manyOneReducible_pure_inter_nonempty :
    (Solvable : List (Domino Bool) → Prop) ≤₀
      (fun p : PureSRegex Bool ℕ × PureSRegex Bool ℕ => (Set.inter p.1.lang p.2.lang).Nonempty) :=
  ⟨pcpToPurePair, primrec_pcpToPurePair.to_comp, solvable_iff_pcpToPurePair_inter_nonempty⟩

/-- **Theorem `thm:undec` (`main.tex:820-826`, pure non-emptiness)**: given two pure sregexes `s`
and `r`, deciding whether `s.lang ∩ r.lang ≠ ∅` is undecidable. -/
theorem not_computablePred_pure_inter_nonempty :
    ¬ ComputablePred
        (fun p : PureSRegex Bool ℕ × PureSRegex Bool ℕ =>
          (Set.inter p.1.lang p.2.lang).Nonempty) := fun h =>
  not_computablePred_solvable_bool
    (ComputablePred.computable_of_manyOneReducible solvable_manyOneReducible_pure_inter_nonempty h)

/-- **Theorem `thm:undec` (`main.tex:820-826`, pure emptiness)**: given two pure sregexes `s` and
`r`, deciding whether `s.lang ∩ r.lang = ∅` is undecidable. -/
theorem not_computablePred_pure_inter_empty :
    ¬ ComputablePred
        (fun p : PureSRegex Bool ℕ × PureSRegex Bool ℕ =>
          Set.inter p.1.lang p.2.lang = ∅) := by
  intro h
  apply not_computablePred_pure_inter_nonempty
  have hnot := h.not
  have heq : (fun p : PureSRegex Bool ℕ × PureSRegex Bool ℕ =>
      (Set.inter p.1.lang p.2.lang).Nonempty) =
      (fun p : PureSRegex Bool ℕ × PureSRegex Bool ℕ =>
        ¬ (Set.inter p.1.lang p.2.lang = ∅)) := by
    funext p
    exact propext Set.nonempty_iff_ne_empty
  rwa [heq]

/-- Pure sregex intersection non-emptiness many-one reduces to full sregex intersection
non-emptiness via `FullSRegex.ofPure`. -/
theorem pure_inter_manyOneReducible_full_inter :
    (fun p : PureSRegex Bool ℕ × PureSRegex Bool ℕ => (Set.inter p.1.lang p.2.lang).Nonempty) ≤₀
      (fun p : FullSRegex Bool ℕ × FullSRegex Bool ℕ => (Set.inter p.1.lang p.2.lang).Nonempty) :=
  ⟨fun p => (FullSRegex.ofPure p.1, FullSRegex.ofPure p.2),
    (Primrec.pair (primrec_ofPure.comp Primrec.fst) (primrec_ofPure.comp Primrec.snd)).to_comp,
    fun p => by
      simp only [← PureSRegex.lang_eq_ofPure_lang]⟩

/-- **Theorem `thm:undec` (`main.tex:820-826`, full non-emptiness)**: given two full sregexes `s`
and `r`, deciding whether `s.lang ∩ r.lang ≠ ∅` is undecidable. -/
theorem not_computablePred_full_inter_nonempty :
    ¬ ComputablePred
        (fun p : FullSRegex Bool ℕ × FullSRegex Bool ℕ =>
          (Set.inter p.1.lang p.2.lang).Nonempty) := fun h =>
  not_computablePred_pure_inter_nonempty
    (ComputablePred.computable_of_manyOneReducible pure_inter_manyOneReducible_full_inter h)

/-- **Theorem `thm:undec` (`main.tex:820-826`, full emptiness)**: given two full sregexes `s` and
`r`, deciding whether `s.lang ∩ r.lang = ∅` is undecidable. -/
theorem not_computablePred_full_inter_empty :
    ¬ ComputablePred
        (fun p : FullSRegex Bool ℕ × FullSRegex Bool ℕ =>
          Set.inter p.1.lang p.2.lang = ∅) := by
  intro h
  apply not_computablePred_full_inter_nonempty
  have hnot := h.not
  have heq : (fun p : FullSRegex Bool ℕ × FullSRegex Bool ℕ =>
      (Set.inter p.1.lang p.2.lang).Nonempty) =
      (fun p : FullSRegex Bool ℕ × FullSRegex Bool ℕ =>
        ¬ (Set.inter p.1.lang p.2.lang = ∅)) := by
    funext p
    exact propext Set.nonempty_iff_ne_empty
  rwa [heq]

end PCPReduction

end Papers.arxiv_2608_18007

end
