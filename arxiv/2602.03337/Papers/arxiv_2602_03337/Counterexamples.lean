module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Ingels, Antoine Limasset, Camille
   Marchet, Mikaël Salson, "Vigemers: on the number of $k$-mers sharing the same XOR-based
   minimizer", arXiv:2602.03337 (v1), https://arxiv.org/abs/2602.03337. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_03337.DNAAlphabet

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card

/-!
# Compiled-TeX Statement Discrepancy Counterexamples

This module provides concrete DNA counterexamples witnessing the two compiled-TeX postmer statement
discrepancies in Florian Ingels, Antoine Limasset, Camille Marchet, and Mikaël Salson, *Vigemers: on
the number of $k$-mers sharing the same XOR-based minimizer* (`arXiv:2602.03337v1`):

1. **Small-postmer inner sum index (`\label{lemma:postmers:small_values}`, `postmers.tex`
   line 9)**: the inner sum writes $P_{i'}(\beta + \mathbf{T}_i(a) + 1)$ instead of
   $P_{i'}(\beta - \mathbf{T}_i(a) + 1)$ (`erratum_postmers_small_values` on `m = 3, w = ACA,
   γ = AAA, i = 1, β = 2`).
2. **Postmer index set $L_i(\beta)$ (`\label{lemma:postmers:letters_possible}` and
   `\label{prop:postmers:general_case}`, `postmers.tex` lines 50–56)**: $L_i(\beta)$ ranges over
   $2 \le j \le m$ and filters by $\widetilde{\mathbf{T}}_i(a_l, \beta) \neq 0$ instead of
   $2 \le j \le i$ with the $m$-mer existence thresholds $\beta \ge m + i$ ($l = 1$) and
   $\beta \ge m - 1 + j$ ($2 \le j \le i$) (`erratum_postmers_letters_possible` and
   `erratum_postmers_general_case` on `m = 5, w = ACACA, γ = AAATA, i = 5, β = 7`, satisfying
   all local and standing bounds including `7 ≤ 5 + betaMax w γ 10` and `7 ≤ betaMax w γ 15`).

## Main declarations

- `Papers.arxiv_2602_03337.erratum_postmers_small_values`: disproof of the published inner sum
  index in `\label{lemma:postmers:small_values}`.
- `Papers.arxiv_2602_03337.erratum_postmers_letters_possible`,
  `Papers.arxiv_2602_03337.erratum_postmers_general_case`: disproofs of the published $L_i(\beta)$
  definition in `\label{lemma:postmers:letters_possible}` and
  `\label{prop:postmers:general_case}`.

## Source correspondence

- `postmers.tex` (`\label{lemma:postmers:small_values}`,
  `\label{lemma:postmers:letters_possible}`, `\label{prop:postmers:general_case}`).

## Formalization notes

All compiled-TeX statement discrepancies documented in `README.md#formalization-notes` are
witnessed here with compiling counterexamples satisfying all standing assumptions of
`arXiv:2602.03337v1`.
-/

public section

namespace Papers.arxiv_2602_03337

open scoped BigOperators

section ErrataCounterexamples

/-- Published small-postmer recurrence formula writing $P_{i'}(\beta + \mathbf{T}_i(a) + 1)$
instead of $P_{i'}(\beta - \mathbf{T}_i(a) + 1)$ in the inner sum. -/
def publishedPostmerSmallRecurrence {α : Type*} {m : ℕ}
    [AddCommGroup α] [LinearOrder α] [Fintype α]
    (w γ : List.Vector α m) (i β : ℕ) : ℕ :=
  (postmerDisjointAlphabetZero w γ i).card * postmerCount w γ (β - (i + 1)) +
    ∑ a ∈ postmerDisjointAlphabetNonzero w γ i,
      ∑ i' ∈ Finset.Icc (i + 2 - prefixLetterVec w γ i a) (β + 1 - prefixLetterVec w γ i a),
        postmerCountPrefix w γ i' (β + prefixLetterVec w γ i a + 1)

/-- Counterexample for the small-postmer recurrence index: on `m = 3, w = ACA, γ = AAA, i = 1,
β = 2` (`0 < i < β ≤ m - 1`), the true count is `P_1(2) = 3` whereas the published formula with
`+` evaluates to a strictly larger value (`≠ 3`). -/
theorem erratum_postmers_small_values :
    ∃ (w γ : List.Vector DNABase 3),
      0 < 1 ∧ 1 < 2 ∧ 2 ≤ 3 - 1 ∧
      postmerCountPrefix w γ 1 2 = 3 ∧
      publishedPostmerSmallRecurrence w γ 1 2 ≠ postmerCountPrefix w γ 1 2 := by
  let w : List.Vector DNABase 3 := dnaVec3 .A .C .A
  let γ : List.Vector DNABase 3 := dnaVec3 .A .A .A
  have htrue : postmerCountPrefix w γ 1 2 = 3 := by decide
  have hpub : 3 < publishedPostmerSmallRecurrence w γ 1 2 := by
    rw [publishedPostmerSmallRecurrence]
    have hzero : (postmerDisjointAlphabetZero w γ 1).card * postmerCount w γ (2 - (1 + 1)) = 2 := by
      decide
    have hnz : postmerDisjointAlphabetNonzero w γ 1 = {.A} := by decide
    have hT : prefixLetterVec w γ 1 .A = 2 := by decide
    rw [hzero, hnz, Finset.sum_singleton, hT]
    change 3 < 2 + ∑ i' ∈ Finset.Icc 1 1, postmerCountPrefix w γ i' 5
    rw [Finset.Icc_self, Finset.sum_singleton]
    let z₁ : List.Vector DNABase 5 := dnaVec5 .A .T .T .T .T
    let z₂ : List.Vector DNABase 5 := dnaVec5 .A .G .T .T .T
    have hp5 : 2 ≤ postmerCountPrefix w γ 1 5 := by
      rw [postmerCountPrefix_def]
      have hsub : ({z₁, z₂} : Finset (List.Vector DNABase 5)) ⊆
          Finset.univ.filter (fun z : List.Vector DNABase 5 ↦
            isPostmer w γ z.toList ∧ lcp z.toList w.toList = 1) := by
        intro z hz
        rw [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;>
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩
      have hne : z₁ ≠ z₂ := by
        intro h
        have h1 := congrArg (fun v : List.Vector DNABase 5 ↦ v.toList) h
        exact absurd h1 (by decide)
      have hcard : ({z₁, z₂} : Finset (List.Vector DNABase 5)).card = 2 :=
        Finset.card_pair hne
      exact hcard ▸ Finset.card_le_card hsub
    omega
  exact ⟨w, γ, by omega, by omega, by omega, htrue, by omega⟩

/-- Published postmer index set $L_i(\beta)$, ranging over $2 \le j \le m$ and filtering by
$\widetilde{\mathbf{T}}_i(a_l, \beta) \neq 0$ (1-indexed `l ∈ Icc 1 m`). -/
def publishedPostmerIndexSet {α : Type*} {m : ℕ}
    [AddCommGroup α] [LinearOrder α]
    (w γ : List.Vector α m) (i β : ℕ) : Finset ℕ :=
  (Finset.Icc 1 m).filter fun l ↦
    (l = 1 ∨ ((Finset.Icc 2 m).filter fun j ↦ autocorrEq w γ i j = 1 ∧ i + 2 - j = l).Nonempty) ∧
    if hl : 1 ≤ l ∧ l ≤ m then
      postmerNextLetterVec w γ i (w.toList[l - 1]'(by rw [vec_len w]; omega)) β ≠ 0
    else False

/-- Published postmer transition alphabet $\Sigma_P(i, \beta)$ built from
`publishedPostmerIndexSet`. -/
def publishedPostmerAlphabet {α : Type*} {m : ℕ}
    [AddCommGroup α] [LinearOrder α] [Fintype α]
    (w γ : List.Vector α m) (i β : ℕ) : Finset α :=
  Finset.univ.filter fun a : α ↦
    a ∈ specAlphabet w γ (i + 1) ∧
    ∀ l ∈ publishedPostmerIndexSet w γ i β,
      if hl : 1 ≤ l ∧ l ≤ m then
        a ∈ insert (w.toList[l - 1]'(by rw [vec_len w]; omega)) (specAlphabet w γ l)
      else True

/-- Published general-case postmer recurrence built over `publishedPostmerAlphabet w γ i β`. -/
def publishedPostmerGeneralRecurrence {α : Type*} {m : ℕ}
    [AddCommGroup α] [LinearOrder α] [Fintype α]
    (w γ : List.Vector α m) (i β : ℕ) : ℕ :=
  let zeroAlph := (publishedPostmerAlphabet w γ i β).filter fun a ↦
    postmerNextLetterVec w γ i a β = 0
  let nzAlph := (publishedPostmerAlphabet w γ i β).filter fun a ↦
    postmerNextLetterVec w γ i a β ≠ 0
  zeroAlph.card * postmerCount w γ (β - (i + 1)) +
    ∑ a ∈ nzAlph,
      ∑ i' ∈ Finset.Icc (i + 2 - postmerNextLetterVec w γ i a β) m,
        postmerCountPrefix w γ i' (β + 1 - postmerNextLetterVec w γ i a β)

/-- Counterexample for the published postmer transition alphabet: on `m = 5, w = ACACA, γ = AAATA,
i = 5, β = 7` (satisfying `5 < 7`, `1 ≤ 5 ≤ 5`, `7 ≤ 5 + betaMax w γ 10`, and
`7 ≤ betaMax w γ 15`), `z = ACACAAA` is a valid postmer sharing a length-5 prefix with `w`, yet its
6th letter `b_6 = A` is excluded from `publishedPostmerAlphabet w γ 5 7` because `a_2 = a_4 = C`
gives $\widetilde{\mathbf{T}}_5(\mathrm{C}, 7) = 3 \neq 0$, falsely activating $l = 2$ even though
$\beta = 7 < m - 1 + 5 = 9$. -/
theorem erratum_postmers_letters_possible :
    ∃ (w γ : List.Vector DNABase 5) (z : List.Vector DNABase 7),
      5 < 7 ∧ 1 ≤ 5 ∧ 5 ≤ 5 ∧
      7 ≤ 5 + betaMax w γ 10 ∧ 7 ≤ betaMax w γ 15 ∧
      isPostmer w γ z.toList ∧
      lcp z.toList w.toList = 5 ∧
      z.toList[5]'(by rw [vec_len z]; omega) ∈ postmerAlphabet w γ 5 7 ∧
      z.toList[5]'(by rw [vec_len z]; omega) ∉ publishedPostmerAlphabet w γ 5 7 := by
  let w : List.Vector DNABase 5 := dnaVec5 .A .C .A .C .A
  let γ : List.Vector DNABase 5 := dnaVec5 .A .A .A .T .A
  let z : List.Vector DNABase 7 := ⟨[.A, .C, .A, .C, .A, .A, .A], rfl⟩
  exact ⟨w, γ, z, by omega, by omega, by omega, by decide, by decide, by decide, by decide,
    by decide, by decide⟩

/-- Counterexample for the published general-case postmer recurrence: on the same witness `m = 5,
w = ACACA, γ = AAATA, i = 5, β = 7` (`7 ≤ 5 + betaMax w γ 10` and `7 ≤ betaMax w γ 15`), the true
count is `P_5(7) = 8` whereas `publishedPostmerGeneralRecurrence w γ 5 7 = 4 ≠ 8`. -/
theorem erratum_postmers_general_case :
    ∃ (w γ : List.Vector DNABase 5),
      5 < 7 ∧ 1 ≤ 5 ∧ 5 ≤ 5 ∧
      7 ≤ 5 + betaMax w γ 10 ∧ 7 ≤ betaMax w γ 15 ∧
      postmerCountPrefix w γ 5 7 = 8 ∧
      publishedPostmerGeneralRecurrence w γ 5 7 = 4 ∧
      publishedPostmerGeneralRecurrence w γ 5 7 ≠ postmerCountPrefix w γ 5 7 := by
  let w : List.Vector DNABase 5 := dnaVec5 .A .C .A .C .A
  let γ : List.Vector DNABase 5 := dnaVec5 .A .A .A .T .A
  have hspec5 : (specAlphabet w γ 5).card = 3 := by decide
  have htrue : postmerCountPrefix w γ 5 7 = 8 := by
    rw [postmerCountPrefix_general w γ (k := 10) (by decide) (by decide) (by decide) (by decide)]
    have hz0 : (postmerAlphabetZero w γ 5 7).card * postmerCount w γ (7 - (5 + 1)) = 4 := by
      have hc : (postmerAlphabetZero w γ 5 7).card = 1 := by decide
      have hp1 : postmerCount w γ 1 = 4 := by decide
      rw [hc, show 7 - (5 + 1) = 1 from rfl, hp1]
    have hnz : postmerAlphabetNonzero w γ 5 7 = {.C} := by decide
    have hTC : postmerNextLetterVec w γ 5 .C 7 = 3 := by decide
    rw [hz0, hnz, Finset.sum_singleton, hTC]
    change 4 + ∑ i' ∈ Finset.Icc 4 5, postmerCountPrefix w γ i' 5 = 8
    rw [show Finset.Icc (4 : ℕ) 5 = {4, 5} by decide, Finset.sum_pair (by decide),
      postmerCountPrefix_m w γ (by decide : 4 < 5), postmerCountPrefix_m_self w γ, hspec5]
    norm_num
  have hpub : publishedPostmerGeneralRecurrence w γ 5 7 = 4 := by
    rw [publishedPostmerGeneralRecurrence]
    set pubAlph := publishedPostmerAlphabet w γ 5 7
    have hz0 : ((pubAlph.filter fun a ↦ postmerNextLetterVec w γ 5 a 7 = 0).card) *
        postmerCount w γ (7 - (5 + 1)) = 0 := by
      have hc : (pubAlph.filter fun a ↦ postmerNextLetterVec w γ 5 a 7 = 0).card = 0 := by decide
      rw [hc, zero_mul]
    have hnz : (pubAlph.filter fun a ↦ postmerNextLetterVec w γ 5 a 7 ≠ 0) = {.C} := by decide
    have hTC : postmerNextLetterVec w γ 5 .C 7 = 3 := by decide
    rw [hz0, zero_add, hnz, Finset.sum_singleton, hTC]
    change ∑ i' ∈ Finset.Icc 4 5, postmerCountPrefix w γ i' 5 = 4
    rw [show Finset.Icc (4 : ℕ) 5 = {4, 5} by decide, Finset.sum_pair (by decide),
      postmerCountPrefix_m w γ (by decide : 4 < 5), postmerCountPrefix_m_self w γ, hspec5]
    norm_num
  exact ⟨w, γ, by omega, by omega, by omega, by decide, by decide, htrue, hpub, by omega⟩

end ErrataCounterexamples

end Papers.arxiv_2602_03337
