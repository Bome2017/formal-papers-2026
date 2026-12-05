module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takuma Imamura, "Hallucination, abstention,
   and computable inseparability", arXiv:2604.28067 (v2), https://arxiv.org/abs/2604.28067v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_28067.Model
public import PaperLib.Computability.TuringDegree.ArithmeticalInseparability

import Mathlib.Computability.PartrecCode

/-!
# Hallucination-Coverage Trade-Offs via Arithmetical Inseparability

This module formalizes Section 3 of Takuma Imamura, *"Hallucination, abstention, and computable
inseparability"* (`arXiv:2604.28067v2`), under standard Lean axioms. It derives Kleene's
existence theorem for $\Delta^0_n$-inseparable pairs of $\Sigma^0_n$ sets (`n ≥ 1`), proves the
induced-separator lemma showing that any system answering `.yes` on `A` and `.no` on `B` yields a
separator `S_F := separatorOf q F` of `A` from `B`, establishes the total coverage trade-off
showing that for $0^{(n-1)}$-computable queries `q` no $0^{(n-1)}$-computable system `F` can be
both sound for a separator `S` and complete on `A ∪ B` (while sound systems abstain infinitely
often on `A ∪ B`), and derives the partial-computation coverage trade-off (`n ≥ 2`) showing that
no $0^{(n-2)}$-computable partial system `F : List α →. Answer` can be both partially sound for
`S` and partially complete on `A ∪ B` via abstention totalization (`RecursiveIn.totalize`).

## Main declarations

- `Papers.arxiv_2604_28067.exists_kleene_inseparable_pair`: Kleene's existence theorem for
  $\Delta^0_n$-inseparable $\Sigma^0_n$ pairs `(A, B)` with $\Pi^0_n$ separator `Bᶜ` (`n ≥ 1`).
- `separates_separatorOf_of_yes_no`, `not_isDelta_separatorOf_of_yes_no`,
  `not_isDelta_yesSet_and_not_computableIn_of_yes_no`,
  `not_isDelta_one_yesSet_and_not_computable_of_yes_no`: induced separator `S_F` and
  non-$\Delta^0_n$ / non-$0^{(n-1)}$-computability of `separatorOf q F`, `yesSet F`, and `F`.
- `yes_no_of_soundOn_completeOn`, `not_isDelta_separatorOf_of_soundOn_completeOn`,
  `not_soundOn_and_completeOn_of_isDeltaInseparable`, `infinite_abstain_of_soundOn`,
  `exists_abstain_of_soundOn`, `infinite_image_abstain_of_soundOn_of_injective`,
  `not_soundOn_and_completeOn_of_computable`, `infinite_abstain_of_soundOn_of_computable`,
  `exists_abstain_of_soundOn_of_computable`, `exists_kleene_abstention_obstruction`:
  total coverage trade-off (`n ≥ 1`), infinite-abstention corollaries, and $n = 1$ computable
  specializations.
- `exists_partrec_separating_rePred`, `exists_partrec_string_separating_rePred`,
  `totalizeAbstain`, `totalizeAbstain_computableIn_dom_oracle`, `totalizeAbstain_computableIn_jump`,
  `totalizeAbstain_computableIn_empty_jump_of_partrec`,
  `IsPartialSoundOn`, `IsPartialCompleteOn`, `isPartialSoundOn_iff_isSoundOn_totalizeAbstain`,
  `isPartialCompleteOn_iff_isCompleteOn_totalizeAbstain`,
  `not_partialSoundOn_and_partialCompleteOn_of_recursiveIn`,
  `infinite_abstain_or_diverge_of_partialSoundOn_recursiveIn`,
  `not_partialSoundOn_and_partialCompleteOn_of_partrec`,
  `infinite_abstain_or_diverge_of_partialSoundOn_partrec`,
  `exists_kleene_partial_abstention_obstruction`, `isPartialSoundOn_none`, `partrec_none`,
  `exists_partrec_partialSoundOn_bool_witness`,
  `not_soundOn_and_completeOn_totalizeAbstain_of_recursiveIn`,
  `infinite_abstain_or_diverge_of_soundOn_recursiveIn`,
  `not_soundOn_and_completeOn_totalizeAbstain_of_partrec`,
  `infinite_abstain_or_diverge_of_soundOn_partrec`: partial-computation model, simultaneous r.e.
  enumeration, faithful partial soundness/coverage predicates, and `n ≥ 2` impossibility theorems.

## Source correspondence

- `hallucination.tex` (Section 3):
  - `Fact` (cf. Odifreddi; existence of $\Delta^0_n$-inseparable $\Sigma^0_n$ pairs with $\Pi^0_n$
    separator, `n ≥ 1`): `exists_kleene_inseparable_pair`.
  - `Lemma` (`lem:induced-separator`; abstaining system induces a separator `S_F`):
    `separates_separatorOf_of_yes_no`.
  - `Theorem` (`thm:coverage-trade-off-total`; $0^{(n-1)}$-computable `q_S`, non-$\Delta^0_n$
    `S_F` and `Y_F`, and total coverage trade-off for `n ≥ 1`):
    `not_isDelta_separatorOf_of_yes_no`, `not_isDelta_separatorOf_of_soundOn_completeOn`,
    `not_isDelta_yesSet_and_not_computableIn_of_yes_no`,
    `not_isDelta_one_yesSet_and_not_computable_of_yes_no`, `yes_no_of_soundOn_completeOn`,
    `not_soundOn_and_completeOn_of_isDeltaInseparable`, `infinite_abstain_of_soundOn`,
    `exists_abstain_of_soundOn`, `infinite_image_abstain_of_soundOn_of_injective`,
    `not_soundOn_and_completeOn_of_computable`, `infinite_abstain_of_soundOn_of_computable`,
    `exists_abstain_of_soundOn_of_computable`, `exists_kleene_abstention_obstruction`.
  - `Remark` & `Corollary` (Coverage trade-off, partial case, `n ≥ 2` with $0^{(n-1)}$-computable
    `q_S` and $0^{(n-2)}$-computable partial `F`):
    `exists_partrec_separating_rePred`, `exists_partrec_string_separating_rePred`,
    `totalizeAbstain`, `totalizeAbstain_def`, `totalizeAbstain_eq_of_dom`,
    `totalizeAbstain_eq_of_not_dom`, `totalizeAbstain_eq_of_mem`,
    `mem_iff_dom_and_totalizeAbstain_eq`, `totalizeAbstain_computableIn_dom_oracle`,
    `totalizeAbstain_computableIn_jump`, `totalizeAbstain_computableIn_empty_jump_of_partrec`,
    `IsPartialSoundOn`, `IsPartialCompleteOn`, `isPartialSoundOn_iff_isSoundOn_totalizeAbstain`,
    `isPartialCompleteOn_iff_isCompleteOn_totalizeAbstain`,
    `not_partialSoundOn_and_partialCompleteOn_of_recursiveIn`,
    `infinite_abstain_or_diverge_of_partialSoundOn_recursiveIn`,
    `not_partialSoundOn_and_partialCompleteOn_of_partrec`,
    `infinite_abstain_or_diverge_of_partialSoundOn_partrec`,
    `exists_kleene_partial_abstention_obstruction`, `isPartialSoundOn_none`, `partrec_none`,
    `exists_partrec_partialSoundOn_bool_witness`,
    `not_soundOn_and_completeOn_totalizeAbstain_of_recursiveIn`,
    `infinite_abstain_or_diverge_of_soundOn_recursiveIn`,
    `not_soundOn_and_completeOn_totalizeAbstain_of_partrec`,
    `infinite_abstain_or_diverge_of_soundOn_partrec`.
-/

public section

namespace Papers.arxiv_2604_28067

open Encodable TauCeti.ArithmeticalHierarchy

/-! ### Kleene existence of $\Delta^0_n$-inseparable $\Sigma^0_n$ pairs -/

section KleeneExistence

/-- **Kleene's existence theorem.** For every `n ≥ 1`, there exist disjoint $\Sigma^0_n$ sets
`A, B : Set ℕ` that are $\Delta^0_n$-inseparable, while the $\Pi^0_n$ set `Bᶜ` separates `A` from
`B`. -/
theorem exists_kleene_inseparable_pair (n : ℕ) (hn : 1 ≤ n) :
    ∃ A B : Set ℕ,
      IsSigma (∅ : Set ℕ) n (· ∈ A) ∧ IsSigma (∅ : Set ℕ) n (· ∈ B) ∧
      IsPi (∅ : Set ℕ) n (· ∈ Bᶜ) ∧ Bᶜ.Separates A B ∧
        Set.IsDeltaInseparable (∅ : Set ℕ) n A B := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  exact Set.exists_isSigma_disjoint_isDeltaInseparable_separates_isPi (∅ : Set ℕ) m

end KleeneExistence

/-! ### Main separation theorem -/

section MainSeparation

/-- If `F (q x) = .yes` on `A` and `F (q x) = .no` on `B`, then the induced set `separatorOf q F`
separates `A` from `B`. -/
theorem separates_separatorOf_of_yes_no {α : Type*} {q : ℕ → List α} {F : List α → Answer}
    {A B : Set ℕ} (hA : ∀ x ∈ A, F (q x) = .yes) (hB : ∀ x ∈ B, F (q x) = .no) :
    (separatorOf q F).Separates A B := by
  rw [Set.separates_iff]
  refine ⟨fun x hx ↦ mem_separatorOf_iff.mpr (hA x hx), fun x hxS hxB ↦ ?_⟩
  have hy := mem_separatorOf_iff.mp hxS
  have hn := hB x hxB
  exact Answer.noConfusion (hy.symm.trans hn)

/-- If `(A, B)` is $\Delta^0_n$-inseparable and `F` answers `.yes` on `q '' A` and `.no` on
`q '' B`, then the induced separator `separatorOf q F` (`S_F`) is not $\Delta^0_n$. -/
theorem not_isDelta_separatorOf_of_yes_no
    {α : Type*} {n : ℕ} {A B : Set ℕ}
    (hinsep : Set.IsDeltaInseparable (∅ : Set ℕ) n A B) {q : ℕ → List α}
    {F : List α → Answer} (hA : ∀ x ∈ A, F (q x) = .yes) (hB : ∀ x ∈ B, F (q x) = .no) :
    ¬ IsDelta (∅ : Set ℕ) n (· ∈ separatorOf q F) :=
  fun hS ↦ hinsep.not_separates (separatorOf q F) hS (separates_separatorOf_of_yes_no hA hB)

/-- **Main separation theorem (level `n ≥ 1`).** If `(A, B)` is $\Delta^0_n$-inseparable,
`q : ℕ → List α` is computable in $0^{(n-1)}$, and `F` answers `.yes` on `q '' A` and `.no` on
`q '' B`, then the yes-answer set `yesSet F` (`Y_F`) is not $\Delta^0_n$, and `F` is not
computable in $0^{(n-1)}$. -/
theorem not_isDelta_yesSet_and_not_computableIn_of_yes_no
    {α : Type*} [Primcodable α] {n : ℕ} (hn : 1 ≤ n) {A B : Set ℕ}
    (hinsep : Set.IsDeltaInseparable (∅ : Set ℕ) n A B) {q : ℕ → List α}
    (hq : ComputableIn {(Set.jump^[n - 1] (∅ : Set ℕ)).oracle} q)
    {F : List α → Answer} (hA : ∀ x ∈ A, F (q x) = .yes) (hB : ∀ x ∈ B, F (q x) = .no) :
    ¬ IsDelta (∅ : Set ℕ) n (· ∈ yesSet F) ∧
      ¬ ComputableIn {(Set.jump^[n - 1] (∅ : Set ℕ)).oracle} F := by
  have hnotY : ¬ IsDelta (∅ : Set ℕ) n (· ∈ yesSet F) := by
    intro hY
    obtain ⟨b, hb, hbiff⟩ := (isDelta_iff_computableIn_bool hn).mp hY
    have hS : IsDelta (∅ : Set ℕ) n (· ∈ separatorOf q F) :=
      (isDelta_iff_computableIn_bool hn).mpr
        ⟨fun x ↦ b (q x), hb.comp hq, fun x ↦ by
          simpa [mem_separatorOf_iff, mem_yesSet_iff] using hbiff (q x)⟩
    exact not_isDelta_separatorOf_of_yes_no hinsep hA hB hS
  refine ⟨hnotY, fun hF ↦ hnotY ?_⟩
  have hbeq : ComputableIn {(Set.jump^[n - 1] (∅ : Set ℕ)).oracle}
      (fun w : List α ↦ F w == Answer.yes) :=
    (Primrec.beq.comp Primrec.id (Primrec.const Answer.yes)).computableIn.comp hF
  exact (isDelta_iff_computableIn_bool hn).mpr
    ⟨fun w ↦ F w == Answer.yes, hbeq, fun w ↦ by simp⟩

/-- Computable (`n = 1`) specialization of `not_isDelta_yesSet_and_not_computableIn_of_yes_no`. -/
theorem not_isDelta_one_yesSet_and_not_computable_of_yes_no
    {α : Type*} [Primcodable α] {A B : Set ℕ}
    (hinsep : Set.IsDeltaInseparable (∅ : Set ℕ) 1 A B) {q : ℕ → List α} (hq : Computable q)
    {F : List α → Answer} (hA : ∀ x ∈ A, F (q x) = .yes) (hB : ∀ x ∈ B, F (q x) = .no) :
    ¬ IsDelta (∅ : Set ℕ) 1 (· ∈ yesSet F) ∧ ¬ Computable F := by
  have h := not_isDelta_yesSet_and_not_computableIn_of_yes_no le_rfl hinsep hq.computableIn hA hB
  exact ⟨h.1, fun hF ↦ h.2 hF.computableIn⟩

end MainSeparation

/-! ### Abstention-coverage trade-off -/

section AbstentionTradeOff

/-- Any system sound for a separator `S` of `(A, B)` and complete on `A ∪ B` must output `.yes`
on `A` and `.no` on `B`. -/
theorem yes_no_of_soundOn_completeOn {α : Type*} {q : ℕ → List α} {F : List α → Answer}
    {A B S : Set ℕ} (hsep : S.Separates A B) (hsound : IsSoundOn q S F)
    (hcomp : IsCompleteOn q (A ∪ B) F) :
    (∀ x ∈ A, F (q x) = .yes) ∧ (∀ x ∈ B, F (q x) = .no) := by
  obtain ⟨hAS, hSB⟩ := Set.separates_iff.mp hsep
  refine ⟨fun x hxA ↦ ?_, fun x hxB ↦ ?_⟩
  · exact (hsound.correct_definite_of_completeOn hcomp (Or.inl hxA)).1 (hAS hxA)
  · exact (hsound.correct_definite_of_completeOn hcomp (Or.inr hxB)).2
      fun hxS ↦ hSB hxS hxB

/-- If `S` separates `(A, B)` for a $\Delta^0_n$-inseparable pair `(A, B)` and `F` is both sound
for `S` on `q` and complete on `A ∪ B`, then the induced separator `separatorOf q F` (`S_F`) is
not $\Delta^0_n$. -/
theorem not_isDelta_separatorOf_of_soundOn_completeOn
    {α : Type*} {n : ℕ} {A B S : Set ℕ}
    (hinsep : Set.IsDeltaInseparable (∅ : Set ℕ) n A B) (hsep : S.Separates A B)
    {q : ℕ → List α} {F : List α → Answer}
    (hsound : IsSoundOn q S F) (hcomp : IsCompleteOn q (A ∪ B) F) :
    ¬ IsDelta (∅ : Set ℕ) n (· ∈ separatorOf q F) := by
  obtain ⟨hA, hB⟩ := yes_no_of_soundOn_completeOn hsep hsound hcomp
  exact not_isDelta_separatorOf_of_yes_no hinsep hA hB

/-- **Abstention-coverage trade-off (total case, `n ≥ 1`).** For a $0^{(n-1)}$-computable query
family `q`, no $0^{(n-1)}$-computable system `F` can be both sound for a separator `S` of a
$\Delta^0_n$-inseparable pair `(A, B)` and complete on `A ∪ B`. -/
theorem not_soundOn_and_completeOn_of_isDeltaInseparable
    {α : Type*} [Primcodable α] {n : ℕ} (hn : 1 ≤ n) {A B S : Set ℕ}
    (hinsep : Set.IsDeltaInseparable (∅ : Set ℕ) n A B) (hsep : S.Separates A B)
    {q : ℕ → List α} (hq : ComputableIn {(Set.jump^[n - 1] (∅ : Set ℕ)).oracle} q)
    {F : List α → Answer} (hF : ComputableIn {(Set.jump^[n - 1] (∅ : Set ℕ)).oracle} F) :
    ¬ (IsSoundOn q S F ∧ IsCompleteOn q (A ∪ B) F) := by
  rintro ⟨hsound, hcomp⟩
  obtain ⟨hA, hB⟩ := yes_no_of_soundOn_completeOn hsep hsound hcomp
  exact (not_isDelta_yesSet_and_not_computableIn_of_yes_no hn hinsep hq hA hB).2 hF

/-- **Infinitely many abstentions.** Every $0^{(n-1)}$-computable system that is sound for a
separator `S` of a $\Delta^0_n$-inseparable pair `(A, B)` on a $0^{(n-1)}$-computable query
family `q` must abstain on infinitely many query indices `x ∈ A ∪ B`. -/
theorem infinite_abstain_of_soundOn
    {α : Type*} [Primcodable α] {n : ℕ} (hn : 1 ≤ n) {A B S : Set ℕ}
    (hinsep : Set.IsDeltaInseparable (∅ : Set ℕ) n A B) (hsep : S.Separates A B)
    {q : ℕ → List α} (hq : ComputableIn {(Set.jump^[n - 1] (∅ : Set ℕ)).oracle} q)
    {F : List α → Answer} (hF : ComputableIn {(Set.jump^[n - 1] (∅ : Set ℕ)).oracle} F)
    (hsound : IsSoundOn q S F) :
    {x ∈ A ∪ B | F (q x) = .abstain}.Infinite := by
  rw [← Set.not_finite]
  intro hfin
  obtain ⟨hAS, hSB⟩ := Set.separates_iff.mp hsep
  let S' : Set ℕ := separatorOf q F
  have hFq : ComputableIn {(Set.jump^[n - 1] (∅ : Set ℕ)).oracle} (fun x ↦ F (q x)) :=
    hF.comp hq
  have hbeq : ComputableIn {(Set.jump^[n - 1] (∅ : Set ℕ)).oracle}
      (fun x ↦ F (q x) == Answer.yes) :=
    (Primrec.beq.comp Primrec.id (Primrec.const Answer.yes)).computableIn.comp hFq
  have hS' : IsDelta (∅ : Set ℕ) n (· ∈ S') :=
    (isDelta_iff_computableIn_bool hn).mpr
      ⟨fun x ↦ F (q x) == Answer.yes, hbeq, fun x ↦ by simp [S', mem_separatorOf_iff]⟩
  have hsymmA : (symmDiff A (A ∩ S')).Finite := by
    refine hfin.subset fun x hx ↦ ?_
    have hdiff : symmDiff A (A ∩ S') = A \ S' := by
      ext y
      simp only [Set.mem_symmDiff, Set.mem_sdiff, Set.mem_inter_iff]
      tauto
    rw [hdiff] at hx
    refine ⟨Or.inl hx.1, ?_⟩
    have hxS : x ∈ S := hAS hx.1
    have hny : F (q x) ≠ .yes := by simpa [S', mem_separatorOf_iff] using hx.2
    have hnn : F (q x) ≠ .no := fun hno ↦ hsound.not_mem_of_no hno hxS
    rcases answer_eq_cases (F (q x)) with h | h | h
    · exact False.elim (hny h)
    · exact False.elim (hnn h)
    · exact h
  have hsymmB : (symmDiff B B).Finite := by simp
  have hdisj : Disjoint (A ∩ S') B := hinsep.disjoint.mono_left Set.inter_subset_left
  have hinsep' : Set.IsDeltaInseparable (∅ : Set ℕ) n (A ∩ S') B :=
    hinsep.of_symmDiff_finite hsymmA hsymmB hdisj
  have hsep' : S'.Separates (A ∩ S') B := by
    rw [Set.separates_iff]
    refine ⟨Set.inter_subset_right, fun x hxS' hxB ↦ ?_⟩
    have hxS : x ∈ S := hsound.mem_of_yes (mem_separatorOf_iff.mp hxS')
    exact hSB hxS hxB
  exact hinsep'.not_separates S' hS' hsep'

/-- Every $0^{(n-1)}$-computable system sound for `S` on a $0^{(n-1)}$-computable query family
`q` must abstain on at least one `x ∈ A ∪ B`. -/
theorem exists_abstain_of_soundOn
    {α : Type*} [Primcodable α] {n : ℕ} (hn : 1 ≤ n) {A B S : Set ℕ}
    (hinsep : Set.IsDeltaInseparable (∅ : Set ℕ) n A B) (hsep : S.Separates A B)
    {q : ℕ → List α} (hq : ComputableIn {(Set.jump^[n - 1] (∅ : Set ℕ)).oracle} q)
    {F : List α → Answer} (hF : ComputableIn {(Set.jump^[n - 1] (∅ : Set ℕ)).oracle} F)
    (hsound : IsSoundOn q S F) :
    ∃ x ∈ A ∪ B, F (q x) = .abstain :=
  (infinite_abstain_of_soundOn hn hinsep hsep hq hF hsound).nonempty

/-- When the $0^{(n-1)}$-computable query encoding `q : ℕ → List α` is injective, a sound
$0^{(n-1)}$-computable system abstains on infinitely many distinct query strings in `q '' (A ∪ B)`.
-/
theorem infinite_image_abstain_of_soundOn_of_injective
    {α : Type*} [Primcodable α] {n : ℕ} (hn : 1 ≤ n) {A B S : Set ℕ}
    (hinsep : Set.IsDeltaInseparable (∅ : Set ℕ) n A B) (hsep : S.Separates A B)
    {q : ℕ → List α} (hq : ComputableIn {(Set.jump^[n - 1] (∅ : Set ℕ)).oracle} q)
    (hqinj : Function.Injective q) {F : List α → Answer}
    (hF : ComputableIn {(Set.jump^[n - 1] (∅ : Set ℕ)).oracle} F)
    (hsound : IsSoundOn q S F) :
    (q '' {x ∈ A ∪ B | F (q x) = .abstain}).Infinite :=
  (infinite_abstain_of_soundOn hn hinsep hsep hq hF hsound).image hqinj.injOn

/-- Computable (`n = 1`) specialization: no total computable system can be sound for a separator
`S` of a computably inseparable pair `(A, B)` and complete on `A ∪ B`. -/
theorem not_soundOn_and_completeOn_of_computable
    {α : Type*} [Primcodable α] {A B S : Set ℕ}
    (hinsep : Set.IsDeltaInseparable (∅ : Set ℕ) 1 A B) (hsep : S.Separates A B)
    {q : ℕ → List α} (hq : Computable q) {F : List α → Answer} (hF : Computable F) :
    ¬ (IsSoundOn q S F ∧ IsCompleteOn q (A ∪ B) F) :=
  not_soundOn_and_completeOn_of_isDeltaInseparable le_rfl hinsep hsep hq.computableIn
    hF.computableIn

/-- Computable (`n = 1`) specialization: every total computable sound system abstains on
infinitely many query indices `x ∈ A ∪ B`. -/
theorem infinite_abstain_of_soundOn_of_computable
    {α : Type*} [Primcodable α] {A B S : Set ℕ}
    (hinsep : Set.IsDeltaInseparable (∅ : Set ℕ) 1 A B) (hsep : S.Separates A B)
    {q : ℕ → List α} (hq : Computable q) {F : List α → Answer} (hF : Computable F)
    (hsound : IsSoundOn q S F) :
    {x ∈ A ∪ B | F (q x) = .abstain}.Infinite :=
  infinite_abstain_of_soundOn le_rfl hinsep hsep hq.computableIn hF.computableIn hsound

/-- Computable (`n = 1`) specialization: every total computable sound system abstains on at least
one `x ∈ A ∪ B`. -/
theorem exists_abstain_of_soundOn_of_computable
    {α : Type*} [Primcodable α] {A B S : Set ℕ}
    (hinsep : Set.IsDeltaInseparable (∅ : Set ℕ) 1 A B) (hsep : S.Separates A B)
    {q : ℕ → List α} (hq : Computable q) {F : List α → Answer} (hF : Computable F)
    (hsound : IsSoundOn q S F) :
    ∃ x ∈ A ∪ B, F (q x) = .abstain :=
  (infinite_abstain_of_soundOn_of_computable hinsep hsep hq hF hsound).nonempty

/-- **Combined Kleene abstention obstruction (total case, `n ≥ 1`).** For every `n ≥ 1` and every
`Primcodable` alphabet `α`, there exist $\Sigma^0_n$ sets `A, B` and a $\Pi^0_n$ separator `S`
(`S = Bᶜ`) such that for every $0^{(n-1)}$-computable query `q` and $0^{(n-1)}$-computable total
system `F`, `(q, F)` cannot be both sound for `S` and complete on `A ∪ B`, and every sound
$0^{(n-1)}$-computable system abstains on infinitely many `x ∈ A ∪ B`. -/
theorem exists_kleene_abstention_obstruction
    (α : Type*) [Primcodable α] (n : ℕ) (hn : 1 ≤ n) :
    ∃ A B S : Set ℕ,
      IsSigma (∅ : Set ℕ) n (· ∈ A) ∧ IsSigma (∅ : Set ℕ) n (· ∈ B) ∧
      IsPi (∅ : Set ℕ) n (· ∈ S) ∧ S.Separates A B ∧
      Set.IsDeltaInseparable (∅ : Set ℕ) n A B ∧
      ∀ (q : ℕ → List α) (F : List α → Answer),
        ComputableIn {(Set.jump^[n - 1] (∅ : Set ℕ)).oracle} q →
        ComputableIn {(Set.jump^[n - 1] (∅ : Set ℕ)).oracle} F →
        ¬ (IsSoundOn q S F ∧ IsCompleteOn q (A ∪ B) F) ∧
          (IsSoundOn q S F → {x ∈ A ∪ B | F (q x) = .abstain}.Infinite) := by
  obtain ⟨A, B, hA, hB, hPi, hsep, hinsep⟩ := exists_kleene_inseparable_pair n hn
  refine ⟨A, B, Bᶜ, hA, hB, hPi, hsep, hinsep, fun q F hq hF ↦ ⟨?_, ?_⟩⟩
  · exact not_soundOn_and_completeOn_of_isDeltaInseparable hn hinsep hsep hq hF
  · exact infinite_abstain_of_soundOn hn hinsep hsep hq hF

end AbstentionTradeOff

/-! ### Partial-computation model and totalization -/

section PartialModel

private theorem exists_primrec₂_bool_of_rePred {α : Type*} [Primcodable α] {p : α → Prop}
    (hp : REPred p) :
    ∃ r : α → ℕ → Bool, Primrec₂ r ∧ ∀ a, p a ↔ ∃ k : ℕ, r a k = true := by
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.1 hp
  let r : α → ℕ → Bool := fun a k ↦ (Nat.Partrec.Code.evaln k c (encode a)).isSome
  refine ⟨r, Primrec₂.mk ?_, fun a ↦ ?_⟩
  · exact Primrec.option_isSome.comp <|
      Nat.Partrec.Code.primrec_evaln.comp <|
        Primrec.pair (Primrec.pair Primrec.snd (Primrec.const c))
          (Primrec.encode.comp Primrec.fst)
  · have hc_eq : c.eval (encode a) = (Part.assert (p a) fun _ ↦ Part.some ()).map encode := by
      simpa [encodek] using congrFun hc (encode a)
    have hdom : p a ↔ (c.eval (encode a)).Dom := by
      rw [hc_eq, Part.dom_iff_mem]
      refine ⟨fun h ↦ ⟨encode (), Part.mem_map encode (Part.mem_assert h (Part.mem_some ()))⟩,
        fun ⟨_, hy⟩ ↦ ?_⟩
      obtain ⟨_, ha, _⟩ := (Part.mem_map_iff encode).mp hy
      exact ha.fst.1
    rw [hdom, Part.dom_iff_mem]
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨k, hk⟩ := Nat.Partrec.Code.evaln_complete.mp hy
      exact ⟨k, Option.isSome_iff_exists.mpr ⟨y, hk⟩⟩
    · rintro ⟨k, hk⟩
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hk
      exact ⟨y, Nat.Partrec.Code.evaln_sound hy⟩

/-- **Simultaneous r.e. enumeration on `ℕ`.** Given disjoint computably enumerable sets `A, B`,
there exists a partial computable function `f : ℕ →. Answer` returning `.yes` on `A`, `.no` on `B`,
and diverging outside `A ∪ B`. -/
theorem exists_partrec_separating_rePred {A B : Set ℕ} (hdisj : Disjoint A B)
    (hA : REPred (· ∈ A)) (hB : REPred (· ∈ B)) :
    ∃ f : ℕ →. Answer, Partrec f ∧ (∀ x ∈ A, Answer.yes ∈ f x) ∧
      (∀ x ∈ B, Answer.no ∈ f x) ∧ (∀ x ∉ A ∪ B, ¬ (f x).Dom) := by
  obtain ⟨rA, hrA, hiffA⟩ := exists_primrec₂_bool_of_rePred hA
  obtain ⟨rB, hrB, hiffB⟩ := exists_primrec₂_bool_of_rePred hB
  let step : ℕ → ℕ → Option Answer := fun x k ↦
    cond (rA x k) (some .yes) (cond (rB x k) (some .no) none)
  have hstep : Computable₂ step := by
    have hrAc : Computable (fun p : ℕ × ℕ ↦ rA p.1 p.2) := hrA.to_comp
    have hrBc : Computable (fun p : ℕ × ℕ ↦ rB p.1 p.2) := hrB.to_comp
    exact Computable₂.mk <|
      Computable.cond hrAc (Computable.const (some Answer.yes))
        (Computable.cond hrBc (Computable.const (some Answer.no)) (Computable.const none))
  let f : ℕ →. Answer := fun x ↦ Nat.rfindOpt (step x)
  refine ⟨f, Partrec.rfindOpt hstep, ?_, ?_, ?_⟩
  · intro x hxA
    obtain ⟨k₀, hk₀⟩ := (hiffA x).mp hxA
    have hxnB : x ∉ B := Set.disjoint_left.mp hdisj hxA
    have hdom : (f x).Dom := Nat.rfindOpt_dom.mpr ⟨k₀, .yes, by simp [step, hk₀]⟩
    have hmem : (f x).get hdom ∈ f x := Part.get_mem hdom
    obtain ⟨k, hk⟩ := Nat.rfindOpt_spec hmem
    have hBk : rB x k = false := Bool.eq_false_iff.mpr fun ht ↦ hxnB ((hiffB x).mpr ⟨k, ht⟩)
    have heq : (f x).get hdom = .yes := by
      cases hAk : rA x k <;> simp [step, hAk, hBk] at hk
      exact hk.symm
    exact heq ▸ hmem
  · intro x hxB
    obtain ⟨k₀, hk₀⟩ := (hiffB x).mp hxB
    have hxnA : x ∉ A := Set.disjoint_right.mp hdisj hxB
    have hAk₀ : rA x k₀ = false := Bool.eq_false_iff.mpr fun ht ↦ hxnA ((hiffA x).mpr ⟨k₀, ht⟩)
    have hdom : (f x).Dom := Nat.rfindOpt_dom.mpr ⟨k₀, .no, by simp [step, hAk₀, hk₀]⟩
    have hmem : (f x).get hdom ∈ f x := Part.get_mem hdom
    obtain ⟨k, hk⟩ := Nat.rfindOpt_spec hmem
    have hAk : rA x k = false := Bool.eq_false_iff.mpr fun ht ↦ hxnA ((hiffA x).mpr ⟨k, ht⟩)
    have heq : (f x).get hdom = .no := by
      cases hBk : rB x k <;> simp [step, hAk, hBk] at hk
      exact hk.symm
    exact heq ▸ hmem
  · intro x hxU hdom
    obtain ⟨k, a, ha⟩ := Nat.rfindOpt_dom.mp hdom
    have hAk : rA x k = false :=
      Bool.eq_false_iff.mpr fun ht ↦ hxU (Or.inl ((hiffA x).mpr ⟨k, ht⟩))
    have hBk : rB x k = false :=
      Bool.eq_false_iff.mpr fun ht ↦ hxU (Or.inr ((hiffB x).mpr ⟨k, ht⟩))
    simp [step, hAk, hBk] at ha

/-- **Simultaneous r.e. enumeration on strings `List α`.** Given computably enumerable sets
`A, B : Set ℕ` and a computable query map `q : ℕ → List α` with `Disjoint (q '' A) (q '' B)`,
there exists a partial computable function `f : List α →. Answer` returning `.yes` on `q '' A`,
`.no` on `q '' B`, and diverging outside `q '' (A ∪ B)`. -/
theorem exists_partrec_string_separating_rePred
    {α : Type*} [Primcodable α] {A B : Set ℕ} (hA : REPred (· ∈ A)) (hB : REPred (· ∈ B))
    {q : ℕ → List α} (hq : Computable q) (hqdisj : Disjoint (q '' A) (q '' B)) :
    ∃ f : List α →. Answer, Partrec f ∧ (∀ x ∈ A, Answer.yes ∈ f (q x)) ∧
      (∀ x ∈ B, Answer.no ∈ f (q x)) ∧ (∀ w ∉ q '' (A ∪ B), ¬ (f w).Dom) := by
  obtain ⟨rA, hrA, hiffA⟩ := exists_primrec₂_bool_of_rePred hA
  obtain ⟨rB, hrB, hiffB⟩ := exists_primrec₂_bool_of_rePred hB
  let step : List α → ℕ → Option Answer := fun w k ↦
    cond (encode (q k.unpair.1) == encode w)
      (cond (rA k.unpair.1 k.unpair.2) (some .yes)
        (cond (rB k.unpair.1 k.unpair.2) (some .no) none))
      none
  have hstep : Computable₂ step := by
    have hx : Computable (fun p : List α × ℕ ↦ p.2.unpair.1) :=
      Computable.fst.comp (Computable.unpair.comp Computable.snd)
    have ht : Computable (fun p : List α × ℕ ↦ p.2.unpair.2) :=
      Computable.snd.comp (Computable.unpair.comp Computable.snd)
    have hmatch : Computable (fun p : List α × ℕ ↦ encode (q p.2.unpair.1) == encode p.1) :=
      Primrec.beq.to_comp.comp
        (Computable.encode.comp (hq.comp hx)) (Computable.encode.comp Computable.fst)
    have hrAc : Computable (fun p : List α × ℕ ↦ rA p.2.unpair.1 p.2.unpair.2) :=
      hrA.to_comp.comp hx ht
    have hrBc : Computable (fun p : List α × ℕ ↦ rB p.2.unpair.1 p.2.unpair.2) :=
      hrB.to_comp.comp hx ht
    exact Computable₂.mk <|
      Computable.cond hmatch
        (Computable.cond hrAc (Computable.const (some Answer.yes))
          (Computable.cond hrBc (Computable.const (some Answer.no)) (Computable.const none)))
        (Computable.const none)
  let f : List α →. Answer := fun w ↦ Nat.rfindOpt (step w)
  refine ⟨f, Partrec.rfindOpt hstep, ?_, ?_, ?_⟩
  · intro x hxA
    obtain ⟨t₀, ht₀⟩ := (hiffA x).mp hxA
    have hstep₀ : step (q x) (Nat.pair x t₀) = some .yes := by
      simp [step, ht₀]
    have hdom : (f (q x)).Dom := Nat.rfindOpt_dom.mpr ⟨Nat.pair x t₀, .yes, by simp [hstep₀]⟩
    have hmem : (f (q x)).get hdom ∈ f (q x) := Part.get_mem hdom
    obtain ⟨k, hk⟩ := Nat.rfindOpt_spec hmem
    have hqeq : q k.unpair.1 = q x := by
      by_contra hne
      have hbf : (encode (q k.unpair.1) == encode (q x)) = false :=
        Bool.eq_false_iff.mpr fun h ↦ hne (encode_injective (beq_iff_eq.mp h))
      simp [step, hbf] at hk
    have hxnB : k.unpair.1 ∉ B := fun hxB ↦
      Set.disjoint_left.mp hqdisj ⟨x, hxA, rfl⟩ ⟨k.unpair.1, hxB, hqeq⟩
    have hBk : rB k.unpair.1 k.unpair.2 = false :=
      Bool.eq_false_iff.mpr fun ht ↦ hxnB ((hiffB k.unpair.1).mpr ⟨k.unpair.2, ht⟩)
    have heq : (f (q x)).get hdom = .yes := by
      cases hAk : rA k.unpair.1 k.unpair.2 <;> simp [step, hqeq, hAk, hBk] at hk
      exact hk.symm
    exact heq ▸ hmem
  · intro x hxB
    obtain ⟨t₀, ht₀⟩ := (hiffB x).mp hxB
    have hxnA : x ∉ A := fun hxA ↦
      Set.disjoint_left.mp hqdisj ⟨x, hxA, rfl⟩ ⟨x, hxB, rfl⟩
    have hAx₀ : rA x t₀ = false :=
      Bool.eq_false_iff.mpr fun ht ↦ hxnA ((hiffA x).mpr ⟨t₀, ht⟩)
    have hstep₀ : step (q x) (Nat.pair x t₀) = some .no := by
      simp [step, hAx₀, ht₀]
    have hdom : (f (q x)).Dom := Nat.rfindOpt_dom.mpr ⟨Nat.pair x t₀, .no, by simp [hstep₀]⟩
    have hmem : (f (q x)).get hdom ∈ f (q x) := Part.get_mem hdom
    obtain ⟨k, hk⟩ := Nat.rfindOpt_spec hmem
    have hqeq : q k.unpair.1 = q x := by
      by_contra hne
      have hbf : (encode (q k.unpair.1) == encode (q x)) = false :=
        Bool.eq_false_iff.mpr fun h ↦ hne (encode_injective (beq_iff_eq.mp h))
      simp [step, hbf] at hk
    have hxnA' : k.unpair.1 ∉ A := fun hxA ↦
      Set.disjoint_left.mp hqdisj ⟨k.unpair.1, hxA, hqeq⟩ ⟨x, hxB, rfl⟩
    have hAk : rA k.unpair.1 k.unpair.2 = false :=
      Bool.eq_false_iff.mpr fun ht ↦ hxnA' ((hiffA k.unpair.1).mpr ⟨k.unpair.2, ht⟩)
    have heq : (f (q x)).get hdom = .no := by
      cases hBk : rB k.unpair.1 k.unpair.2 <;> simp [step, hqeq, hAk, hBk] at hk
      exact hk.symm
    exact heq ▸ hmem
  · intro w hw hdom
    obtain ⟨k, a, ha⟩ := Nat.rfindOpt_dom.mp hdom
    have hqeq : q k.unpair.1 = w := by
      by_contra hne
      have hbf : (encode (q k.unpair.1) == encode w) = false :=
        Bool.eq_false_iff.mpr fun h ↦ hne (encode_injective (beq_iff_eq.mp h))
      simp [step, hbf] at ha
    have hnotA : k.unpair.1 ∉ A := fun hxA ↦ hw ⟨k.unpair.1, Or.inl hxA, hqeq⟩
    have hnotB : k.unpair.1 ∉ B := fun hxB ↦ hw ⟨k.unpair.1, Or.inr hxB, hqeq⟩
    have hAk : rA k.unpair.1 k.unpair.2 = false :=
      Bool.eq_false_iff.mpr fun ht ↦ hnotA ((hiffA k.unpair.1).mpr ⟨k.unpair.2, ht⟩)
    have hBk : rB k.unpair.1 k.unpair.2 = false :=
      Bool.eq_false_iff.mpr fun ht ↦ hnotB ((hiffB k.unpair.1).mpr ⟨k.unpair.2, ht⟩)
    simp [step, hAk, hBk] at ha

/-- Totalize a partial abstaining system `F : List α →. Answer` by assigning `.abstain` whenever
`F w` diverges (`¬ (F w).Dom`). -/
noncomputable def totalizeAbstain {α : Type*} (F : List α →. Answer) : List α → Answer :=
  RecursiveIn.totalize F .abstain

/-- Definitional unfolding of `totalizeAbstain`. -/
theorem totalizeAbstain_def {α : Type*} (F : List α →. Answer) :
    totalizeAbstain F = RecursiveIn.totalize F .abstain := by rfl

/-- On inputs where `F w` halts, `totalizeAbstain F w` agrees with `(F w).get h`. -/
@[simp, grind =]
theorem totalizeAbstain_eq_of_dom {α : Type*} {F : List α →. Answer} {w : List α}
    (h : (F w).Dom) : totalizeAbstain F w = (F w).get h := by
  rw [totalizeAbstain_def]
  exact RecursiveIn.totalize_eq_of_dom h

/-- On inputs where `F w` diverges, `totalizeAbstain F w` returns `.abstain`. -/
@[simp, grind =]
theorem totalizeAbstain_eq_of_not_dom {α : Type*} {F : List α →. Answer} {w : List α}
    (h : ¬ (F w).Dom) : totalizeAbstain F w = .abstain := by
  rw [totalizeAbstain_def]
  exact RecursiveIn.totalize_eq_of_not_dom h

/-- If `a ∈ F w`, then `totalizeAbstain F w = a`. -/
theorem totalizeAbstain_eq_of_mem {α : Type*} {F : List α →. Answer} {w : List α} {a : Answer}
    (ha : a ∈ F w) : totalizeAbstain F w = a := by
  rw [totalizeAbstain_def]
  exact RecursiveIn.totalize_eq_of_mem ha

/-- Characterization of `a ∈ F w` via halting domain and `totalizeAbstain F w = a`. -/
theorem mem_iff_dom_and_totalizeAbstain_eq {α : Type*} {F : List α →. Answer} {w : List α}
    {a : Answer} : a ∈ F w ↔ (F w).Dom ∧ totalizeAbstain F w = a := by
  rw [totalizeAbstain_def]
  exact RecursiveIn.mem_iff_dom_and_totalize_eq

/-- Totalization relative to the encoded partial graph of `F` and its halting oracle. -/
theorem totalizeAbstain_computableIn_dom_oracle {α : Type*} [Primcodable α]
    (F : List α →. Answer) :
    ComputableIn
      {fun n ↦ Part.bind (decode (α := List α) n) fun w ↦ (F w).map encode,
        (encode '' {w | (F w).Dom}).oracle}
      (totalizeAbstain F) := by
  rw [totalizeAbstain_def]
  exact RecursiveIn.totalize_computableIn_dom_oracle F .abstain

/-- If `F` is recursive in `Z.oracle`, then `totalizeAbstain F` is computable in `Z.jump.oracle`.
-/
theorem totalizeAbstain_computableIn_jump {α : Type*} [Primcodable α] {Z : Set ℕ}
    {F : List α →. Answer} (hF : RecursiveIn {Z.oracle} F) :
    ComputableIn {Z.jump.oracle} (totalizeAbstain F) := by
  rw [totalizeAbstain_def]
  exact RecursiveIn.totalize_computableIn_jump hF .abstain

/-- If `F : List α →. Answer` is partial computable, then `totalizeAbstain F` is computable in the
halting jump `0'` (`(∅ : Set ℕ).jump`). -/
theorem totalizeAbstain_computableIn_empty_jump_of_partrec {α : Type*} [Primcodable α]
    {F : List α →. Answer} (hF : Partrec F) :
    ComputableIn {((∅ : Set ℕ).jump).oracle} (totalizeAbstain F) :=
  totalizeAbstain_computableIn_jump hF.recursiveIn

/-- A partial system `F : List α →. Answer` is **sound** for `A` on query family `q` if whenever
`F (q x)` halts with `.yes` then `x ∈ A`, and whenever `F (q x)` halts with `.no` then `x ∉ A`.
Both `.abstain` and divergence count as non-hallucinating. -/
def IsPartialSoundOn {α : Type*} (q : ℕ → List α) (A : Set ℕ) (F : List α →. Answer) : Prop :=
  ∀ x : ℕ, (.yes ∈ F (q x) → x ∈ A) ∧ (.no ∈ F (q x) → x ∉ A)

/-- Definitional unfolding of `IsPartialSoundOn`. -/
theorem isPartialSoundOn_def {α : Type*} (q : ℕ → List α) (A : Set ℕ) (F : List α →. Answer) :
    IsPartialSoundOn q A F =
      ∀ x : ℕ, (.yes ∈ F (q x) → x ∈ A) ∧ (.no ∈ F (q x) → x ∉ A) := by rfl

/-- Characterization of `IsPartialSoundOn`. -/
@[simp, grind =]
theorem isPartialSoundOn_iff {α : Type*} {q : ℕ → List α} {A : Set ℕ} {F : List α →. Answer} :
    IsPartialSoundOn q A F ↔
      ∀ x : ℕ, (.yes ∈ F (q x) → x ∈ A) ∧ (.no ∈ F (q x) → x ∉ A) := Iff.rfl

/-- From partial soundness and `.yes ∈ F (q x)`, deduce `x ∈ A`. -/
theorem IsPartialSoundOn.mem_of_yes {α : Type*} {q : ℕ → List α} {A : Set ℕ}
    {F : List α →. Answer} (hsound : IsPartialSoundOn q A F) {x : ℕ} (hy : .yes ∈ F (q x)) :
    x ∈ A :=
  ((isPartialSoundOn_iff.mp hsound) x).1 hy

/-- From partial soundness and `.no ∈ F (q x)`, deduce `x ∉ A`. -/
theorem IsPartialSoundOn.not_mem_of_no {α : Type*} {q : ℕ → List α} {A : Set ℕ}
    {F : List α →. Answer} (hsound : IsPartialSoundOn q A F) {x : ℕ} (hn : .no ∈ F (q x)) :
    x ∉ A :=
  ((isPartialSoundOn_iff.mp hsound) x).2 hn

/-- A partial system `F : List α →. Answer` **covers** (is partially complete on) `D : Set ℕ` for
query family `q` if `F (q x)` halts with a definite answer (`.yes` or `.no`, neither `.abstain`
nor divergence) for every `x ∈ D`. -/
def IsPartialCompleteOn {α : Type*} (q : ℕ → List α) (D : Set ℕ) (F : List α →. Answer) :
    Prop :=
  ∀ x ∈ D, .yes ∈ F (q x) ∨ .no ∈ F (q x)

/-- Definitional unfolding of `IsPartialCompleteOn`. -/
theorem isPartialCompleteOn_def {α : Type*} (q : ℕ → List α) (D : Set ℕ)
    (F : List α →. Answer) :
    IsPartialCompleteOn q D F = ∀ x ∈ D, .yes ∈ F (q x) ∨ .no ∈ F (q x) := by rfl

/-- Characterization of `IsPartialCompleteOn`. -/
@[simp, grind =]
theorem isPartialCompleteOn_iff {α : Type*} {q : ℕ → List α} {D : Set ℕ}
    {F : List α →. Answer} :
    IsPartialCompleteOn q D F ↔ ∀ x ∈ D, .yes ∈ F (q x) ∨ .no ∈ F (q x) := Iff.rfl

/-- Partial coverage on `D` restricts to any subset `D' ⊆ D`. -/
theorem IsPartialCompleteOn.mono {α : Type*} {q : ℕ → List α} {D D' : Set ℕ}
    {F : List α →. Answer} (hcomp : IsPartialCompleteOn q D F) (hsub : D' ⊆ D) :
    IsPartialCompleteOn q D' F :=
  fun x hx ↦ isPartialCompleteOn_iff.mp hcomp x (hsub hx)

/-- Partial coverage is closed under union of query index sets. -/
theorem IsPartialCompleteOn.union {α : Type*} {q : ℕ → List α} {D₁ D₂ : Set ℕ}
    {F : List α →. Answer} (h₁ : IsPartialCompleteOn q D₁ F)
    (h₂ : IsPartialCompleteOn q D₂ F) : IsPartialCompleteOn q (D₁ ∪ D₂) F := by
  rintro x (hx | hx)
  · exact isPartialCompleteOn_iff.mp h₁ x hx
  · exact isPartialCompleteOn_iff.mp h₂ x hx

/-- A partial system `F` is partially sound for `A` on `q` if and only if its abstention
totalization `totalizeAbstain F` is sound for `A` on `q`. -/
theorem isPartialSoundOn_iff_isSoundOn_totalizeAbstain {α : Type*} {q : ℕ → List α}
    {A : Set ℕ} {F : List α →. Answer} :
    IsPartialSoundOn q A F ↔ IsSoundOn q A (totalizeAbstain F) := by
  rw [isPartialSoundOn_iff, isSoundOn_iff]
  refine forall_congr' fun x ↦ and_congr ?_ ?_
  · constructor
    · intro h hy
      by_cases hdom : (F (q x)).Dom
      · exact h (mem_iff_dom_and_totalizeAbstain_eq.mpr ⟨hdom, hy⟩)
      · rw [totalizeAbstain_eq_of_not_dom hdom] at hy
        exact Answer.noConfusion hy
    · intro h hy
      exact h (totalizeAbstain_eq_of_mem hy)
  · constructor
    · intro h hn
      by_cases hdom : (F (q x)).Dom
      · exact h (mem_iff_dom_and_totalizeAbstain_eq.mpr ⟨hdom, hn⟩)
      · rw [totalizeAbstain_eq_of_not_dom hdom] at hn
        exact Answer.noConfusion hn
    · intro h hn
      exact h (totalizeAbstain_eq_of_mem hn)

/-- A partial system `F` is partially complete on `D` for `q` if and only if its abstention
totalization `totalizeAbstain F` is complete on `D` for `q`. -/
theorem isPartialCompleteOn_iff_isCompleteOn_totalizeAbstain {α : Type*} {q : ℕ → List α}
    {D : Set ℕ} {F : List α →. Answer} :
    IsPartialCompleteOn q D F ↔ IsCompleteOn q D (totalizeAbstain F) := by
  rw [isPartialCompleteOn_iff, isCompleteOn_iff]
  refine forall₂_congr fun x _ ↦ ?_
  constructor
  · rintro (hy | hn)
    · exact Or.inl (totalizeAbstain_eq_of_mem hy)
    · exact Or.inr (totalizeAbstain_eq_of_mem hn)
  · rintro (hy | hn)
    · by_cases hdom : (F (q x)).Dom
      · exact Or.inl (mem_iff_dom_and_totalizeAbstain_eq.mpr ⟨hdom, hy⟩)
      · rw [totalizeAbstain_eq_of_not_dom hdom] at hy
        exact Answer.noConfusion hy
    · by_cases hdom : (F (q x)).Dom
      · exact Or.inr (mem_iff_dom_and_totalizeAbstain_eq.mpr ⟨hdom, hn⟩)
      · rw [totalizeAbstain_eq_of_not_dom hdom] at hn
        exact Answer.noConfusion hn

private theorem totalizeAbstain_computableIn_of_recursiveIn_sub_two {α : Type*} [Primcodable α]
    {n : ℕ} (hn : 2 ≤ n) {F : List α →. Answer}
    (hF : RecursiveIn {(Set.jump^[n - 2] (∅ : Set ℕ)).oracle} F) :
    ComputableIn {(Set.jump^[n - 1] (∅ : Set ℕ)).oracle} (totalizeAbstain F) := by
  have hjump := totalizeAbstain_computableIn_jump hF
  have hidx : (Set.jump^[n - 2] (∅ : Set ℕ)).jump = Set.jump^[n - 1] (∅ : Set ℕ) := by
    rw [← Function.iterate_succ_apply' Set.jump (n - 2)]
    congr 1
    omega
  rwa [hidx] at hjump

/-- **Coverage trade-off (partial case, `n ≥ 2`).** For a $0^{(n-1)}$-computable query family
`q`, no $0^{(n-2)}$-computable partial system `F : List α →. Answer` can be both partially sound
for a separator `S` of a $\Delta^0_n$-inseparable pair `(A, B)` and partially complete on `A ∪ B`.
-/
theorem not_partialSoundOn_and_partialCompleteOn_of_recursiveIn
    {α : Type*} [Primcodable α] {n : ℕ} (hn : 2 ≤ n) {A B S : Set ℕ}
    (hinsep : Set.IsDeltaInseparable (∅ : Set ℕ) n A B) (hsep : S.Separates A B)
    {q : ℕ → List α} (hq : ComputableIn {(Set.jump^[n - 1] (∅ : Set ℕ)).oracle} q)
    {F : List α →. Answer}
    (hF : RecursiveIn {(Set.jump^[n - 2] (∅ : Set ℕ)).oracle} F) :
    ¬ (IsPartialSoundOn q S F ∧ IsPartialCompleteOn q (A ∪ B) F) := by
  rw [isPartialSoundOn_iff_isSoundOn_totalizeAbstain,
    isPartialCompleteOn_iff_isCompleteOn_totalizeAbstain]
  exact not_soundOn_and_completeOn_of_isDeltaInseparable (by omega) hinsep hsep hq
    (totalizeAbstain_computableIn_of_recursiveIn_sub_two hn hF)

/-- **Infinitely many abstentions or divergences (partial case, `n ≥ 2`).** If `q` is
$0^{(n-1)}$-computable, `F : List α →. Answer` is $0^{(n-2)}$-computable, and `F` is partially
sound for a separator `S` of a $\Delta^0_n$-inseparable pair `(A, B)`, then `F (q x)` either
explicitly abstains or diverges for infinitely many `x ∈ A ∪ B`. -/
theorem infinite_abstain_or_diverge_of_partialSoundOn_recursiveIn
    {α : Type*} [Primcodable α] {n : ℕ} (hn : 2 ≤ n) {A B S : Set ℕ}
    (hinsep : Set.IsDeltaInseparable (∅ : Set ℕ) n A B) (hsep : S.Separates A B)
    {q : ℕ → List α} (hq : ComputableIn {(Set.jump^[n - 1] (∅ : Set ℕ)).oracle} q)
    {F : List α →. Answer}
    (hF : RecursiveIn {(Set.jump^[n - 2] (∅ : Set ℕ)).oracle} F)
    (hsound : IsPartialSoundOn q S F) :
    {x ∈ A ∪ B | F (q x) = Part.some .abstain ∨ ¬ (F (q x)).Dom}.Infinite := by
  have hsound' := isPartialSoundOn_iff_isSoundOn_totalizeAbstain.mp hsound
  have hinf := infinite_abstain_of_soundOn (by omega) hinsep hsep hq
    (totalizeAbstain_computableIn_of_recursiveIn_sub_two hn hF) hsound'
  refine hinf.mono ?_
  rintro x ⟨hxAB, hxab⟩
  refine ⟨hxAB, ?_⟩
  by_cases hdom : (F (q x)).Dom
  · exact Or.inl (Part.eq_some_iff.mpr (mem_iff_dom_and_totalizeAbstain_eq.mpr ⟨hdom, hxab⟩))
  · exact Or.inr hdom

/-- **Partial-computable coverage trade-off (`n = 2`).** For a $0'$-computable query family `q`, no
partial computable system `F : List α →. Answer` can be both partially sound for a separator `S`
of a $\Delta^0_2$-inseparable pair `(A, B)` and partially complete on `A ∪ B`. -/
theorem not_partialSoundOn_and_partialCompleteOn_of_partrec
    {α : Type*} [Primcodable α] {A B S : Set ℕ}
    (hinsep : Set.IsDeltaInseparable (∅ : Set ℕ) 2 A B) (hsep : S.Separates A B)
    {q : ℕ → List α} (hq : ComputableIn {((∅ : Set ℕ).jump).oracle} q)
    {F : List α →. Answer} (hF : Partrec F) :
    ¬ (IsPartialSoundOn q S F ∧ IsPartialCompleteOn q (A ∪ B) F) := by
  have hq' : ComputableIn {(Set.jump^[2 - 1] (∅ : Set ℕ)).oracle} q := by
    simpa only [Nat.reduceSub, Function.iterate_one] using hq
  have hF' : RecursiveIn {(Set.jump^[2 - 2] (∅ : Set ℕ)).oracle} F := hF.recursiveIn
  exact not_partialSoundOn_and_partialCompleteOn_of_recursiveIn (n := 2) le_rfl hinsep hsep hq' hF'

/-- **Infinitely many abstentions or divergences for partial computable systems (`n = 2`).** For a
$0'$-computable query family `q` and partial computable `F : List α →. Answer` partially sound for a
separator `S` of a $\Delta^0_2$-inseparable pair `(A, B)`, `F (q x)` either explicitly abstains
or diverges for infinitely many `x ∈ A ∪ B`. -/
theorem infinite_abstain_or_diverge_of_partialSoundOn_partrec
    {α : Type*} [Primcodable α] {A B S : Set ℕ}
    (hinsep : Set.IsDeltaInseparable (∅ : Set ℕ) 2 A B) (hsep : S.Separates A B)
    {q : ℕ → List α} (hq : ComputableIn {((∅ : Set ℕ).jump).oracle} q)
    {F : List α →. Answer} (hF : Partrec F) (hsound : IsPartialSoundOn q S F) :
    {x ∈ A ∪ B | F (q x) = Part.some .abstain ∨ ¬ (F (q x)).Dom}.Infinite := by
  have hq' : ComputableIn {(Set.jump^[2 - 1] (∅ : Set ℕ)).oracle} q := by
    simpa only [Nat.reduceSub, Function.iterate_one] using hq
  have hF' : RecursiveIn {(Set.jump^[2 - 2] (∅ : Set ℕ)).oracle} F := hF.recursiveIn
  exact infinite_abstain_or_diverge_of_partialSoundOn_recursiveIn (n :=
    2) le_rfl hinsep hsep hq' hF'
    hsound

/-- **Combined Kleene partial abstention obstruction (`n ≥ 2`).** For every `n ≥ 2` and every
`Primcodable` alphabet `α`, there exist $\Sigma^0_n$ sets `A, B` and a $\Pi^0_n$ separator `S`
(`S = Bᶜ`) such that for every $0^{(n-1)}$-computable query `q` and $0^{(n-2)}$-computable
partial system `F : List α →. Answer`, `(q, F)` cannot be both partially sound for `S` and
partially complete on `A ∪ B`, and every partially sound `F` abstains or diverges on infinitely
many `x ∈ A ∪ B`. -/
theorem exists_kleene_partial_abstention_obstruction
    (α : Type*) [Primcodable α] (n : ℕ) (hn : 2 ≤ n) :
    ∃ A B S : Set ℕ,
      IsSigma (∅ : Set ℕ) n (· ∈ A) ∧ IsSigma (∅ : Set ℕ) n (· ∈ B) ∧
      IsPi (∅ : Set ℕ) n (· ∈ S) ∧ S.Separates A B ∧
      Set.IsDeltaInseparable (∅ : Set ℕ) n A B ∧
      ∀ (q : ℕ → List α) (F : List α →. Answer),
        ComputableIn {(Set.jump^[n - 1] (∅ : Set ℕ)).oracle} q →
        RecursiveIn {(Set.jump^[n - 2] (∅ : Set ℕ)).oracle} F →
        ¬ (IsPartialSoundOn q S F ∧ IsPartialCompleteOn q (A ∪ B) F) ∧
          (IsPartialSoundOn q S F →
            {x ∈ A ∪ B | F (q x) = Part.some .abstain ∨ ¬ (F (q x)).Dom}.Infinite) := by
  obtain ⟨A, B, hA, hB, hPi, hsep, hinsep⟩ := exists_kleene_inseparable_pair n (by omega)
  refine ⟨A, B, Bᶜ, hA, hB, hPi, hsep, hinsep, fun q F hq hF ↦ ⟨?_, ?_⟩⟩
  · exact not_partialSoundOn_and_partialCompleteOn_of_recursiveIn hn hinsep hsep hq hF
  · exact infinite_abstain_or_diverge_of_partialSoundOn_recursiveIn hn hinsep hsep hq hF

/-- The everywhere-divergent partial system `fun _ ↦ Part.none` is partially sound for every set
and query family. -/
theorem isPartialSoundOn_none {α : Type*} (q : ℕ → List α) (A : Set ℕ) :
    IsPartialSoundOn q A (fun _ ↦ (Part.none : Part Answer)) := by
  intro x
  simp

/-- The everywhere-divergent partial system `fun _ ↦ Part.none` is partial computable for any
`Primcodable` alphabet `α`. -/
theorem partrec_none {α : Type*} [Primcodable α] :
    Partrec (fun _ : List α ↦ (Part.none : Part Answer)) :=
  Partrec.none

/-- The everywhere-divergent partial system is not partially complete on any nonempty query domain
`D`. -/
theorem not_isPartialCompleteOn_none {α : Type*} {q : ℕ → List α} {D : Set ℕ} (hD : D.Nonempty) :
    ¬ IsPartialCompleteOn q D (fun _ ↦ (Part.none : Part Answer)) := by
  intro hcomp
  obtain ⟨x, hx⟩ := hD
  rcases isPartialCompleteOn_iff.mp hcomp x hx with h | h <;> simp at h

/-- Non-vacuity witness for partial soundness on `α = Bool`: taking `A = {x | Even x}`, unary
encoding `q x = List.replicate x true`, and the partial computable function returning `.yes` on
even-length inputs and diverging on odd-length inputs yields a partially sound system that halts
with `.yes` on `A` and diverges outside `A` (while `fun _ ↦ Part.none` is also partially sound
and `Partrec`). -/
theorem exists_partrec_partialSoundOn_bool_witness :
    Partrec (fun _ : List Bool ↦ (Part.none : Part Answer)) ∧
      ∃ (A : Set ℕ) (q : ℕ → List Bool) (F : List Bool →. Answer),
        Computable q ∧ Partrec F ∧ IsPartialSoundOn q A F ∧ IsPartialCompleteOn q A F ∧
          (∃ x, Answer.yes ∈ F (q x)) ∧ (∃ y, ¬ (F (q y)).Dom) := by
  let A : Set ℕ := {x | Even x}
  let q : ℕ → List Bool := fun x ↦ List.replicate x true
  let F : List Bool →. Answer := fun w ↦ cond (w.length % 2 == 0) (Part.some .yes) Part.none
  have hq : Computable q := by
    have hrec : Computable (fun x ↦ Nat.rec (motive := fun _ ↦ List Bool) []
        (fun _ ih ↦ true :: ih) x) :=
      Computable.nat_rec Computable.id (Computable.const [])
        (Computable.list_cons.comp₂ (Computable.const true).to₂
          (Computable.snd.comp Computable.snd).to₂)
    refine hrec.of_eq fun x ↦ ?_
    induction x with
    | zero => rfl
    | succ n ih => simp [q, List.replicate_succ, ih]
  have hF : Partrec F := by
    have hmod : Computable (fun w : List Bool ↦ w.length % 2 == 0) :=
      (Primrec.beq.comp (Primrec.nat_mod.comp Primrec.list_length (Primrec.const 2))
        (Primrec.const 0)).to_comp
    exact Partrec.cond hmod (Computable.const Answer.yes).partrec Partrec.none
  refine ⟨Partrec.none, A, q, F, hq, hF, ?_, ?_, ⟨0, by simp [F, q]⟩, ⟨1, by simp [F, q]⟩⟩
  · intro x
    have hlen : (q x).length = x := List.length_replicate
    by_cases he : x % 2 = 0
    · have hxA : x ∈ A := Nat.even_iff.mpr he
      simp [F, hlen, he, hxA]
    · simp [F, hlen, he]
  · intro x hxA
    have he : x % 2 = 0 := Nat.even_iff.mp hxA
    exact Or.inl (by simp [F, q, he])

/-- **Relativized partial abstention-coverage trade-off via totalization (`n + 1`, `1 ≤ n`).**
For a $0^{(n)}$-computable query family `q`, no $0^{(n-1)}$-recursive partial system
`F : List α →. Answer` has a totalization `totalizeAbstain F` that is both sound for a separator
`S` of a $\Delta^0_{n+1}$-inseparable pair `(A, B)` and complete on `A ∪ B`. -/
theorem not_soundOn_and_completeOn_totalizeAbstain_of_recursiveIn
    {α : Type*} [Primcodable α] {n : ℕ} (hn : 1 ≤ n) {A B S : Set ℕ}
    (hinsep : Set.IsDeltaInseparable (∅ : Set ℕ) (n + 1) A B) (hsep : S.Separates A B)
    {q : ℕ → List α} (hq : ComputableIn {(Set.jump^[(n + 1) - 1] (∅ : Set ℕ)).oracle} q)
    {F : List α →. Answer} (hF : RecursiveIn {(Set.jump^[n - 1] (∅ : Set ℕ)).oracle} F) :
    ¬ (IsSoundOn q S (totalizeAbstain F) ∧ IsCompleteOn q (A ∪ B) (totalizeAbstain F)) := by
  have htot : ComputableIn {(Set.jump^[(n + 1) - 1] (∅ : Set ℕ)).oracle} (totalizeAbstain F) := by
    have hjump := totalizeAbstain_computableIn_jump hF
    have hidx : (Set.jump^[n - 1] (∅ : Set ℕ)).jump = Set.jump^[(n + 1) - 1] (∅ : Set ℕ) := by
      rw [← Function.iterate_succ_apply' Set.jump (n - 1)]
      congr 1
      omega
    rwa [hidx] at hjump
  exact not_soundOn_and_completeOn_of_isDeltaInseparable (Nat.le_add_left 1 n) hinsep hsep hq htot

/-- **Relativized partial abstention/divergence infinitude via totalization (`n + 1`, `1 ≤ n`).**
If `q` is $0^{(n)}$-computable, `F : List α →. Answer` is recursive in $0^{(n-1)}$, and
`totalizeAbstain F` is sound for a separator `S` of a $\Delta^0_{n+1}$-inseparable pair `(A, B)`,
then `F (q x)` either abstains or diverges for infinitely many `x ∈ A ∪ B`. -/
theorem infinite_abstain_or_diverge_of_soundOn_recursiveIn
    {α : Type*} [Primcodable α] {n : ℕ} (hn : 1 ≤ n) {A B S : Set ℕ}
    (hinsep : Set.IsDeltaInseparable (∅ : Set ℕ) (n + 1) A B) (hsep : S.Separates A B)
    {q : ℕ → List α} (hq : ComputableIn {(Set.jump^[(n + 1) - 1] (∅ : Set ℕ)).oracle} q)
    {F : List α →. Answer} (hF : RecursiveIn {(Set.jump^[n - 1] (∅ : Set ℕ)).oracle} F)
    (hsound : IsSoundOn q S (totalizeAbstain F)) :
    {x ∈ A ∪ B | F (q x) = Part.some .abstain ∨ ¬ (F (q x)).Dom}.Infinite := by
  have htot : ComputableIn {(Set.jump^[(n + 1) - 1] (∅ : Set ℕ)).oracle} (totalizeAbstain F) := by
    have hjump := totalizeAbstain_computableIn_jump hF
    have hidx : (Set.jump^[n - 1] (∅ : Set ℕ)).jump = Set.jump^[(n + 1) - 1] (∅ : Set ℕ) := by
      rw [← Function.iterate_succ_apply' Set.jump (n - 1)]
      congr 1
      omega
    rwa [hidx] at hjump
  have hinf := infinite_abstain_of_soundOn (Nat.le_add_left 1 n) hinsep hsep hq htot hsound
  refine hinf.mono ?_
  rintro x ⟨hxAB, hxab⟩
  refine ⟨hxAB, ?_⟩
  by_cases hdom : (F (q x)).Dom
  · left
    exact Part.eq_some_iff.mpr (mem_iff_dom_and_totalizeAbstain_eq.mpr ⟨hdom, hxab⟩)
  · exact Or.inr hdom

/-- **Partial-computable abstention-coverage trade-off (`n = 2`).** No partial computable
function `F : List α →. Answer` has a totalization `totalizeAbstain F` that is both sound for a
separator `S` of a $\Delta^0_2$-inseparable pair `(A, B)` and complete on `A ∪ B`. -/
theorem not_soundOn_and_completeOn_totalizeAbstain_of_partrec
    {α : Type*} [Primcodable α] {A B S : Set ℕ}
    (hinsep : Set.IsDeltaInseparable (∅ : Set ℕ) 2 A B) (hsep : S.Separates A B)
    {q : ℕ → List α} (hq : Computable q) {F : List α →. Answer} (hF : Partrec F) :
    ¬ (IsSoundOn q S (totalizeAbstain F) ∧ IsCompleteOn q (A ∪ B) (totalizeAbstain F)) :=
  not_soundOn_and_completeOn_totalizeAbstain_of_recursiveIn le_rfl hinsep hsep hq.computableIn
    hF.recursiveIn

/-- **Infinitely many abstentions or divergences for partial computable systems (`n = 2`).** If
`F : List α →. Answer` is partial computable and `totalizeAbstain F` is sound for a separator `S`
of a $\Delta^0_2$-inseparable pair `(A, B)`, then `F (q x)` either explicitly abstains or diverges
for infinitely many `x ∈ A ∪ B`. -/
theorem infinite_abstain_or_diverge_of_soundOn_partrec
    {α : Type*} [Primcodable α] {A B S : Set ℕ}
    (hinsep : Set.IsDeltaInseparable (∅ : Set ℕ) 2 A B) (hsep : S.Separates A B)
    {q : ℕ → List α} (hq : Computable q) {F : List α →. Answer} (hF : Partrec F)
    (hsound : IsSoundOn q S (totalizeAbstain F)) :
    {x ∈ A ∪ B | F (q x) = Part.some .abstain ∨ ¬ (F (q x)).Dom}.Infinite :=
  infinite_abstain_or_diverge_of_soundOn_recursiveIn le_rfl hinsep hsep hq.computableIn
    hF.recursiveIn hsound

end PartialModel

end Papers.arxiv_2604_28067
