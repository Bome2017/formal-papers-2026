module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Campioni, "Unrefinable Partitions
   into Distinct Parts and Numerical Semigroups", arXiv:2601.10227v1,
   https://arxiv.org/abs/2601.10227. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_10227.ForbiddenVectorInvariants
public import Papers.arxiv_2601_10227.ForbiddenVectorEval
public import Mathlib.NumberTheory.FrobeniusNumber
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring

/-!
# Forbidden-Vector Threshold Criterion, Unrefinable Sequences, and Saturation

This module formalizes the threshold characterization of unrefinability via `forbiddenVector`,
worked examples, infinite unrefinable sequences, saturation, Lemma 3, and a sharp `Nat.setGcd`
characterization of saturation and extension finiteness from Section 2.1 of Lorenzo Campioni,
*Unrefinable Partitions into Distinct Parts and Numerical Semigroups* (`arXiv:2601.10227v1`), under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2601_10227.IsUnrefinableSet`,
  `Papers.arxiv_2601_10227.IsUnrefinableSequence`,
  `Papers.arxiv_2601_10227.isUnrefinable_iff_isUnrefinableSet`,
  `Papers.arxiv_2601_10227.odd_isUnrefinableSet`,
  `Papers.arxiv_2601_10227.odd_isUnrefinableSequence`: finite and infinite unrefinable sequences
  of parts, equivalence with `IsUnrefinable`, and the odd-number example.
- `Papers.arxiv_2601_10227.mem_missingParts_of_forbiddenVector_eq`,
  `Papers.arxiv_2601_10227.isUnrefinable_iff_lt_forbiddenVector`: missing-part invariant and
  exact threshold characterization of unrefinability via `forbiddenVector`.
- `Papers.arxiv_2601_10227.example1_refinable`,
  `Papers.arxiv_2601_10227.example1_unrefinable`,
  `Papers.arxiv_2601_10227.evalVectorOfList_6_10`,
  `Papers.arxiv_2601_10227.evalVectorOfList_6_18`: worked Examples 1 and 2.
- `Papers.arxiv_2601_10227.IsSaturatedForbiddenVector`,
  `Papers.arxiv_2601_10227.saturated_card_le_length_erratum`,
  `Papers.arxiv_2601_10227.isSaturatedForbiddenVector_iff_setGcd_eq_one`,
  `Papers.arxiv_2601_10227.lemma3_saturated_of_coprime`,
  `Papers.arxiv_2601_10227.lemma3_finite_of_coprime`,
  `Papers.arxiv_2601_10227.lemma3_saturated_and_finite_of_coprime`,
  `Papers.arxiv_2601_10227.lemma3_converse_counterexample`,
  `Papers.arxiv_2601_10227.exists_infinite_unrefinableSet_of_one_lt_setGcd`,
  `Papers.arxiv_2601_10227.isSaturatedForbiddenVector_iff_forall_extension_finite`: saturation,
  Lemma 3, converse counterexample, and sharp `Nat.setGcd` characterization.

## Source correspondence

Specification file: `main.tex` (`arXiv:2601.10227v1`).

- `main.tex:202-208` (Remark after ): `mem_missingParts_of_forbiddenVector_eq`,
  `isUnrefinable_iff_lt_forbiddenVector`.
- `main.tex:213-288` (Example 1): `evalVectorOfList_6_7`, `evalVectorOfList_6_7_9`,
  `evalVectorOfList_6_7_9_13`, `example1_refinable`, `example1_unrefinable`.
- `main.tex:292-320` (Example 2): `evalVectorOfList_6_10`, `evalVectorOfList_6_18`.
- `main.tex:326-333` (Definition 5 , Example 3):
  `IsUnrefinableSet`, `IsUnrefinableSequence`, `isUnrefinable_iff_isUnrefinableSet`,
  `odd_isUnrefinableSet`, `odd_isUnrefinableSequence`.
- `main.tex:335-341` (Definition 6 ): `IsSaturatedForbiddenVector`,
  `saturated_card_le_length_erratum`.
- `main.tex:344-351` (Lemma 3): `lemma3_saturated_of_coprime`, `lemma3_finite_of_coprime`,
  `lemma3_saturated_and_finite_of_coprime`, `lemma3_converse_counterexample`,
  `isSaturatedForbiddenVector_iff_setGcd_eq_one`,
  `exists_infinite_unrefinableSet_of_one_lt_setGcd`,
  `isSaturatedForbiddenVector_iff_forall_extension_finite`.

## Formalization Notes

- In `main.tex:337-340`, the displayed condition
  `#{p_j ≤ l | 0 ≤ j ≤ μ_1 - 1} = μ_1` disagrees with the prose definition requiring all entries
  of `p_λ` to be finite (`saturated_card_le_length_erratum`).
- In `main.tex:344-351` (Lemma 3), the converse assertion ("Otherwise, the sequence may continue
  indefinitely...") fails when no single non-minimal missing part is coprime to `μ_1` yet
  `Nat.setGcd (missingParts p) = 1` (`lemma3_converse_counterexample`); the sharp criterion is
  `Nat.setGcd (missingParts p) = 1` (`isSaturatedForbiddenVector_iff_setGcd_eq_one`,
  `isSaturatedForbiddenVector_iff_forall_extension_finite`).
-/

public section

namespace Papers.arxiv_2601_10227

section UnrefinableSetsAndSequences

/-- A set `A ⊆ ℕ` of positive integers is an unrefinable set of parts if no element of `A` is
the sum of two or more distinct positive integers outside `A`. -/
def IsUnrefinableSet (A : Set ℕ) : Prop :=
  (∀ x ∈ A, 0 < x) ∧
    ∀ a ∈ A, ∀ T : Finset ℕ, (∀ m ∈ T, 0 < m ∧ m ∉ A) → 2 ≤ T.card → ∑ m ∈ T, m ≠ a

theorem isUnrefinableSet_def (A : Set ℕ) :
    IsUnrefinableSet A = ((∀ x ∈ A, 0 < x) ∧
      ∀ a ∈ A, ∀ T : Finset ℕ, (∀ m ∈ T, 0 < m ∧ m ∉ A) → 2 ≤ T.card → ∑ m ∈ T, m ≠ a) := by
  rfl

@[simp]
theorem isUnrefinableSet_iff {A : Set ℕ} :
    IsUnrefinableSet A ↔ (∀ x ∈ A, 0 < x) ∧
      ∀ a ∈ A, ∀ T : Finset ℕ, (∀ m ∈ T, 0 < m ∧ m ∉ A) → 2 ≤ T.card → ∑ m ∈ T, m ≠ a := by
  rfl

/-- A strictly increasing sequence `v : ℕ → ℕ` is an infinite unrefinable sequence of parts if
its range is an unrefinable set of positive integers. -/
def IsUnrefinableSequence (v : ℕ → ℕ) : Prop :=
  StrictMono v ∧ IsUnrefinableSet (Set.range v)

theorem isUnrefinableSequence_def (v : ℕ → ℕ) :
    IsUnrefinableSequence v = (StrictMono v ∧ IsUnrefinableSet (Set.range v)) := by
  rfl

@[simp]
theorem isUnrefinableSequence_iff {v : ℕ → ℕ} :
    IsUnrefinableSequence v ↔ StrictMono v ∧ IsUnrefinableSet (Set.range v) := by
  rfl

/-- For a partition `p` into distinct parts, `IsUnrefinable p` holds if and only if the set of
its parts satisfies `IsUnrefinableSet`. -/
theorem isUnrefinable_iff_isUnrefinableSet {N : ℕ} {p : N.Partition}
    (hp : p ∈ Nat.Partition.distincts N) :
    IsUnrefinable p ↔ IsUnrefinableSet {x : ℕ | x ∈ p.parts} := by
  rw [isUnrefinable_iff, isUnrefinableSet_iff, isRefinable_iff]
  refine ⟨fun ⟨_, hnot⟩ ↦ ⟨fun x hx ↦ p.parts_pos hx, fun a ha T hT hcard hsum ↦ ?_⟩,
    fun ⟨_, hset⟩ ↦ ⟨hp, ?_⟩⟩
  · refine hnot ⟨a, ha, T, fun m hm ↦ ?_, hcard, hsum⟩
    have hm_pos : 0 < m := (hT m hm).1
    have hm_not : m ∉ p.parts := (hT m hm).2
    have hm_le_sum : m ≤ ∑ x ∈ T, x :=
      Finset.single_le_sum (f := fun x ↦ x) (fun _ _ ↦ Nat.zero_le _) hm
    have ha_le : a ≤ p.largestPart := Nat.Partition.le_largestPart_of_mem ha
    exact mem_missingParts_iff.mpr ⟨⟨by omega, by omega⟩, hm_not⟩
  · rintro ⟨a, ha, T, hTsub, hcard, hsum⟩
    refine hset a ha T (fun m hm ↦ ?_) hcard hsum
    have hm_miss := mem_missingParts_iff.mp (hTsub hm)
    exact ⟨by omega, hm_miss.2⟩

/-- The set of all odd natural numbers is unrefinable. -/
theorem odd_isUnrefinableSet : IsUnrefinableSet {n : ℕ | Odd n} := by
  rw [isUnrefinableSet_iff]
  refine ⟨fun x hx ↦ hx.pos, fun a ha T hT _ hsum ↦ ?_⟩
  have heven : Even (∑ m ∈ T, m) :=
    Finset.sum_induction (fun m ↦ m) Even (fun _ _ ↦ Even.add) ⟨0, rfl⟩
      fun m hm ↦ Nat.not_odd_iff_even.mp (hT m hm).2
  rw [hsum] at heven
  exact (Nat.not_odd_iff_even.mpr heven) ha

/-- The set of all odd natural numbers is infinite. -/
theorem odd_infinite : {n : ℕ | Odd n}.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ 2 * k + 1) ?_ ?_
  · intro a b hab
    dsimp only at hab
    omega
  · intro k
    exact ⟨k, rfl⟩

/-- The sequence `k ↦ 2 * k + 1` of all odd positive integers is an infinite unrefinable
sequence. -/
theorem odd_isUnrefinableSequence : IsUnrefinableSequence (fun k : ℕ ↦ 2 * k + 1) := by
  rw [isUnrefinableSequence_iff]
  refine ⟨strictMono_nat_of_lt_succ fun k ↦ by omega, ?_⟩
  have hrange : Set.range (fun k : ℕ ↦ 2 * k + 1) = {n : ℕ | Odd n} := by
    ext n
    simp only [Set.mem_range, Set.mem_ofPred_eq, Odd]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, hk.symm⟩, fun ⟨k, hk⟩ ↦ ⟨k, hk.symm⟩⟩
  rw [hrange]
  exact odd_isUnrefinableSet

end UnrefinableSetsAndSequences

section ThresholdCriterion

private lemma inf_eq_natCast_exists {α : Type*} (s : Finset α) (f : α → ℕ∞) {w : ℕ}
    (h : s.inf f = (w : ℕ∞)) : ∃ x ∈ s, f x = (w : ℕ∞) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at h
  | insert a s _ ih =>
    rw [Finset.inf_insert] at h
    rcases le_total (f a) (s.inf f) with hle | hle
    · rw [inf_eq_left.mpr hle] at h
      exact ⟨a, Finset.mem_insert_self a s, h⟩
    · rw [inf_eq_right.mpr hle] at h
      obtain ⟨x, hx, hfx⟩ := ih h
      exact ⟨x, Finset.mem_insert_of_mem hx, hfx⟩

private lemma notMem_add_of_isUnrefinableSet {A : Set ℕ} (hA : IsUnrefinableSet A)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) (haNot : a ∉ A) (hbNot : b ∉ A) :
    a + b ∉ A := by
  intro hmem
  have hcard : ({a, b} : Finset ℕ).card = 2 := Finset.card_pair hne
  have hsum : ∑ x ∈ ({a, b} : Finset ℕ), x = a + b := Finset.sum_pair hne
  refine (isUnrefinableSet_iff.mp hA).2 (a + b) hmem {a, b} (fun m hm ↦ ?_) hcard.ge hsum
  rcases Finset.mem_insert.mp hm with rfl | hm'
  · exact ⟨ha, haNot⟩
  · rw [Finset.mem_singleton.mp hm']
    exact ⟨hb, hbNot⟩

private lemma notMem_progression_of_isUnrefinableSet {A : Set ℕ} (hA : IsUnrefinableSet A)
    {m₁ μ : ℕ} (hm₁ : 0 < m₁) (hμ : m₁ < μ) (hm₁_not : m₁ ∉ A) (hμ_not : μ ∉ A) :
    ∀ k : ℕ, 1 ≤ k → m₁ + k * μ ∉ A := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simpa using notMem_add_of_isUnrefinableSet hA hm₁ (by omega) (by omega) hm₁_not hμ_not
    · have hprev := ih hkpos
      have hstep : m₁ + (k + 1) * μ = (m₁ + k * μ) + μ := by ring
      have hle : 1 * μ ≤ k * μ := Nat.mul_le_mul_right μ hkpos
      rw [hstep]
      exact notMem_add_of_isUnrefinableSet hA (by omega) (by omega) (by omega) hprev hμ_not

private lemma notMem_add_mul_of_isUnrefinableSet {A : Set ℕ} (hA : IsUnrefinableSet A)
    {m₁ w : ℕ} (hm₁ : 0 < m₁) (hw : m₁ < w) (hm₁_not : m₁ ∉ A) (hw_not : w ∉ A) :
    ∀ t : ℕ, w + t * m₁ ∉ A := by
  intro t
  induction t with
  | zero => simpa using hw_not
  | succ t ih =>
    have hstep : w + (t + 1) * m₁ = (w + t * m₁) + m₁ := by ring
    rw [hstep]
    exact notMem_add_of_isUnrefinableSet hA (by omega) hm₁ (by omega) ih hm₁_not

private def InvProp {m₁ : ℕ} (P : Fin m₁ → ℕ → Prop) (vec : Fin m₁ → ℕ∞) : Prop :=
  ∀ (r : Fin m₁) (w : ℕ), vec r = (w : ℕ∞) → P r w

private lemma invProp_progression {m₁ μ : ℕ} (hm₁ : 0 < m₁) {P : Fin m₁ → ℕ → Prop}
    (hμ : P ⟨μ % m₁, Nat.mod_lt μ hm₁⟩ μ)
    (hprog : ∀ k : ℕ, 1 ≤ k → P ⟨(m₁ + k * μ) % m₁, Nat.mod_lt _ hm₁⟩ (m₁ + k * μ))
    {vec : Fin m₁ → ℕ∞} (hvec : InvProp P vec) :
    InvProp P (forbiddenProgressionStep m₁ vec μ) := by
  intro r w hw
  rw [forbiddenProgressionStep_apply] at hw
  let s := Finset.Icc 1 (m₁ / Nat.gcd m₁ μ)
  let g : ℕ → ℕ∞ := fun k ↦ if (m₁ + k * μ) % m₁ = r.1 then (↑(m₁ + k * μ) : ℕ∞) else ⊤
  change min (if r.1 = μ % m₁ then min (vec r) ↑μ else vec r) (s.inf g) = ↑w at hw
  rcases le_total (if r.1 = μ % m₁ then min (vec r) ↑μ else vec r) (s.inf g) with hle | hle
  · rw [min_eq_left hle] at hw
    split_ifs at hw with hmod
    · rcases le_total (vec r) ↑μ with hle' | hle'
      · rw [min_eq_left hle'] at hw
        exact hvec r w hw
      · rw [min_eq_right hle', ENat.natCast_inj] at hw
        subst hw
        have hr_eq : (⟨μ % m₁, Nat.mod_lt μ hm₁⟩ : Fin m₁) = r := Fin.ext hmod.symm
        exact hr_eq ▸ hμ
    · exact hvec r w hw
  · rw [min_eq_right hle] at hw
    obtain ⟨k, hk, hgk⟩ := inf_eq_natCast_exists s g hw
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    dsimp only [g] at hgk
    split_ifs at hgk with hmod
    · rw [ENat.natCast_inj] at hgk
      subst hgk
      have hr_eq : (⟨(m₁ + k * μ) % m₁, Nat.mod_lt _ hm₁⟩ : Fin m₁) = r := Fin.ext hmod
      exact hr_eq ▸ hprog k hk1
    · exact absurd hgk (ENat.top_ne_natCast w)

private lemma invProp_mixedSum {m₁ μ : ℕ} (hm₁ : 0 < m₁) {P : Fin m₁ → ℕ → Prop}
    (hmix : ∀ (j : Fin m₁) (u : ℕ), j.1 ≠ μ % m₁ → P j u →
      P ⟨(j.1 + μ) % m₁, Nat.mod_lt _ hm₁⟩ (u + μ))
    {vec : Fin m₁ → ℕ∞} (hvec : InvProp P vec) :
    InvProp P (forbiddenMixedSumStep m₁ vec μ) := by
  intro r w hw
  rw [forbiddenMixedSumStep_apply] at hw
  let g : Fin m₁ → ℕ∞ := fun j ↦
    if j.1 ≠ μ % m₁ ∧ (j.1 + μ) % m₁ = r.1 then vec j + ↑μ else ⊤
  change min (vec r) (Finset.univ.inf g) = ↑w at hw
  rcases le_total (vec r) (Finset.univ.inf g) with hle | hle
  · rw [min_eq_left hle] at hw
    exact hvec r w hw
  · rw [min_eq_right hle] at hw
    obtain ⟨j, _, hgj⟩ := inf_eq_natCast_exists Finset.univ g hw
    dsimp only [g] at hgj
    split_ifs at hgj with hcond
    · obtain ⟨hjne, hmod⟩ := hcond
      have hj_ne_top : vec j ≠ ⊤ := (WithTop.add_ne_top.mp (hgj ▸ ENat.natCast_ne_top w)).1
      lift vec j to ℕ using hj_ne_top with u hu
      have hadd : u + μ = w := by exact_mod_cast hgj
      subst hadd
      have hr_eq : (⟨(j.1 + μ) % m₁, Nat.mod_lt _ hm₁⟩ : Fin m₁) = r := Fin.ext hmod
      exact hr_eq ▸ hmix j u hjne (hvec j u hu.symm)
    · exact absurd hgj (ENat.top_ne_natCast w)

private lemma invProp_closureOnce {m₁ : ℕ} {P : Fin m₁ → ℕ → Prop}
    (hpair : ∀ (s j : Fin m₁) (u v : ℕ), s ≠ j → P s u → P j v →
      P ⟨(s.1 + j.1) % m₁, Nat.mod_lt _ s.pos⟩ (u + v))
    {vec : Fin m₁ → ℕ∞} (hvec : InvProp P vec) :
    InvProp P (forbiddenClosureOnce m₁ vec) := by
  intro r w hw
  rw [forbiddenClosureOnce_apply] at hw
  let g : Fin m₁ × Fin m₁ → ℕ∞ := fun p ↦
    if p.1 ≠ p.2 ∧ (p.1.1 + p.2.1) % m₁ = r.1 then vec p.1 + vec p.2 else ⊤
  change min (vec r) (Finset.univ.inf g) = ↑w at hw
  rcases le_total (vec r) (Finset.univ.inf g) with hle | hle
  · rw [min_eq_left hle] at hw
    exact hvec r w hw
  · rw [min_eq_right hle] at hw
    obtain ⟨⟨s, j⟩, _, hgp⟩ := inf_eq_natCast_exists Finset.univ g hw
    dsimp only [g] at hgp
    split_ifs at hgp with hcond
    · obtain ⟨hne, hmod⟩ := hcond
      have hne_top : vec s + vec j ≠ ⊤ := hgp ▸ ENat.natCast_ne_top w
      obtain ⟨hs_ne, hj_ne⟩ := WithTop.add_ne_top.mp hne_top
      lift vec s to ℕ using hs_ne with u hu
      lift vec j to ℕ using hj_ne with v hv
      have hadd : u + v = w := by exact_mod_cast hgp
      subst hadd
      have hr_eq : (⟨(s.1 + j.1) % m₁, Nat.mod_lt _ s.pos⟩ : Fin m₁) = r := Fin.ext hmod
      exact hr_eq ▸ hpair s j u v hne (hvec s u hu.symm) (hvec j v hv.symm)
    · exact absurd hgp (ENat.top_ne_natCast w)

private lemma invProp_closure {m₁ : ℕ} {P : Fin m₁ → ℕ → Prop}
    (hpair : ∀ (s j : Fin m₁) (u v : ℕ), s ≠ j → P s u → P j v →
      P ⟨(s.1 + j.1) % m₁, Nat.mod_lt _ s.pos⟩ (u + v))
    {vec : Fin m₁ → ℕ∞} (hvec : InvProp P vec) :
    InvProp P (forbiddenClosure m₁ vec) := by
  rw [forbiddenClosure_def]
  suffices ∀ n : ℕ, InvProp P ((forbiddenClosureOnce m₁)^[n] vec) from this m₁
  intro n
  induction n with
  | zero => exact hvec
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact invProp_closureOnce hpair ih

private lemma invProp_processPart {m₁ μ : ℕ} {P : Fin m₁ → ℕ → Prop}
    (hμ : ∀ hm₁ : 0 < m₁, P ⟨μ % m₁, Nat.mod_lt μ hm₁⟩ μ)
    (hprog : ∀ hm₁ : 0 < m₁, ∀ k : ℕ, 1 ≤ k →
      P ⟨(m₁ + k * μ) % m₁, Nat.mod_lt _ hm₁⟩ (m₁ + k * μ))
    (hmix : ∀ hm₁ : 0 < m₁, ∀ (j : Fin m₁) (u : ℕ), j.1 ≠ μ % m₁ → P j u →
      P ⟨(j.1 + μ) % m₁, Nat.mod_lt _ hm₁⟩ (u + μ))
    (hpair : ∀ (s j : Fin m₁) (u v : ℕ), s ≠ j → P s u → P j v →
      P ⟨(s.1 + j.1) % m₁, Nat.mod_lt _ s.pos⟩ (u + v))
    {vec : Fin m₁ → ℕ∞} (hvec : InvProp P vec) :
    InvProp P (forbiddenProcessPart m₁ vec μ) := by
  rw [forbiddenProcessPart_def]
  split_ifs with hm₁ hlt
  · exact hvec
  · exact invProp_closure hpair (invProp_mixedSum hm₁ (hmix hm₁)
      (invProp_progression hm₁ (hμ hm₁) (hprog hm₁) hvec))
  · exact hvec

private lemma invProp_forbiddenVectorOfList {m₁ : ℕ} {P : Fin m₁ → ℕ → Prop} (mus : List ℕ)
    (hμ : ∀ hm₁ : 0 < m₁, ∀ μ ∈ mus, P ⟨μ % m₁, Nat.mod_lt μ hm₁⟩ μ)
    (hprog : ∀ hm₁ : 0 < m₁, ∀ μ ∈ mus, ∀ k : ℕ, 1 ≤ k →
      P ⟨(m₁ + k * μ) % m₁, Nat.mod_lt _ hm₁⟩ (m₁ + k * μ))
    (hmix : ∀ hm₁ : 0 < m₁, ∀ μ ∈ mus, ∀ (j : Fin m₁) (u : ℕ), j.1 ≠ μ % m₁ → P j u →
      P ⟨(j.1 + μ) % m₁, Nat.mod_lt _ hm₁⟩ (u + μ))
    (hpair : ∀ (s j : Fin m₁) (u v : ℕ), s ≠ j → P s u → P j v →
      P ⟨(s.1 + j.1) % m₁, Nat.mod_lt _ s.pos⟩ (u + v)) :
    InvProp P (forbiddenVectorOfList m₁ mus) := by
  rw [forbiddenVectorOfList_def]
  suffices ∀ (l : List ℕ) (vec : Fin m₁ → ℕ∞),
      (∀ μ ∈ l, ∀ hm₁ : 0 < m₁, P ⟨μ % m₁, Nat.mod_lt μ hm₁⟩ μ) →
      (∀ μ ∈ l, ∀ hm₁ : 0 < m₁, ∀ k : ℕ, 1 ≤ k →
        P ⟨(m₁ + k * μ) % m₁, Nat.mod_lt _ hm₁⟩ (m₁ + k * μ)) →
      (∀ μ ∈ l, ∀ hm₁ : 0 < m₁, ∀ (j : Fin m₁) (u : ℕ), j.1 ≠ μ % m₁ → P j u →
        P ⟨(j.1 + μ) % m₁, Nat.mod_lt _ hm₁⟩ (u + μ)) →
      InvProp P vec →
      InvProp P (l.foldl (forbiddenProcessPart m₁) vec) from
    this mus (fun _ ↦ ⊤) (fun μ hmem hm₁ ↦ hμ hm₁ μ hmem)
      (fun μ hmem hm₁ ↦ hprog hm₁ μ hmem) (fun μ hmem hm₁ ↦ hmix hm₁ μ hmem)
      (fun _ w h ↦ absurd h (ENat.top_ne_natCast w))
  intro l
  induction l with
  | nil => intro _ _ _ _ hv; exact hv
  | cons a l ih =>
    intro vec hl1 hl2 hl3 hv
    refine ih _ (fun μ hm ↦ hl1 μ (List.mem_cons_of_mem a hm))
      (fun μ hm ↦ hl2 μ (List.mem_cons_of_mem a hm))
      (fun μ hm ↦ hl3 μ (List.mem_cons_of_mem a hm)) ?_
    exact invProp_processPart (hl1 a List.mem_cons_self)
      (hl2 a List.mem_cons_self) (hl3 a List.mem_cons_self) hpair hv

private lemma invRes_and_notMemSet_forbiddenVectorOfList {m₁ : ℕ} (hm₁ : 0 < m₁)
    {A : Set ℕ} (hA : IsUnrefinableSet A) (hm₁_not : m₁ ∉ A)
    (mus : List ℕ) (hmus : ∀ μ ∈ mus, m₁ < μ ∧ μ ∉ A) :
    InvProp (fun r w ↦ (w % m₁ = r.1 ∧ m₁ < w) ∧ w ∉ A) (forbiddenVectorOfList m₁ mus) := by
  refine invProp_forbiddenVectorOfList mus
    (fun _ μ hmem ↦ ⟨⟨rfl, (hmus μ hmem).1⟩, (hmus μ hmem).2⟩)
    (fun _ μ hmem k hk ↦ ?_)
    (fun _ μ hmem j u hjne ⟨⟨humod, hugt⟩, hu_not⟩ ↦ ?_)
    (fun s j u v hne ⟨⟨humod, hugt⟩, hu_not⟩ ⟨⟨hvmod, hvgt⟩, hv_not⟩ ↦ ?_)
  · obtain ⟨hμ_gt, hμ_not⟩ := hmus μ hmem
    have hmul : 1 * μ ≤ k * μ := Nat.mul_le_mul_right μ hk
    exact ⟨⟨rfl, by omega⟩, notMem_progression_of_isUnrefinableSet hA hm₁ hμ_gt hm₁_not hμ_not k hk⟩
  · obtain ⟨hμ_gt, hμ_not⟩ := hmus μ hmem
    have hu_ne : u ≠ μ := fun heq ↦ hjne (by rw [← humod, heq])
    refine ⟨⟨?_, by omega⟩,
      notMem_add_of_isUnrefinableSet hA (by omega) (by omega) hu_ne hu_not hμ_not⟩
    rw [Nat.add_mod, humod, Nat.add_mod_mod]
  · have huv_ne : u ≠ v := fun heq ↦ hne (Fin.ext (by rw [← humod, ← hvmod, heq]))
    refine ⟨⟨?_, by omega⟩,
      notMem_add_of_isUnrefinableSet hA (by omega) (by omega) huv_ne hu_not hv_not⟩
    rw [Nat.add_mod, humod, hvmod]

/-- Invariant for unrefinable partitions: every finite entry `w` of `forbiddenVector p` satisfying
`w ≤ p.largestPart` belongs to `missingParts p`. -/
theorem mem_missingParts_of_forbiddenVector_eq {N : ℕ} {p : N.Partition}
    (hp : IsUnrefinable p) {r : Fin (distinctMex p)} {w : ℕ}
    (hw : forbiddenVector p r = (w : ℕ∞)) (hle : w ≤ p.largestPart) :
    w ∈ missingParts p := by
  have hp_dist : p ∈ Nat.Partition.distincts N := (isUnrefinable_iff.mp hp).1
  have hA : IsUnrefinableSet {x : ℕ | x ∈ p.parts} :=
    (isUnrefinable_iff_isUnrefinableSet hp_dist).mp hp
  have hm₁_pos : 0 < distinctMex p := r.pos
  have hm₁_mem : distinctMex p ∈ missingParts p :=
    distinctMex_mem_missingParts (distinctMex_pos_iff.mp hm₁_pos)
  have hm₁_not : distinctMex p ∉ {x : ℕ | x ∈ p.parts} := (mem_missingParts_iff.mp hm₁_mem).2
  have hmus : ∀ μ ∈ sortedNonMexMissingParts p,
      distinctMex p < μ ∧ μ ∉ {x : ℕ | x ∈ p.parts} := by
    intro μ hμ
    obtain ⟨hmem, hne⟩ := mem_sortedNonMexMissingParts_iff.mp hμ
    exact ⟨lt_of_le_of_ne (distinctMex_le_of_mem_missingParts hmem) hne.symm,
      (mem_missingParts_iff.mp hmem).2⟩
  rw [forbiddenVector_def] at hw
  have hinv := invRes_and_notMemSet_forbiddenVectorOfList hm₁_pos hA hm₁_not
    (sortedNonMexMissingParts p) hmus r w hw
  exact mem_missingParts_iff.mpr ⟨⟨by omega, hle⟩, hinv.2⟩

/-- Every integer `x ≥ w` congruent to `r` modulo `distinctMex p` is excluded from any
unrefinable set `A` missing all elements of `missingParts p`, whenever
`forbiddenVector p r = (w : ℕ∞)`. -/
theorem notMem_unrefinableSet_of_forbiddenVector_eq {N : ℕ} {p : N.Partition}
    {A : Set ℕ} (hA : IsUnrefinableSet A)
    (hmiss : ∀ μ ∈ missingParts p, μ ∉ A)
    {r : Fin (distinctMex p)} {w : ℕ} (hw : forbiddenVector p r = (w : ℕ∞))
    {x : ℕ} (hle : w ≤ x) (hmod : x ≡ r.1 [MOD distinctMex p]) :
    x ∉ A := by
  have hm₁_pos : 0 < distinctMex p := r.pos
  have hm₁_mem : distinctMex p ∈ missingParts p :=
    distinctMex_mem_missingParts (distinctMex_pos_iff.mp hm₁_pos)
  have hm₁_not : distinctMex p ∉ A := hmiss _ hm₁_mem
  have hmus : ∀ μ ∈ sortedNonMexMissingParts p, distinctMex p < μ ∧ μ ∉ A := by
    intro μ hμ
    obtain ⟨hmem, hne⟩ := mem_sortedNonMexMissingParts_iff.mp hμ
    exact ⟨lt_of_le_of_ne (distinctMex_le_of_mem_missingParts hmem) hne.symm, hmiss μ hmem⟩
  rw [forbiddenVector_def] at hw
  obtain ⟨⟨hw_mod, hw_gt⟩, hw_not⟩ :=
    invRes_and_notMemSet_forbiddenVectorOfList hm₁_pos hA hm₁_not
      (sortedNonMexMissingParts p) hmus r w hw
  have hx_mod_w : x ≡ w [MOD distinctMex p] := by
    change x % distinctMex p = w % distinctMex p
    rw [hw_mod]
    have hr_mod : r.1 % distinctMex p = r.1 := Nat.mod_eq_of_lt r.isLt
    exact hr_mod ▸ hmod
  obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' hle).mp hx_mod_w.symm
  rw [mul_comm] at ht
  have hx_eq : x = w + t * distinctMex p := by omega
  rw [hx_eq]
  exact notMem_add_mul_of_isUnrefinableSet hA hm₁_pos hw_gt hm₁_not hw_not t

/-- Forbidden-vector threshold criterion: a partition `p` into distinct parts is unrefinable if
and only if every part `a ∈ p.parts` is strictly smaller than `forbiddenVector p (a % mex(p))`
(vacuously true when `distinctMex p = 0`). -/
theorem isUnrefinable_iff_lt_forbiddenVector {N : ℕ} {p : N.Partition}
    (hp : p ∈ Nat.Partition.distincts N) :
    IsUnrefinable p ↔
      ∀ (hm : 0 < distinctMex p), ∀ a ∈ p.parts,
        (a : ℕ∞) < forbiddenVector p ⟨a % distinctMex p, Nat.mod_lt a hm⟩ := by
  constructor
  · intro hunref hm a ha
    by_contra hle
    push Not at hle
    have hlt_top : forbiddenVector p ⟨a % distinctMex p, Nat.mod_lt a hm⟩ < ⊤ :=
      lt_of_le_of_lt hle (WithTop.coe_lt_top a)
    lift forbiddenVector p ⟨a % distinctMex p, Nat.mod_lt a hm⟩ to ℕ using
      WithTop.lt_top_iff_ne_top.mp hlt_top with w hw
    have hw_le : w ≤ a := by exact_mod_cast hle
    have hw_miss : w ∈ missingParts p :=
      mem_missingParts_of_forbiddenVector_eq hunref hw.symm
        (hw_le.trans (Nat.Partition.le_largestPart_of_mem ha))
    obtain ⟨hw_mod, hw_gt⟩ := forbiddenVector_mod_and_gt hw.symm
    have hmod : a ≡ w [MOD distinctMex p] := by
      change a % distinctMex p = w % distinctMex p
      rw [hw_mod]
    exact notMem_parts_of_modEq_missingPart hunref hw_miss (by omega) hw_le hmod ha
  · intro hbound
    by_contra hnot
    have href : IsRefinable p := by
      rw [isUnrefinable_iff] at hnot
      push Not at hnot
      exact hnot hp
    obtain ⟨c, hc, a, ha, b, hb, hab, hsum⟩ := isRefinable_iff_exists_pair_missingParts.mp href
    have hm : 0 < distinctMex p := distinctMex_pos_iff.mpr ⟨a, ha⟩
    have hc_lt := hbound hm c hc
    set m₁ := distinctMex p
    change (c : ℕ∞) < forbiddenVector p ⟨c % m₁, Nat.mod_lt c hm⟩ at hc_lt
    have hm_le_a : m₁ ≤ a := distinctMex_le_of_mem_missingParts ha
    have hb_ne : b ≠ m₁ := by omega
    have hle_b := forbiddenVector_le_of_mem_missingParts hb hb_ne
    rcases eq_or_ne a m₁ with rfl | ha_ne
    · have hmod : c % m₁ = b % m₁ := by rw [← hsum, Nat.add_mod_left]
      have hidx : (⟨c % m₁, Nat.mod_lt c hm⟩ : Fin m₁) = ⟨b % m₁, Nat.mod_lt b hm⟩ :=
        Fin.ext hmod
      rw [hidx] at hc_lt
      have hcb : (b : ℕ∞) < (c : ℕ∞) := ENat.natCast_lt_natCast.mpr (by omega)
      exact absurd (lt_trans hcb hc_lt) (not_lt_of_ge hle_b)
    · have hle_a := forbiddenVector_le_of_mem_missingParts ha ha_ne
      let ra : Fin m₁ := ⟨a % m₁, Nat.mod_lt a hm⟩
      let rb : Fin m₁ := ⟨b % m₁, Nat.mod_lt b hm⟩
      by_cases hne : ra ≠ rb
      · have hadd := forbiddenVector_add_le hne
        have hmod : (ra.1 + rb.1) % m₁ = c % m₁ := by
          dsimp only [ra, rb]
          rw [Nat.add_mod_mod, Nat.mod_add_mod, hsum]
        have hidx : (⟨c % m₁, Nat.mod_lt c hm⟩ : Fin m₁) =
            ⟨(ra.1 + rb.1) % m₁, Nat.mod_lt _ hm⟩ := Fin.ext hmod.symm
        rw [hidx] at hc_lt
        have hle_c : forbiddenVector p ⟨(ra.1 + rb.1) % m₁, Nat.mod_lt _ hm⟩ ≤ (c : ℕ∞) := by
          calc
            forbiddenVector p ⟨(ra.1 + rb.1) % m₁, Nat.mod_lt _ hm⟩
                ≤ forbiddenVector p ra + forbiddenVector p rb := hadd
            _ ≤ (a : ℕ∞) + (b : ℕ∞) := add_le_add hle_a hle_b
            _ = (c : ℕ∞) := by norm_cast
        exact absurd hc_lt (not_lt_of_ge hle_c)
      · push Not at hne
        have hmod_ab : a % m₁ = b % m₁ := congrArg Fin.val hne
        by_cases ha0 : ra.1 = 0
        · have hmod0 : c % m₁ = ra.1 := by
            dsimp only [ra] at ha0 ⊢
            rw [← hsum, Nat.add_mod, ha0, ← hmod_ab, ha0]
            simp
          have hidx : (⟨c % m₁, Nat.mod_lt c hm⟩ : Fin m₁) = ra := Fin.ext hmod0
          rw [hidx] at hc_lt
          have hac : (a : ℕ∞) < (c : ℕ∞) := by
            have hapos := pos_of_mem_missingParts ha
            have hbpos := pos_of_mem_missingParts hb
            exact ENat.natCast_lt_natCast.mpr (by omega)
          exact absurd (lt_trans hac hc_lt) (not_lt_of_ge hle_a)
        · have hlt_top : forbiddenVector p ra < ⊤ := lt_of_le_of_lt hle_a (WithTop.coe_lt_top a)
          lift forbiddenVector p ra to ℕ using WithTop.lt_top_iff_ne_top.mp hlt_top with w hw
          rw [← hw] at hle_a
          have hw_le : w ≤ a := by exact_mod_cast hle_a
          have hdiv_lt : a / m₁ < b / m₁ := by
            have ha_decomp := Nat.div_add_mod a m₁
            have hb_decomp := Nat.div_add_mod b m₁
            nlinarith
          have hab_gap : a + m₁ ≤ b := by
            have ha_decomp := Nat.div_add_mod a m₁
            have hb_decomp := Nat.div_add_mod b m₁
            nlinarith
          have hbound_c : m₁ + 2 * w ≤ c := by omega
          have h2mod : (2 * ra.1) % m₁ = c % m₁ := by
            dsimp only [ra]
            rw [← hsum, two_mul, ← Nat.add_mod, Nat.add_mod a b m₁, ← hmod_ab, ← Nat.add_mod]
          have hidx : (⟨c % m₁, Nat.mod_lt c hm⟩ : Fin m₁) =
              ⟨(2 * ra.1) % m₁, Nat.mod_lt _ hm⟩ := Fin.ext h2mod.symm
          rw [hidx] at hc_lt
          have h2le := forbiddenVector_two_mul_le ha0 hw.symm
          have hle_c : forbiddenVector p ⟨(2 * ra.1) % m₁, Nat.mod_lt _ hm⟩ ≤ (c : ℕ∞) :=
            h2le.trans (ENat.natCast_le_natCast.mpr hbound_c)
          exact absurd hc_lt (not_lt_of_ge hle_c)

end ThresholdCriterion

section WorkedExamples

private lemma missingParts_distinctPartitionOfFinset_eq {S M : Finset ℕ} (L : ℕ)
    (hpos : ∀ x ∈ S, 0 < x) (hmax : S.max.getD 0 = L)
    (hM : ∀ x ∈ M, 1 ≤ x ∧ x ≤ L) (hcheck : ∀ x ≤ L, x ∈ M ↔ 1 ≤ x ∧ x ∉ S) :
    missingParts (distinctPartitionOfFinset S hpos) = M := by
  ext x
  rw [mem_missingParts_iff, largestPart_distinctPartitionOfFinset,
    mem_parts_distinctPartitionOfFinset, hmax]
  rcases le_or_gt x L with hle | hgt
  · rw [hcheck x hle]
    exact ⟨fun ⟨⟨h1, _⟩, hn⟩ ↦ ⟨h1, hn⟩, fun ⟨h1, hn⟩ ↦ ⟨⟨h1, hle⟩, hn⟩⟩
  · constructor
    · intro ⟨⟨_, hle⟩, _⟩; omega
    · intro hx; have := (hM x hx).2; omega

private lemma vector_eq_of_evalVec_six {m : ℕ} (hm : m = 6) {vec : Fin m → ℕ∞}
    {l : List (Option ℕ)} (hrep : RepVec vec l) {a0 a1 a2 a3 a4 a5 : Option ℕ}
    (hl : l = [a0, a1, a2, a3, a4, a5]) :
    cast (congrArg (fun n ↦ Fin n → ℕ∞) hm) vec =
      ![toENatOpt a0, toENatOpt a1, toENatOpt a2,
        toENatOpt a3, toENatOpt a4, toENatOpt a5] := by
  subst hm hl
  funext i
  fin_cases i <;> exact repVec_apply hrep _

private lemma evalVec_vectorOfList (m₁ : ℕ) (mus : List ℕ) :
    RepVec (forbiddenVectorOfList m₁ mus) (evalVectorOfList m₁ mus) :=
  repVec_vectorOfList m₁ mus

/-- Computable evaluator step: evaluating `[7]` modulo `6`. -/
theorem evalVectorOfList_6_7 :
    evalVectorOfList 6 [7] = [some 48, some 7, some 20, some 27, some 34, some 41] := by
  decide

/-- Computable progression step for `9` modulo `6` after `[7]`. -/
theorem evalProgressionList_6_example1_9 :
    evalProgressionList 6 [some 48, some 7, some 20, some 27, some 34, some 41] 9 =
      [some 24, some 7, some 20, some 9, some 34, some 41] := by
  decide

/-- Computable mixed-sum step for `9` modulo `6`. -/
theorem evalMixedSumList_6_example1_9 :
    evalMixedSumList 6 [some 24, some 7, some 20, some 9, some 34, some 41] 9 =
      [some 24, some 7, some 20, some 9, some 16, some 29] := by
  decide

/-- Computable evaluator step: evaluating `[7, 9]` modulo `6`. -/
theorem evalVectorOfList_6_7_9 :
    evalVectorOfList 6 [7, 9] = [some 24, some 7, some 20, some 9, some 16, some 23] := by
  change evalVectorOfList 6 ([7] ++ [9]) = _
  rw [evalVectorOfList_snoc, evalVectorOfList_6_7]
  decide

/-- Computable evaluator step: evaluating `[7, 9, 13]` modulo `6`. -/
theorem evalVectorOfList_6_7_9_13 :
    evalVectorOfList 6 [7, 9, 13] = [some 24, some 7, some 20, some 9, some 16, some 23] := by
  change evalVectorOfList 6 ([7, 9] ++ [13]) = _
  rw [evalVectorOfList_snoc, evalVectorOfList_6_7_9]
  decide

private lemma evalVectorOfList_6_7_9_13_16 :
    evalVectorOfList 6 [7, 9, 13, 16] =
      [some 24, some 7, some 20, some 9, some 16, some 23] := by
  change evalVectorOfList 6 ([7, 9, 13] ++ [16]) = _
  rw [evalVectorOfList_snoc, evalVectorOfList_6_7_9_13]
  decide

private lemma evalVectorOfList_6_7_9_13_15_16 :
    evalVectorOfList 6 [7, 9, 13, 15, 16] =
      [some 24, some 7, some 20, some 9, some 16, some 23] := by
  have h15 : evalVectorOfList 6 [7, 9, 13, 15] =
      [some 24, some 7, some 20, some 9, some 16, some 23] := by
    change evalVectorOfList 6 ([7, 9, 13] ++ [15]) = _
    rw [evalVectorOfList_snoc, evalVectorOfList_6_7_9_13]
    decide
  change evalVectorOfList 6 ([7, 9, 13, 15] ++ [16]) = _
  rw [evalVectorOfList_snoc, h15]
  decide

/-- The partition `(1, 2, 3, 4, 5, 8, 10, 11, 12, 14, 15, 17, 18)` has `mex = 6`, forbidden vector
`![24, 7, 20, 9, 16, 23]`, and is refinable (`15 = 6 + 9`). -/
theorem example1_refinable :
    let p₁ := distinctPartitionOfFinset
      {1, 2, 3, 4, 5, 8, 10, 11, 12, 14, 15, 17, 18} (by decide)
    distinctMex p₁ = 6 ∧
      (∀ h : distinctMex p₁ = 6,
        cast (congrArg (fun n ↦ Fin n → ℕ∞) h) (forbiddenVector p₁) =
          ![(24 : ℕ∞), 7, 20, 9, 16, 23]) ∧
      IsRefinable p₁ := by
  dsimp only
  set p₁ := distinctPartitionOfFinset {1, 2, 3, 4, 5, 8, 10, 11, 12, 14, 15, 17, 18} (by decide)
  have hmiss : missingParts p₁ = {6, 7, 9, 13, 16} :=
    missingParts_distinctPartitionOfFinset_eq 18 (by decide) (by decide) (by decide) (by decide)
  have hmex : distinctMex p₁ = 6 := by
    rw [distinctMex_eq_iff_of_pos (by decide), hmiss]
    decide
  have hvec_eq : forbiddenVector p₁ = forbiddenVectorOfList (distinctMex p₁) [7, 9, 13, 16] := by
    refine forbiddenVector_eq_of_sorted (by decide) (by decide) fun x ↦ ?_
    rw [hmiss, hmex]
    simp only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_singleton]
    omega
  refine ⟨hmex, fun h ↦ ?_, ?_⟩
  · have hrep := evalVec_vectorOfList (distinctMex p₁) [7, 9, 13, 16]
    rw [← hvec_eq] at hrep
    exact vector_eq_of_evalVec_six h hrep (by rw [h, evalVectorOfList_6_7_9_13_16])
  · rw [isRefinable_iff_exists_pair_missingParts]
    refine ⟨15, ?_, 6, ?_, 9, ?_, by decide, by decide⟩
    · rw [mem_parts_distinctPartitionOfFinset]; decide
    · rw [hmiss]; decide
    · rw [hmiss]; decide

/-- The partition `(1, 2, 3, 4, 5, 8, 10, 11, 12, 14, 17)` has `mex = 6`, forbidden vector
`![24, 7, 20, 9, 16, 23]`, and is unrefinable. -/
theorem example1_unrefinable :
    let p₂ := distinctPartitionOfFinset {1, 2, 3, 4, 5, 8, 10, 11, 12, 14, 17} (by decide)
    distinctMex p₂ = 6 ∧
      (∀ h : distinctMex p₂ = 6,
        cast (congrArg (fun n ↦ Fin n → ℕ∞) h) (forbiddenVector p₂) =
          ![(24 : ℕ∞), 7, 20, 9, 16, 23]) ∧
      IsUnrefinable p₂ := by
  dsimp only
  set p₂ := distinctPartitionOfFinset {1, 2, 3, 4, 5, 8, 10, 11, 12, 14, 17} (by decide)
  have hmiss : missingParts p₂ = {6, 7, 9, 13, 15, 16} :=
    missingParts_distinctPartitionOfFinset_eq 17 (by decide) (by decide) (by decide) (by decide)
  have hmex : distinctMex p₂ = 6 := by
    rw [distinctMex_eq_iff_of_pos (by decide), hmiss]
    decide
  have hvec_eq : forbiddenVector p₂ =
      forbiddenVectorOfList (distinctMex p₂) [7, 9, 13, 15, 16] := by
    refine forbiddenVector_eq_of_sorted (by decide) (by decide) fun x ↦ ?_
    rw [hmiss, hmex]
    simp only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_singleton]
    omega
  refine ⟨hmex, fun h ↦ ?_, ?_⟩
  · have hrep := evalVec_vectorOfList (distinctMex p₂) [7, 9, 13, 15, 16]
    rw [← hvec_eq] at hrep
    exact vector_eq_of_evalVec_six h hrep (by rw [h, evalVectorOfList_6_7_9_13_15_16])
  · refine isUnrefinable_iff_forall_pair_missingParts.mpr
      ⟨distinctPartitionOfFinset_mem_distincts _ _, ?_⟩
    rw [hmiss]
    have hdec : ∀ a ∈ ({6, 7, 9, 13, 15, 16} : Finset ℕ),
        ∀ b ∈ ({6, 7, 9, 13, 15, 16} : Finset ℕ),
          a < b → a + b ∉ ({1, 2, 3, 4, 5, 8, 10, 11, 12, 14, 17} : Finset ℕ) := by decide
    intro a ha b hb hab
    rw [mem_parts_distinctPartitionOfFinset]
    exact hdec a ha b hb hab

/-- Computable evaluator step: evaluating `[10]` modulo `6`. -/
theorem evalVectorOfList_6_10 :
    evalVectorOfList 6 [10] = [some 36, none, some 26, none, some 10, none] := by
  decide

/-- Computable evaluator step: evaluating `[18]` modulo `6`. -/
theorem evalVectorOfList_6_18 :
    evalVectorOfList 6 [18] = [some 18, none, none, none, none, none] := by
  decide

end WorkedExamples

section SaturationAndLemma3

/-- The forbidden vector `forbiddenVector p` is saturated if `0 < distinctMex p` and every entry
of `forbiddenVector p` is finite (`≠ ⊤`). -/
def IsSaturatedForbiddenVector {N : ℕ} (p : N.Partition) : Prop :=
  0 < distinctMex p ∧ ∀ r : Fin (distinctMex p), forbiddenVector p r ≠ ⊤

theorem isSaturatedForbiddenVector_def {N : ℕ} (p : N.Partition) :
    IsSaturatedForbiddenVector p =
      (0 < distinctMex p ∧ ∀ r : Fin (distinctMex p), forbiddenVector p r ≠ ⊤) := by
  rfl

@[simp]
theorem isSaturatedForbiddenVector_iff {N : ℕ} {p : N.Partition} :
    IsSaturatedForbiddenVector p ↔
      0 < distinctMex p ∧ ∀ r : Fin (distinctMex p), forbiddenVector p r ≠ ⊤ := by
  rfl

private lemma cast_fin_apply {m n : ℕ} (h : m = n) (f : Fin m → ℕ∞) (i : Fin m) :
    f i = (cast (congrArg (fun k ↦ Fin k → ℕ∞) h) f) ⟨i.1, h ▸ i.isLt⟩ := by
  subst h
  rfl

/-- Counterexample showing saturation does not require entries `≤ p.parts.card`: the partition
`(1, 2, 3, 4, 5, 8, 10, 11, 12, 14, 17)` of length `l = 11` has a saturated forbidden vector
`![24, 7, 20, 9, 16, 23]` modulo `6`, yet only `2` entries (`7` and `9`) satisfy `p_j ≤ 11`,
refuting `#{p_j ≤ l | 0 ≤ j ≤ μ_1 - 1} = μ_1`. -/
theorem saturated_card_le_length_erratum :
    let p₂ := distinctPartitionOfFinset {1, 2, 3, 4, 5, 8, 10, 11, 12, 14, 17} (by decide)
    IsSaturatedForbiddenVector p₂ ∧ p₂.parts.card = 11 ∧
      ((Finset.univ : Finset (Fin (distinctMex p₂))).filter
        fun r ↦ forbiddenVector p₂ r ≤ (p₂.parts.card : ℕ∞)).card = 2 ∧
      2 ≠ distinctMex p₂ := by
  dsimp only
  set p₂ := distinctPartitionOfFinset {1, 2, 3, 4, 5, 8, 10, 11, 12, 14, 17} (by decide)
  obtain ⟨hmex, hvec, _⟩ := example1_unrefinable
  have hvec6 := hvec hmex
  have hcard11 : p₂.parts.card = 11 := by
    rw [card_parts_distinctPartitionOfFinset]
    decide
  have hsat : IsSaturatedForbiddenVector p₂ := by
    rw [isSaturatedForbiddenVector_iff]
    refine ⟨by rw [hmex]; omega, fun r ↦ ?_⟩
    have hfin6 : ∀ j : Fin 6, ![(24 : ℕ∞), 7, 20, 9, 16, 23] j ≠ ⊤ := by
      intro j; fin_cases j <;> simp
    rw [cast_fin_apply hmex (forbiddenVector p₂) r, hvec6]
    exact hfin6 ⟨r.1, hmex ▸ r.isLt⟩
  refine ⟨hsat, hcard11, ?_, by rw [hmex]; omega⟩
  rw [hcard11]
  have hfilt : ((Finset.univ : Finset (Fin (distinctMex p₂))).filter
      fun r ↦ forbiddenVector p₂ r ≤ ((11 : ℕ) : ℕ∞)).card =
      ((Finset.univ : Finset (Fin 6)).filter fun r : Fin 6 ↦
        (cast (congrArg (fun k ↦ Fin k → ℕ∞) hmex) (forbiddenVector p₂)) r ≤
          ((11 : ℕ) : ℕ∞)).card := by
    have : ∀ (m : ℕ) (h : m = 6) (f : Fin m → ℕ∞),
        ((Finset.univ : Finset (Fin m)).filter fun r ↦ f r ≤ ((11 : ℕ) : ℕ∞)).card =
          ((Finset.univ : Finset (Fin 6)).filter fun r : Fin 6 ↦
            (cast (congrArg (fun k ↦ Fin k → ℕ∞) h) f) r ≤ ((11 : ℕ) : ℕ∞)).card := by
      intro m h f; subst h; rfl
    exact this _ hmex (forbiddenVector p₂)
  rw [hfilt, hvec6]
  decide

private lemma dvd_of_forbiddenVector_eq {N d : ℕ} {p : N.Partition}
    (hdvd_all : ∀ μ ∈ missingParts p, d ∣ μ) {r : Fin (distinctMex p)} {w : ℕ}
    (hw : forbiddenVector p r = (w : ℕ∞)) : d ∣ w := by
  have hm₁_dvd : d ∣ distinctMex p :=
    hdvd_all _ (distinctMex_mem_missingParts (distinctMex_pos_iff.mp r.pos))
  rw [forbiddenVector_def] at hw
  refine invProp_forbiddenVectorOfList (P := fun _ w ↦ d ∣ w) (sortedNonMexMissingParts p)
    (fun _ μ hμ ↦ hdvd_all μ (mem_sortedNonMexMissingParts_iff.mp hμ).1)
    (fun _ μ hμ k _ ↦ dvd_add hm₁_dvd
      (dvd_mul_of_dvd_right (hdvd_all μ (mem_sortedNonMexMissingParts_iff.mp hμ).1) k))
    (fun _ μ hμ _ _ _ hu ↦ dvd_add hu (hdvd_all μ (mem_sortedNonMexMissingParts_iff.mp hμ).1))
    (fun _ _ _ _ _ hu hv ↦ dvd_add hu hv) r w hw

/-- Sharp characterization of saturation: when `2 ≤ (missingParts p).card`, `forbiddenVector p` is
saturated if and only if `Nat.setGcd (missingParts p : Set ℕ) = 1`. -/
theorem isSaturatedForbiddenVector_iff_setGcd_eq_one {N : ℕ} {p : N.Partition}
    (hcard : 2 ≤ (missingParts p).card) :
    IsSaturatedForbiddenVector p ↔ Nat.setGcd (missingParts p : Set ℕ) = 1 := by
  have hne : (missingParts p).Nonempty := Finset.card_pos.mp (by omega)
  have hm₁ : 0 < distinctMex p := distinctMex_pos_iff.mpr hne
  set m₁ := distinctMex p
  set d := Nat.setGcd (missingParts p : Set ℕ)
  constructor
  · intro hsat
    have hd_all : ∀ μ ∈ missingParts p, d ∣ μ := fun μ hμ ↦ Nat.setGcd_dvd_of_mem hμ
    have hd_m₁ : d ∣ m₁ := hd_all m₁ (distinctMex_mem_missingParts hne)
    rcases Nat.eq_or_lt_of_le hm₁ with hm1 | hm1
    · rw [← hm1] at hd_m₁
      exact Nat.eq_one_of_dvd_one hd_m₁
    · have hne_top := (isSaturatedForbiddenVector_iff.mp hsat).2 ⟨1, hm1⟩
      lift forbiddenVector p ⟨1, hm1⟩ to ℕ using hne_top with w hw
      have hmod := (forbiddenVector_mod_and_gt hw.symm).1
      have hd_w : d ∣ w := dvd_of_forbiddenVector_eq hd_all hw.symm
      have hdiv := Nat.div_add_mod w m₁
      rw [hmod] at hdiv
      have hd_one : d ∣ 1 := by
        have : w = m₁ * (w / m₁) + 1 := hdiv.symm
        exact (Nat.dvd_add_right (dvd_mul_of_dvd_left hd_m₁ (w / m₁))).mp (this ▸ hd_w)
      exact Nat.eq_one_of_dvd_one hd_one
  · intro hgcd1
    have hex_ne : ∃ μ₀ ∈ missingParts p, μ₀ ≠ m₁ := by
      by_contra hnone
      push Not at hnone
      have hsub : missingParts p ⊆ {m₁} := fun μ hμ ↦ Finset.mem_singleton.mpr (hnone μ hμ)
      have hle1 := Finset.card_le_card hsub
      simp only [Finset.card_singleton] at hle1
      omega
    obtain ⟨μ₀, hμ₀_mem, hμ₀_ne⟩ := hex_ne
    let G : Set (Fin m₁) := {r : Fin m₁ | forbiddenVector p r ≠ ⊤}
    have hr₀ : ⟨μ₀ % m₁, Nat.mod_lt μ₀ hm₁⟩ ∈ G :=
      ne_top_of_le_ne_top (ENat.natCast_ne_top μ₀)
        (forbiddenVector_le_of_mem_missingParts hμ₀_mem hμ₀_ne)
    have hadd_closed : ∀ s ∈ G, ∀ j ∈ G,
        (⟨(s.1 + j.1) % m₁, Nat.mod_lt _ hm₁⟩ : Fin m₁) ∈ G := by
      intro s hs j hj
      change forbiddenVector p ⟨(s.1 + j.1) % m₁, Nat.mod_lt _ hm₁⟩ ≠ ⊤
      by_cases hne_sj : s ≠ j
      · exact ne_top_of_le_ne_top (WithTop.add_ne_top.mpr ⟨hs, hj⟩)
          (forbiddenVector_add_le hne_sj)
      · push Not at hne_sj
        subst hne_sj
        by_cases hs0 : s.1 = 0
        · have hidx : (⟨(s.1 + s.1) % m₁, Nat.mod_lt _ hm₁⟩ : Fin m₁) = s := by
            apply Fin.ext; simp [hs0]
          rwa [hidx]
        · lift forbiddenVector p s to ℕ using hs with w hw
          have h2le := forbiddenVector_two_mul_le hs0 hw.symm
          rw [two_mul] at h2le
          exact ne_top_of_le_ne_top (ENat.natCast_ne_top _) h2le
    have hzero : (⟨0, hm₁⟩ : Fin m₁) ∈ G := by
      have hmul : ∀ k : ℕ, 1 ≤ k →
          (⟨(k * (μ₀ % m₁)) % m₁, Nat.mod_lt _ hm₁⟩ : Fin m₁) ∈ G := by
        intro k hk
        induction k with
        | zero => omega
        | succ k ih =>
          rcases Nat.eq_zero_or_pos k with rfl | hkpos
          · simpa using hr₀
          · have hprev := ih hkpos
            have hstep : (⟨((k + 1) * (μ₀ % m₁)) % m₁, Nat.mod_lt _ hm₁⟩ : Fin m₁) =
                ⟨((k * (μ₀ % m₁)) % m₁ + μ₀ % m₁) % m₁, Nat.mod_lt _ hm₁⟩ := by
              apply Fin.ext
              rw [add_mul, one_mul]
              exact (Nat.mod_add_mod _ m₁ _).symm
            rw [hstep]
            exact hadd_closed _ hprev _ hr₀
      have hm := hmul m₁ hm₁
      have hzero_eq : (⟨(m₁ * (μ₀ % m₁)) % m₁, Nat.mod_lt _ hm₁⟩ : Fin m₁) = ⟨0, hm₁⟩ := by
        apply Fin.ext; simp
      rwa [hzero_eq] at hm
    have hclosure : ∀ n ∈ AddSubmonoid.closure (missingParts p : Set ℕ),
        (⟨n % m₁, Nat.mod_lt n hm₁⟩ : Fin m₁) ∈ G := by
      intro n hn
      induction hn using AddSubmonoid.closure_induction with
      | mem x hx =>
        rcases eq_or_ne x m₁ with rfl | hx_ne
        · simpa using hzero
        · exact ne_top_of_le_ne_top (ENat.natCast_ne_top x)
            (forbiddenVector_le_of_mem_missingParts hx hx_ne)
      | zero => simpa using hzero
      | add x y _ _ ihx ihy =>
        have hidx : (⟨(x + y) % m₁, Nat.mod_lt _ hm₁⟩ : Fin m₁) =
            ⟨(x % m₁ + y % m₁) % m₁, Nat.mod_lt _ hm₁⟩ := Fin.ext (Nat.add_mod x y m₁)
        rw [hidx]
        exact hadd_closed _ ihx _ ihy
    obtain ⟨N₀, hN₀⟩ := Nat.exists_mem_closure_of_ge (missingParts p : Set ℕ)
    rw [isSaturatedForbiddenVector_iff]
    refine ⟨hm₁, fun r ↦ ?_⟩
    have hm_ge : N₀ ≤ r.1 + N₀ * m₁ := by nlinarith
    have hgcd1' : Nat.setGcd (missingParts p : Set ℕ) = 1 := hgcd1
    have hm_mem : r.1 + N₀ * m₁ ∈ AddSubmonoid.closure (missingParts p : Set ℕ) :=
      hN₀ (r.1 + N₀ * m₁) hm_ge (by rw [hgcd1']; exact one_dvd _)
    have hr_mem := hclosure (r.1 + N₀ * m₁) hm_mem
    have hidx : (⟨(r.1 + N₀ * m₁) % m₁, Nat.mod_lt _ hm₁⟩ : Fin m₁) = r := by
      apply Fin.ext
      dsimp only
      rw [Nat.add_mul_mod_self_right]
      exact Nat.mod_eq_of_lt r.isLt
    rwa [hidx] at hr_mem

/-- If a partition `p` has a non-minimal missing part `μ` coprime to `distinctMex p`, then
`forbiddenVector p` is saturated. -/
theorem lemma3_saturated_of_coprime {N : ℕ} {p : N.Partition} {μ : ℕ}
    (hμ : μ ∈ missingParts p) (hne : μ ≠ distinctMex p)
    (hcop : Nat.Coprime (distinctMex p) μ) :
    IsSaturatedForbiddenVector p := by
  have hm₁_mem : distinctMex p ∈ missingParts p := distinctMex_mem_missingParts ⟨μ, hμ⟩
  have hpair : ({distinctMex p, μ} : Finset ℕ) ⊆ missingParts p := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact hm₁_mem
    · exact (Finset.mem_singleton.mp hx') ▸ hμ
  have hcard : 2 ≤ (missingParts p).card := by
    calc
      2 = ({distinctMex p, μ} : Finset ℕ).card := (Finset.card_pair hne.symm).symm
      _ ≤ (missingParts p).card := Finset.card_le_card hpair
  rw [isSaturatedForbiddenVector_iff_setGcd_eq_one hcard]
  have hd_m₁ := Nat.setGcd_dvd_of_mem hm₁_mem
  have hd_μ := Nat.setGcd_dvd_of_mem hμ
  exact Nat.eq_one_of_dvd_one (hcop ▸ Nat.dvd_gcd hd_m₁ hd_μ)

private lemma exists_mod_eq_of_coprime {m₁ μ a : ℕ} (hm₁ : 0 < m₁) (hcop : Nat.Coprime m₁ μ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ m₁ ∧ (m₁ + k * μ) % m₁ = a % m₁ := by
  let f : Fin m₁ → Fin m₁ := fun i ↦ ⟨(i.1 * μ) % m₁, Nat.mod_lt _ hm₁⟩
  have hinj : Function.Injective f := by
    intro i j hij
    have hval : (i.1 * μ) % m₁ = (j.1 * μ) % m₁ := congrArg Fin.val hij
    suffices hle : ∀ x y : Fin m₁, x.1 ≤ y.1 → (x.1 * μ) % m₁ = (y.1 * μ) % m₁ → x = y by
      rcases le_total i.1 j.1 with h1 | h2
      · exact hle i j h1 hval
      · exact (hle j i h2 hval.symm).symm
    intro x y hxy hmod
    have hdvd_sub : m₁ ∣ y.1 * μ - x.1 * μ :=
      (Nat.modEq_iff_dvd' (Nat.mul_le_mul_right μ hxy)).mp hmod
    rw [← Nat.sub_mul] at hdvd_sub
    have hdvd : m₁ ∣ y.1 - x.1 := hcop.dvd_of_dvd_mul_right hdvd_sub
    have hzero : y.1 - x.1 = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
    exact Fin.ext (by omega)
  obtain ⟨i, hi⟩ := Finite.injective_iff_surjective.mp hinj ⟨a % m₁, Nat.mod_lt a hm₁⟩
  have himod : (i.1 * μ) % m₁ = a % m₁ := congrArg Fin.val hi
  rcases Nat.eq_zero_or_pos i.1 with h0 | hipos
  · refine ⟨m₁, hm₁, le_rfl, ?_⟩
    rw [Nat.add_mod_left, Nat.mul_mod_right, ← himod, h0, zero_mul, Nat.zero_mod]
  · refine ⟨i.1, hipos, i.isLt.le, ?_⟩
    rwa [Nat.add_mod_left]

/-- If an unrefinable set `A` misses `m₁ > 0` and `μ > m₁` with `Nat.Coprime m₁ μ`, then
`A ⊆ {1, ..., m₁ + m₁ * μ}` and hence `A.Finite`. -/
theorem lemma3_finite_of_coprime {A : Set ℕ} {m₁ μ : ℕ}
    (hA : IsUnrefinableSet A) (hm₁ : 0 < m₁) (hm₁_not : m₁ ∉ A)
    (hμ_gt : m₁ < μ) (hμ_not : μ ∉ A) (hcop : Nat.Coprime m₁ μ) :
    A ⊆ (Finset.Icc 1 (m₁ + m₁ * μ) : Set ℕ) ∧ A.Finite := by
  have hsub : A ⊆ (Finset.Icc 1 (m₁ + m₁ * μ) : Set ℕ) := by
    intro a ha
    have ha_pos : 0 < a := (isUnrefinableSet_iff.mp hA).1 a ha
    rw [Finset.mem_coe, Finset.mem_Icc]
    refine ⟨ha_pos, ?_⟩
    by_contra hgt
    push Not at hgt
    obtain ⟨k, hk1, hk2, hmod⟩ := exists_mod_eq_of_coprime hm₁ hcop (a := a)
    set w := m₁ + k * μ
    have hw_gt : m₁ < w := by
      have : 1 * μ ≤ k * μ := Nat.mul_le_mul_right μ hk1
      omega
    have hw_le : w ≤ a := by
      have : k * μ ≤ m₁ * μ := Nat.mul_le_mul_right μ hk2
      omega
    have hw_not : w ∉ A :=
      notMem_progression_of_isUnrefinableSet hA hm₁ hμ_gt hm₁_not hμ_not k hk1
    obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' hw_le).mp hmod
    rw [mul_comm] at ht
    have ha_eq : a = w + t * m₁ := by omega
    exact notMem_add_mul_of_isUnrefinableSet hA hm₁ hw_gt hm₁_not hw_not t (ha_eq ▸ ha)
  exact ⟨hsub, (Finset.finite_toSet _).subset hsub⟩

/-- If a partition `p` has a non-minimal missing part `μ` coprime to `distinctMex p`, then
`forbiddenVector p` is saturated and every unrefinable extension `A` agreeing with `p` on
`{1, ..., p.largestPart}` is bounded by `distinctMex p + distinctMex p * μ` and finite. -/
theorem lemma3_saturated_and_finite_of_coprime {N : ℕ} {p : N.Partition} {μ : ℕ}
    (hμ : μ ∈ missingParts p) (hne : μ ≠ distinctMex p)
    (hcop : Nat.Coprime (distinctMex p) μ) :
    IsSaturatedForbiddenVector p ∧
      ∀ A : Set ℕ, IsUnrefinableSet A →
        A ∩ Set.Icc 1 p.largestPart = {x : ℕ | x ∈ p.parts} →
        A ⊆ (Finset.Icc 1 (distinctMex p + distinctMex p * μ) : Set ℕ) ∧ A.Finite := by
  refine ⟨lemma3_saturated_of_coprime hμ hne hcop, fun A hA hext ↦ ?_⟩
  have hm₁_pos : 0 < distinctMex p := distinctMex_pos_iff.mpr ⟨μ, hμ⟩
  have hm₁_mem : distinctMex p ∈ missingParts p := distinctMex_mem_missingParts ⟨μ, hμ⟩
  have hmiss_not : ∀ m ∈ missingParts p, m ∉ A := by
    intro m hm hmA
    have hm_icc : m ∈ Set.Icc 1 p.largestPart := (mem_missingParts_iff.mp hm).1
    have hm_part : m ∈ ({x : ℕ | x ∈ p.parts} : Set ℕ) := by
      rw [← hext]; exact ⟨hmA, hm_icc⟩
    exact (mem_missingParts_iff.mp hm).2 hm_part
  have hμ_gt : distinctMex p < μ :=
    lt_of_le_of_ne (distinctMex_le_of_mem_missingParts hμ) hne.symm
  exact lemma3_finite_of_coprime hA hm₁_pos (hmiss_not _ hm₁_mem) hμ_gt (hmiss_not μ hμ) hcop

private lemma evalVectorOfList_6_8 :
    evalVectorOfList 6 [8] = [some 30, none, some 8, none, some 22, none] := by
  decide

private lemma evalVectorOfList_6_8_9 :
    evalVectorOfList 6 [8, 9] = [some 24, some 25, some 8, some 9, some 22, some 17] := by
  change evalVectorOfList 6 ([8] ++ [9]) = _
  rw [evalVectorOfList_snoc, evalVectorOfList_6_8]
  decide

/-- Counterexample showing pairwise non-coprimality of each missing part with `mex` does not
yield an infinite unrefinable extension: the unrefinable partition `p = (1, 2, 3, 4, 5, 7, 10, 11)`
has missing parts `{6, 8, 9}` and `mex = 6`, so no non-minimal missing part is coprime to `6`, yet
`forbiddenVector p = ![24, 25, 8, 9, 22, 17]` is saturated and every unrefinable set containing
`{1, 2, 3, 4, 5, 7, 10, 11}` and missing `{6, 8, 9}` is contained in `{1, ..., 25}` and finite. -/
theorem lemma3_converse_counterexample :
    let p := distinctPartitionOfFinset {1, 2, 3, 4, 5, 7, 10, 11} (by decide)
    IsUnrefinable p ∧
      missingParts p = {6, 8, 9} ∧
      distinctMex p = 6 ∧
      (¬ ∃ μ ∈ missingParts p, μ ≠ distinctMex p ∧ Nat.Coprime (distinctMex p) μ) ∧
      IsSaturatedForbiddenVector p ∧
      (∀ h : distinctMex p = 6,
        cast (congrArg (fun n ↦ Fin n → ℕ∞) h) (forbiddenVector p) =
          ![(24 : ℕ∞), 25, 8, 9, 22, 17]) ∧
      ∀ A : Set ℕ, IsUnrefinableSet A →
        ({1, 2, 3, 4, 5, 7, 10, 11} : Set ℕ) ⊆ A → 6 ∉ A → 8 ∉ A → 9 ∉ A →
        A ⊆ (Finset.Icc 1 25 : Set ℕ) ∧ A.Finite := by
  dsimp only
  set p := distinctPartitionOfFinset {1, 2, 3, 4, 5, 7, 10, 11} (by decide)
  have hmiss : missingParts p = {6, 8, 9} :=
    missingParts_distinctPartitionOfFinset_eq 11 (by decide) (by decide) (by decide) (by decide)
  have hunref : IsUnrefinable p := by
    refine isUnrefinable_iff_forall_pair_missingParts.mpr
      ⟨distinctPartitionOfFinset_mem_distincts _ _, ?_⟩
    rw [hmiss]
    have hdec : ∀ a ∈ ({6, 8, 9} : Finset ℕ), ∀ b ∈ ({6, 8, 9} : Finset ℕ),
        a < b → a + b ∉ ({1, 2, 3, 4, 5, 7, 10, 11} : Finset ℕ) := by decide
    intro a ha b hb hab
    rw [mem_parts_distinctPartitionOfFinset]
    exact hdec a ha b hb hab
  have hmex : distinctMex p = 6 := by
    rw [distinctMex_eq_iff_of_pos (by decide), hmiss]
    decide
  have hno_cop : ¬ ∃ μ ∈ missingParts p, μ ≠ distinctMex p ∧ Nat.Coprime (distinctMex p) μ := by
    rw [hmiss, hmex]
    decide
  have hvec_eq : forbiddenVector p = forbiddenVectorOfList (distinctMex p) [8, 9] := by
    refine forbiddenVector_eq_of_sorted (by decide) (by decide) fun x ↦ ?_
    rw [hmiss, hmex]
    simp only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_singleton]
    omega
  have hvec6 : ∀ h : distinctMex p = 6,
      cast (congrArg (fun n ↦ Fin n → ℕ∞) h) (forbiddenVector p) =
        ![(24 : ℕ∞), 25, 8, 9, 22, 17] := by
    intro h
    have hrep := evalVec_vectorOfList (distinctMex p) [8, 9]
    rw [← hvec_eq] at hrep
    exact vector_eq_of_evalVec_six h hrep (by rw [h, evalVectorOfList_6_8_9])
  have hsat : IsSaturatedForbiddenVector p := by
    rw [isSaturatedForbiddenVector_iff]
    refine ⟨by rw [hmex]; omega, fun r ↦ ?_⟩
    have hfin6 : ∀ j : Fin 6, ![(24 : ℕ∞), 25, 8, 9, 22, 17] j ≠ ⊤ := by
      intro j; fin_cases j <;> simp
    rw [cast_fin_apply hmex (forbiddenVector p) r, hvec6 hmex]
    exact hfin6 ⟨r.1, hmex ▸ r.isLt⟩
  refine ⟨hunref, hmiss, hmex, hno_cop, hsat, hvec6, fun A hA _ h6 h8 h9 ↦ ?_⟩
  have hmiss_not : ∀ μ ∈ missingParts p, μ ∉ A := by
    intro μ hμ
    rw [hmiss] at hμ
    rcases Finset.mem_insert.mp hμ with rfl | hμ'
    · exact h6
    · rcases Finset.mem_insert.mp hμ' with rfl | hμ''
      · exact h8
      · rw [Finset.mem_singleton.mp hμ'']; exact h9
  have hsub : A ⊆ (Finset.Icc 1 25 : Set ℕ) := by
    intro x hx
    have hxpos : 0 < x := (isUnrefinableSet_iff.mp hA).1 x hx
    rw [Finset.mem_coe, Finset.mem_Icc]
    refine ⟨hxpos, ?_⟩
    by_contra hgt
    push Not at hgt
    let r : Fin (distinctMex p) := ⟨x % distinctMex p, Nat.mod_lt x (by rw [hmex]; omega)⟩
    have hne_top := (isSaturatedForbiddenVector_iff.mp hsat).2 r
    lift forbiddenVector p r to ℕ using hne_top with w hw
    have hw_le25 : w ≤ 25 := by
      have hfin6 : ∀ j : Fin 6, ![(24 : ℕ∞), 25, 8, 9, 22, 17] j ≤ (25 : ℕ∞) := by
        intro j
        fin_cases j <;> exact ENat.natCast_le_natCast.mpr (by decide)
      have hw_eq : (w : ℕ∞) =
          (cast (congrArg (fun k ↦ Fin k → ℕ∞) hmex) (forbiddenVector p))
            ⟨r.1, hmex ▸ r.isLt⟩ := by
        rw [hw]
        exact cast_fin_apply hmex (forbiddenVector p) r
      have hle25 : (w : ℕ∞) ≤ (25 : ℕ∞) := by
        rw [hw_eq, hvec6 hmex]
        exact hfin6 ⟨r.1, hmex ▸ r.isLt⟩
      exact_mod_cast hle25
    exact notMem_unrefinableSet_of_forbiddenVector_eq (x := x) hA hmiss_not hw.symm
      (by omega) (Nat.mod_mod x (distinctMex p)).symm hx
  exact ⟨hsub, (Finset.finite_toSet _).subset hsub⟩

/-- If `p` is unrefinable and `d := Nat.setGcd (missingParts p) > 1`, then adjoining all integers
greater than `p.largestPart` not divisible by `d` produces an infinite unrefinable set agreeing
with `p` on `{1, ..., p.largestPart}`. -/
theorem exists_infinite_unrefinableSet_of_one_lt_setGcd {N : ℕ} {p : N.Partition}
    (hp : IsUnrefinable p) (hgcd : 1 < Nat.setGcd (missingParts p : Set ℕ)) :
    ∃ A : Set ℕ, IsUnrefinableSet A ∧ A.Infinite ∧
      A ∩ Set.Icc 1 p.largestPart = {x : ℕ | x ∈ p.parts} := by
  set d := Nat.setGcd (missingParts p : Set ℕ)
  let A : Set ℕ := {x : ℕ | x ∈ p.parts} ∪ {x : ℕ | p.largestPart < x ∧ ¬ d ∣ x}
  refine ⟨A, ?_, ?_, ?_⟩
  · rw [isUnrefinableSet_iff]
    refine ⟨fun x hx ↦ ?_, fun a ha T hT hcard hsum ↦ ?_⟩
    · rcases hx with hx | ⟨hx, _⟩
      · exact p.parts_pos hx
      · omega
    · have hd_T : ∀ m ∈ T, d ∣ m := by
        intro m hmT
        obtain ⟨hmpos, hmNot⟩ := hT m hmT
        rcases le_or_gt m p.largestPart with hle | hgt
        · have hm_not_part : m ∉ p.parts := fun hmem ↦ hmNot (Or.inl hmem)
          exact Nat.setGcd_dvd_of_mem (mem_missingParts_iff.mpr ⟨⟨by omega, hle⟩, hm_not_part⟩)
        · by_contra hndvd
          exact hmNot (Or.inr ⟨hgt, hndvd⟩)
      have hd_a : d ∣ a := by
        rw [← hsum]
        exact Finset.dvd_sum hd_T
      rcases ha with ha_part | ⟨_, ha_ndvd⟩
      · have ha_le : a ≤ p.largestPart := Nat.Partition.le_largestPart_of_mem ha_part
        have hT_sub : T ⊆ missingParts p := by
          intro m hmT
          obtain ⟨hmpos, hmNot⟩ := hT m hmT
          have hm_le_sum : m ≤ ∑ x ∈ T, x :=
            Finset.single_le_sum (f := fun x ↦ x) (fun _ _ ↦ Nat.zero_le _) hmT
          have hm_not_part : m ∉ p.parts := fun hmem ↦ hmNot (Or.inl hmem)
          exact mem_missingParts_iff.mpr ⟨⟨by omega, by omega⟩, hm_not_part⟩
        exact (isUnrefinable_iff.mp hp).2 (isRefinable_iff.mpr ⟨a, ha_part, T, hT_sub, hcard, hsum⟩)
      · exact ha_ndvd hd_a
  · refine Set.infinite_of_injective_forall_mem
        (f := fun k : ℕ ↦ (p.largestPart + 1 + k) * d + 1) ?_ ?_
    · intro a b hab
      have hdpos : 0 < d := by omega
      have hmul : (p.largestPart + 1 + a) * d = (p.largestPart + 1 + b) * d := Nat.succ_inj.mp hab
      have hsum_eq := mul_right_cancel₀ hdpos.ne' hmul
      omega
    · intro k
      refine Or.inr ⟨by nlinarith, fun hdvd ↦ ?_⟩
      have hd1 : d ∣ 1 := (Nat.dvd_add_right (dvd_mul_left d _)).mp hdvd
      have := Nat.le_of_dvd (by omega) hd1
      omega
  · ext x
    simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq, Set.mem_Icc, A]
    constructor
    · rintro ⟨hx | ⟨hxgt, _⟩, hxicc⟩
      · exact hx
      · omega
    · intro hx
      exact ⟨Or.inl hx, p.parts_pos hx, Nat.Partition.le_largestPart_of_mem hx⟩

/-- Sharp equivalence between saturation of `forbiddenVector p` and finiteness of all unrefinable
extensions of `p` (for `p` unrefinable with `2 ≤ (missingParts p).card`). -/
theorem isSaturatedForbiddenVector_iff_forall_extension_finite {N : ℕ} {p : N.Partition}
    (hp : IsUnrefinable p) (hcard : 2 ≤ (missingParts p).card) :
    IsSaturatedForbiddenVector p ↔
      ∀ A : Set ℕ, IsUnrefinableSet A →
        A ∩ Set.Icc 1 p.largestPart = {x : ℕ | x ∈ p.parts} → A.Finite := by
  constructor
  · intro hsat A hA hext
    obtain ⟨hm, hne_top⟩ := isSaturatedForbiddenVector_iff.mp hsat
    have hmiss : ∀ μ ∈ missingParts p, μ ∉ A := by
      intro μ hμ hmA
      have hm_icc : μ ∈ Set.Icc 1 p.largestPart := (mem_missingParts_iff.mp hμ).1
      have hm_part : μ ∈ ({x : ℕ | x ∈ p.parts} : Set ℕ) := by
        rw [← hext]; exact ⟨hmA, hm_icc⟩
      exact (mem_missingParts_iff.mp hμ).2 hm_part
    let B : ℕ := Finset.univ.sup fun r : Fin (distinctMex p) ↦ (forbiddenVector p r).untopD 0
    have hsub : A ⊆ (Finset.Icc 1 B : Set ℕ) := by
      intro x hx
      have hxpos : 0 < x := (isUnrefinableSet_iff.mp hA).1 x hx
      rw [Finset.mem_coe, Finset.mem_Icc]
      refine ⟨hxpos, ?_⟩
      by_contra hgt
      push Not at hgt
      let r : Fin (distinctMex p) := ⟨x % distinctMex p, Nat.mod_lt x hm⟩
      have hr_ne := hne_top r
      lift forbiddenVector p r to ℕ using hr_ne with w hw
      have hw_le_B : w ≤ B := by
        have hle := Finset.le_sup (f := fun q : Fin (distinctMex p) ↦
          (forbiddenVector p q).untopD 0) (Finset.mem_univ r)
        change (forbiddenVector p r).untopD 0 ≤ B at hle
        rw [← hw] at hle
        simpa using hle
      exact notMem_unrefinableSet_of_forbiddenVector_eq (x := x) hA hmiss hw.symm
        (by omega) (Nat.mod_mod x (distinctMex p)).symm hx
    exact (Finset.finite_toSet _).subset hsub
  · intro hfin
    by_contra hnsat
    have hm : 0 < distinctMex p := distinctMex_pos_iff.mpr (Finset.card_pos.mp (by omega))
    have hne1 : Nat.setGcd (missingParts p : Set ℕ) ≠ 1 :=
      mt (isSaturatedForbiddenVector_iff_setGcd_eq_one hcard).mpr hnsat
    have hne0 : Nat.setGcd (missingParts p : Set ℕ) ≠ 0 := by
      intro h0
      have hsub := Nat.setGcd_eq_zero_iff.mp h0
      have hmem : distinctMex p ∈ (missingParts p : Set ℕ) :=
        distinctMex_mem_missingParts (distinctMex_pos_iff.mp hm)
      have := hsub hmem
      simp only [Set.mem_singleton_iff] at this
      omega
    obtain ⟨A, hA, hA_inf, hext⟩ :=
      exists_infinite_unrefinableSet_of_one_lt_setGcd hp (by omega)
    exact hA_inf (hfin A hA hext)

end SaturationAndLemma3

end Papers.arxiv_2601_10227
