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

public import Papers.arxiv_2601_10227.SemigroupSymmetry
public import Papers.arxiv_2601_10227.KeithNathYoung
public import Papers.arxiv_2601_10227.ForbiddenVectorEval
public import Papers.arxiv_2601_10227.ForbiddenVectorInvariants
public import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Correspondence Between Unrefinable Partitions and Numerical Semigroups

This module formalizes the inclusion `NS ⊂ U` (Proposition ), Example
 showing strictness, the true general relationship between Apéry sets and
`forbiddenVector`, worked examples and counterexamples to the Apéry–`forbiddenVector` coincidence
claim, and the hookset characterization of unrefinable partitions on the Keith–Nath diagram
`Y_{S_λ}` (Lemma  and worked diagram example) from Section 3 of Lorenzo Campioni,
*Unrefinable Partitions into Distinct Parts and Numerical Semigroups* (`arXiv:2601.10227v1`), under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2601_10227.numericalSemigroupPartition_isUnrefinable`,
  `Papers.arxiv_2601_10227.numericalSemigroupPartitionSet`,
  `Papers.arxiv_2601_10227.unrefinableSet`,
  `Papers.arxiv_2601_10227.numericalSemigroupPartitionSet_ssubset_unrefinableSet`,
  `Papers.arxiv_2601_10227.example19Partition`: strict inclusion `NS ⊂ U` and `(1, 2, 5, 6, 8)`.
- `Papers.arxiv_2601_10227.exampleSemigroup558`,
  `Papers.arxiv_2601_10227.forbiddenVector_mem_of_isNumericalSemigroup`,
  `Papers.arxiv_2601_10227.aperySet_le_forbiddenVector`,
  `Papers.arxiv_2601_10227.counterexample_apery_vs_forbidden_390`,
  `Papers.arxiv_2601_10227.counterexample_forbidden0_not_two_mul`,
  `Papers.arxiv_2601_10227.counterexample_forbidden_top`: general Apéry–forbidden-vector bounds
  and counterexamples to exact equality and `2 * mex(λ)` claims.
- `Papers.arxiv_2601_10227.sortedParts`,
  `Papers.arxiv_2601_10227.hookLength_firstCol_partitionDiagram`,
  `Papers.arxiv_2601_10227.hookLength_topRow_partitionDiagram`,
  `Papers.arxiv_2601_10227.isUnrefinable_iff_hookLength_partitionDiagram`,
  `Papers.arxiv_2601_10227.rowLens_diagram_example19Partition`,
  `Papers.arxiv_2601_10227.hookLengths_diagram_example19Partition`: hookset criterion on
  `Y_{S_λ}` and worked example on `(1, 2, 5, 6, 8)`.

## Source correspondence

Specification file: `main.tex` (`arXiv:2601.10227v1`).

- `main.tex:545-576` (Proposition 3 , Example ):
  `numericalSemigroupPartition_isUnrefinable`,
  `numericalSemigroupPartitionSet_ssubset_unrefinableSet`, `example19Partition`.
- `main.tex:555-559, 724, 728` (Example 8 and Apéry comparison): `exampleSemigroup558`,
  `forbiddenVector_mem_of_isNumericalSemigroup`, `aperySet_le_forbiddenVector`,
  `counterexample_apery_vs_forbidden_390`, `counterexample_forbidden0_not_two_mul`,
  `counterexample_forbidden_top`.
- `main.tex:581-633` (Lemma 6  and Example 10): `sortedParts`,
  `hookLength_firstCol_partitionDiagram`, `hookLength_topRow_partitionDiagram`,
  `isUnrefinable_iff_hookLength_partitionDiagram`, `rowLens_diagram_example19Partition`,
  `hookLengths_diagram_example19Partition`.

## Formalization Notes

- In `main.tex:555` and `main.tex:728`, `Ap(S, s_1)` is claimed to agree with `p_λ` outside index
  `0`, and `p_λ = (6, 16, 8)` is stated for `S = ⟨3, 8⟩`; actually `16 ∉ M_λ` and `p_λ = (6, 19, 8)`
  while `Ap(S, 3) = {0, 16, 8}` (and `p_λ` can contain `⊤`, e.g. `S = ⟨2, 5⟩`).
- In `main.tex:724`, `(p_λ)_1 = 2 μ_1` is claimed for `λ ∈ \bar{\mathcal{U}}(λ_t)` with `λ_t` prime;
  for `S = ⟨4, 5, 6⟩`, `λ = (1, 2, 3, 7)` has `λ_t = 7` prime and `#M_λ = 3 = ⌊7/2⌋`, yet
  `(p_λ)_0 = 16 ≠ 8 = 2 * 4`.
- In `main.tex:585` (Lemma  item 2), the column range omits the final column
  `i = #M_λ + 1`, which is present in `main.tex:602-633`.
-/

public section

namespace Papers.arxiv_2601_10227

section InclusionNSInU

/-- Every numerical semigroup `S` yields an unrefinable partition into distinct parts via its gap
set `Sᶜ`. -/
theorem numericalSemigroupPartition_isUnrefinable (S : AddSubmonoid ℕ)
    (hS : S.IsNumericalSemigroup) :
    IsUnrefinable (numericalSemigroupPartition S hS).2 := by
  rw [isUnrefinable_iff_forall_pair_missingParts]
  refine ⟨numericalSemigroupPartition_mem_distincts S hS, fun a ha b hb _ hmem ↦ ?_⟩
  have haS : a ∈ S := by
    change a ∈ (S : Set ℕ)
    rw [← partitionNumericalSet_numericalSemigroupPartition S hS, mem_partitionNumericalSet_iff]
    exact (mem_missingParts_iff.mp ha).2
  have hbS : b ∈ S := by
    change b ∈ (S : Set ℕ)
    rw [← partitionNumericalSet_numericalSemigroupPartition S hS, mem_partitionNumericalSet_iff]
    exact (mem_missingParts_iff.mp hb).2
  have habS : a + b ∈ (S : Set ℕ) := S.add_mem haS hbS
  rw [← partitionNumericalSet_numericalSemigroupPartition S hS,
    mem_partitionNumericalSet_iff] at habS
  exact habS hmem

/-- Image of all numerical semigroups in `Σ N : ℕ, N.Partition` under `numericalSemigroupPartition`.
-/
def numericalSemigroupPartitionSet : Set (Σ N : ℕ, N.Partition) :=
  {numericalSemigroupPartition S hS | (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)}

theorem numericalSemigroupPartitionSet_def :
    numericalSemigroupPartitionSet =
      {numericalSemigroupPartition S hS | (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)} := by
  rfl

@[simp]
theorem mem_numericalSemigroupPartitionSet_iff {p : Σ N : ℕ, N.Partition} :
    p ∈ numericalSemigroupPartitionSet ↔
      ∃ (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup),
        numericalSemigroupPartition S hS = p := by
  rfl

/-- Set of all unrefinable partitions into distinct parts in `Σ N : ℕ, N.Partition`. -/
def unrefinableSet : Set (Σ N : ℕ, N.Partition) :=
  {p : Σ N : ℕ, N.Partition | IsUnrefinable p.2}

theorem unrefinableSet_def :
    unrefinableSet = {p : Σ N : ℕ, N.Partition | IsUnrefinable p.2} := by
  rfl

@[simp]
theorem mem_unrefinableSet_iff {p : Σ N : ℕ, N.Partition} :
    p ∈ unrefinableSet ↔ IsUnrefinable p.2 := by
  rfl

/-- The partition `(1, 2, 5, 6, 8)` of `22`. -/
def example19Partition : (∑ x ∈ ({1, 2, 5, 6, 8} : Finset ℕ), x).Partition :=
  distinctPartitionOfFinset {1, 2, 5, 6, 8} (by decide)

theorem example19Partition_def :
    example19Partition = distinctPartitionOfFinset {1, 2, 5, 6, 8} (by decide) := by
  rfl

@[simp]
theorem parts_example19Partition :
    example19Partition.parts = ({1, 2, 5, 6, 8} : Finset ℕ).val := by
  rw [example19Partition_def, parts_distinctPartitionOfFinset]

theorem toFinset_parts_example19Partition :
    example19Partition.parts.toFinset = {1, 2, 5, 6, 8} := by
  rw [example19Partition_def]
  exact toFinset_parts_distinctPartitionOfFinset _ _

theorem card_parts_example19Partition : example19Partition.parts.card = 5 := by
  rw [example19Partition_def, card_parts_distinctPartitionOfFinset]; decide

@[simp]
theorem largestPart_example19Partition : example19Partition.largestPart = 8 := by
  rw [example19Partition_def, largestPart_distinctPartitionOfFinset]; decide

@[simp]
theorem missingParts_example19Partition : missingParts example19Partition = {3, 4, 7} := by
  ext x
  rw [mem_missingParts_iff, largestPart_example19Partition, example19Partition_def,
    mem_parts_distinctPartitionOfFinset]
  rcases le_or_gt x 8 with hle | hgt
  · revert hle; revert x; decide
  · simp only [Finset.mem_insert, Finset.mem_singleton]; omega

/-- The partition `(1, 2, 5, 6, 8)` is unrefinable. -/
theorem isUnrefinable_example19Partition : IsUnrefinable example19Partition := by
  rw [example19Partition_def]
  refine isUnrefinable_iff_forall_pair_missingParts.mpr
    ⟨distinctPartitionOfFinset_mem_distincts _ _, ?_⟩
  rw [← example19Partition_def, missingParts_example19Partition]
  have hdec : ∀ a ∈ ({3, 4, 7} : Finset ℕ), ∀ b ∈ ({3, 4, 7} : Finset ℕ),
      a < b → a + b ∉ ({1, 2, 5, 6, 8} : Finset ℕ) := by decide
  intro a ha b hb hab
  rw [example19Partition_def, mem_parts_distinctPartitionOfFinset]
  exact hdec a ha b hb hab

/-- The numerical set associated with `(1, 2, 5, 6, 8)` is `{0, 3, 4, 7} ∪ [9, ∞)`. -/
theorem partitionNumericalSet_example19Partition :
    partitionNumericalSet example19Partition = {0, 3, 4, 7} ∪ Set.Ici 9 := by
  ext x
  rw [mem_partitionNumericalSet_iff, example19Partition_def, mem_parts_distinctPartitionOfFinset]
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_Ici,
    Finset.mem_insert, Finset.mem_singleton]
  omega

/-- `6 = 3 + 3` witnesses non-closure of `S_λ` for `λ = (1, 2, 5, 6, 8)`. -/
theorem six_notMem_partitionNumericalSet_example19Partition :
    3 ∈ partitionNumericalSet example19Partition ∧
      3 + 3 ∉ partitionNumericalSet example19Partition := by
  rw [partitionNumericalSet_example19Partition]; simp

/-- `8 = 4 + 4` witnesses non-closure of `S_λ` for `λ = (1, 2, 5, 6, 8)`. -/
theorem eight_notMem_partitionNumericalSet_example19Partition :
    4 ∈ partitionNumericalSet example19Partition ∧
      4 + 4 ∉ partitionNumericalSet example19Partition := by
  rw [partitionNumericalSet_example19Partition]; simp

/-- The numerical set `{0, 3, 4, 7} ∪ [9, ∞)` is not closed under addition, hence does not underlie
any numerical semigroup. -/
theorem not_exists_addSubmonoid_example19Partition :
    ¬ ∃ S : AddSubmonoid ℕ,
      (S : Set ℕ) = partitionNumericalSet example19Partition ∧ S.IsNumericalSemigroup := by
  rw [exists_addSubmonoid_partitionNumericalSet_iff]
  intro hadd
  exact six_notMem_partitionNumericalSet_example19Partition.2
    (hadd 3 six_notMem_partitionNumericalSet_example19Partition.1
      3 six_notMem_partitionNumericalSet_example19Partition.1)

/-- Strict inclusion `NS ⊂ U`: every numerical semigroup gives an unrefinable partition, while
`(1, 2, 5, 6, 8)` is unrefinable without coming from a semigroup. -/
theorem numericalSemigroupPartitionSet_ssubset_unrefinableSet :
    numericalSemigroupPartitionSet ⊂ unrefinableSet := by
  refine ⟨?_, ?_⟩
  · rintro p hp
    rw [mem_numericalSemigroupPartitionSet_iff] at hp
    rcases hp with ⟨S, hS, rfl⟩
    exact mem_unrefinableSet_iff.mpr (numericalSemigroupPartition_isUnrefinable S hS)
  · intro hsub
    have hex : (⟨_, example19Partition⟩ : Σ N : ℕ, N.Partition) ∈ unrefinableSet :=
      mem_unrefinableSet_iff.mpr isUnrefinable_example19Partition
    obtain ⟨S, hS, heq⟩ := mem_numericalSemigroupPartitionSet_iff.mp (hsub hex)
    apply not_exists_addSubmonoid_example19Partition
    refine ⟨S, ?_, hS⟩
    rw [← partitionNumericalSet_numericalSemigroupPartition S hS]
    exact congrArg (fun z : Σ N : ℕ, N.Partition ↦ partitionNumericalSet z.2) heq

end InclusionNSInU

section AperyAndForbiddenVector

private lemma inf_eq_natCast_exists {α : Type*} (s : Finset α) (f : α → ℕ∞) {w : ℕ}
    (h : s.inf f = (w : ℕ∞)) : ∃ x ∈ s, f x = (w : ℕ∞) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at h
  | insert a s _ ih =>
    rw [Finset.inf_insert] at h
    rcases le_total (f a) (s.inf f) with hle | hle
    · rw [inf_eq_left.mpr hle] at h; exact ⟨a, Finset.mem_insert_self a s, h⟩
    · rw [inf_eq_right.mpr hle] at h
      obtain ⟨x, hx, hfx⟩ := ih h
      exact ⟨x, Finset.mem_insert_of_mem hx, hfx⟩

private def AllFiniteIn (S : AddSubmonoid ℕ) (m₁ : ℕ) (vec : Fin m₁ → ℕ∞) : Prop :=
  ∀ (r : Fin m₁) (w : ℕ), vec r = (w : ℕ∞) → w ∈ S

private lemma allFiniteIn_progression {S : AddSubmonoid ℕ} {m₁ μ : ℕ} (hm₁ : m₁ ∈ S) (hμ : μ ∈ S)
    {vec : Fin m₁ → ℕ∞} (hvec : AllFiniteIn S m₁ vec) :
    AllFiniteIn S m₁ (forbiddenProgressionStep m₁ vec μ) := by
  intro r w hw
  rw [forbiddenProgressionStep_apply] at hw
  let s := Finset.Icc 1 (m₁ / Nat.gcd m₁ μ)
  let g : ℕ → ℕ∞ := fun k ↦ if (m₁ + k * μ) % m₁ = r.1 then (↑(m₁ + k * μ) : ℕ∞) else ⊤
  change min (if r.1 = μ % m₁ then min (vec r) ↑μ else vec r) (s.inf g) = ↑w at hw
  rcases le_total (if r.1 = μ % m₁ then min (vec r) ↑μ else vec r) (s.inf g) with hle | hle
  · rw [min_eq_left hle] at hw
    split_ifs at hw
    · rcases le_total (vec r) ↑μ with hle' | hle'
      · rw [min_eq_left hle'] at hw; exact hvec r w hw
      · rw [min_eq_right hle', ENat.natCast_inj] at hw; exact hw ▸ hμ
    · exact hvec r w hw
  · rw [min_eq_right hle] at hw
    obtain ⟨k, _, hgk⟩ := inf_eq_natCast_exists s g hw
    dsimp only [g] at hgk
    split_ifs at hgk
    · rw [ENat.natCast_inj] at hgk; rw [← hgk]; exact S.add_mem hm₁ (nsmul_mem hμ k)
    · exact absurd hgk (ENat.top_ne_natCast w)

private lemma allFiniteIn_mixedSum {S : AddSubmonoid ℕ} {m₁ μ : ℕ} (hμ : μ ∈ S)
    {vec : Fin m₁ → ℕ∞} (hvec : AllFiniteIn S m₁ vec) :
    AllFiniteIn S m₁ (forbiddenMixedSumStep m₁ vec μ) := by
  intro r w hw
  rw [forbiddenMixedSumStep_apply] at hw
  let g : Fin m₁ → ℕ∞ := fun j ↦
    if j.1 ≠ μ % m₁ ∧ (j.1 + μ) % m₁ = r.1 then vec j + ↑μ else ⊤
  change min (vec r) (Finset.univ.inf g) = ↑w at hw
  rcases le_total (vec r) (Finset.univ.inf g) with hle | hle
  · rw [min_eq_left hle] at hw; exact hvec r w hw
  · rw [min_eq_right hle] at hw
    obtain ⟨j, _, hgj⟩ := inf_eq_natCast_exists Finset.univ g hw
    dsimp only [g] at hgj
    split_ifs at hgj
    · have hj_ne : vec j ≠ ⊤ := (WithTop.add_ne_top.mp (hgj ▸ ENat.natCast_ne_top w)).1
      lift vec j to ℕ using hj_ne with u hu
      have hadd : u + μ = w := by exact_mod_cast hgj
      exact hadd ▸ S.add_mem (hvec j u hu.symm) hμ
    · exact absurd hgj (ENat.top_ne_natCast w)

private lemma allFiniteIn_closureOnce {S : AddSubmonoid ℕ} {m₁ : ℕ} {vec : Fin m₁ → ℕ∞}
    (hvec : AllFiniteIn S m₁ vec) :
    AllFiniteIn S m₁ (forbiddenClosureOnce m₁ vec) := by
  intro r w hw
  rw [forbiddenClosureOnce_apply] at hw
  let g : Fin m₁ × Fin m₁ → ℕ∞ := fun p ↦
    if p.1 ≠ p.2 ∧ (p.1.1 + p.2.1) % m₁ = r.1 then vec p.1 + vec p.2 else ⊤
  change min (vec r) (Finset.univ.inf g) = ↑w at hw
  rcases le_total (vec r) (Finset.univ.inf g) with hle | hle
  · rw [min_eq_left hle] at hw; exact hvec r w hw
  · rw [min_eq_right hle] at hw
    obtain ⟨⟨s, j⟩, _, hgp⟩ := inf_eq_natCast_exists Finset.univ g hw
    dsimp only [g] at hgp
    split_ifs at hgp
    · obtain ⟨hs_ne, hj_ne⟩ := WithTop.add_ne_top.mp (hgp ▸ ENat.natCast_ne_top w)
      lift vec s to ℕ using hs_ne with u hu
      lift vec j to ℕ using hj_ne with v hv
      have hadd : u + v = w := by exact_mod_cast hgp
      exact hadd ▸ S.add_mem (hvec s u hu.symm) (hvec j v hv.symm)
    · exact absurd hgp (ENat.top_ne_natCast w)

private lemma allFiniteIn_closure {S : AddSubmonoid ℕ} {m₁ : ℕ} {vec : Fin m₁ → ℕ∞}
    (hvec : AllFiniteIn S m₁ vec) :
    AllFiniteIn S m₁ (forbiddenClosure m₁ vec) := by
  rw [forbiddenClosure_def]
  suffices ∀ n : ℕ, AllFiniteIn S m₁ ((forbiddenClosureOnce m₁)^[n] vec) from this m₁
  intro n
  induction n with
  | zero => exact hvec
  | succ k ih => rw [Function.iterate_succ_apply']; exact allFiniteIn_closureOnce ih

private lemma allFiniteIn_processPart {S : AddSubmonoid ℕ} {m₁ μ : ℕ} (hm₁ : m₁ ∈ S) (hμ : μ ∈ S)
    {vec : Fin m₁ → ℕ∞} (hvec : AllFiniteIn S m₁ vec) :
    AllFiniteIn S m₁ (forbiddenProcessPart m₁ vec μ) := by
  rw [forbiddenProcessPart_def]
  split_ifs
  · exact hvec
  · exact allFiniteIn_closure (allFiniteIn_mixedSum hμ (allFiniteIn_progression hm₁ hμ hvec))
  · exact hvec

private lemma allFiniteIn_forbiddenVectorOfList {S : AddSubmonoid ℕ} {m₁ : ℕ} (hm₁ : m₁ ∈ S)
    {mus : List ℕ} (hmus : ∀ μ ∈ mus, μ ∈ S) :
    AllFiniteIn S m₁ (forbiddenVectorOfList m₁ mus) := by
  rw [forbiddenVectorOfList_def]
  suffices ∀ (ms : List ℕ) (vec : Fin m₁ → ℕ∞), (∀ μ ∈ ms, μ ∈ S) →
      AllFiniteIn S m₁ vec → AllFiniteIn S m₁ (ms.foldl (forbiddenProcessPart m₁) vec) from
    this mus (fun _ ↦ ⊤) hmus (fun _ w h ↦ absurd h (ENat.top_ne_natCast w))
  intro ms
  induction ms with
  | nil => intro _ _ hvec; exact hvec
  | cons a ms ih =>
    intro vec ha hvec
    exact ih _ (fun μ hμ ↦ ha μ (List.mem_cons_of_mem a hμ))
      (allFiniteIn_processPart hm₁ (ha a List.mem_cons_self) hvec)

/-- Every finite entry of `forbiddenVector` associated with a numerical semigroup `S` belongs to
`S`. -/
theorem forbiddenVector_mem_of_isNumericalSemigroup {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) {r : Fin (distinctMex (numericalSemigroupPartition S hS).2)}
    {w : ℕ} (hw : forbiddenVector (numericalSemigroupPartition S hS).2 r = (w : ℕ∞)) :
    w ∈ S := by
  let p := (numericalSemigroupPartition S hS).2
  have hm_pos : 0 < distinctMex p := r.pos
  have hm_miss : distinctMex p ∈ missingParts p :=
    distinctMex_mem_missingParts (distinctMex_pos_iff.mp hm_pos)
  have hm_S : distinctMex p ∈ S := by
    change distinctMex p ∈ (S : Set ℕ)
    rw [← partitionNumericalSet_numericalSemigroupPartition S hS, mem_partitionNumericalSet_iff]
    exact (mem_missingParts_iff.mp hm_miss).2
  have hmus : ∀ μ ∈ sortedNonMexMissingParts p, μ ∈ S := by
    intro μ hμ
    have hmiss : μ ∈ missingParts p := (mem_sortedNonMexMissingParts_iff.mp hμ).1
    change μ ∈ (S : Set ℕ)
    rw [← partitionNumericalSet_numericalSemigroupPartition S hS, mem_partitionNumericalSet_iff]
    exact (mem_missingParts_iff.mp hmiss).2
  rw [forbiddenVector_def] at hw
  exact allFiniteIn_forbiddenVectorOfList hm_S hmus r w hw

/-- Whenever `0 < distinctMex (numericalSemigroupPartition S hS).2`, the multiplicity of `S`
equals `distinctMex`. -/
theorem numericalMultiplicity_numericalSemigroupPartition_eq_distinctMex {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup)
    (hm : 0 < distinctMex (numericalSemigroupPartition S hS).2) :
    S.numericalMultiplicity = distinctMex (numericalSemigroupPartition S hS).2 :=
  numericalMultiplicity_eq_distinctMex hS (distinctMex_pos_iff.mp hm)

/-- True general relation between the Apéry set `Ap(S, M(S))` and `forbiddenVector`: for every
nonzero residue `r`, `w_r = min {s ∈ S | s ≡ r (mod M(S))}` belongs to `S.aperySet M(S)` and
satisfies `(w_r : ℕ∞) ≤ forbiddenVector p r`. -/
theorem aperySet_le_forbiddenVector {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {r : Fin (distinctMex (numericalSemigroupPartition S hS).2)} (hr : r.1 ≠ 0) :
    sInf {s ∈ S | s ≡ r.1 [MOD distinctMex (numericalSemigroupPartition S hS).2]} ∈
        S.aperySet S.numericalMultiplicity ∧
      ((sInf {s ∈ S | s ≡ r.1 [MOD distinctMex (numericalSemigroupPartition S hS).2]} : ℕ) :
          ℕ∞) ≤
        forbiddenVector (numericalSemigroupPartition S hS).2 r := by
  have hm_pos : 0 < distinctMex (numericalSemigroupPartition S hS).2 := r.pos
  have hmult : S.numericalMultiplicity = distinctMex (numericalSemigroupPartition S hS).2 :=
    numericalMultiplicity_numericalSemigroupPartition_eq_distinctMex hS hm_pos
  have hm_mem : distinctMex (numericalSemigroupPartition S hS).2 ∈ S :=
    hmult ▸ AddSubmonoid.numericalMultiplicity_mem hS
  refine ⟨?_, ?_⟩
  · rw [hmult, aperySet_eq_insert_zero_sInf hS hm_mem hm_pos]
    exact Set.mem_insert_of_mem 0 ⟨r.1, ⟨Nat.pos_of_ne_zero hr, r.2⟩, rfl⟩
  · rcases eq_or_ne (forbiddenVector (numericalSemigroupPartition S hS).2 r) ⊤ with htop | hne
    · rw [htop]; exact le_top
    · lift forbiddenVector (numericalSemigroupPartition S hS).2 r to ℕ using hne with w hw
      have hw_mem : w ∈ S := forbiddenVector_mem_of_isNumericalSemigroup hS hw.symm
      have hw_mod : w % distinctMex (numericalSemigroupPartition S hS).2 = r.1 :=
        (forbiddenVector_mod_and_gt hw.symm).1
      have hw_modEq : w ≡ r.1 [MOD distinctMex (numericalSemigroupPartition S hS).2] := by
        rw [Nat.ModEq, hw_mod, Nat.mod_eq_of_lt r.2]
      exact ENat.natCast_le_natCast.mpr (Nat.sInf_le ⟨hw_mem, hw_modEq⟩)

/-- For any finite entry `w` at index `0` of `forbiddenVector` of a numerical semigroup,
`w = k * distinctMex p` for some `k > 1`. -/
theorem forbiddenVector_zero_eq_mul {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    (hm : 0 < distinctMex (numericalSemigroupPartition S hS).2) {w : ℕ}
    (hw : forbiddenVector (numericalSemigroupPartition S hS).2 ⟨0, hm⟩ = (w : ℕ∞)) :
    ∃ k > 1, w = k * distinctMex (numericalSemigroupPartition S hS).2 := by
  obtain ⟨hmod, hgt⟩ := forbiddenVector_mod_and_gt hw
  obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hmod
  have hk_gt : 1 < k := by
    by_contra! hle
    have hmul := Nat.mul_le_mul_left (distinctMex (numericalSemigroupPartition S hS).2) hle
    omega
  exact ⟨k, hk_gt, by rw [hk, mul_comm]⟩

private lemma mem_toFinset_parts_numericalSemigroupPartition {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) {x : ℕ} :
    x ∈ (numericalSemigroupPartition S hS).2.parts.toFinset ↔ x ∉ S := by
  rw [Multiset.mem_toFinset, numericalSemigroupPartition_def, parts_partitionOfNumericalSet,
    Finset.mem_val, mem_numericalSetGapsFinset_iff, SetLike.mem_coe]

/-- The concrete numerical semigroup `S = ⟨4, 7, 10⟩ = {0, 4, 7, 8, 10, 11, 12} ∪ [14, ∞)`. -/
def exampleSemigroup558 : AddSubmonoid ℕ :=
  AddSubmonoid.closure ({4, 7, 10} : Set ℕ)

theorem exampleSemigroup558_def :
    exampleSemigroup558 = AddSubmonoid.closure ({4, 7, 10} : Set ℕ) := by
  rfl

theorem mem_exampleSemigroup558_iff (n : ℕ) :
    n ∈ exampleSemigroup558 ↔ n ∈ ({0, 4, 7, 8, 10, 11, 12} : Set ℕ) ∨ 14 ≤ n := by
  have h4 : 4 ∈ exampleSemigroup558 := AddSubmonoid.subset_closure (by simp)
  have h7 : 7 ∈ exampleSemigroup558 := AddSubmonoid.subset_closure (by simp)
  have h10 : 10 ∈ exampleSemigroup558 := AddSubmonoid.subset_closure (by simp)
  have h8 := exampleSemigroup558.add_mem h4 h4
  have h11 := exampleSemigroup558.add_mem h4 h7
  have h12 := exampleSemigroup558.add_mem h4 h8
  have h14 := exampleSemigroup558.add_mem h4 h10
  have h15 := exampleSemigroup558.add_mem h4 h11
  have h16 := exampleSemigroup558.add_mem h4 h12
  have h17 := exampleSemigroup558.add_mem h7 h10
  constructor
  · refine AddSubmonoid.closure_induction ?_ (Or.inl (by simp)) ?_
    · rintro x (rfl | rfl | rfl) <;> simp
    · rintro a b _ _ ha hb
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb ⊢; omega
  · rintro (hsmall | hge)
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hsmall
      rcases hsmall with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        [exact exampleSemigroup558.zero_mem; exact h4; exact h7; exact h8;
          exact h10; exact h11; exact h12]
    · induction n using Nat.strong_induction_on with
      | ind m ih =>
        by_cases hm18 : m < 18
        · interval_cases m <;> [exact h14; exact h15; exact h16; exact h17]
        · simpa [Nat.sub_add_cancel (by omega : 4 ≤ m)] using
            exampleSemigroup558.add_mem (ih (m - 4) (by omega) (by omega)) h4

theorem isNumericalSemigroup_exampleSemigroup558 : exampleSemigroup558.IsNumericalSemigroup := by
  rw [AddSubmonoid.isNumericalSemigroup_iff_exists_bound]
  exact ⟨14, fun n hn ↦ (mem_exampleSemigroup558_iff n).mpr (Or.inr hn)⟩

theorem numericalGaps_exampleSemigroup558 :
    exampleSemigroup558.numericalGaps = {1, 2, 3, 5, 6, 9, 13} := by
  ext n
  simp only [AddSubmonoid.mem_numericalGaps, mem_exampleSemigroup558_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  omega

theorem numericalGenus_exampleSemigroup558 : exampleSemigroup558.numericalGenus = 7 := by
  rw [AddSubmonoid.numericalGenus_def, numericalGaps_exampleSemigroup558]
  have hcoe : ({1, 2, 3, 5, 6, 9, 13} : Set ℕ) =
      (({1, 2, 3, 5, 6, 9, 13} : Finset ℕ) : Set ℕ) := by simp
  rw [hcoe, Set.ncard_coe_finset]; decide

theorem numericalFrobenius_exampleSemigroup558 : exampleSemigroup558.numericalFrobenius = 13 := by
  rw [show (13 : ℤ) = ((13 : ℕ) : ℤ) by rfl, AddSubmonoid.numericalFrobenius_eq_natCast_iff]
  refine ⟨?_, fun k hk ↦ (mem_exampleSemigroup558_iff k).mpr (Or.inr (by omega))⟩
  rw [mem_exampleSemigroup558_iff]; simp

theorem numericalMultiplicity_exampleSemigroup558 :
    exampleSemigroup558.numericalMultiplicity = 4 := by
  apply le_antisymm
  · exact AddSubmonoid.numericalMultiplicity_le
      ((mem_exampleSemigroup558_iff 4).mpr (Or.inl (by simp))) (by decide)
  · have hmem := (mem_exampleSemigroup558_iff _).mp
      (AddSubmonoid.numericalMultiplicity_mem isNumericalSemigroup_exampleSemigroup558)
    have hpos := AddSubmonoid.numericalMultiplicity_pos isNumericalSemigroup_exampleSemigroup558
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem; omega

theorem toFinset_parts_exampleSemigroup558 :
    (numericalSemigroupPartition exampleSemigroup558
      isNumericalSemigroup_exampleSemigroup558).2.parts.toFinset = {1, 2, 3, 5, 6, 9, 13} := by
  ext x
  rw [mem_toFinset_parts_numericalSemigroupPartition, mem_exampleSemigroup558_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton]
  omega

theorem missingParts_exampleSemigroup558 :
    missingParts (numericalSemigroupPartition exampleSemigroup558
      isNumericalSemigroup_exampleSemigroup558).2 = {4, 7, 8, 10, 11, 12} := by
  have hlp : (numericalSemigroupPartition exampleSemigroup558
      isNumericalSemigroup_exampleSemigroup558).2.largestPart = 13 := by
    rw [Nat.Partition.largestPart_def, toFinset_parts_exampleSemigroup558]; decide
  ext x
  rw [mem_missingParts_iff, hlp, ← Multiset.mem_toFinset, toFinset_parts_exampleSemigroup558]
  rcases le_or_gt x 13 with hle | hgt
  · revert hle; revert x; decide
  · simp only [Finset.mem_insert, Finset.mem_singleton]; omega

theorem distinctMex_exampleSemigroup558 :
    distinctMex (numericalSemigroupPartition exampleSemigroup558
      isNumericalSemigroup_exampleSemigroup558).2 = 4 := by
  rw [distinctMex_eq_iff_of_pos (by decide), missingParts_exampleSemigroup558]; decide

theorem aperySet_exampleSemigroup558_four :
    exampleSemigroup558.aperySet 4 = {0, 17, 10, 7} := by
  ext x
  rw [AddSubmonoid.mem_aperySet_iff_lt_or_sub, mem_exampleSemigroup558_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, mem_exampleSemigroup558_iff]
  omega

theorem list_ofFn_forbiddenVector_exampleSemigroup558 :
    List.ofFn (forbiddenVector (numericalSemigroupPartition exampleSemigroup558
      isNumericalSemigroup_exampleSemigroup558).2) = [8, 17, 10, 7] := by
  have hlist := list_ofFn_forbiddenVector_eq distinctMex_exampleSemigroup558
    (mus := [7, 8, 10, 11, 12]) (by decide) (by decide) fun x ↦ by
      rw [missingParts_exampleSemigroup558, distinctMex_exampleSemigroup558]
      simp only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert,
        Finset.mem_singleton]
      omega
  have heval : evalVectorOfList 4 [7, 8, 10, 11, 12] =
      [some 8, some 17, some 10, some 7] := by decide
  rw [hlist, heval]; rfl

theorem forbiddenVector_exampleSemigroup558 :
    forbiddenVector (numericalSemigroupPartition exampleSemigroup558
      isNumericalSemigroup_exampleSemigroup558).2 ∘
        Fin.cast distinctMex_exampleSemigroup558.symm =
      ![8, 17, 10, 7] :=
  forbiddenVector_comp_cast_eq_of_list_ofFn distinctMex_exampleSemigroup558 ![8, 17, 10, 7]
    (list_ofFn_forbiddenVector_exampleSemigroup558.trans (by simp [List.ofFn_succ]))

theorem toFinset_parts_exampleSemigroup390 :
    (numericalSemigroupPartition exampleSemigroup390
      isNumericalSemigroup_exampleSemigroup390).2.parts.toFinset = {1, 2, 4, 5, 7, 10, 13} := by
  ext x
  rw [mem_toFinset_parts_numericalSemigroupPartition, mem_exampleSemigroup390_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton]
  omega

theorem missingParts_exampleSemigroup390 :
    missingParts (numericalSemigroupPartition exampleSemigroup390
      isNumericalSemigroup_exampleSemigroup390).2 = {3, 6, 8, 9, 11, 12} := by
  have hlp : (numericalSemigroupPartition exampleSemigroup390
      isNumericalSemigroup_exampleSemigroup390).2.largestPart = 13 := by
    rw [Nat.Partition.largestPart_def, toFinset_parts_exampleSemigroup390]; decide
  ext x
  rw [mem_missingParts_iff, hlp, ← Multiset.mem_toFinset, toFinset_parts_exampleSemigroup390]
  rcases le_or_gt x 13 with hle | hgt
  · revert hle; revert x; decide
  · simp only [Finset.mem_insert, Finset.mem_singleton]; omega

theorem distinctMex_exampleSemigroup390 :
    distinctMex (numericalSemigroupPartition exampleSemigroup390
      isNumericalSemigroup_exampleSemigroup390).2 = 3 := by
  rw [distinctMex_eq_iff_of_pos (by decide), missingParts_exampleSemigroup390]; decide

theorem list_ofFn_forbiddenVector_exampleSemigroup390 :
    List.ofFn (forbiddenVector (numericalSemigroupPartition exampleSemigroup390
      isNumericalSemigroup_exampleSemigroup390).2) = [6, 19, 8] := by
  have hlist := list_ofFn_forbiddenVector_eq distinctMex_exampleSemigroup390
    (mus := [6, 8, 9, 11, 12]) (by decide) (by decide) fun x ↦ by
      rw [missingParts_exampleSemigroup390, distinctMex_exampleSemigroup390]
      simp only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert,
        Finset.mem_singleton]
      omega
  have heval : evalVectorOfList 3 [6, 8, 9, 11, 12] = [some 6, some 19, some 8] := by decide
  rw [hlist, heval]; rfl

/-- Counterexample comparing Apéry and forbidden-vector coordinates: for `S = ⟨3, 8⟩`
(`λ = (1, 2, 4, 5, 7, 10, 13)`), `Ap(S, 3) = {0, 16, 8}` whereas `p_λ = (6, 19, 8)`, so
coordinate `1` is `19 ≠ 16`. -/
theorem counterexample_apery_vs_forbidden_390 :
    let p := (numericalSemigroupPartition exampleSemigroup390
      isNumericalSemigroup_exampleSemigroup390).2
    exampleSemigroup390.aperySet 3 = {0, 16, 8} ∧
      forbiddenVector p ∘ Fin.cast distinctMex_exampleSemigroup390.symm = ![6, 19, 8] ∧
      19 ∉ exampleSemigroup390.aperySet 3 ∧
      (16 : ℕ∞) < forbiddenVector p ⟨1, by rw [distinctMex_exampleSemigroup390]; decide⟩ := by
  have hcast := forbiddenVector_comp_cast_eq_of_list_ofFn distinctMex_exampleSemigroup390
    ![6, 19, 8] (list_ofFn_forbiddenVector_exampleSemigroup390.trans (by simp [List.ofFn_succ]))
  refine ⟨aperySet_exampleSemigroup390_three, hcast, ?_, ?_⟩
  · rw [aperySet_exampleSemigroup390_three]; decide
  · have h1 := congrFun hcast 1
    dsimp only [Function.comp_apply, Fin.cast_mk] at h1
    change forbiddenVector _ ⟨1, _⟩ = (19 : ℕ∞) at h1
    rw [h1]
    exact ENat.natCast_lt_natCast.mpr (by decide)

/-- Concrete numerical semigroup `⟨4, 5, 6⟩ = {0, 4, 5, 6} ∪ [8, ∞)` (`λ = (1, 2, 3, 7)`). -/
def exampleSemigroup456 : AddSubmonoid ℕ :=
  AddSubmonoid.closure ({4, 5, 6} : Set ℕ)

theorem exampleSemigroup456_def :
    exampleSemigroup456 = AddSubmonoid.closure ({4, 5, 6} : Set ℕ) := by
  rfl

theorem mem_exampleSemigroup456_iff (n : ℕ) :
    n ∈ exampleSemigroup456 ↔ n ∈ ({0, 4, 5, 6} : Set ℕ) ∨ 8 ≤ n := by
  have h4 : 4 ∈ exampleSemigroup456 := AddSubmonoid.subset_closure (by simp)
  have h5 : 5 ∈ exampleSemigroup456 := AddSubmonoid.subset_closure (by simp)
  have h6 : 6 ∈ exampleSemigroup456 := AddSubmonoid.subset_closure (by simp)
  have h8 := exampleSemigroup456.add_mem h4 h4
  have h9 := exampleSemigroup456.add_mem h4 h5
  have h10 := exampleSemigroup456.add_mem h4 h6
  have h11 := exampleSemigroup456.add_mem h5 h6
  constructor
  · refine AddSubmonoid.closure_induction ?_ (Or.inl (by simp)) ?_
    · rintro x (rfl | rfl | rfl) <;> simp
    · rintro a b _ _ ha hb
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb ⊢; omega
  · rintro (hsmall | hge)
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hsmall
      rcases hsmall with rfl | rfl | rfl | rfl <;>
        [exact exampleSemigroup456.zero_mem; exact h4; exact h5; exact h6]
    · induction n using Nat.strong_induction_on with
      | ind m ih =>
        by_cases hm12 : m < 12
        · interval_cases m <;> [exact h8; exact h9; exact h10; exact h11]
        · simpa [Nat.sub_add_cancel (by omega : 4 ≤ m)] using
            exampleSemigroup456.add_mem (ih (m - 4) (by omega) (by omega)) h4

theorem isNumericalSemigroup_exampleSemigroup456 : exampleSemigroup456.IsNumericalSemigroup := by
  rw [AddSubmonoid.isNumericalSemigroup_iff_exists_bound]
  exact ⟨8, fun n hn ↦ (mem_exampleSemigroup456_iff n).mpr (Or.inr hn)⟩

/-- Counterexample showing `(p_λ)_0 ≠ 2 * mex(λ)` even when `λ ∈ \bar{U}(λ_t)` has prime `λ_t`:
for `S = ⟨4, 5, 6⟩`, `λ = (1, 2, 3, 7)` has prime `λ_t = 7`, `#M_λ = 3 = ⌊7/2⌋`, `distinctMex = 4`,
and `forbiddenVector p = ![16, 5, 6, 11]`, so coordinate `0` is `16 ≠ 8 = 2 * 4`. -/
theorem counterexample_forbidden0_not_two_mul :
    let p := (numericalSemigroupPartition exampleSemigroup456
      isNumericalSemigroup_exampleSemigroup456).2
    ∃ hm : distinctMex p = 4,
      p.parts.toFinset = {1, 2, 3, 7} ∧
      missingParts p = {4, 5, 6} ∧
      (missingParts p).card = p.largestPart / 2 ∧
      Nat.Prime p.largestPart ∧
      forbiddenVector p ∘ Fin.cast hm.symm = ![16, 5, 6, 11] ∧
      forbiddenVector p ⟨0, hm ▸ (by decide : 0 < 4)⟩ = 16 ∧
      (16 : ℕ∞) ≠ ↑(2 * distinctMex p) := by
  have hparts : (numericalSemigroupPartition exampleSemigroup456
      isNumericalSemigroup_exampleSemigroup456).2.parts.toFinset = {1, 2, 3, 7} := by
    ext x
    rw [mem_toFinset_parts_numericalSemigroupPartition, mem_exampleSemigroup456_iff]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton]
    omega
  have hlp : (numericalSemigroupPartition exampleSemigroup456
      isNumericalSemigroup_exampleSemigroup456).2.largestPart = 7 := by
    rw [Nat.Partition.largestPart_def, hparts]; decide
  have hmiss : missingParts (numericalSemigroupPartition exampleSemigroup456
      isNumericalSemigroup_exampleSemigroup456).2 = {4, 5, 6} := by
    ext x
    rw [mem_missingParts_iff, hlp, ← Multiset.mem_toFinset, hparts]
    rcases le_or_gt x 7 with hle | hgt
    · revert hle; revert x; decide
    · simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have hm : distinctMex (numericalSemigroupPartition exampleSemigroup456
      isNumericalSemigroup_exampleSemigroup456).2 = 4 := by
    rw [distinctMex_eq_iff_of_pos (by decide), hmiss]; decide
  have hlist : List.ofFn (forbiddenVector (numericalSemigroupPartition exampleSemigroup456
      isNumericalSemigroup_exampleSemigroup456).2) = [16, 5, 6, 11] := by
    have h1 := list_ofFn_forbiddenVector_eq hm (mus := [5, 6]) (by decide) (by decide) fun x ↦ by
      rw [hmiss, hm]
      simp only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert,
        Finset.mem_singleton]
      omega
    have heval : evalVectorOfList 4 [5, 6] = [some 16, some 5, some 6, some 11] := by decide
    rw [h1, heval]; rfl
  have hcast := forbiddenVector_comp_cast_eq_of_list_ofFn hm ![16, 5, 6, 11]
    (hlist.trans (by simp [List.ofFn_succ]))
  have h0 := congrFun hcast 0
  dsimp only [Function.comp_apply, Fin.cast_mk] at h0
  refine ⟨hm, hparts, hmiss, ?_, ?_, hcast, h0, ?_⟩
  · rw [hmiss, hlp]; decide
  · rw [hlp]; decide
  · rw [hm]; exact mt ENat.natCast_inj.mp (by decide)

/-- Concrete numerical semigroup `⟨2, 5⟩ = {0, 2} ∪ [4, ∞)` (`λ = (1, 3)`). -/
def exampleSemigroup25 : AddSubmonoid ℕ :=
  AddSubmonoid.closure ({2, 5} : Set ℕ)

theorem exampleSemigroup25_def :
    exampleSemigroup25 = AddSubmonoid.closure ({2, 5} : Set ℕ) := by
  rfl

theorem mem_exampleSemigroup25_iff (n : ℕ) :
    n ∈ exampleSemigroup25 ↔ n ∈ ({0, 2} : Set ℕ) ∨ 4 ≤ n := by
  have h2 : 2 ∈ exampleSemigroup25 := AddSubmonoid.subset_closure (by simp)
  have h5 : 5 ∈ exampleSemigroup25 := AddSubmonoid.subset_closure (by simp)
  have h4 := exampleSemigroup25.add_mem h2 h2
  constructor
  · refine AddSubmonoid.closure_induction ?_ (Or.inl (by simp)) ?_
    · rintro x (rfl | rfl) <;> simp
    · rintro a b _ _ ha hb
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb ⊢; omega
  · rintro (hsmall | hge)
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hsmall
      rcases hsmall with rfl | rfl <;> [exact exampleSemigroup25.zero_mem; exact h2]
    · induction n using Nat.strong_induction_on with
      | ind m ih =>
        by_cases hm6 : m < 6
        · interval_cases m <;> [exact h4; exact h5]
        · simpa [Nat.sub_add_cancel (by omega : 2 ≤ m)] using
            exampleSemigroup25.add_mem (ih (m - 2) (by omega) (by omega)) h2

theorem isNumericalSemigroup_exampleSemigroup25 : exampleSemigroup25.IsNumericalSemigroup := by
  rw [AddSubmonoid.isNumericalSemigroup_iff_exists_bound]
  exact ⟨4, fun n hn ↦ (mem_exampleSemigroup25_iff n).mpr (Or.inr hn)⟩

/-- Counterexample showing `forbiddenVector` may remain infinite (`⊤`) on a numerical semigroup:
for `S = ⟨2, 5⟩` (`λ = (1, 3)`), `distinctMex = 2`, `Ap(S, 2) = {0, 5}`, and
`forbiddenVector p = ![⊤, ⊤]`. -/
theorem counterexample_forbidden_top :
    let p := (numericalSemigroupPartition exampleSemigroup25
      isNumericalSemigroup_exampleSemigroup25).2
    ∃ hm : distinctMex p = 2,
      exampleSemigroup25.aperySet 2 = {0, 5} ∧
      forbiddenVector p ∘ Fin.cast hm.symm = ![⊤, ⊤] ∧
      forbiddenVector p ⟨0, hm ▸ (by decide : 0 < 2)⟩ = ⊤ ∧
      forbiddenVector p ⟨1, hm ▸ (by decide : 1 < 2)⟩ = ⊤ := by
  have hparts : (numericalSemigroupPartition exampleSemigroup25
      isNumericalSemigroup_exampleSemigroup25).2.parts.toFinset = {1, 3} := by
    ext x
    rw [mem_toFinset_parts_numericalSemigroupPartition, mem_exampleSemigroup25_iff]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton]
    omega
  have hlp : (numericalSemigroupPartition exampleSemigroup25
      isNumericalSemigroup_exampleSemigroup25).2.largestPart = 3 := by
    rw [Nat.Partition.largestPart_def, hparts]; decide
  have hmiss : missingParts (numericalSemigroupPartition exampleSemigroup25
      isNumericalSemigroup_exampleSemigroup25).2 = {2} := by
    ext x
    rw [mem_missingParts_iff, hlp, ← Multiset.mem_toFinset, hparts]
    rcases le_or_gt x 3 with hle | hgt
    · revert hle; revert x; decide
    · simp only [Finset.mem_singleton]; omega
  have hm : distinctMex (numericalSemigroupPartition exampleSemigroup25
      isNumericalSemigroup_exampleSemigroup25).2 = 2 := by
    rw [distinctMex_eq_iff_of_pos (by decide), hmiss]; decide
  have hlist : List.ofFn (forbiddenVector (numericalSemigroupPartition exampleSemigroup25
      isNumericalSemigroup_exampleSemigroup25).2) = [⊤, ⊤] := by
    have h1 := list_ofFn_forbiddenVector_eq hm (mus := []) (by decide) (by decide) fun x ↦ by
      rw [hmiss, hm]; simp
    have heval : evalVectorOfList 2 [] = [none, none] := rfl
    rw [h1, heval]; rfl
  have hcast := forbiddenVector_comp_cast_eq_of_list_ofFn hm ![⊤, ⊤]
    (hlist.trans (by simp [List.ofFn_succ]))
  have hap : exampleSemigroup25.aperySet 2 = {0, 5} := by
    rw [exampleSemigroup25_def, AddSubmonoid.aperySet_closure_pair (by decide : (2 : ℕ).Coprime 5)]
    ext x
    simp only [Set.mem_image, Set.mem_Iio, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨k, hk, rfl⟩; interval_cases k <;> simp
    · rintro (rfl | rfl)
      · exact ⟨0, by decide, by simp⟩
      · exact ⟨1, by decide, by simp⟩
  have h0 := congrFun hcast 0
  have h1 := congrFun hcast 1
  dsimp only [Function.comp_apply, Fin.cast_mk] at h0 h1
  exact ⟨hm, hap, hcast, h0, h1⟩

end AperyAndForbiddenVector

section PartitionDiagramAndHookset

/-- Cardinality of `p.parts.toFinset` equals `p.parts.card` for any partition into distinct parts.
-/
theorem card_toFinset_parts_of_mem_distincts {N : ℕ} {p : N.Partition}
    (hp : p ∈ Nat.Partition.distincts N) :
    p.parts.toFinset.card = p.parts.card := by
  rw [← Nat.Partition.numDistinctParts_def,
    Nat.Partition.numDistinctParts_eq_card_parts_of_mem_distincts hp]

/-- Order isomorphism enumerating the distinct parts of `p` in strictly increasing order
`λ_1 < ... < λ_t`. -/
noncomputable def sortedParts {N : ℕ} {p : N.Partition} (hp : p ∈ Nat.Partition.distincts N) :
    Fin p.parts.card ≃o p.parts.toFinset :=
  p.parts.toFinset.orderIsoOfFin (card_toFinset_parts_of_mem_distincts hp)

@[simp]
theorem coe_sortedParts_apply {N : ℕ} {p : N.Partition} (hp : p ∈ Nat.Partition.distincts N)
    (i : Fin p.parts.card) :
    (sortedParts hp i : ℕ) =
      p.parts.toFinset.orderEmbOfFin (card_toFinset_parts_of_mem_distincts hp) i := by
  rfl

private lemma orderEmbOfFin_apply_congr {B₁ B₂ : Finset ℕ} (hB : B₁ = B₂) {m₁ m₂ : ℕ}
    (h₁ : B₁.card = m₁) (h₂ : B₂.card = m₂) (x : Fin m₁) (y : Fin m₂) (hxy : x.1 = y.1) :
    B₁.orderEmbOfFin h₁ x = B₂.orderEmbOfFin h₂ y := by
  subst hB; subst h₁; subst h₂; congr 1; exact Fin.ext hxy

/-- For `p ∈ Nat.Partition.distincts N`, the first-column hook length of `Y_{S_λ}` in row
`p.parts.card - 1 - i` equals the `i`-th smallest part of `p`. -/
theorem hookLength_firstCol_partitionDiagram {N : ℕ} {p : N.Partition}
    (hp : p ∈ Nat.Partition.distincts N) (i : Fin p.parts.card) :
    (numericalSetDiagram (isNumericalSet_partitionNumericalSet p)).hookLength
        (p.parts.card - 1 - i.1, 0) =
      (sortedParts hp i : ℕ) := by
  have hG : numericalSetGenus (partitionNumericalSet p) = p.parts.card :=
    numericalSetGenus_partitionNumericalSet hp
  let i' : Fin (numericalSetGenus (partitionNumericalSet p)) := ⟨i.1, i.2.trans_eq hG.symm⟩
  have h1 := hookLength_firstCol_numericalSetDiagram (isNumericalSet_partitionNumericalSet p) i'
  have hidx : p.parts.card - 1 - i.1 =
      numericalSetGenus (partitionNumericalSet p) - 1 - i'.1 := by
    change p.parts.card - 1 - i.1 = numericalSetGenus (partitionNumericalSet p) - 1 - i.1
    rw [hG]
  rw [hidx, h1, coe_sortedGaps_apply, coe_sortedParts_apply]
  exact orderEmbOfFin_apply_congr (numericalSetGapsFinset_partitionNumericalSet p)
    (card_numericalSetGapsFinset _) (card_toFinset_parts_of_mem_distincts hp) _ _ rfl

/-- For `N > 0`, `smallElementsFinset (isNumericalSet_partitionNumericalSet p)` equals
`insert 0 (missingParts p)`. -/
theorem smallElementsFinset_partitionNumericalSet {N : ℕ} (hN : 0 < N) (p : N.Partition) :
    smallElementsFinset (isNumericalSet_partitionNumericalSet p) = insert 0 (missingParts p) := by
  ext k
  rw [mem_smallElementsFinset_iff, Finset.mem_insert, mem_missingParts_iff,
    mem_partitionNumericalSet_iff, numericalSetFrobenius_partitionNumericalSet hN p,
    Int.toNat_natCast]
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · exact ⟨fun _ ↦ Or.inl rfl,
      fun _ ↦ ⟨Nat.Partition.largestPart_pos hN p, fun h0 ↦ absurd (p.parts_pos h0) (by omega)⟩⟩
  · constructor
    · rintro ⟨hk_lt, hk_not⟩; exact Or.inr ⟨⟨hkpos, hk_lt.le⟩, hk_not⟩
    · rintro (rfl | ⟨⟨_, hk_le⟩, hk_not⟩)
      · omega
      · have hlp_mem : p.largestPart ∈ p.parts := Nat.Partition.largestPart_mem_parts hN p
        exact ⟨lt_of_le_of_ne hk_le (fun hEq ↦ hk_not (hEq ▸ hlp_mem)), hk_not⟩

private lemma orderEmbOfFin_insert_zero {B : Finset ℕ} (hpos : ∀ x ∈ B, 0 < x)
    {m : ℕ} (hm : (insert 0 B).card = m) (j : Fin m) (hj : 1 ≤ j.1) :
    (insert 0 B).orderEmbOfFin hm j = B.orderEmbOfFin rfl ⟨j.1 - 1, by
      have h0 : 0 ∉ B := fun h ↦ absurd (hpos 0 h) (Nat.lt_irrefl 0)
      have hcard : (insert 0 B).card = B.card + 1 := Finset.card_insert_of_notMem h0
      omega⟩ := by
  have h0 : 0 ∉ B := fun h ↦ absurd (hpos 0 h) (Nat.lt_irrefl 0)
  have hcard : (insert 0 B).card = B.card + 1 := Finset.card_insert_of_notMem h0
  let f : Fin m → ℕ := fun i ↦ if hi : i.1 = 0 then 0 else
    B.orderEmbOfFin rfl ⟨i.1 - 1, by omega⟩
  have hf_eq : ⇑((insert 0 B).orderEmbOfFin hm) = f := by
    symm
    refine Finset.orderEmbOfFin_unique hm (fun i ↦ ?_) (fun a b hab ↦ ?_)
    · dsimp only [f]
      split_ifs
      · exact Finset.mem_insert_self 0 B
      · exact Finset.mem_insert_of_mem (B.orderEmbOfFin_mem rfl _)
    · dsimp only [f]
      split_ifs with ha hb hb
      · omega
      · exact hpos _ (B.orderEmbOfFin_mem rfl _)
      · omega
      · exact (B.orderEmbOfFin rfl).strictMono (Fin.lt_def.mpr (by
          dsimp only; have := Fin.lt_def.mp hab; omega))
  have hfj := congr_fun hf_eq j
  dsimp only [f] at hfj
  split_ifs at hfj with hj0
  · omega
  · exact hfj

/-- For `1 ≤ j ≤ (missingParts p).card` (covering both `2 ≤ i ≤ #M_λ` and `i = #M_λ + 1`),
the top-row hook length at `(0, j)` of `Y_{S_λ}` equals `p.largestPart - μ_j`, where
`μ_j = (missingParts p).orderEmbOfFin rfl ⟨j - 1, _⟩`. -/
theorem hookLength_topRow_partitionDiagram {N : ℕ} (p : N.Partition) {j : ℕ}
    (hj1 : 1 ≤ j) (hj2 : j ≤ (missingParts p).card) :
    (numericalSetDiagram (isNumericalSet_partitionNumericalSet p)).hookLength (0, j) =
      p.largestPart - (missingParts p).orderEmbOfFin rfl ⟨j - 1, by omega⟩ := by
  have hne : (missingParts p).Nonempty := Finset.card_pos.mp (by omega)
  have hN : 0 < N := by
    by_contra! h0
    have hN0 : N = 0 := by omega
    subst hN0
    rcases hne with ⟨x, hx⟩
    have h1 := (mem_missingParts_iff.mp hx).1.1
    have h2 := (mem_missingParts_iff.mp hx).1.2
    rw [Nat.Partition.largestPart_zero] at h2; omega
  have hsmall := smallElementsFinset_partitionNumericalSet hN p
  have h0not : 0 ∉ missingParts p := fun h ↦ absurd (pos_of_mem_missingParts h) (Nat.lt_irrefl 0)
  have hcard : (insert 0 (missingParts p)).card =
      (smallElementsFinset (isNumericalSet_partitionNumericalSet p)).card := by rw [hsmall]
  have hcard' : (smallElementsFinset (isNumericalSet_partitionNumericalSet p)).card =
      (missingParts p).card + 1 := by
    rw [hsmall, Finset.card_insert_of_notMem h0not]
  let j' : Fin (smallElementsFinset (isNumericalSet_partitionNumericalSet p)).card :=
    ⟨j, by omega⟩
  have htop := hookLength_topRow_numericalSetDiagram (isNumericalSet_partitionNumericalSet p) j'
  have hF : (numericalSetFrobenius (partitionNumericalSet p)).toNat = p.largestPart := by
    rw [numericalSetFrobenius_partitionNumericalSet hN p, Int.toNat_natCast]
  have hsj : (sortedSmallElements (isNumericalSet_partitionNumericalSet p) j' : ℕ) =
      (missingParts p).orderEmbOfFin rfl ⟨j - 1, by omega⟩ := by
    rw [coe_sortedSmallElements_apply,
      orderEmbOfFin_apply_congr hsmall rfl hcard j' j' rfl]
    exact orderEmbOfFin_insert_zero (fun _ hx ↦ pos_of_mem_missingParts hx) hcard j' hj1
  change (numericalSetDiagram (isNumericalSet_partitionNumericalSet p)).hookLength (0, j'.1) = _
  rw [htop, hF, hsj]

/-- For a partition `p` into distinct parts with Keith–Nath diagram `Y = Y_{S_λ}`, `p` is
unrefinable if and only if for every cell `c ∈ Y`, either `Y.hookLength c ∈ Y.betaSet` or
`Y.hookLength (c.1, 0) = 2 * Y.hookLength c`. -/
theorem isUnrefinable_iff_hookLength_partitionDiagram {N : ℕ} {p : N.Partition}
    (hp : p ∈ Nat.Partition.distincts N) :
    IsUnrefinable p ↔
      ∀ c ∈ numericalSetDiagram (isNumericalSet_partitionNumericalSet p),
        (numericalSetDiagram (isNumericalSet_partitionNumericalSet p)).hookLength c ∈
            (numericalSetDiagram (isNumericalSet_partitionNumericalSet p)).betaSet ∨
          (numericalSetDiagram (isNumericalSet_partitionNumericalSet p)).hookLength (c.1, 0) =
            2 * (numericalSetDiagram
              (isNumericalSet_partitionNumericalSet p)).hookLength c := by
  set hS := isNumericalSet_partitionNumericalSet p
  set Y := numericalSetDiagram hS
  have hbeta : Y.betaSet = p.parts.toFinset := by
    rw [betaSet_numericalSetDiagram hS, numericalSetGapsFinset_partitionNumericalSet]
  rw [isUnrefinable_iff_forall_pair_missingParts, and_iff_right hp]
  constructor
  · intro hpair ⟨r, j⟩ hc
    rcases (mem_numericalSetDiagram_iff hS).mp hc with ⟨hj, hr, hslt⟩
    have hcell := hookLength_numericalSetDiagram hS r ⟨j, hj⟩ hc
    set a := (sortedSmallElements hS ⟨j, hj⟩ : ℕ)
    set b := Y.hookLength (r, j)
    set z := Y.hookLength (r, 0)
    have hsum : a + b = z := by omega
    have hbpos : 0 < b := YoungDiagram.hookLength_pos Y (r, j)
    have ha_mem : a ∈ partitionNumericalSet p :=
      ((mem_smallElementsFinset_iff hS).mp (sortedSmallElements hS ⟨j, hj⟩).2).2
    have ha_not : a ∉ p.parts := (mem_partitionNumericalSet_iff.mp ha_mem)
    have hz_beta : z ∈ Y.betaSet := by
      change Y.firstColHook r ∈ Y.betaSet
      exact YoungDiagram.firstColHook_mem_betaSet ((colLen_zero_numericalSetDiagram hS).symm ▸ hr)
    have hz_part : z ∈ p.parts := Multiset.mem_toFinset.mp (hbeta ▸ hz_beta)
    have hz_le : z ≤ p.largestPart := Nat.Partition.le_largestPart_of_mem hz_part
    rcases Nat.eq_zero_or_pos a with ha0 | hapos
    · left; rw [show b = z by omega]; exact hz_beta
    · by_cases hb_beta : b ∈ Y.betaSet
      · exact Or.inl hb_beta
      · right
        have ha_miss : a ∈ missingParts p :=
          mem_missingParts_iff.mpr ⟨⟨hapos, by omega⟩, ha_not⟩
        have hb_not : b ∉ p.parts := fun hbp ↦ hb_beta (hbeta ▸ Multiset.mem_toFinset.mpr hbp)
        have hb_miss : b ∈ missingParts p :=
          mem_missingParts_iff.mpr ⟨⟨hbpos, by omega⟩, hb_not⟩
        have hnot_lt1 : ¬ a < b := fun hlt ↦ hpair a ha_miss b hb_miss hlt (hsum ▸ hz_part)
        have hnot_lt2 : ¬ b < a := fun hlt ↦
          hpair b hb_miss a ha_miss hlt ((add_comm b a ▸ hsum) ▸ hz_part)
        omega
  · intro hhook a ha b hb hab hab_part
    have hN : 0 < N := by
      by_contra! h0
      have hN0 : N = 0 := by omega
      subst hN0
      have h1 := (mem_missingParts_iff.mp ha).1.1
      have h2 := (mem_missingParts_iff.mp ha).1.2
      rw [Nat.Partition.largestPart_zero] at h2; omega
    have ha_mem : a ∈ partitionNumericalSet p :=
      mem_partitionNumericalSet_iff.mpr (mem_missingParts_iff.mp ha).2
    have hle_lp : a + b ≤ p.largestPart := Nat.Partition.le_largestPart_of_mem hab_part
    have hb_pos : 0 < b := pos_of_mem_missingParts hb
    have ha_lt_F : a < (numericalSetFrobenius (partitionNumericalSet p)).toNat := by
      rw [numericalSetFrobenius_partitionNumericalSet hN p, Int.toNat_natCast]; omega
    have ha_small : a ∈ smallElementsFinset hS :=
      (mem_smallElementsFinset_iff hS).mpr ⟨ha_lt_F, ha_mem⟩
    let j : Fin (smallElementsFinset hS).card := (sortedSmallElements hS).symm ⟨a, ha_small⟩
    have hsj : (sortedSmallElements hS j : ℕ) = a :=
      congrArg Subtype.val ((sortedSmallElements hS).apply_symm_apply ⟨a, ha_small⟩)
    have hab_beta : a + b ∈ Y.betaSet := hbeta ▸ Multiset.mem_toFinset.mpr hab_part
    rcases YoungDiagram.mem_betaSet_iff.mp hab_beta with ⟨r, hr_col, hr_hook⟩
    rw [YoungDiagram.firstColHook_apply] at hr_hook
    have hr_lt : r < numericalSetGenus (partitionNumericalSet p) :=
      (colLen_zero_numericalSetDiagram hS) ▸ hr_col
    have hc : (r, j.1) ∈ Y := by
      rw [mem_numericalSetDiagram_iff hS]
      refine ⟨j.2, hr_lt, ?_⟩
      change (sortedSmallElements hS j : ℕ) < _
      rw [hsj, hr_hook]; omega
    have hcell := hookLength_numericalSetDiagram hS r j hc
    rw [hr_hook, hsj, show a + b - a = b by omega] at hcell
    rcases hhook (r, j.1) hc with hbeta_c | hdbl_c
    · rw [hcell, hbeta, Multiset.mem_toFinset] at hbeta_c
      exact (mem_missingParts_iff.mp hb).2 hbeta_c
    · dsimp only at hdbl_c; rw [hr_hook, hcell] at hdbl_c; omega

private lemma example19Partition_mem_distincts :
    example19Partition ∈ Nat.Partition.distincts _ := by
  rw [example19Partition_def]; exact distinctPartitionOfFinset_mem_distincts _ _

private lemma gapsFinset_example19Partition :
    numericalSetGapsFinset (isNumericalSet_partitionNumericalSet example19Partition) =
      {1, 2, 5, 6, 8} := by
  rw [numericalSetGapsFinset_partitionNumericalSet, toFinset_parts_example19Partition]

private lemma smallElementsFinset_example19Partition :
    smallElementsFinset (isNumericalSet_partitionNumericalSet example19Partition) =
      {0, 3, 4, 7} := by
  rw [smallElementsFinset_partitionNumericalSet
      (by decide : 0 < ∑ x ∈ ({1, 2, 5, 6, 8} : Finset ℕ), x) example19Partition,
    missingParts_example19Partition]

private lemma orderEmbOfFin_gaps_example19Partition (i : Fin 5) :
    (numericalSetGapsFinset (isNumericalSet_partitionNumericalSet example19Partition)).orderEmbOfFin
      (by rw [gapsFinset_example19Partition]; decide) i = ![1, 2, 5, 6, 8] i := by
  have hfun : ⇑((numericalSetGapsFinset
      (isNumericalSet_partitionNumericalSet example19Partition)).orderEmbOfFin
      (by rw [gapsFinset_example19Partition]; decide)) = ![1, 2, 5, 6, 8] := by
    symm
    refine Finset.orderEmbOfFin_unique (by rw [gapsFinset_example19Partition]; decide)
      (fun k ↦ ?_) (fun a b hab ↦ ?_)
    · rw [gapsFinset_example19Partition]; fin_cases k <;> decide
    · fin_cases a <;> fin_cases b <;> simp at hab ⊢
  exact congr_fun hfun i

private lemma orderEmbOfFin_small_example19Partition (j : Fin 4) :
    (smallElementsFinset (isNumericalSet_partitionNumericalSet example19Partition)).orderEmbOfFin
      (by rw [smallElementsFinset_example19Partition]; decide) j = ![0, 3, 4, 7] j := by
  have hfun : ⇑((smallElementsFinset
      (isNumericalSet_partitionNumericalSet example19Partition)).orderEmbOfFin
      (by rw [smallElementsFinset_example19Partition]; decide)) = ![0, 3, 4, 7] := by
    symm
    refine Finset.orderEmbOfFin_unique (by rw [smallElementsFinset_example19Partition]; decide)
      (fun k ↦ ?_) (fun a b hab ↦ ?_)
    · rw [smallElementsFinset_example19Partition]; fin_cases k <;> decide
    · fin_cases a <;> fin_cases b <;> simp at hab ⊢
  exact congr_fun hfun j

private lemma hookLength_firstCol_example19Partition (r : Fin 5) :
    (numericalSetDiagram
      (isNumericalSet_partitionNumericalSet example19Partition)).hookLength (r.1, 0) =
      ![1, 2, 5, 6, 8] r.rev := by
  have hG : numericalSetGenus (partitionNumericalSet example19Partition) = 5 := by
    rw [numericalSetGenus_partitionNumericalSet example19Partition_mem_distincts,
      card_parts_example19Partition]
  let r' : Fin (numericalSetGenus (partitionNumericalSet example19Partition)) :=
    ⟨r.1, r.2.trans_eq hG.symm⟩
  have h1 := hookLength_firstCol_topDown_numericalSetDiagram
    (isNumericalSet_partitionNumericalSet example19Partition) r'
  dsimp only [r'] at h1
  rw [h1, coe_sortedGaps_apply, ← orderEmbOfFin_gaps_example19Partition r.rev]
  exact orderEmbOfFin_apply_congr rfl _ _ _ _ (by simp [hG])

/-- For `λ = (1, 2, 5, 6, 8)`, the row lengths of `Y_{S_λ}` are `[4, 3, 3, 1, 1]`. -/
theorem rowLens_diagram_example19Partition :
    (numericalSetDiagram (isNumericalSet_partitionNumericalSet example19Partition)).rowLens =
      [4, 3, 3, 1, 1] := by
  set Y := numericalSetDiagram (isNumericalSet_partitionNumericalSet example19Partition)
  have hG : numericalSetGenus (partitionNumericalSet example19Partition) = 5 := by
    rw [numericalSetGenus_partitionNumericalSet example19Partition_mem_distincts,
      card_parts_example19Partition]
  have hcol0 : Y.colLen 0 = 5 := by rw [colLen_zero_numericalSetDiagram, hG]
  have hlen : Y.rowLens.length = 5 := by
    have hcard := congr_arg Multiset.card (YoungDiagram.coe_rowLens Y)
    rw [Multiset.coe_card, Multiset.card_map, Finset.card_val, Finset.card_range, hcol0] at hcard
    exact hcard
  refine List.ext_getElem (by rw [hlen]; rfl) fun i hi1 _ ↦ ?_
  have hi5 : i < 5 := hi1.trans_eq hlen
  have hgetD : Y.rowLens[i] = Y.rowLen i := by
    have hg := YoungDiagram.getD_rowLens Y i
    rwa [List.getD_eq_getElem _ _ hi1] at hg
  rw [hgetD, YoungDiagram.rowLen_eq_firstColHook_sub (hi5.trans_eq hcol0.symm),
    YoungDiagram.firstColHook_apply, hcol0]
  have hfi := hookLength_firstCol_example19Partition ⟨i, hi5⟩
  dsimp only at hfi; rw [hfi]
  interval_cases i <;> rfl

private lemma rowLen_diagram_example19Partition_nat (r : ℕ) :
    (numericalSetDiagram (isNumericalSet_partitionNumericalSet example19Partition)).rowLen r =
      [4, 3, 3, 1, 1].getD r 0 := by
  rw [← YoungDiagram.getD_rowLens, rowLens_diagram_example19Partition]

private lemma hookLength_cell_example19Partition (r : Fin 5) (j : Fin 4)
    (hc : (r.1, j.1) ∈ numericalSetDiagram
      (isNumericalSet_partitionNumericalSet example19Partition)) :
    (numericalSetDiagram
      (isNumericalSet_partitionNumericalSet example19Partition)).hookLength (r.1, j.1) =
      ![8, 6, 5, 2, 1] r - ![0, 3, 4, 7] j := by
  have hcard : (smallElementsFinset
      (isNumericalSet_partitionNumericalSet example19Partition)).card = 4 := by
    rw [smallElementsFinset_example19Partition]; decide
  let j' : Fin (smallElementsFinset
      (isNumericalSet_partitionNumericalSet example19Partition)).card :=
    ⟨j.1, j.2.trans_eq hcard.symm⟩
  have h1 := hookLength_numericalSetDiagram
    (isNumericalSet_partitionNumericalSet example19Partition) r.1 j' hc
  have hr0 := hookLength_firstCol_example19Partition r
  have hrev : ![1, 2, 5, 6, 8] r.rev = ![8, 6, 5, 2, 1] r := by fin_cases r <;> rfl
  have hsj : (sortedSmallElements
      (isNumericalSet_partitionNumericalSet example19Partition) j' : ℕ) = ![0, 3, 4, 7] j := by
    rw [coe_sortedSmallElements_apply, ← orderEmbOfFin_small_example19Partition j]
    exact orderEmbOfFin_apply_congr rfl _ _ _ _ rfl
  change (numericalSetDiagram _).hookLength (r.1, j'.1) = _
  rw [h1, hr0, hrev, hsj]

private lemma hookLength_val_example19Partition {r j : ℕ} (hr : r < 5) (hj : j < 4)
    (hc : (r, j) ∈ numericalSetDiagram
      (isNumericalSet_partitionNumericalSet example19Partition)) :
    (numericalSetDiagram
      (isNumericalSet_partitionNumericalSet example19Partition)).hookLength (r, j) =
      ![8, 6, 5, 2, 1] ⟨r, hr⟩ - ![0, 3, 4, 7] ⟨j, hj⟩ :=
  hookLength_cell_example19Partition ⟨r, hr⟩ ⟨j, hj⟩ hc

/-- Exact row-by-row hook lengths of `Y_{S_λ}` for `λ = (1, 2, 5, 6, 8)`:
`[[8, 5, 4, 1], [6, 3, 2], [5, 2, 1], [2], [1]]`. -/
theorem hookLengths_diagram_example19Partition :
    let Y := numericalSetDiagram (isNumericalSet_partitionNumericalSet example19Partition)
    (List.range 5).map (fun r ↦ (List.range (Y.rowLen r)).map (fun j ↦ Y.hookLength (r, j))) =
      [[8, 5, 4, 1], [6, 3, 2], [5, 2, 1], [2], [1]] := by
  dsimp only
  have hc : ∀ r j, r < 5 → j < [4, 3, 3, 1, 1].getD r 0 → (r, j) ∈ numericalSetDiagram
      (isNumericalSet_partitionNumericalSet example19Partition) := fun r j _ hj ↦
    YoungDiagram.mem_iff_lt_rowLen.mpr ((rowLen_diagram_example19Partition_nat r).symm ▸ hj)
  have hval : ∀ (r j : ℕ) (hr : r < 5) (hj : j < 4)
      (hrow : j < [4, 3, 3, 1, 1].getD r 0),
      (numericalSetDiagram
        (isNumericalSet_partitionNumericalSet example19Partition)).hookLength (r, j) =
        ![8, 6, 5, 2, 1] ⟨r, hr⟩ - ![0, 3, 4, 7] ⟨j, hj⟩ :=
    fun r j hr hj hrow ↦ hookLength_val_example19Partition hr hj (hc r j hr hrow)
  rw [show List.range 5 = [0, 1, 2, 3, 4] by decide]
  simp only [List.map_cons, List.map_nil, rowLen_diagram_example19Partition_nat]
  rw [show ([4, 3, 3, 1, 1].getD 0 0) = 4 by decide,
    show ([4, 3, 3, 1, 1].getD 1 0) = 3 by decide,
    show ([4, 3, 3, 1, 1].getD 2 0) = 3 by decide,
    show ([4, 3, 3, 1, 1].getD 3 0) = 1 by decide,
    show ([4, 3, 3, 1, 1].getD 4 0) = 1 by decide,
    show List.range 4 = [0, 1, 2, 3] by decide,
    show List.range 3 = [0, 1, 2] by decide,
    show List.range 1 = [0] by decide]
  simp only [List.map_cons, List.map_nil]
  rw [hval 0 0 (by decide) (by decide) (by decide),
    hval 0 1 (by decide) (by decide) (by decide),
    hval 0 2 (by decide) (by decide) (by decide),
    hval 0 3 (by decide) (by decide) (by decide),
    hval 1 0 (by decide) (by decide) (by decide),
    hval 1 1 (by decide) (by decide) (by decide),
    hval 1 2 (by decide) (by decide) (by decide),
    hval 2 0 (by decide) (by decide) (by decide),
    hval 2 1 (by decide) (by decide) (by decide),
    hval 2 2 (by decide) (by decide) (by decide),
    hval 3 0 (by decide) (by decide) (by decide),
    hval 4 0 (by decide) (by decide) (by decide)]
  decide

/-- Direct confirmation of the hookset criterion on `(1, 2, 5, 6, 8)`: every cell in `Y_{S_λ}`
satisfies `hookLength c ∈ β` or `hookLength (c.1, 0) = 2 * hookLength c`. -/
theorem hookset_condition_example19Partition :
    ∀ c ∈ numericalSetDiagram (isNumericalSet_partitionNumericalSet example19Partition),
      (numericalSetDiagram (isNumericalSet_partitionNumericalSet example19Partition)).hookLength c ∈
          (numericalSetDiagram (isNumericalSet_partitionNumericalSet example19Partition)).betaSet ∨
        (numericalSetDiagram
            (isNumericalSet_partitionNumericalSet example19Partition)).hookLength (c.1, 0) =
          2 * (numericalSetDiagram
            (isNumericalSet_partitionNumericalSet example19Partition)).hookLength c :=
  (isUnrefinable_iff_hookLength_partitionDiagram example19Partition_mem_distincts).mp
    isUnrefinable_example19Partition

/-- Verification of `IsUnrefinable (1, 2, 5, 6, 8)` directly from the hookset diagram values via
`isUnrefinable_iff_hookLength_partitionDiagram`. -/
theorem isUnrefinable_example19Partition_via_hookset :
    IsUnrefinable example19Partition := by
  rw [isUnrefinable_iff_hookLength_partitionDiagram example19Partition_mem_distincts]
  have hbeta : (numericalSetDiagram
      (isNumericalSet_partitionNumericalSet example19Partition)).betaSet = {1, 2, 5, 6, 8} := by
    rw [betaSet_numericalSetDiagram, gapsFinset_example19Partition]
  have hG : (numericalSetDiagram
      (isNumericalSet_partitionNumericalSet example19Partition)).colLen 0 = 5 := by
    rw [colLen_zero_numericalSetDiagram,
      numericalSetGenus_partitionNumericalSet example19Partition_mem_distincts,
      card_parts_example19Partition]
  rintro ⟨r, j⟩ hc
  have hr : r < 5 := hG ▸ YoungDiagram.lt_colLen_zero_of_mem hc
  have hj_row : j < (numericalSetDiagram
      (isNumericalSet_partitionNumericalSet example19Partition)).rowLen r :=
    YoungDiagram.mem_iff_lt_rowLen.mp hc
  rw [rowLen_diagram_example19Partition_nat] at hj_row
  rw [hbeta]
  have hcol0 : ∀ (k : ℕ) (hk : k < 5), (numericalSetDiagram
      (isNumericalSet_partitionNumericalSet example19Partition)).hookLength (k, 0) =
      ![8, 6, 5, 2, 1] ⟨k, hk⟩ := fun k hk ↦ by
    have h1 := hookLength_firstCol_example19Partition ⟨k, hk⟩
    have hrev : ![1, 2, 5, 6, 8] (⟨k, hk⟩ : Fin 5).rev = ![8, 6, 5, 2, 1] ⟨k, hk⟩ := by
      interval_cases k <;> rfl
    exact h1.trans hrev
  interval_cases r <;> simp only [List.getD_cons_zero, List.getD_cons_succ] at hj_row <;>
    interval_cases j <;>
    (rw [hookLength_val_example19Partition (by decide) (by decide) hc]
     try rw [hcol0 _ (by decide)]) <;>
    decide

end PartitionDiagramAndHookset

end Papers.arxiv_2601_10227
