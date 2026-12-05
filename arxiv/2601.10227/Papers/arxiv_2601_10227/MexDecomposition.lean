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

public import Papers.arxiv_2601_10227.UnrefinableSequences
public import Papers.arxiv_2601_10227.SemigroupCorrespondence
public import Papers.arxiv_2601_10227.MaximalPartitionFamilies
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Minimal-Excludant Decomposition, Sharp Insertion, and Figure

This module formalizes the `mex`-decomposition `U(L, m₁)` and `\bar{U}(L, m₁)`, the sharp
single-element insertion criterion, the prime-`λ_t` insertion counterexamples, and the complete
12-partition grid and path-preservation proof for Figure  at `(13, 3)` from
Section 3 of Lorenzo Campioni, *Unrefinable Partitions into Distinct Parts and Numerical Semigroups*
(`arXiv:2601.10227v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2601_10227.unrefinableOfLargestPartMex`,
  `Papers.arxiv_2601_10227.maxMissingUnrefinableOfLargestPartMex`,
  `Papers.arxiv_2601_10227.insert_mem_unrefinableOfLargestPartMex`,
  `Papers.arxiv_2601_10227.insert_forbiddenVector_mem_unrefinableOfLargestPartMex`.
- `Papers.arxiv_2601_10227.reticoloBasePartition`,
  `Papers.arxiv_2601_10227.forbiddenVector_reticoloBasePartition`,
  `Papers.arxiv_2601_10227.counterexample_insertion_updates_other_coord`,
  `Papers.arxiv_2601_10227.counterexample_insertion_unbounded_refinable`,
  `Papers.arxiv_2601_10227.counterexample_insertion_same_residue_refinable`.
- `Papers.arxiv_2601_10227.reticoloAdditions`,
  `Papers.arxiv_2601_10227.reticoloPartition`,
  `Papers.arxiv_2601_10227.mem_unrefinableOfLargestPartMex_thirteen_three_iff`,
  `Papers.arxiv_2601_10227.maxMissingUnrefinableOfLargestPartMex_thirteen_three`,
  `Papers.arxiv_2601_10227.ncard_unrefinableOfLargestPartMex_thirteen_three`,
  `Papers.arxiv_2601_10227.ReticoloStep`,
  `Papers.arxiv_2601_10227.reticoloStep_via_insertion`,
  `Papers.arxiv_2601_10227.reticolo_path_preserves_unrefinable`.

## Source correspondence

Specification file: `main.tex` (`arXiv:2601.10227v1`).

- `main.tex:716-725` (`U(λ_t, μ_1)` and insertion criterion): `unrefinableOfLargestPartMex`,
  `maxMissingUnrefinableOfLargestPartMex`, `insert_mem_unrefinableOfLargestPartMex`,
  `insert_forbiddenVector_mem_unrefinableOfLargestPartMex`,
  `counterexample_insertion_updates_other_coord`, `counterexample_insertion_unbounded_refinable`,
  `counterexample_insertion_same_residue_refinable`.
- `main.tex:727-743` (Example 12 and Figure ): `reticoloBasePartition`,
  `forbiddenVector_reticoloBasePartition`, `reticoloAdditions`, `reticoloPartition`,
  `mem_unrefinableOfLargestPartMex_thirteen_three_iff`,
  `maxMissingUnrefinableOfLargestPartMex_thirteen_three`,
  `ncard_unrefinableOfLargestPartMex_thirteen_three`, `ReticoloStep`,
  `reticoloStep_via_insertion`, `reticolo_path_preserves_unrefinable`.

## Formalization Notes

- `main.tex:724-725`: on `\bar{U}(13, 3)` (`reticoloBasePartition`, `13` prime), inserting
  `w = 8 < 13` updates coordinates `2` and `1` (`counterexample_insertion_updates_other_coord`), and
  without `w < λ_t` (`w = 19`) insertion leaves `U(13, 3)` and refines
  (`counterexample_insertion_unbounded_refinable`); along the iterated `U(19, 5)` procedure from
  `\bar{U}(19, 5)` (`19` prime), even with `w < 19`, avoiding distinct-coordinate sums does not
  prevent same-residue refinements (`counterexample_insertion_same_residue_refinable`).
- `main.tex:728`: `forbiddenVector` of `(1, 2, 4, 5, 7, 10, 13)` is `![6, 19, 8]`, not `(6, 16, 8)`
  (`forbiddenVector_reticoloBasePartition`).
-/

public section

namespace Papers.arxiv_2601_10227

section SharedHelpers

private lemma sigma_mk_distinct_eq_iff {N₁ N₂ : ℕ} {p₁ : N₁.Partition} {p₂ : N₂.Partition}
    (hp₁ : p₁ ∈ Nat.Partition.distincts N₁) (hp₂ : p₂ ∈ Nat.Partition.distincts N₂) :
    (⟨N₁, p₁⟩ : Σ N : ℕ, N.Partition) = ⟨N₂, p₂⟩ ↔ p₁.parts.toFinset = p₂.parts.toFinset := by
  refine ⟨congrArg (fun z : Σ N : ℕ, N.Partition ↦ z.2.parts.toFinset), fun h ↦ ?_⟩
  have hp₁' : p₁.parts.Nodup := by
    simpa [Nat.Partition.distincts, Multiset.nodup_iff_count_le_one] using hp₁
  have hp₂' : p₂.parts.Nodup := by
    simpa [Nat.Partition.distincts, Multiset.nodup_iff_count_le_one] using hp₂
  have hparts : p₁.parts = p₂.parts := by
    simpa [Multiset.dedup_eq_self.mpr hp₁', Multiset.dedup_eq_self.mpr hp₂'] using
      congrArg Finset.val h
  have hN : N₁ = N₂ := by rw [← p₁.parts_sum, ← p₂.parts_sum, hparts]
  subst hN; exact congrArg (Sigma.mk _) (Nat.Partition.ext hparts)

private lemma missingParts_distinctPartitionOfFinset_eq {S M : Finset ℕ} (L : ℕ)
    (hpos : ∀ x ∈ S, 0 < x) (hmax : S.max.getD 0 = L)
    (hM : ∀ x ∈ M, 1 ≤ x ∧ x ≤ L) (hcheck : ∀ x ≤ L, x ∈ M ↔ 1 ≤ x ∧ x ∉ S) :
    missingParts (distinctPartitionOfFinset S hpos) = M := by
  ext x
  rw [mem_missingParts_iff, largestPart_distinctPartitionOfFinset,
    mem_parts_distinctPartitionOfFinset, hmax]
  rcases le_or_gt x L with hle | hgt
  · rw [hcheck x hle]; exact ⟨fun ⟨⟨h1, _⟩, hn⟩ ↦ ⟨h1, hn⟩, fun ⟨h1, hn⟩ ↦ ⟨⟨h1, hle⟩, hn⟩⟩
  · exact ⟨fun ⟨⟨_, hle⟩, _⟩ ↦ by omega, fun hx ↦ by have := (hM x hx).2; omega⟩

private lemma isUnrefinable_distinctPartitionOfFinset {S M : Finset ℕ}
    (hpos : ∀ x ∈ S, 0 < x) (hmiss : missingParts (distinctPartitionOfFinset S hpos) = M)
    (hdec : ∀ a ∈ M, ∀ b ∈ M, a < b → a + b ∉ S) :
    IsUnrefinable (distinctPartitionOfFinset S hpos) := by
  refine isUnrefinable_iff_forall_pair_missingParts.mpr
    ⟨distinctPartitionOfFinset_mem_distincts _ _, fun a ha b hb hab ↦ ?_⟩
  rw [hmiss] at ha hb; rw [mem_parts_distinctPartitionOfFinset]; exact hdec a ha b hb hab

private lemma forbiddenVector_eval_eq {N m : ℕ} {p : N.Partition} (hm : distinctMex p = m)
    {mus : List ℕ} (hnd : mus.Nodup) (hpw : mus.Pairwise (· ≤ ·))
    (hmus : ∀ x, x ∈ mus ↔ x ∈ missingParts p ∧ x ≠ m)
    {ev : List (Option ℕ)} (heval : evalVectorOfList m mus = ev)
    (vec : Fin m → ℕ∞) (hvec : ev.map toENatOpt = List.ofFn vec) :
    forbiddenVector p ∘ Fin.cast hm.symm = vec := by
  have h1 := list_ofFn_forbiddenVector_eq hm hnd hpw (fun x ↦ by rw [hmus x, hm])
  rw [heval, hvec] at h1; exact forbiddenVector_comp_cast_eq_of_list_ofFn hm vec h1

private lemma forbiddenVector_at_of_comp_eq {N m : ℕ} {p : N.Partition}
    (hm : distinctMex p = m) {vec : Fin m → ℕ∞}
    (h : forbiddenVector p ∘ Fin.cast hm.symm = vec) (i : ℕ) (hi : i < m)
    {w : ℕ∞} (hw : vec ⟨i, hi⟩ = w) :
    forbiddenVector p ⟨i, hm ▸ hi⟩ = w := by
  have h1 := congrFun h ⟨i, hi⟩; dsimp only [Function.comp_apply] at h1
  rwa [show Fin.cast hm.symm ⟨i, hi⟩ = ⟨i, hm ▸ hi⟩ from rfl, hw] at h1

private lemma pos_weight_of_largestPart_pos {N : ℕ} {p : N.Partition} (hL : 0 < p.largestPart) :
    0 < N := by
  by_contra h0; obtain rfl : N = 0 := by omega
  rw [Nat.Partition.largestPart_zero] at hL; omega

private lemma isRefinable_distinctPartitionOfFinset (S : Finset ℕ) (hpos : ∀ x ∈ S, 0 < x)
    {L a b : ℕ} (hL : S.max.getD 0 = L) (habS : a + b ∈ S) (ha1 : 1 ≤ a) (haL : a ≤ L)
    (haNot : a ∉ S) (hb1 : 1 ≤ b) (hbL : b ≤ L) (hbNot : b ∉ S) (hab : a < b) :
    IsRefinable (distinctPartitionOfFinset S hpos) :=
  isRefinable_iff_exists_pair_missingParts.mpr
    ⟨a + b, mem_parts_distinctPartitionOfFinset.mpr habS,
      a, mem_missingParts_iff.mpr ⟨⟨ha1, (largestPart_distinctPartitionOfFinset S hpos).symm ▸
        hL.symm ▸ haL⟩, by rw [mem_parts_distinctPartitionOfFinset]; exact haNot⟩,
      b, mem_missingParts_iff.mpr ⟨⟨hb1, (largestPart_distinctPartitionOfFinset S hpos).symm ▸
        hL.symm ▸ hbL⟩, by rw [mem_parts_distinctPartitionOfFinset]; exact hbNot⟩, hab, rfl⟩

end SharedHelpers

section MexDecompositionAndReticolo

/-- Stratum `U(L, m₁)` of unrefinable partitions with largest part `L` and minimal excludant
`m₁`. -/
def unrefinableOfLargestPartMex (L m₁ : ℕ) : Set (Σ N : ℕ, N.Partition) :=
  {x | x ∈ unrefinableOfLargestPart L ∧ distinctMex x.2 = m₁}

theorem unrefinableOfLargestPartMex_def (L m₁ : ℕ) :
    unrefinableOfLargestPartMex L m₁ =
      {x | x ∈ unrefinableOfLargestPart L ∧ distinctMex x.2 = m₁} := by rfl

@[simp]
theorem mem_unrefinableOfLargestPartMex_iff {L m₁ : ℕ} {x : Σ N : ℕ, N.Partition} :
    x ∈ unrefinableOfLargestPartMex L m₁ ↔
      x ∈ unrefinableOfLargestPart L ∧ distinctMex x.2 = m₁ := by rfl

/-- Stratum `\bar{U}(L, m₁)` of unrefinable partitions with largest part `L`, minimal excludant
`m₁`, and `⌊L / 2⌋` missing parts. -/
def maxMissingUnrefinableOfLargestPartMex (L m₁ : ℕ) : Set (Σ N : ℕ, N.Partition) :=
  {x | x ∈ maxMissingUnrefinableOfLargestPart L ∧ distinctMex x.2 = m₁}

theorem maxMissingUnrefinableOfLargestPartMex_def (L m₁ : ℕ) :
    maxMissingUnrefinableOfLargestPartMex L m₁ =
      {x | x ∈ maxMissingUnrefinableOfLargestPart L ∧ distinctMex x.2 = m₁} := by rfl

@[simp]
theorem mem_maxMissingUnrefinableOfLargestPartMex_iff {L m₁ : ℕ} {x : Σ N : ℕ, N.Partition} :
    x ∈ maxMissingUnrefinableOfLargestPartMex L m₁ ↔
      x ∈ maxMissingUnrefinableOfLargestPart L ∧ distinctMex x.2 = m₁ := by rfl

theorem finite_unrefinableOfLargestPartMex (L m₁ : ℕ) :
    (unrefinableOfLargestPartMex L m₁).Finite :=
  (finite_unrefinableOfLargestPart L).subset fun _ hx ↦ hx.1

theorem finite_maxMissingUnrefinableOfLargestPartMex (L m₁ : ℕ) :
    (maxMissingUnrefinableOfLargestPartMex L m₁).Finite :=
  (finite_maxMissingUnrefinableOfLargestPart L).subset fun _ hx ↦ hx.1

private lemma mem_unrefinableOfLargestPartMex_distinct {S M : Finset ℕ} {L m₁ : ℕ}
    (hpos : ∀ x ∈ S, 0 < x) (hmiss : missingParts (distinctPartitionOfFinset S hpos) = M)
    (hunref : ∀ a ∈ M, ∀ b ∈ M, a < b → a + b ∉ S) (hL : S.max.getD 0 = L)
    (hm : distinctMex (distinctPartitionOfFinset S hpos) = m₁) :
    (⟨_, distinctPartitionOfFinset S hpos⟩ : Σ N : ℕ, N.Partition) ∈
      unrefinableOfLargestPartMex L m₁ :=
  mem_unrefinableOfLargestPartMex_iff.mpr ⟨mem_unrefinableOfLargestPart_iff.mpr
    ⟨isUnrefinable_distinctPartitionOfFinset hpos hmiss hunref,
      (largestPart_distinctPartitionOfFinset S hpos).trans hL⟩, hm⟩

private lemma mem_maxMissingUnrefinableOfLargestPartMex_distinct {S M : Finset ℕ} {L m₁ : ℕ}
    (hpos : ∀ x ∈ S, 0 < x) (hmiss : missingParts (distinctPartitionOfFinset S hpos) = M)
    (hunref : ∀ a ∈ M, ∀ b ∈ M, a < b → a + b ∉ S) (hL : S.max.getD 0 = L)
    (hmax : M.card = L / 2) (hm : distinctMex (distinctPartitionOfFinset S hpos) = m₁) :
    (⟨_, distinctPartitionOfFinset S hpos⟩ : Σ N : ℕ, N.Partition) ∈
      maxMissingUnrefinableOfLargestPartMex L m₁ := by
  refine mem_maxMissingUnrefinableOfLargestPartMex_iff.mpr
    ⟨mem_maxMissingUnrefinableOfLargestPart_iff.mpr ⟨isMaxMissingUnrefinable_iff.mpr
      ⟨isUnrefinable_distinctPartitionOfFinset hpos hmiss hunref, ?_⟩, ?_⟩, hm⟩
  · rw [hmiss, largestPart_distinctPartitionOfFinset, hL, hmax]
  · rw [largestPart_distinctPartitionOfFinset, hL]

/-- Sharp single-element insertion criterion: inserting a missing part `w < L` (`w ≠ m₁`) into
`p ∈ U(L, m₁)` yields `q ∈ U(L, m₁)` provided `w` is not a sum `a + b` of two distinct remaining
missing parts `a < b ∈ missingParts p \ {w}`. -/
theorem insert_mem_unrefinableOfLargestPartMex {L m₁ N : ℕ} {p : N.Partition}
    (hp : (⟨N, p⟩ : Σ k : ℕ, k.Partition) ∈ unrefinableOfLargestPartMex L m₁) {w : ℕ}
    (hwL : w < L) (hwM : w ∈ missingParts p) (hwm₁ : w ≠ m₁)
    (hnoSum : ∀ a ∈ missingParts p \ {w}, ∀ b ∈ missingParts p \ {w}, a < b → a + b ≠ w) :
    ∃ q : (N + w).Partition,
      (⟨N + w, q⟩ : Σ k : ℕ, k.Partition) ∈ unrefinableOfLargestPartMex L m₁ ∧
        q.parts.toFinset = insert w p.parts.toFinset ∧
        missingParts q = (missingParts p).erase w := by
  obtain ⟨hp_u, hmex⟩ := mem_unrefinableOfLargestPartMex_iff.mp hp
  obtain ⟨hunref, hlp⟩ := mem_unrefinableOfLargestPart_iff.mp hp_u
  dsimp only at hmex hunref hlp
  have hp_dist := (isUnrefinable_iff.mp hunref).1
  have hw_not : w ∉ p.parts.toFinset := by
    rw [Multiset.mem_toFinset]; exact (mem_missingParts_iff.mp hwM).2
  let S : Finset ℕ := insert w p.parts.toFinset
  have hS_pos : ∀ x ∈ S, 0 < x := fun x hx ↦
    (Finset.mem_insert.mp hx).elim (fun h ↦ h ▸ pos_of_mem_missingParts hwM)
      fun h ↦ p.parts_pos (Multiset.mem_toFinset.mp h)
  have hS_sum : ∑ x ∈ S, x = N + w := by
    rw [Finset.sum_insert hw_not, sum_toFinset_parts_of_mem_distincts hp_dist, add_comm]
  let q : (N + w).Partition := distinctPartitionOfFinsetWithSum S hS_pos hS_sum
  have hq_dist := distinctPartitionOfFinsetWithSum_mem_distincts S hS_pos hS_sum
  have hq_parts : q.parts.toFinset = S :=
    toFinset_parts_distinctPartitionOfFinsetWithSum S hS_pos hS_sum
  have hNpos := pos_weight_of_largestPart_pos (by omega : 0 < p.largestPart)
  have hw_pos := pos_of_mem_missingParts hwM
  have hq_lp : q.largestPart = L := by
    rw [Nat.Partition.largestPart_eq_iff (by omega)]
    refine ⟨?_, fun x hx ↦ ?_⟩
    · rw [mem_parts_distinctPartitionOfFinsetWithSum]
      exact Finset.mem_insert_of_mem (Multiset.mem_toFinset.mpr
        (hlp ▸ Nat.Partition.largestPart_mem_parts hNpos p))
    · rw [mem_parts_distinctPartitionOfFinsetWithSum] at hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hwL.le
      · exact (Nat.Partition.le_largestPart_of_mem (Multiset.mem_toFinset.mp hx')).trans_eq hlp
  have hq_miss : missingParts q = (missingParts p).erase w := by
    ext x; rw [mem_missingParts_iff, hq_lp, mem_parts_distinctPartitionOfFinsetWithSum,
      Finset.mem_erase, mem_missingParts_iff, hlp, ← Multiset.mem_toFinset]
    simp only [S, Finset.mem_insert, not_or]; tauto
  have hq_unref : IsUnrefinable q := by
    rw [isUnrefinable_iff_forall_pair_missingParts]
    refine ⟨hq_dist, fun a ha b hb hab hab_mem ↦ ?_⟩
    rw [hq_miss, Finset.mem_erase] at ha hb
    rw [mem_parts_distinctPartitionOfFinsetWithSum] at hab_mem
    rcases Finset.mem_insert.mp hab_mem with heqw | hab_p
    · exact hnoSum a (Finset.mem_sdiff.mpr ⟨ha.2, Finset.notMem_singleton.mpr ha.1⟩)
        b (Finset.mem_sdiff.mpr ⟨hb.2, Finset.notMem_singleton.mpr hb.1⟩) hab heqw
    · exact (isUnrefinable_iff_forall_pair_missingParts.mp hunref).2 a ha.2 b hb.2 hab
        (Multiset.mem_toFinset.mp hab_p)
  have hq_mex : distinctMex q = m₁ := by
    rw [distinctMex_eq_iff_of_pos (by rw [← hmex]; exact distinctMex_pos_iff.mpr ⟨w, hwM⟩),
      hq_miss]
    refine ⟨Finset.mem_erase.mpr ⟨hwm₁.symm, hmex ▸ distinctMex_mem_missingParts ⟨w, hwM⟩⟩,
      fun x hx ↦ ?_⟩
    rw [← hmex]; exact distinctMex_le_of_mem_missingParts (Finset.mem_erase.mp hx).2
  exact ⟨q, mem_unrefinableOfLargestPartMex_iff.mpr
    ⟨mem_unrefinableOfLargestPart_iff.mpr ⟨hq_unref, hq_lp⟩, hq_mex⟩, hq_parts, hq_miss⟩

/-- Specialization of `insert_mem_unrefinableOfLargestPartMex` to inserting an entry
`w = forbiddenVector p i` with `w < L`. -/
theorem insert_forbiddenVector_mem_unrefinableOfLargestPartMex {L m₁ N : ℕ} {p : N.Partition}
    (hp : (⟨N, p⟩ : Σ k : ℕ, k.Partition) ∈ unrefinableOfLargestPartMex L m₁)
    {i : Fin (distinctMex p)} {w : ℕ} (hwi : forbiddenVector p i = (w : ℕ∞)) (hwL : w < L)
    (hnoSum : ∀ a ∈ missingParts p \ {w}, ∀ b ∈ missingParts p \ {w}, a < b → a + b ≠ w) :
    ∃ q : (N + w).Partition,
      (⟨N + w, q⟩ : Σ k : ℕ, k.Partition) ∈ unrefinableOfLargestPartMex L m₁ ∧
        q.parts.toFinset = insert w p.parts.toFinset ∧
        missingParts q = (missingParts p).erase w := by
  obtain ⟨hp_u, hmex⟩ := mem_unrefinableOfLargestPartMex_iff.mp hp
  obtain ⟨hunref, hlp⟩ := mem_unrefinableOfLargestPart_iff.mp hp_u
  dsimp only at hmex hunref hlp
  have hwM := mem_missingParts_of_forbiddenVector_eq hunref hwi (hlp ▸ hwL.le)
  exact insert_mem_unrefinableOfLargestPartMex hp hwL hwM
    (by have := (forbiddenVector_mod_and_gt hwi).2; omega) hnoSum

/-- Base partition `(1, 2, 4, 5, 7, 10, 13)` of `42` in the `(13, 3)` insertion lattice. -/
def reticoloBasePartition : (∑ x ∈ ({1, 2, 4, 5, 7, 10, 13} : Finset ℕ), x).Partition :=
  distinctPartitionOfFinset {1, 2, 4, 5, 7, 10, 13} (by decide)

theorem reticoloBasePartition_def : reticoloBasePartition =
    distinctPartitionOfFinset {1, 2, 4, 5, 7, 10, 13} (by decide) := by rfl

@[simp]
theorem toFinset_parts_reticoloBasePartition :
    reticoloBasePartition.parts.toFinset = {1, 2, 4, 5, 7, 10, 13} := by
  rw [reticoloBasePartition_def, toFinset_parts_distinctPartitionOfFinset]

@[simp]
theorem largestPart_reticoloBasePartition : reticoloBasePartition.largestPart = 13 := by
  rw [reticoloBasePartition_def, largestPart_distinctPartitionOfFinset]; decide

@[simp]
theorem missingParts_reticoloBasePartition :
    missingParts reticoloBasePartition = {3, 6, 8, 9, 11, 12} :=
  missingParts_distinctPartitionOfFinset_eq 13 (by decide) (by decide) (by decide) (by decide)

@[simp]
theorem distinctMex_reticoloBasePartition : distinctMex reticoloBasePartition = 3 := by
  rw [distinctMex_eq_iff_of_pos (by decide), missingParts_reticoloBasePartition]; decide

theorem weight_reticoloBasePartition : reticoloBasePartition.parts.sum = 42 := by
  rw [reticoloBasePartition.parts_sum]; decide

private lemma forbiddenVector_comp_cast_of_sigma_eq {x y : Σ N : ℕ, N.Partition} (hxy : x = y)
    {m : ℕ} (hx : distinctMex x.2 = m) (hy : distinctMex y.2 = m) :
    forbiddenVector x.2 ∘ Fin.cast hx.symm = forbiddenVector y.2 ∘ Fin.cast hy.symm := by
  subst hxy; rfl

/-- Exact forbidden vector of `reticoloBasePartition`: `forbiddenVector = ![6, 19, 8]`, where
`19 ∉ Ap(⟨3, 8⟩, 3)` and `16 < 19`. -/
theorem forbiddenVector_reticoloBasePartition :
    forbiddenVector reticoloBasePartition ∘
        Fin.cast distinctMex_reticoloBasePartition.symm = ![6, 19, 8] ∧
      19 ∉ exampleSemigroup390.aperySet 3 ∧
      (16 : ℕ∞) < forbiddenVector reticoloBasePartition
        ⟨1, distinctMex_reticoloBasePartition ▸ (by decide : 1 < 3)⟩ := by
  have heq : (⟨_, reticoloBasePartition⟩ : Σ N : ℕ, N.Partition) =
      numericalSemigroupPartition exampleSemigroup390 isNumericalSemigroup_exampleSemigroup390 := by
    refine (sigma_mk_distinct_eq_iff (distinctPartitionOfFinset_mem_distincts _ _)
      (numericalSemigroupPartition_mem_distincts _ _)).mpr ?_
    rw [← reticoloBasePartition_def, toFinset_parts_reticoloBasePartition,
      toFinset_parts_exampleSemigroup390]
  obtain ⟨_, hcast390, h19, _⟩ := counterexample_apery_vs_forbidden_390
  have hcast := (forbiddenVector_comp_cast_of_sigma_eq heq distinctMex_reticoloBasePartition
    distinctMex_exampleSemigroup390).trans hcast390
  have h1 := forbiddenVector_at_of_comp_eq distinctMex_reticoloBasePartition hcast 1 (by decide)
    (w := (19 : ℕ∞)) rfl
  exact ⟨hcast, h19, h1 ▸ ENat.natCast_lt_natCast.mpr (by decide)⟩

/-- Counterexample showing insertion can update multiple coordinates of `forbiddenVector`: for
`reticoloBasePartition = (1, 2, 4, 5, 7, 10, 13) ∈ \bar{U}(13, 3)` (`13` prime), inserting
`w = 8 = (p_λ)_2 < 13` produces `λ* = (1, 2, 4, 5, 7, 8, 10, 13) ∈ U(13, 3)` and changes
`forbiddenVector` from `![6, 19, 8]` to `![6, 25, 11]` at both coordinates `2` and `1`. -/
theorem counterexample_insertion_updates_other_coord :
    let lamStar := distinctPartitionOfFinset {1, 2, 4, 5, 7, 8, 10, 13} (by decide)
    Nat.Prime 13 ∧
      (⟨_, reticoloBasePartition⟩ : Σ N : ℕ, N.Partition) ∈
        maxMissingUnrefinableOfLargestPartMex 13 3 ∧
      (⟨_, lamStar⟩ : Σ N : ℕ, N.Partition) ∈ unrefinableOfLargestPartMex 13 3 ∧
      lamStar.parts.toFinset = insert 8 reticoloBasePartition.parts.toFinset ∧
      ∃ hm2 : distinctMex lamStar = 3,
        forbiddenVector reticoloBasePartition ∘
            Fin.cast distinctMex_reticoloBasePartition.symm = ![6, 19, 8] ∧
        forbiddenVector lamStar ∘ Fin.cast hm2.symm = ![6, 25, 11] ∧
        forbiddenVector reticoloBasePartition
            ⟨2, distinctMex_reticoloBasePartition ▸ (by decide : 2 < 3)⟩ = (8 : ℕ∞) ∧
        forbiddenVector reticoloBasePartition
            ⟨1, distinctMex_reticoloBasePartition ▸ (by decide : 1 < 3)⟩ ≠
          forbiddenVector lamStar ⟨1, hm2 ▸ (by decide : 1 < 3)⟩ := by
  dsimp only
  set lamStar := distinctPartitionOfFinset {1, 2, 4, 5, 7, 8, 10, 13} (by decide)
  have hmiss2 : missingParts lamStar = {3, 6, 9, 11, 12} :=
    missingParts_distinctPartitionOfFinset_eq 13 (by decide) (by decide) (by decide) (by decide)
  have hm2 : distinctMex lamStar = 3 := by
    rw [distinctMex_eq_iff_of_pos (by decide), hmiss2]; decide
  have hcast0 := forbiddenVector_reticoloBasePartition.1
  have hcast2 := forbiddenVector_eval_eq hm2 (mus := [6, 9, 11, 12]) (by decide) (by decide)
    (fun x ↦ by rw [hmiss2]; simp only [List.mem_cons, List.not_mem_nil, or_false,
      Finset.mem_insert, Finset.mem_singleton]; omega)
    (by decide : evalVectorOfList 3 [6, 9, 11, 12] = [some 6, some 25, some 11])
    ![6, 25, 11] (by simp only [List.ofFn_succ, List.ofFn_zero]; rfl)
  have h1_diff : forbiddenVector reticoloBasePartition
      ⟨1, distinctMex_reticoloBasePartition ▸ (by decide : 1 < 3)⟩ ≠
      forbiddenVector lamStar ⟨1, hm2 ▸ (by decide : 1 < 3)⟩ := by
    rw [forbiddenVector_at_of_comp_eq distinctMex_reticoloBasePartition hcast0 1 (by decide)
        (w := (19 : ℕ∞)) rfl,
      forbiddenVector_at_of_comp_eq hm2 hcast2 1 (by decide) (w := (25 : ℕ∞)) rfl]
    exact mt ENat.natCast_inj.mp (by decide)
  refine ⟨by decide,
    mem_maxMissingUnrefinableOfLargestPartMex_distinct (by decide)
      missingParts_reticoloBasePartition (by decide) (by decide) (by decide)
      distinctMex_reticoloBasePartition,
    mem_unrefinableOfLargestPartMex_distinct (by decide) hmiss2 (by decide) (by decide) hm2,
    ?_, hm2, hcast0, hcast2,
    forbiddenVector_at_of_comp_eq distinctMex_reticoloBasePartition hcast0 2 (by decide)
      (w := (8 : ℕ∞)) rfl,
    h1_diff⟩
  rw [toFinset_parts_distinctPartitionOfFinset, toFinset_parts_reticoloBasePartition]; decide

/-- Counterexample showing necessity of the `w < λ_t` bound in insertion: on
`reticoloBasePartition ∈ \bar{U}(13, 3)` (`13` prime), `w = 19 = (p_λ)_1` is not a sum
`(p_λ)_j + (p_λ)_k` for `j ≠ k` different from `1`, yet adjoining `19` leaves `U(13, 3)`
(`largestPart = 19 ≠ 13`) and produces a refinable partition (`8 + 11 = 19`). -/
theorem counterexample_insertion_unbounded_refinable :
    let q := distinctPartitionOfFinset {1, 2, 4, 5, 7, 10, 13, 19} (by decide)
    Nat.Prime 13 ∧
      (⟨_, reticoloBasePartition⟩ : Σ N : ℕ, N.Partition) ∈
        maxMissingUnrefinableOfLargestPartMex 13 3 ∧
      forbiddenVector reticoloBasePartition
          ⟨1, distinctMex_reticoloBasePartition ▸ (by decide : 1 < 3)⟩ = (19 : ℕ∞) ∧
      (∀ j k : Fin 3, j ≠ k → j.1 ≠ 1 → k.1 ≠ 1 →
        forbiddenVector reticoloBasePartition
            (Fin.cast distinctMex_reticoloBasePartition.symm j) +
          forbiddenVector reticoloBasePartition
            (Fin.cast distinctMex_reticoloBasePartition.symm k) ≠ (19 : ℕ∞)) ∧
      q.parts.toFinset = insert 19 reticoloBasePartition.parts.toFinset ∧
      q.largestPart = 19 ∧
      IsRefinable q := by
  dsimp only
  have hcast0 := forbiddenVector_reticoloBasePartition.1
  refine ⟨by decide,
    mem_maxMissingUnrefinableOfLargestPartMex_distinct (by decide)
      missingParts_reticoloBasePartition (by decide) (by decide) (by decide)
      distinctMex_reticoloBasePartition,
    forbiddenVector_at_of_comp_eq distinctMex_reticoloBasePartition hcast0 1 (by decide)
      (w := (19 : ℕ∞)) rfl,
    fun j k hne hj1 hk1 ↦ ?_, ?_, ?_,
    isRefinable_distinctPartitionOfFinset {1, 2, 4, 5, 7, 10, 13, 19} (by decide) (L := 19)
      (a := 8) (b := 11) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)⟩
  · have hj := congrFun hcast0 j; have hk := congrFun hcast0 k
    dsimp only [Function.comp_apply] at hj hk
    rw [hj, hk]
    fin_cases j <;> fin_cases k <;> simp_all <;> norm_cast
  · rw [toFinset_parts_distinctPartitionOfFinset, toFinset_parts_reticoloBasePartition]; decide
  · rw [largestPart_distinctPartitionOfFinset]; decide

/-- Counterexample showing same-residue refinements can arise during iterated `U(λ_t, μ_1)`
insertion even with prime `λ_t` and `w < λ_t`: starting from
`λ₀ = (1, 2, 3, 4, 7, 8, 9, 13, 14, 19) ∈ \bar{U}(19, 5)` (`19` prime), inserting
`12 = (p_{λ₀})_2 < 19` gives `λ₁ = (1, 2, 3, 4, 7, 8, 9, 12, 13, 14, 19) ∈ U(19, 5)` with
`forbiddenVector = ![10, 6, 17, 18, 24]`. Here `w = 17 < 19` is not any sum
`(p_{λ₁})_j + (p_{λ₁})_k` for `j ≠ k`, yet inserting `17` produces a refinement (`6 + 11 = 17`).
-/
theorem counterexample_insertion_same_residue_refinable :
    let lam0 := distinctPartitionOfFinset {1, 2, 3, 4, 7, 8, 9, 13, 14, 19} (by decide)
    let lam1 := distinctPartitionOfFinset {1, 2, 3, 4, 7, 8, 9, 12, 13, 14, 19} (by decide)
    let q := distinctPartitionOfFinset {1, 2, 3, 4, 7, 8, 9, 12, 13, 14, 17, 19} (by decide)
    Nat.Prime 19 ∧
      (⟨_, lam0⟩ : Σ N : ℕ, N.Partition) ∈ maxMissingUnrefinableOfLargestPartMex 19 5 ∧
      (⟨_, lam1⟩ : Σ N : ℕ, N.Partition) ∈ unrefinableOfLargestPartMex 19 5 ∧
      lam1.parts.toFinset = insert 12 lam0.parts.toFinset ∧
      (∃ hm0 : distinctMex lam0 = 5,
        forbiddenVector lam0 ∘ Fin.cast hm0.symm = ![10, 6, 12, 18, 24]) ∧
      (∃ hm1 : distinctMex lam1 = 5,
        forbiddenVector lam1 ∘ Fin.cast hm1.symm = ![10, 6, 17, 18, 24] ∧
        forbiddenVector lam1 ⟨2, hm1 ▸ (by decide : 2 < 5)⟩ = (17 : ℕ∞) ∧
        ∀ j k : Fin 5, j ≠ k →
          forbiddenVector lam1 (Fin.cast hm1.symm j) +
            forbiddenVector lam1 (Fin.cast hm1.symm k) ≠ (17 : ℕ∞)) ∧
      q.parts.toFinset = insert 17 lam1.parts.toFinset ∧
      IsRefinable q := by
  dsimp only
  set lam0 := distinctPartitionOfFinset {1, 2, 3, 4, 7, 8, 9, 13, 14, 19} (by decide)
  set lam1 := distinctPartitionOfFinset {1, 2, 3, 4, 7, 8, 9, 12, 13, 14, 19} (by decide)
  have hmiss0 : missingParts lam0 = {5, 6, 10, 11, 12, 15, 16, 17, 18} :=
    missingParts_distinctPartitionOfFinset_eq 19 (by decide) (by decide) (by decide) (by decide)
  have hmiss1 : missingParts lam1 = {5, 6, 10, 11, 15, 16, 17, 18} :=
    missingParts_distinctPartitionOfFinset_eq 19 (by decide) (by decide) (by decide) (by decide)
  have hm0 : distinctMex lam0 = 5 := by rw [distinctMex_eq_iff_of_pos (by decide), hmiss0]; decide
  have hm1 : distinctMex lam1 = 5 := by rw [distinctMex_eq_iff_of_pos (by decide), hmiss1]; decide
  have hev0_a : evalVectorOfList 5 [6, 10, 11, 12] = [some 10, some 6, some 12, some 18, some 24] :=
    by decide
  have hev0_b : evalVectorOfList 5 [6, 10, 11, 12, 15, 16, 17, 18] =
      [some 10, some 6, some 12, some 18, some 24] := by
    rw [show ([6, 10, 11, 12, 15, 16, 17, 18] : List ℕ) = [6, 10, 11, 12] ++ [15, 16, 17, 18]
        from rfl,
      evalVectorOfList_append, hev0_a]
    decide
  have hev1_a : evalVectorOfList 5 [6, 10, 11] = [some 10, some 6, some 17, some 23, some 29] := by
    decide
  have hev1_b : evalVectorOfList 5 [6, 10, 11, 15, 16, 17, 18] =
      [some 10, some 6, some 17, some 18, some 24] := by
    rw [show ([6, 10, 11, 15, 16, 17, 18] : List ℕ) = [6, 10, 11] ++ [15, 16, 17, 18] from rfl,
      evalVectorOfList_append, hev1_a]
    decide
  have hcast0 := forbiddenVector_eval_eq hm0 (mus := [6, 10, 11, 12, 15, 16, 17, 18])
    (by decide) (by decide) (fun x ↦ by rw [hmiss0]; simp only [List.mem_cons, List.not_mem_nil,
      or_false, Finset.mem_insert, Finset.mem_singleton]; omega)
    hev0_b ![10, 6, 12, 18, 24] (by simp only [List.ofFn_succ, List.ofFn_zero]; rfl)
  have hcast1 := forbiddenVector_eval_eq hm1 (mus := [6, 10, 11, 15, 16, 17, 18])
    (by decide) (by decide) (fun x ↦ by rw [hmiss1]; simp only [List.mem_cons, List.not_mem_nil,
      or_false, Finset.mem_insert, Finset.mem_singleton]; omega)
    hev1_b ![10, 6, 17, 18, 24] (by simp only [List.ofFn_succ, List.ofFn_zero]; rfl)
  refine ⟨by decide,
    mem_maxMissingUnrefinableOfLargestPartMex_distinct (by decide) hmiss0 (by decide) (by decide)
      (by decide) hm0,
    mem_unrefinableOfLargestPartMex_distinct (by decide) hmiss1 (by decide) (by decide) hm1,
    ?_, ⟨hm0, hcast0⟩,
    ⟨hm1, hcast1, forbiddenVector_at_of_comp_eq hm1 hcast1 2 (by decide) (w := (17 : ℕ∞)) rfl, ?_⟩,
    ?_,
    isRefinable_distinctPartitionOfFinset {1, 2, 3, 4, 7, 8, 9, 12, 13, 14, 17, 19} (by decide)
      (L := 19) (a := 6) (b := 11) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)⟩
  · rw [toFinset_parts_distinctPartitionOfFinset, toFinset_parts_distinctPartitionOfFinset]; decide
  · intro j k hne
    have hj := congrFun hcast1 j; have hk := congrFun hcast1 k
    dsimp only [Function.comp_apply] at hj hk
    rw [hj, hk]
    fin_cases j <;> fin_cases k <;> simp_all <;> norm_cast
  · rw [toFinset_parts_distinctPartitionOfFinset, toFinset_parts_distinctPartitionOfFinset]; decide

/-- The 12-element lattice of added part sets extending `(1, 2, 4, 5, 7, 10, 13)` inside
`U(13, 3)`. -/
def reticoloAdditions : Finset (Finset ℕ) :=
  (({∅, {8}, {8, 11}} : Finset (Finset ℕ)) ×ˢ
    ({∅, {6}, {6, 9}, {6, 9, 12}} : Finset (Finset ℕ))).image fun p ↦ p.1 ∪ p.2

theorem reticoloAdditions_def : reticoloAdditions =
    (({∅, {8}, {8, 11}} : Finset (Finset ℕ)) ×ˢ
      ({∅, {6}, {6, 9}, {6, 9, 12}} : Finset (Finset ℕ))).image fun p ↦ p.1 ∪ p.2 := by rfl

theorem card_reticoloAdditions : reticoloAdditions.card = 12 := by decide

private lemma mem_reticoloAdditions_iff {S : Finset ℕ} :
    S ∈ reticoloAdditions ↔
      S ⊆ {6, 8, 9, 11, 12} ∧ (9 ∈ S → 6 ∈ S) ∧ (12 ∈ S → 9 ∈ S) ∧ (11 ∈ S → 8 ∈ S) :=
  ⟨(by decide : ∀ T ∈ reticoloAdditions, T ⊆ ({6, 8, 9, 11, 12} : Finset ℕ) ∧
      (9 ∈ T → 6 ∈ T) ∧ (12 ∈ T → 9 ∈ T) ∧ (11 ∈ T → 8 ∈ T)) S,
   fun ⟨hsub, h9, h12, h11⟩ ↦
     (by decide : ∀ T ∈ ({6, 8, 9, 11, 12} : Finset ℕ).powerset,
       (9 ∈ T → 6 ∈ T) → (12 ∈ T → 9 ∈ T) → (11 ∈ T → 8 ∈ T) → T ∈ reticoloAdditions)
       S (Finset.mem_powerset.mpr hsub) h9 h12 h11⟩

/-- Partition in `U(13, 3)` corresponding to an addition set `S ∈ reticoloAdditions`. -/
def reticoloPartition (S : Finset ℕ) (hS : S ∈ reticoloAdditions) :
    (∑ x ∈ ({1, 2, 4, 5, 7, 10, 13} : Finset ℕ) ∪ S, x).Partition :=
  distinctPartitionOfFinset ({1, 2, 4, 5, 7, 10, 13} ∪ S) fun x hx ↦
    (Finset.mem_union.mp hx).elim
      (fun hx1 ↦ (by decide : ∀ y ∈ ({1, 2, 4, 5, 7, 10, 13} : Finset ℕ), 0 < y) x hx1)
      fun hx2 ↦ (by decide : ∀ y ∈ ({6, 8, 9, 11, 12} : Finset ℕ), 0 < y) x
        ((mem_reticoloAdditions_iff.mp hS).1 hx2)

@[simp]
theorem toFinset_parts_reticoloPartition (S : Finset ℕ) (hS : S ∈ reticoloAdditions) :
    (reticoloPartition S hS).parts.toFinset = {1, 2, 4, 5, 7, 10, 13} ∪ S := by
  rw [reticoloPartition, toFinset_parts_distinctPartitionOfFinset]

@[simp]
theorem reticoloPartition_mem_distincts (S : Finset ℕ) (hS : S ∈ reticoloAdditions) :
    reticoloPartition S hS ∈
      Nat.Partition.distincts (∑ x ∈ ({1, 2, 4, 5, 7, 10, 13} : Finset ℕ) ∪ S, x) :=
  distinctPartitionOfFinset_mem_distincts _ _

/-- Exact characterization of `U(13, 3)`: a partition `q` of `N` belongs to
`unrefinableOfLargestPartMex 13 3` if and only if `q` has distinct parts and its part set equals
`{1, 2, 4, 5, 7, 10, 13} ∪ S` for some `S ∈ reticoloAdditions`. -/
theorem mem_unrefinableOfLargestPartMex_thirteen_three_iff {N : ℕ} {q : N.Partition} :
    (⟨N, q⟩ : Σ k : ℕ, k.Partition) ∈ unrefinableOfLargestPartMex 13 3 ↔
      q ∈ Nat.Partition.distincts N ∧
        ∃ S ∈ reticoloAdditions, q.parts.toFinset = {1, 2, 4, 5, 7, 10, 13} ∪ S := by
  constructor
  · intro hx
    obtain ⟨hq_u, hmex⟩ := mem_unrefinableOfLargestPartMex_iff.mp hx
    obtain ⟨hunref, hlp⟩ := mem_unrefinableOfLargestPart_iff.mp hq_u
    dsimp only at hmex hunref hlp
    have hq_dist := (isUnrefinable_iff.mp hunref).1
    have hpair := (isUnrefinable_iff_forall_pair_missingParts.mp hunref).2
    have hNpos := pos_weight_of_largestPart_pos (by omega : 0 < q.largestPart)
    have h13 : 13 ∈ q.parts := hlp ▸ Nat.Partition.largestPart_mem_parts hNpos q
    have h1 : 1 ∈ q.parts := mem_parts_of_pos_of_lt_distinctMex (by decide) (by omega)
    have h2 : 2 ∈ q.parts := mem_parts_of_pos_of_lt_distinctMex (by decide) (by omega)
    have h3M : 3 ∈ missingParts q :=
      hmex ▸ distinctMex_mem_missingParts (distinctMex_pos_iff.mp (by omega))
    have h10 : 10 ∈ q.parts := by_contra fun hn ↦
      hpair 3 h3M 10 (mem_missingParts_iff.mpr ⟨⟨by decide, by omega⟩, hn⟩) (by decide) h13
    have h7 : 7 ∈ q.parts := by_contra fun hn ↦
      hpair 3 h3M 7 (mem_missingParts_iff.mpr ⟨⟨by decide, by omega⟩, hn⟩) (by decide) h10
    have h4 : 4 ∈ q.parts := by_contra fun hn ↦
      hpair 3 h3M 4 (mem_missingParts_iff.mpr ⟨⟨by decide, by omega⟩, hn⟩) (by decide) h7
    have h5 : 5 ∈ q.parts := by_contra fun hn ↦ by
      have h5M := mem_missingParts_iff.mpr ⟨⟨by decide, by omega⟩, hn⟩
      exact hpair 5 h5M 8 (mem_missingParts_iff.mpr ⟨⟨by decide, by omega⟩,
        hpair 3 h3M 5 h5M (by decide)⟩) (by decide) h13
    let S := q.parts.toFinset \ {1, 2, 4, 5, 7, 10, 13}
    have hS_sub : S ⊆ {6, 8, 9, 11, 12} := fun x hx ↦ by
      rw [Finset.mem_sdiff, Multiset.mem_toFinset] at hx
      have := q.parts_pos hx.1; have := (Nat.Partition.le_largestPart_of_mem hx.1).trans_eq hlp
      have h3_not : 3 ∉ q.parts := (mem_missingParts_iff.mp h3M).2
      interval_cases x <;> simp_all
    have hmiss_imp : ∀ a b : ℕ, a ∈ ({6, 8, 9} : Finset ℕ) → 3 + a = b → b ∈ S → a ∈ S := by
      intro a b haP hsum hb; by_contra hnot
      have hbq : b ∈ q.parts := Multiset.mem_toFinset.mp (Finset.mem_sdiff.mp hb).1
      have haB := (by decide : ∀ y ∈ ({6, 8, 9} : Finset ℕ), 6 ≤ y ∧ y ≤ 9) a haP
      have ha_not : a ∉ q.parts := fun hap ↦ hnot (Finset.mem_sdiff.mpr
        ⟨Multiset.mem_toFinset.mpr hap, (by decide : ∀ y ∈ ({6, 8, 9} : Finset ℕ),
          y ∉ ({1, 2, 4, 5, 7, 10, 13} : Finset ℕ)) a haP⟩)
      exact hpair 3 h3M a (mem_missingParts_iff.mpr ⟨⟨by omega, by omega⟩, ha_not⟩)
        (by omega) (hsum ▸ hbq)
    have hS_mem : S ∈ reticoloAdditions := mem_reticoloAdditions_iff.mpr
      ⟨hS_sub, fun h9 ↦ hmiss_imp 6 9 (by decide) rfl h9,
        fun h12 ↦ hmiss_imp 9 12 (by decide) rfl h12,
        fun h11 ↦ hmiss_imp 8 11 (by decide) rfl h11⟩
    have hF_eq : q.parts.toFinset = {1, 2, 4, 5, 7, 10, 13} ∪ S := by
      ext x; rw [Finset.mem_union, Finset.mem_sdiff, Multiset.mem_toFinset]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun hx ↦ ?_, ?_⟩
      · by_cases hb : x = 1 ∨ x = 2 ∨ x = 4 ∨ x = 5 ∨ x = 7 ∨ x = 10 ∨ x = 13
        · exact Or.inl hb
        · exact Or.inr ⟨hx, hb⟩
      · rintro ((rfl | rfl | rfl | rfl | rfl | rfl | rfl) | ⟨hx, _⟩) <;>
          first | exact h1 | exact h2 | exact h4 | exact h5 | exact h7 | exact h10 | exact h13 |
            exact hx
    exact ⟨hq_dist, S, hS_mem, hF_eq⟩
  · rintro ⟨hq_dist, S, hS, hF_eq⟩
    obtain ⟨hS_sub, h9, h12, h11⟩ := mem_reticoloAdditions_iff.mp hS
    have hpool_le : ∀ y ∈ ({6, 8, 9, 11, 12} : Finset ℕ), y ≤ 13 := by decide
    have h3_notS : 3 ∉ S := fun h3 ↦ absurd (hS_sub h3) (by decide)
    have hlp : q.largestPart = 13 := by
      rw [Nat.Partition.largestPart_def, hF_eq]
      have hmax : (({1, 2, 4, 5, 7, 10, 13} : Finset ℕ) ∪ S).max = some 13 :=
        le_antisymm (Finset.max_le fun x hx ↦ WithBot.coe_le_coe.mpr
          ((Finset.mem_union.mp hx).elim
            (fun hx1 ↦ (by decide : ∀ y ∈ ({1, 2, 4, 5, 7, 10, 13} : Finset ℕ), y ≤ 13) x hx1)
            fun hx2 ↦ hpool_le x (hS_sub hx2))) (Finset.le_max (by simp))
      rw [hmax]; rfl
    have hmiss : missingParts q = {3} ∪ ({6, 8, 9, 11, 12} \ S) := by
      ext x; rw [mem_missingParts_iff, hlp, ← Multiset.mem_toFinset, hF_eq]
      rcases le_or_gt x 13 with hle | hgt
      · have hx14 : x < 14 := by omega
        interval_cases x <;> simp [h3_notS]
      · have hx_pool : x ∉ ({6, 8, 9, 11, 12} : Finset ℕ) :=
          fun hx ↦ by have := hpool_le x hx; omega
        simp [hx_pool]; omega
    have hm : distinctMex q = 3 := by
      rw [distinctMex_eq_iff_of_pos (by decide), hmiss]
      refine ⟨by simp, fun x hx ↦ ?_⟩
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_sdiff, Finset.mem_insert] at hx
      omega
    have hunref : IsUnrefinable q := by
      rw [isUnrefinable_iff_forall_pair_missingParts]
      refine ⟨hq_dist, fun a ha b hb hab hab_mem ↦ ?_⟩
      rw [hmiss] at ha hb; rw [← Multiset.mem_toFinset, hF_eq] at hab_mem
      have hsubP : ∀ {u}, u ∈ ({3} ∪ ({6, 8, 9, 11, 12} \ S) : Finset ℕ) →
          u ∈ ({3, 6, 8, 9, 11, 12} : Finset ℕ) := fun {u} hu ↦
        (Finset.mem_union.mp hu).elim (fun h ↦ by rw [Finset.mem_singleton.mp h]; decide)
          fun h ↦ Finset.mem_insert_of_mem (Finset.mem_sdiff.mp h).1
      have habP : a + b ∈ ({1, 2, 4, 5, 7, 10, 13, 6, 8, 9, 11, 12} : Finset ℕ) :=
        (Finset.mem_union.mp hab_mem).elim
          (fun h ↦ (by decide : ∀ y ∈ ({1, 2, 4, 5, 7, 10, 13} : Finset ℕ),
            y ∈ ({1, 2, 4, 5, 7, 10, 13, 6, 8, 9, 11, 12} : Finset ℕ)) _ h)
          fun h ↦ (by decide : ∀ y ∈ ({6, 8, 9, 11, 12} : Finset ℕ),
            y ∈ ({1, 2, 4, 5, 7, 10, 13, 6, 8, 9, 11, 12} : Finset ℕ)) _ (hS_sub h)
      have hcases := (by decide : ∀ x ∈ ({3, 6, 8, 9, 11, 12} : Finset ℕ),
        ∀ y ∈ ({3, 6, 8, 9, 11, 12} : Finset ℕ), x < y →
          x + y ∈ ({1, 2, 4, 5, 7, 10, 13, 6, 8, 9, 11, 12} : Finset ℕ) →
          (x = 3 ∧ y = 6 ∧ x + y = 9) ∨ (x = 3 ∧ y = 8 ∧ x + y = 11) ∨
            (x = 3 ∧ y = 9 ∧ x + y = 12)) a (hsubP ha) b (hsubP hb) hab habP
      have hb_notS : b ∉ S := (Finset.mem_union.mp hb).elim
        (fun h ↦ (Finset.mem_singleton.mp h) ▸ h3_notS) fun h ↦ (Finset.mem_sdiff.mp h).2
      rcases hcases with ⟨_, rfl, heq⟩ | ⟨_, rfl, heq⟩ | ⟨_, rfl, heq⟩
      · exact hb_notS (h9 ((Finset.mem_union.mp (heq ▸ hab_mem)).resolve_left (by decide)))
      · exact hb_notS (h11 ((Finset.mem_union.mp (heq ▸ hab_mem)).resolve_left (by decide)))
      · exact hb_notS (h12 ((Finset.mem_union.mp (heq ▸ hab_mem)).resolve_left (by decide)))
    exact mem_unrefinableOfLargestPartMex_iff.mpr
      ⟨mem_unrefinableOfLargestPart_iff.mpr ⟨hunref, hlp⟩, hm⟩

private lemma reticoloPartition_mem_unrefinableMex {S : Finset ℕ} (hS : S ∈ reticoloAdditions) :
    (⟨_, reticoloPartition S hS⟩ : Σ k : ℕ, k.Partition) ∈
      unrefinableOfLargestPartMex 13 3 :=
  mem_unrefinableOfLargestPartMex_thirteen_three_iff.mpr
    ⟨reticoloPartition_mem_distincts S hS, S, hS, toFinset_parts_reticoloPartition S hS⟩

/-- Unique element of `\bar{U}(13, 3)`: `\bar{U}(13, 3) = {⟨42, (1, 2, 4, 5, 7, 10, 13)⟩}`. -/
theorem maxMissingUnrefinableOfLargestPartMex_thirteen_three :
    maxMissingUnrefinableOfLargestPartMex 13 3 = {⟨_, reticoloBasePartition⟩} := by
  ext ⟨N, p⟩
  rw [mem_maxMissingUnrefinableOfLargestPartMex_iff, mem_maxMissingUnrefinableOfLargestPart_iff,
    isMaxMissingUnrefinable_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨⟨⟨hunref, hmiss_lp⟩, hlp⟩, hmex⟩ ↦ ?_, fun h ↦ ?_⟩
  · dsimp only at hunref hmiss_lp hlp hmex
    obtain ⟨hp_dist, S, hS, hparts⟩ := mem_unrefinableOfLargestPartMex_thirteen_three_iff.mp
      (mem_unrefinableOfLargestPartMex_iff.mpr
        ⟨mem_unrefinableOfLargestPart_iff.mpr ⟨hunref, hlp⟩, hmex⟩)
    have hdisj : Disjoint ({1, 2, 4, 5, 7, 10, 13} : Finset ℕ) S := Finset.disjoint_left.mpr
      fun y hy1 hy2 ↦ (by decide : ∀ z ∈ ({6, 8, 9, 11, 12} : Finset ℕ),
        z ∉ ({1, 2, 4, 5, 7, 10, 13} : Finset ℕ)) y ((mem_reticoloAdditions_iff.mp hS).1 hy2) hy1
    have hcard_p := congrArg Finset.card hparts
    rw [card_toFinset_parts_of_mem_distincts hp_dist,
      Finset.card_union_of_disjoint hdisj] at hcard_p
    have hbase_c : ({1, 2, 4, 5, 7, 10, 13} : Finset ℕ).card = 7 := by decide
    have hsum := card_missingParts_add_card_parts hp_dist
    have hS0 : S = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [hS0, Finset.union_empty] at hparts
    refine (sigma_mk_distinct_eq_iff hp_dist (distinctPartitionOfFinset_mem_distincts _ _)).mpr ?_
    rw [hparts, ← reticoloBasePartition_def, toFinset_parts_reticoloBasePartition]
  · cases h
    have hmem : (⟨_, reticoloBasePartition⟩ : Σ k : ℕ, k.Partition) ∈
        unrefinableOfLargestPartMex 13 3 :=
      mem_unrefinableOfLargestPartMex_thirteen_three_iff.mpr
        ⟨reticoloBasePartition_def ▸ distinctPartitionOfFinset_mem_distincts _ _,
          ∅, by decide, by rw [Finset.union_empty, toFinset_parts_reticoloBasePartition]⟩
    obtain ⟨hp_u, hmex⟩ := mem_unrefinableOfLargestPartMex_iff.mp hmem
    obtain ⟨hunref, hlp⟩ := mem_unrefinableOfLargestPart_iff.mp hp_u
    dsimp only at hmex hunref hlp
    exact ⟨⟨⟨hunref, by rw [missingParts_reticoloBasePartition, hlp]; decide⟩, hlp⟩, hmex⟩

/-- Exact count `#U(13, 3) = 12`. -/
theorem ncard_unrefinableOfLargestPartMex_thirteen_three :
    (unrefinableOfLargestPartMex 13 3).ncard = 12 := by
  let f : Finset ℕ → Σ N : ℕ, N.Partition := fun S ↦
    if hS : S ∈ reticoloAdditions then ⟨_, reticoloPartition S hS⟩ else ⟨_, completePartition 0⟩
  have hf_eq : ∀ {S : Finset ℕ} (hS : S ∈ reticoloAdditions),
      f S = ⟨_, reticoloPartition S hS⟩ := fun hS ↦ by dsimp only [f]; split_ifs; rfl
  have himg : f '' (reticoloAdditions : Set (Finset ℕ)) = unrefinableOfLargestPartMex 13 3 := by
    ext ⟨N, q⟩; simp only [Set.mem_image, Finset.mem_coe]
    refine ⟨fun ⟨S, hS, heq⟩ ↦ ?_, fun hq ↦ ?_⟩
    · rw [hf_eq hS] at heq; exact heq ▸ reticoloPartition_mem_unrefinableMex hS
    · obtain ⟨hq_dist, S, hS, hparts⟩ := mem_unrefinableOfLargestPartMex_thirteen_three_iff.mp hq
      refine ⟨S, hS, ?_⟩; rw [hf_eq hS]
      refine (sigma_mk_distinct_eq_iff (reticoloPartition_mem_distincts S hS) hq_dist).mpr ?_
      rw [toFinset_parts_reticoloPartition, hparts]
  have hinj : Set.InjOn f (reticoloAdditions : Set (Finset ℕ)) := by
    intro S₁ h₁ S₂ h₂ heq; rw [Finset.mem_coe] at h₁ h₂; rw [hf_eq h₁, hf_eq h₂] at heq
    have hparts := congrArg (fun z : Σ N : ℕ, N.Partition ↦ z.2.parts.toFinset) heq
    dsimp only at hparts
    rw [toFinset_parts_reticoloPartition, toFinset_parts_reticoloPartition] at hparts
    have hdisj : ∀ S ∈ reticoloAdditions, Disjoint ({1, 2, 4, 5, 7, 10, 13} : Finset ℕ) S :=
      fun S hS ↦ Finset.disjoint_left.mpr fun x hx1 hx2 ↦
        (by decide : ∀ y ∈ ({6, 8, 9, 11, 12} : Finset ℕ),
          y ∉ ({1, 2, 4, 5, 7, 10, 13} : Finset ℕ)) x ((mem_reticoloAdditions_iff.mp hS).1 hx2) hx1
    rw [← Finset.union_sdiff_cancel_left (hdisj S₁ h₁),
      ← Finset.union_sdiff_cancel_left (hdisj S₂ h₂), hparts]
  rw [← himg, hinj.ncard_image, Set.ncard_coe_finset, card_reticoloAdditions]

/-- One directed insertion edge step in the `(13, 3)` lattice `reticoloAdditions`. -/
def ReticoloStep (S₁ S₂ : Finset ℕ) : Prop :=
  S₁ ∈ reticoloAdditions ∧ S₂ ∈ reticoloAdditions ∧ ∃ w : ℕ, w ∉ S₁ ∧ S₂ = insert w S₁

theorem reticoloStep_def (S₁ S₂ : Finset ℕ) : ReticoloStep S₁ S₂ =
    (S₁ ∈ reticoloAdditions ∧ S₂ ∈ reticoloAdditions ∧
      ∃ w : ℕ, w ∉ S₁ ∧ S₂ = insert w S₁) := by rfl

@[simp]
theorem reticoloStep_iff {S₁ S₂ : Finset ℕ} : ReticoloStep S₁ S₂ ↔
    S₁ ∈ reticoloAdditions ∧ S₂ ∈ reticoloAdditions ∧
      ∃ w : ℕ, w ∉ S₁ ∧ S₂ = insert w S₁ := by rfl

/-- Every directed edge in `reticoloAdditions` is realized by
`insert_mem_unrefinableOfLargestPartMex`. -/
theorem reticoloStep_via_insertion {S₁ S₂ : Finset ℕ} (hstep : ReticoloStep S₁ S₂) :
    ∃ (h₁ : S₁ ∈ reticoloAdditions) (h₂ : S₂ ∈ reticoloAdditions) (w : ℕ),
      S₂ = insert w S₁ ∧
      w < 13 ∧ w ∈ missingParts (reticoloPartition S₁ h₁) ∧ w ≠ 3 ∧
      (∀ a ∈ missingParts (reticoloPartition S₁ h₁) \ {w},
        ∀ b ∈ missingParts (reticoloPartition S₁ h₁) \ {w}, a < b → a + b ≠ w) ∧
      ∃ q : ((∑ x ∈ ({1, 2, 4, 5, 7, 10, 13} : Finset ℕ) ∪ S₁, x) + w).Partition,
        (⟨_, q⟩ : Σ k : ℕ, k.Partition) = ⟨_, reticoloPartition S₂ h₂⟩ ∧
        (⟨_, q⟩ : Σ k : ℕ, k.Partition) ∈ unrefinableOfLargestPartMex 13 3 := by
  obtain ⟨h₁, h₂, w, hw_not, rfl⟩ := hstep
  have hmem₁ := reticoloPartition_mem_unrefinableMex h₁
  obtain ⟨hp_u₂, _⟩ := mem_unrefinableOfLargestPartMex_iff.mp
    (reticoloPartition_mem_unrefinableMex h₂)
  obtain ⟨hunref₂, hlp₂⟩ := mem_unrefinableOfLargestPart_iff.mp hp_u₂
  have hlp₁ : (reticoloPartition S₁ h₁).largestPart = 13 :=
    (mem_unrefinableOfLargestPart_iff.mp (mem_unrefinableOfLargestPartMex_iff.mp hmem₁).1).2
  dsimp only at hunref₂ hlp₂ hlp₁
  have hw_pool : w ∈ ({6, 8, 9, 11, 12} : Finset ℕ) :=
    (mem_reticoloAdditions_iff.mp h₂).1 (Finset.mem_insert_self w S₁)
  obtain ⟨hw1, hwL, hw3⟩ :=
    (by decide : ∀ y ∈ ({6, 8, 9, 11, 12} : Finset ℕ), 1 ≤ y ∧ y < 13 ∧ y ≠ 3) w hw_pool
  have hwM : w ∈ missingParts (reticoloPartition S₁ h₁) := by
    refine mem_missingParts_iff.mpr ⟨⟨hw1, by omega⟩, ?_⟩
    rw [← Multiset.mem_toFinset, toFinset_parts_reticoloPartition, Finset.mem_union]
    rintro (hw_base | hw_s)
    · exact (by decide : ∀ y ∈ ({6, 8, 9, 11, 12} : Finset ℕ),
        y ∉ ({1, 2, 4, 5, 7, 10, 13} : Finset ℕ)) w hw_pool hw_base
    · exact hw_not hw_s
  have hnoSum : ∀ a ∈ missingParts (reticoloPartition S₁ h₁) \ {w},
      ∀ b ∈ missingParts (reticoloPartition S₁ h₁) \ {w}, a < b → a + b ≠ w := by
    intro a ha b hb hab hsum
    have hmiss₂ : ∀ {u}, u ∈ missingParts (reticoloPartition S₁ h₁) \ {w} →
        u ∈ missingParts (reticoloPartition (insert w S₁) h₂) := fun {u} hu ↦ by
      obtain ⟨huM, huw⟩ := Finset.mem_sdiff.mp hu
      have hu_lt := lt_largestPart_of_mem_missingParts huM
      rw [mem_missingParts_iff, hlp₂, ← Multiset.mem_toFinset, toFinset_parts_reticoloPartition,
        Finset.mem_union]
      refine ⟨⟨pos_of_mem_missingParts huM, by omega⟩, ?_⟩
      rintro (hu_base | hu_ins)
      · exact (mem_missingParts_iff.mp huM).2 (Multiset.mem_toFinset.mp
          (by rw [toFinset_parts_reticoloPartition]; exact Finset.mem_union_left _ hu_base))
      · rcases Finset.mem_insert.mp hu_ins with rfl | hu_s
        · exact (Finset.notMem_singleton.mp huw) rfl
        · exact (mem_missingParts_iff.mp huM).2 (Multiset.mem_toFinset.mp
            (by rw [toFinset_parts_reticoloPartition]; exact Finset.mem_union_right _ hu_s))
    have hw_part₂ : w ∈ (reticoloPartition (insert w S₁) h₂).parts := by
      rw [← Multiset.mem_toFinset, toFinset_parts_reticoloPartition]
      exact Finset.mem_union_right _ (Finset.mem_insert_self w S₁)
    exact (isUnrefinable_iff_forall_pair_missingParts.mp hunref₂).2 a (hmiss₂ ha) b (hmiss₂ hb) hab
      (hsum ▸ hw_part₂)
  obtain ⟨q, hq_mem, hq_parts, _⟩ :=
    insert_mem_unrefinableOfLargestPartMex hmem₁ hwL hwM hw3 hnoSum
  have hq_dist := (isUnrefinable_iff.mp (mem_unrefinableOfLargestPart_iff.mp
    (mem_unrefinableOfLargestPartMex_iff.mp hq_mem).1).1).1
  have hq_eq : (⟨_, q⟩ : Σ k : ℕ, k.Partition) = ⟨_, reticoloPartition (insert w S₁) h₂⟩ := by
    refine (sigma_mk_distinct_eq_iff hq_dist
      (reticoloPartition_mem_distincts (insert w S₁) h₂)).mpr ?_
    rw [hq_parts, toFinset_parts_reticoloPartition, toFinset_parts_reticoloPartition,
      Finset.union_insert]
  exact ⟨h₁, h₂, w, rfl, hwL, hwM, hw3, hnoSum, q, hq_eq, hq_mem⟩

/-- Every set reachable along a directed path from `∅` in `reticoloAdditions` gives a partition
in `U(13, 3)`, and every `S ∈ reticoloAdditions` lies on a directed path from `∅` to
`{6, 8, 9, 11, 12}` (including the horizontal chain `∅ → {6} → {6, 9} → {6, 9, 12}` and
vertical chain `∅ → {8} → {8, 11}`). -/
theorem reticolo_path_preserves_unrefinable :
    (∀ S : Finset ℕ, Relation.ReflTransGen ReticoloStep ∅ S →
      ∃ hS : S ∈ reticoloAdditions,
        (⟨_, reticoloPartition S hS⟩ : Σ k : ℕ, k.Partition) ∈
          unrefinableOfLargestPartMex 13 3) ∧
    (∀ S ∈ reticoloAdditions,
      Relation.ReflTransGen ReticoloStep ∅ S ∧
        Relation.ReflTransGen ReticoloStep S {6, 8, 9, 11, 12}) ∧
    ReticoloStep ∅ {6} ∧ ReticoloStep {6} {6, 9} ∧ ReticoloStep {6, 9} {6, 9, 12} ∧
    ReticoloStep ∅ {8} ∧ ReticoloStep {8} {8, 11} := by
  have h1 : ∀ S : Finset ℕ, Relation.ReflTransGen ReticoloStep ∅ S →
      ∃ hS : S ∈ reticoloAdditions,
        (⟨_, reticoloPartition S hS⟩ : Σ k : ℕ, k.Partition) ∈
          unrefinableOfLargestPartMex 13 3 := fun S hpath ↦ by
    have hS : S ∈ reticoloAdditions := by
      induction hpath with
      | refl => decide
      | tail _ hstep _ => exact hstep.2.1
    exact ⟨hS, reticoloPartition_mem_unrefinableMex hS⟩
  have h2 : ∀ S ∈ reticoloAdditions,
      Relation.ReflTransGen ReticoloStep ∅ S ∧
        Relation.ReflTransGen ReticoloStep S {6, 8, 9, 11, 12} := by
    have hrow : ∀ A ∈ ({∅, {8}, {8, 11}} : Finset (Finset ℕ)),
        Relation.ReflTransGen ReticoloStep A (A ∪ {6}) ∧
        Relation.ReflTransGen ReticoloStep (A ∪ {6}) (A ∪ {6, 9}) ∧
        Relation.ReflTransGen ReticoloStep (A ∪ {6, 9}) (A ∪ {6, 9, 12}) := fun A hA ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hA
      rcases hA with rfl | rfl | rfl <;>
        exact ⟨Relation.ReflTransGen.single ⟨by decide, by decide, 6, by decide, by decide⟩,
          Relation.ReflTransGen.single ⟨by decide, by decide, 9, by decide, by decide⟩,
          Relation.ReflTransGen.single ⟨by decide, by decide, 12, by decide, by decide⟩⟩
    have hcol : ∀ B ∈ ({∅, {6}, {6, 9}, {6, 9, 12}} : Finset (Finset ℕ)),
        Relation.ReflTransGen ReticoloStep B ({8} ∪ B) ∧
        Relation.ReflTransGen ReticoloStep ({8} ∪ B) ({8, 11} ∪ B) := fun B hB ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hB
      rcases hB with rfl | rfl | rfl | rfl <;>
        exact ⟨Relation.ReflTransGen.single ⟨by decide, by decide, 8, by decide, by decide⟩,
          Relation.ReflTransGen.single ⟨by decide, by decide, 11, by decide, by decide⟩⟩
    intro S hS; rw [reticoloAdditions_def, Finset.mem_image] at hS
    rcases hS with ⟨⟨A, B⟩, hAB, rfl⟩; obtain ⟨hA, hB⟩ := Finset.mem_product.mp hAB
    obtain ⟨hr1, hr2, hr3⟩ := hrow A hA
    have hhoriz : Relation.ReflTransGen ReticoloStep A (A ∪ B) ∧
        Relation.ReflTransGen ReticoloStep (A ∪ B) (A ∪ {6, 9, 12}) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hB
      rcases hB with rfl | rfl | rfl | rfl
      · simpa only [Finset.union_empty] using ⟨.refl, (hr1.trans hr2).trans hr3⟩
      · exact ⟨hr1, hr2.trans hr3⟩
      · exact ⟨hr1.trans hr2, hr3⟩
      · exact ⟨(hr1.trans hr2).trans hr3, .refl⟩
    obtain ⟨hc01, hc02⟩ := hcol ∅ (by decide)
    obtain ⟨hct1, hct2⟩ := hcol {6, 9, 12} (by decide)
    rw [show ({8, 11} ∪ {6, 9, 12} : Finset ℕ) = {6, 8, 9, 11, 12} by decide] at hct2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl
    · refine ⟨hhoriz.1, hhoriz.2.trans ((by simpa [Finset.empty_union] using hct1.trans hct2))⟩
    · exact ⟨(by simpa [Finset.union_empty] using hc01 :
        Relation.ReflTransGen ReticoloStep ∅ {8}).trans hhoriz.1, hhoriz.2.trans hct2⟩
    · refine ⟨(by simpa [Finset.union_empty] using hc01.trans hc02 :
        Relation.ReflTransGen ReticoloStep ∅ {8, 11}).trans hhoriz.1, ?_⟩
      simpa [show ({8, 11} ∪ {6, 9, 12} : Finset ℕ) = {6, 8, 9, 11, 12} by decide] using hhoriz.2
  exact ⟨h1, h2, ⟨by decide, by decide, 6, by decide, by decide⟩,
    ⟨by decide, by decide, 9, by decide, by decide⟩,
    ⟨by decide, by decide, 12, by decide, by decide⟩,
    ⟨by decide, by decide, 8, by decide, by decide⟩,
    ⟨by decide, by decide, 11, by decide, by decide⟩⟩

end MexDecompositionAndReticolo

end Papers.arxiv_2601_10227
