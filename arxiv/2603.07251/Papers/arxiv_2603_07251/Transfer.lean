module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krishnendu Paul, Shameek Paul, "$\{\pm
   1\}$-weighted zero-sum constants", arXiv:2603.07251 (v1), https://arxiv.org/abs/2603.07251.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_07251.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.BigOperators

/-!
# Semilinear Transfer and Sequence Translation Invariance

This module formalizes semilinear/linear/ring transfer for doubly-weighted zero-sum predicates
together with sequence translation $S + x = (x_1 + x, \dots, x_k + x)$ and Observation 1.1 from
Section 1 of Krishnendu Paul and Shameek Paul,
*$\{\pm 1\}$-weighted zero-sum constants* (`arXiv:2603.07251v1`).

## Main declarations

- **Semilinear, linear & ring transfer**: `IsDoublyWeightedZeroSum.map`,
  `IsDoublyWeightedZeroSum.of_map_injective`, `isDoublyWeightedZeroSum_map_iff_of_injective`,
  `hasDoublyWeightedZeroSumSubseq_map_iff_of_injective`,
  `hasDoublyWeightedConsecZeroSum_map_iff_of_injective`,
  `hasDoublyWeightedZeroSumSubseqOfLength_map_iff_of_injective`,
  `hasWeightedZeroSumSubseqOfLength_map_iff_of_injective`,
  `isDoublyWeightedZeroSum_map_linearEquiv_iff`,
  `hasDoublyWeightedZeroSumSubseq_map_linearEquiv_iff`,
  `hasDoublyWeightedConsecZeroSum_map_linearEquiv_iff`,
  `hasDoublyWeightedZeroSumSubseqOfLength_map_linearEquiv_iff`,
  `hasWeightedZeroSumSubseqOfLength_map_linearEquiv_iff`, and `*_map_ringEquiv_iff`.
- **Sequence translation**: `translateSeq`, `sum_smul_translateSeq`,
  `IsDoublyWeightedZeroSum.translateSeq`, `isDoublyWeightedZeroSum_translateSeq_iff`,
  `hasDoublyWeightedZeroSumSubseq_translateSeq_iff`,
  `hasDoublyWeightedConsecZeroSum_translateSeq_iff`, and
  `hasDoublyWeightedZeroSumSubseqOfLength_translateSeq_iff`.

## Source correspondence

Corresponds to Section 1 (, lines 67–74) of
`Plus_minus_1.tex` (`arXiv:2603.07251v1`):
- Definition of translate $S + x$: `translateSeq`.
-  (Observation 1.1, lines 69–74): `sum_smul_translateSeq`,
  `IsDoublyWeightedZeroSum.translateSeq`, `isDoublyWeightedZeroSum_translateSeq_iff`,
  `hasDoublyWeightedZeroSumSubseq_translateSeq_iff`,
  `hasDoublyWeightedConsecZeroSum_translateSeq_iff`,
  `hasDoublyWeightedZeroSumSubseqOfLength_translateSeq_iff`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators List

namespace Papers.arxiv_2603_07251

section Helpers

private lemma exists_sublist_of_sublist_map {α β : Type*} (f : α → β) :
    ∀ {S : List α} {T' : List β}, T' <+ S.map f → ∃ T, T <+ S ∧ T.map f = T'
  | [], _, h => by obtain rfl := List.sublist_nil.mp h; exact ⟨[], List.Sublist.refl [], rfl⟩
  | _ :: _, [], _ => ⟨[], List.nil_sublist _, rfl⟩
  | a :: S, _ :: _, h => by
    rw [List.map_cons] at h
    cases h with
    | cons _ hd =>
      rcases exists_sublist_of_sublist_map f hd with ⟨T, hTS, hm⟩
      exact ⟨T, List.Sublist.cons a hTS, hm⟩
    | cons_cons _ hk =>
      rcases exists_sublist_of_sublist_map f hk with ⟨T, hTS, hm⟩
      exact ⟨a :: T, List.Sublist.cons_cons a hTS, by simp [hm]⟩

private lemma exists_infix_of_infix_map {α β : Type*} (f : α → β) {S : List α} {T' : List β}
    (h : T' <:+: S.map f) : ∃ T, T <:+: S ∧ T.map f = T' := by
  rcases h with ⟨L', R', hLR⟩
  exact ⟨(S.drop L'.length).take T'.length, List.infix_iff_prefix_suffix.mpr
    ⟨S.drop L'.length, List.take_prefix _ _, List.drop_suffix _ _⟩,
    by rw [List.map_take, List.map_drop, ← hLR, List.append_assoc, List.drop_left, List.take_left]⟩

end Helpers

section Transfer

section Semilinear

variable {R R' M N : Type*} [Semiring R] [Semiring R'] [AddCommMonoid M] [AddCommMonoid N]
  [Module R M] [Module R' N] {σ : R →+* R'}

/-- Pushing forward `IsDoublyWeightedZeroSum` along a semilinear map. -/
theorem IsDoublyWeightedZeroSum.map (f : M →ₛₗ[σ] N) {A B : Set R} {A' B' : Set R'}
    (hA : σ '' A ⊆ A') (hB : σ '' B ⊆ B') {S : List M}
    (hS : IsDoublyWeightedZeroSum A B S) : IsDoublyWeightedZeroSum A' B' (S.map f) := by
  rw [isDoublyWeightedZeroSum_iff] at hS ⊢
  rcases hS with ⟨a, b, ha, hb, hsum, hscal⟩
  refine ⟨fun i ↦ σ (a (i.cast (List.length_map f))),
    fun i ↦ σ (b (i.cast (List.length_map f))),
    fun i ↦ hA ⟨_, ha _, rfl⟩, fun i ↦ hB ⟨_, hb _, rfl⟩, ?_, ?_⟩
  · refine (Fintype.sum_equiv (finCongr (List.length_map f)) _
      (fun i : Fin S.length ↦ σ (a i) • f S[i]) fun i ↦ by simp).trans ?_
    have hmap : ∑ i : Fin S.length, σ (a i) • f S[i] = f (∑ i : Fin S.length, a i • S[i]) := by
      rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ (f.map_smulₛₗ (a i) S[i]).symm
    rw [hmap, hsum, map_zero]
  · refine (Fintype.sum_equiv (finCongr (List.length_map f)) _
      (fun i : Fin S.length ↦ σ (b i) * σ (a i)) fun i ↦ by simp).trans ?_
    have hmap : ∑ i : Fin S.length, σ (b i) * σ (a i) = σ (∑ i : Fin S.length, b i * a i) := by
      rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ (σ.map_mul (b i) (a i)).symm
    rw [hmap, hscal, map_zero]

/-- Pulling back `IsDoublyWeightedZeroSum` along an injective semilinear map and injective ring
homomorphism. -/
theorem IsDoublyWeightedZeroSum.of_map_injective {f : M →ₛₗ[σ] N} (hf : Function.Injective f)
    (hσ : Function.Injective σ) {A B : Set R} {S : List M}
    (h : IsDoublyWeightedZeroSum (σ '' A) (σ '' B) (S.map f)) :
    IsDoublyWeightedZeroSum A B S := by
  classical
  rw [isDoublyWeightedZeroSum_iff] at h ⊢
  rcases h with ⟨a', b', ha', hb', hsum, hscal⟩
  choose a ha hσa using fun i : Fin S.length ↦ ha' (i.cast (List.length_map f).symm)
  choose b hb hσb using fun i : Fin S.length ↦ hb' (i.cast (List.length_map f).symm)
  refine ⟨a, b, ha, hb, hf ?_, hσ ?_⟩
  · rw [map_zero, map_sum]
    exact (Fintype.sum_equiv (finCongr (List.length_map f).symm) _ _ fun i ↦ by
      rw [f.map_smulₛₗ, hσa]; simp).trans hsum
  · rw [map_zero, map_sum]
    exact (Fintype.sum_equiv (finCongr (List.length_map f).symm) _ _ fun i ↦ by
      rw [σ.map_mul, hσb, hσa]; rfl).trans hscal

/-- Equivalence of `IsDoublyWeightedZeroSum` under an injective semilinear map and injective ring
homomorphism. -/
theorem isDoublyWeightedZeroSum_map_iff_of_injective {f : M →ₛₗ[σ] N} (hf : Function.Injective f)
    (hσ : Function.Injective σ) {A B : Set R} {S : List M} :
    IsDoublyWeightedZeroSum (σ '' A) (σ '' B) (S.map f) ↔ IsDoublyWeightedZeroSum A B S :=
  ⟨IsDoublyWeightedZeroSum.of_map_injective hf hσ, fun h ↦ h.map f Set.Subset.rfl Set.Subset.rfl⟩

/-- Equivalence of `HasDoublyWeightedZeroSumSubseq` under an injective semilinear map and injective
ring homomorphism. -/
theorem hasDoublyWeightedZeroSumSubseq_map_iff_of_injective {f : M →ₛₗ[σ] N}
    (hf : Function.Injective f) (hσ : Function.Injective σ) {A B : Set R} {S : List M} :
    HasDoublyWeightedZeroSumSubseq (σ '' A) (σ '' B) (S.map f) ↔
      HasDoublyWeightedZeroSumSubseq A B S := by
  simp only [hasDoublyWeightedZeroSumSubseq_iff]
  exact ⟨fun ⟨_, hne, hsub, hT'⟩ ↦ let ⟨T, hTS, hmap⟩ := exists_sublist_of_sublist_map f hsub
    ⟨T, by simpa [← hmap] using hne, hTS,
      (isDoublyWeightedZeroSum_map_iff_of_injective hf hσ).mp (hmap ▸ hT')⟩,
   fun ⟨T, hne, hsub, hT⟩ ↦ ⟨T.map f, by simpa using hne, hsub.map f,
    (isDoublyWeightedZeroSum_map_iff_of_injective hf hσ).mpr hT⟩⟩

/-- Equivalence of `HasDoublyWeightedConsecZeroSum` under an injective semilinear map and injective
ring homomorphism. -/
theorem hasDoublyWeightedConsecZeroSum_map_iff_of_injective {f : M →ₛₗ[σ] N}
    (hf : Function.Injective f) (hσ : Function.Injective σ) {A B : Set R} {S : List M} :
    HasDoublyWeightedConsecZeroSum (σ '' A) (σ '' B) (S.map f) ↔
      HasDoublyWeightedConsecZeroSum A B S := by
  simp only [hasDoublyWeightedConsecZeroSum_iff]
  exact ⟨fun ⟨_, hne, hinf, hT'⟩ ↦ let ⟨T, hTS, hmap⟩ := exists_infix_of_infix_map f hinf
    ⟨T, by simpa [← hmap] using hne, hTS,
      (isDoublyWeightedZeroSum_map_iff_of_injective hf hσ).mp (hmap ▸ hT')⟩,
   fun ⟨T, hne, hinf, hT⟩ ↦ ⟨T.map f, by simpa using hne, hinf.map f,
    (isDoublyWeightedZeroSum_map_iff_of_injective hf hσ).mpr hT⟩⟩

/-- Equivalence of `HasDoublyWeightedZeroSumSubseqOfLength` under an injective semilinear map and
injective ring homomorphism. -/
theorem hasDoublyWeightedZeroSumSubseqOfLength_map_iff_of_injective {f : M →ₛₗ[σ] N}
    (hf : Function.Injective f) (hσ : Function.Injective σ) {A B : Set R} {m : ℕ} {S : List M} :
    HasDoublyWeightedZeroSumSubseqOfLength (σ '' A) (σ '' B) m (S.map f) ↔
      HasDoublyWeightedZeroSumSubseqOfLength A B m S := by
  simp only [hasDoublyWeightedZeroSumSubseqOfLength_iff]
  exact ⟨fun ⟨_, hne, hlen, hsub, hT'⟩ ↦ let ⟨T, hTS, hmap⟩ := exists_sublist_of_sublist_map f hsub
    ⟨T, by simpa [← hmap] using hne, by simpa [← hmap] using hlen, hTS,
      (isDoublyWeightedZeroSum_map_iff_of_injective hf hσ).mp (hmap ▸ hT')⟩,
   fun ⟨T, hne, hlen, hsub, hT⟩ ↦ ⟨T.map f, by simpa using hne, by simpa using hlen, hsub.map f,
    (isDoublyWeightedZeroSum_map_iff_of_injective hf hσ).mpr hT⟩⟩

/-- Equivalence of `HasWeightedZeroSumSubseqOfLength` under an injective semilinear map. -/
theorem hasWeightedZeroSumSubseqOfLength_map_iff_of_injective {f : M →ₛₗ[σ] N}
    (hf : Function.Injective f) {A : Set R} {m : ℕ} {S : List M} :
    HasWeightedZeroSumSubseqOfLength (σ '' A) m (S.map f) ↔
      HasWeightedZeroSumSubseqOfLength A m S := by
  simp only [hasWeightedZeroSumSubseqOfLength_iff]
  exact ⟨fun ⟨_, hne, hlen, hsub, hT'⟩ ↦ let ⟨T, hTS, hmap⟩ := exists_sublist_of_sublist_map f hsub
    ⟨T, by simpa [← hmap] using hne, by simpa [← hmap] using hlen, hTS,
      (List.isWeightedZeroSum_map_iff_of_injective hf).mp (hmap ▸ hT')⟩,
   fun ⟨T, hne, hlen, hsub, hT⟩ ↦ ⟨T.map f, by simpa using hne, by simpa using hlen, hsub.map f,
    hT.map f Set.Subset.rfl⟩⟩

end Semilinear

section LinearEquiv

variable {R M N : Type*} [Semiring R] [AddCommMonoid M] [AddCommMonoid N]
  [Module R M] [Module R N]

/-- Linear equivalence invariance of `IsDoublyWeightedZeroSum`. -/
@[simp]
theorem isDoublyWeightedZeroSum_map_linearEquiv_iff (e : M ≃ₗ[R] N) {A B : Set R} {S : List M} :
    IsDoublyWeightedZeroSum A B (S.map e) ↔ IsDoublyWeightedZeroSum A B S := by
  simpa using isDoublyWeightedZeroSum_map_iff_of_injective (f := e.toLinearMap) e.injective
    Function.injective_id (A := A) (B := B) (S := S)

/-- Linear equivalence invariance of `HasDoublyWeightedZeroSumSubseq`. -/
@[simp]
theorem hasDoublyWeightedZeroSumSubseq_map_linearEquiv_iff (e : M ≃ₗ[R] N) {A B : Set R}
    {S : List M} :
    HasDoublyWeightedZeroSumSubseq A B (S.map e) ↔ HasDoublyWeightedZeroSumSubseq A B S := by
  simpa using hasDoublyWeightedZeroSumSubseq_map_iff_of_injective (f := e.toLinearMap) e.injective
    Function.injective_id (A := A) (B := B) (S := S)

/-- Linear equivalence invariance of `HasDoublyWeightedConsecZeroSum`. -/
@[simp]
theorem hasDoublyWeightedConsecZeroSum_map_linearEquiv_iff (e : M ≃ₗ[R] N) {A B : Set R}
    {S : List M} :
    HasDoublyWeightedConsecZeroSum A B (S.map e) ↔ HasDoublyWeightedConsecZeroSum A B S := by
  simpa using hasDoublyWeightedConsecZeroSum_map_iff_of_injective (f := e.toLinearMap) e.injective
    Function.injective_id (A := A) (B := B) (S := S)

/-- Linear equivalence invariance of `HasDoublyWeightedZeroSumSubseqOfLength`. -/
@[simp]
theorem hasDoublyWeightedZeroSumSubseqOfLength_map_linearEquiv_iff (e : M ≃ₗ[R] N) {A B : Set R}
    {m : ℕ} {S : List M} :
    HasDoublyWeightedZeroSumSubseqOfLength A B m (S.map e) ↔
      HasDoublyWeightedZeroSumSubseqOfLength A B m S := by
  simpa using hasDoublyWeightedZeroSumSubseqOfLength_map_iff_of_injective (f := e.toLinearMap)
    e.injective Function.injective_id (A := A) (B := B) (m := m) (S := S)

/-- Linear equivalence invariance of `HasWeightedZeroSumSubseqOfLength`. -/
@[simp]
theorem hasWeightedZeroSumSubseqOfLength_map_linearEquiv_iff (e : M ≃ₗ[R] N) {A : Set R} {m : ℕ}
    {S : List M} :
    HasWeightedZeroSumSubseqOfLength A m (S.map e) ↔ HasWeightedZeroSumSubseqOfLength A m S := by
  simpa using hasWeightedZeroSumSubseqOfLength_map_iff_of_injective (f := e.toLinearMap)
    e.injective (A := A) (m := m) (S := S)

end LinearEquiv

section RingEquiv

variable {R R' : Type*} [Semiring R] [Semiring R']

private def ringHomSemilinearMap (σ : R →+* R') : R →ₛₗ[σ] R' where
  toFun := σ
  map_add' := σ.map_add
  map_smul' _ _ := σ.map_mul _ _

/-- Ring isomorphism transfer for `IsDoublyWeightedZeroSum`. -/
theorem isDoublyWeightedZeroSum_map_ringEquiv_iff (e : R ≃+* R') {A B : Set R} {S : List R} :
    IsDoublyWeightedZeroSum (e '' A) (e '' B) (S.map e) ↔ IsDoublyWeightedZeroSum A B S :=
  isDoublyWeightedZeroSum_map_iff_of_injective (f := ringHomSemilinearMap e.toRingHom)
    e.injective e.injective

/-- Ring isomorphism transfer for `HasDoublyWeightedZeroSumSubseq`. -/
theorem hasDoublyWeightedZeroSumSubseq_map_ringEquiv_iff (e : R ≃+* R') {A B : Set R}
    {S : List R} :
    HasDoublyWeightedZeroSumSubseq (e '' A) (e '' B) (S.map e) ↔
      HasDoublyWeightedZeroSumSubseq A B S :=
  hasDoublyWeightedZeroSumSubseq_map_iff_of_injective (f := ringHomSemilinearMap e.toRingHom)
    e.injective e.injective

/-- Ring isomorphism transfer for `HasDoublyWeightedConsecZeroSum`. -/
theorem hasDoublyWeightedConsecZeroSum_map_ringEquiv_iff (e : R ≃+* R') {A B : Set R}
    {S : List R} :
    HasDoublyWeightedConsecZeroSum (e '' A) (e '' B) (S.map e) ↔
      HasDoublyWeightedConsecZeroSum A B S :=
  hasDoublyWeightedConsecZeroSum_map_iff_of_injective (f := ringHomSemilinearMap e.toRingHom)
    e.injective e.injective

/-- Ring isomorphism transfer for `HasDoublyWeightedZeroSumSubseqOfLength`. -/
theorem hasDoublyWeightedZeroSumSubseqOfLength_map_ringEquiv_iff (e : R ≃+* R') {A B : Set R}
    {m : ℕ} {S : List R} :
    HasDoublyWeightedZeroSumSubseqOfLength (e '' A) (e '' B) m (S.map e) ↔
      HasDoublyWeightedZeroSumSubseqOfLength A B m S :=
  hasDoublyWeightedZeroSumSubseqOfLength_map_iff_of_injective
    (f := ringHomSemilinearMap e.toRingHom) e.injective e.injective

end RingEquiv

end Transfer

section Translate

/-- The translate $S + x = (x_1 + x, \dots, x_k + x)$ of a finite sequence $S$ by an element $x$. -/
def translateSeq {M : Type*} [Add M] (S : List M) (x : M) : List M :=
  S.map (· + x)

theorem translateSeq_def {M : Type*} [Add M] (S : List M) (x : M) :
    translateSeq S x = S.map (· + x) := by rfl

@[simp]
theorem length_translateSeq {M : Type*} [Add M] (S : List M) (x : M) :
    (translateSeq S x).length = S.length := by rw [translateSeq_def, List.length_map]

@[simp]
theorem getElem_translateSeq {M : Type*} [Add M] (S : List M) (x : M) (i : ℕ)
    (hi : i < (translateSeq S x).length) :
    (translateSeq S x)[i] = S[i]'(by simpa using hi) + x := by
  simp only [translateSeq_def, List.getElem_map]

@[simp]
theorem translateSeq_nil {M : Type*} [Add M] (x : M) :
    translateSeq ([] : List M) x = [] := by rfl

@[simp]
theorem translateSeq_cons {M : Type*} [Add M] (y : M) (S : List M) (x : M) :
    translateSeq (y :: S) x = (y + x) :: translateSeq S x := by rfl

@[simp]
theorem translateSeq_append {M : Type*} [Add M] (S₁ S₂ : List M) (x : M) :
    translateSeq (S₁ ++ S₂) x = translateSeq S₁ x ++ translateSeq S₂ x := by
  simp only [translateSeq_def, List.map_append]

@[simp]
theorem translateSeq_zero {M : Type*} [AddZeroClass M] (S : List M) :
    translateSeq S 0 = S := by simp [translateSeq_def]

/-- Iterated sequence translation adds the shifts: $(S + x) + y = S + (x + y)$. -/
theorem translateSeq_translateSeq {M : Type*} [AddSemigroup M] (S : List M) (x y : M) :
    translateSeq (translateSeq S x) y = translateSeq S (x + y) := by
  simp [translateSeq_def, List.map_map, Function.comp_def, add_assoc]

/-- Scalar-sum identity for a translated sequence:
$\sum_i a_i \cdot (S_i + x) = \sum_i a_i \cdot S_i + (\sum_i a_i) \cdot x$. -/
theorem sum_smul_translateSeq {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (S : List M) (x : M) (a : Fin S.length → R) :
    ∑ i : Fin (translateSeq S x).length,
        a (i.cast (length_translateSeq S x)) • (translateSeq S x)[i] =
      (∑ i : Fin S.length, a i • S[i]) + (∑ i : Fin S.length, a i) • x := by
  refine (Fintype.sum_equiv (finCongr (length_translateSeq S x)) _
    (fun i : Fin S.length ↦ a i • (S[i] + x)) fun i ↦ by simp).trans ?_
  simp_rw [smul_add, Finset.sum_add_distrib, Finset.sum_smul]

/-- Every translate of an $(A, \{1\})$-weighted zero-sum sequence in an $R$-module $M$ is again an
$(A, \{1\})$-weighted zero-sum sequence. -/
theorem IsDoublyWeightedZeroSum.translateSeq {R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] {A : Set R} {S : List M} (hS : IsDoublyWeightedZeroSum A ({1} : Set R) S)
    (x : M) : IsDoublyWeightedZeroSum A ({1} : Set R) (translateSeq S x) := by
  rcases isDoublyWeightedZeroSum_singleton_one_right.mp hS with ⟨a, ha, hsum, hscal⟩
  rw [isDoublyWeightedZeroSum_singleton_one_right]
  refine ⟨fun i ↦ a (i.cast (length_translateSeq S x)), fun i ↦ ha _, ?_, ?_⟩
  · rw [sum_smul_translateSeq, hsum, hscal, zero_smul, add_zero]
  · exact (Fintype.sum_equiv (finCongr (length_translateSeq S x)) _ a fun _ ↦ rfl).trans hscal

section GroupTranslate

variable {R M : Type*} [Semiring R] [AddCommGroup M] [Module R M]

/-- Over an $R$-module with additive inverses, translating a sequence by $x$ preserves and reflects
being an $(A, \{1\})$-weighted zero-sum sequence. -/
@[simp]
theorem isDoublyWeightedZeroSum_translateSeq_iff {A : Set R} {S : List M} {x : M} :
    IsDoublyWeightedZeroSum A ({1} : Set R) (translateSeq S x) ↔
      IsDoublyWeightedZeroSum A ({1} : Set R) S := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.translateSeq x⟩
  have h' := h.translateSeq (-x)
  rwa [translateSeq_translateSeq, add_neg_cancel, translateSeq_zero] at h'

/-- A sequence $S$ has an $(A, \{1\})$-weighted zero-sum subsequence if and only if its translate
$S + x$ does. -/
@[simp]
theorem hasDoublyWeightedZeroSumSubseq_translateSeq_iff {A : Set R} {S : List M} {x : M} :
    HasDoublyWeightedZeroSumSubseq A ({1} : Set R) (translateSeq S x) ↔
      HasDoublyWeightedZeroSumSubseq A ({1} : Set R) S := by
  simp only [hasDoublyWeightedZeroSumSubseq_iff]
  constructor
  · rintro ⟨_, hne, hsub, hT'⟩
    rw [translateSeq_def] at hsub
    rcases exists_sublist_of_sublist_map (· + x) hsub with ⟨T, hTS, rfl⟩
    rw [← translateSeq_def] at hT' hne
    exact ⟨T, fun h0 ↦ hne (h0 ▸ translateSeq_nil x), hTS,
      isDoublyWeightedZeroSum_translateSeq_iff.mp hT'⟩
  · rintro ⟨T, hne, hsub, hT⟩
    exact ⟨translateSeq T x, by simpa [translateSeq_def] using hne,
      by rw [translateSeq_def]; exact hsub.map _, isDoublyWeightedZeroSum_translateSeq_iff.mpr hT⟩

/-- A sequence $S$ has a consecutive $(A, \{1\})$-weighted zero-sum subsequence if and only if its
translate $S + x$ does. -/
@[simp]
theorem hasDoublyWeightedConsecZeroSum_translateSeq_iff {A : Set R} {S : List M} {x : M} :
    HasDoublyWeightedConsecZeroSum A ({1} : Set R) (translateSeq S x) ↔
      HasDoublyWeightedConsecZeroSum A ({1} : Set R) S := by
  simp only [hasDoublyWeightedConsecZeroSum_iff]
  constructor
  · rintro ⟨_, hne, hinf, hT'⟩
    rw [translateSeq_def] at hinf
    rcases exists_infix_of_infix_map (· + x) hinf with ⟨T, hTS, rfl⟩
    rw [← translateSeq_def] at hT' hne
    exact ⟨T, fun h0 ↦ hne (h0 ▸ translateSeq_nil x), hTS,
      isDoublyWeightedZeroSum_translateSeq_iff.mp hT'⟩
  · rintro ⟨T, hne, hinf, hT⟩
    exact ⟨translateSeq T x, by simpa [translateSeq_def] using hne,
      by rw [translateSeq_def]; exact hinf.map _, isDoublyWeightedZeroSum_translateSeq_iff.mpr hT⟩

/-- A sequence $S$ has an $(A, \{1\})$-weighted zero-sum subsequence of length $m$ if and only if
its translate $S + x$ does. -/
@[simp]
theorem hasDoublyWeightedZeroSumSubseqOfLength_translateSeq_iff {A : Set R} {m : ℕ} {S : List M}
    {x : M} :
    HasDoublyWeightedZeroSumSubseqOfLength A ({1} : Set R) m (translateSeq S x) ↔
      HasDoublyWeightedZeroSumSubseqOfLength A ({1} : Set R) m S := by
  simp only [hasDoublyWeightedZeroSumSubseqOfLength_iff]
  constructor
  · rintro ⟨_, hne, hlen, hsub, hT'⟩
    rw [translateSeq_def] at hsub
    rcases exists_sublist_of_sublist_map (· + x) hsub with ⟨T, hTS, rfl⟩
    rw [← translateSeq_def] at hT' hne hlen
    exact ⟨T, fun h0 ↦ hne (h0 ▸ translateSeq_nil x), by simpa using hlen, hTS,
      isDoublyWeightedZeroSum_translateSeq_iff.mp hT'⟩
  · rintro ⟨T, hne, hlen, hsub, hT⟩
    exact ⟨translateSeq T x, by simpa [translateSeq_def] using hne, by simpa using hlen,
      by rw [translateSeq_def]; exact hsub.map _, isDoublyWeightedZeroSum_translateSeq_iff.mpr hT⟩

end GroupTranslate

end Translate

end Papers.arxiv_2603_07251
