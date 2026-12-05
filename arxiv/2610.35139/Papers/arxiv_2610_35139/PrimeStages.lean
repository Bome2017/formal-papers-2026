module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jihui Chen, "Weighted density bounds for
   covering systems over Dedekind domains", arXiv:2610.35139, https://arxiv.org/abs/2610.35139.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_35139.PeriodicDensity

/-!
# Prime-Stage Filtration and Distorted Quotient Measures

This module develops the prime-by-prime stage filtration (`stagePrime`, `stageExp`, `stageModulus`,
`tailModulus`, `stageIndices`, `stageSet`, `stageProj`, `quotProj`, `stageCrtEquiv`,
`quotCrtEquiv`), fiber cardinality identities (`card_stageFiber`, `card_quotFiber`), and the
distorted probability measures (`stageAlpha`, `stageFactor`, `distortMeas`, `distortExtMeas`,
`distortSetMeas`) along with Lemma 3.1 (`lem:measureBasic`) for finite covering systems over a
Dedekind domain `D` with finite residue quotients.

## Main declarations

- **Prime-stage filtration**: `Papers.arxiv_2610_35139.stagePrimeList`,
  `Papers.arxiv_2610_35139.stageCount`,
  `Papers.arxiv_2610_35139.stagePrime`, `Papers.arxiv_2610_35139.stageExp`,
  `Papers.arxiv_2610_35139.stageModulus`,
  `Papers.arxiv_2610_35139.tailModulus`, `Papers.arxiv_2610_35139.stageIndices`,
  `Papers.arxiv_2610_35139.stageSet`,
  `Papers.arxiv_2610_35139.stageProj`, `Papers.arxiv_2610_35139.quotProj`,
  `Papers.arxiv_2610_35139.stageCrtEquiv`,
  `Papers.arxiv_2610_35139.quotCrtEquiv`, `Papers.arxiv_2610_35139.card_stageFiber`, and
  `Papers.arxiv_2610_35139.card_quotFiber`.
- **Distorted measures and uniform extensions**: `Papers.arxiv_2610_35139.stageAlpha`,
  `Papers.arxiv_2610_35139.stageFactor`, `Papers.arxiv_2610_35139.distortMeas`,
  `Papers.arxiv_2610_35139.distortExtMeas`, `Papers.arxiv_2610_35139.distortSetMeas`,
  `Papers.arxiv_2610_35139.distortSetMeas_succ_eq_of_isPeriodicMod`,
  `Papers.arxiv_2610_35139.distortSetMeas_succ_le`, and
  `Papers.arxiv_2610_35139.distortSetMeas_succ_le_of_subset`.

## Source correspondence

- `arXiv:2610.35139`: Section 2 and Section 3 (`\label{sec:distortion}`,
  up through `\label{lem:measureBasic}`).

## Formalization Notes

None.
-/

@[expose] public section

open scoped nonZeroDivisors

namespace Papers.arxiv_2610_35139

open IsDedekindDomain

section Helpers

private lemma ideal_ne_bot {D : Type*} [CommRing D] [IsDedekindDomain D] (Q : (Ideal D)⁰) :
    (Q : Ideal D) ≠ ⊥ := by
  simpa only [Submodule.zero_eq_bot] using nonZeroDivisors.ne_zero Q.2

private lemma quot_finite {D : Type*} [CommRing D] [IsDedekindDomain D]
    [Ring.HasFiniteQuotients D] (Q : (Ideal D)⁰) : Finite (D ⧸ (Q : Ideal D)) :=
  Ring.HasFiniteQuotients.finiteQuotient (ideal_ne_bot Q)

private lemma natCard_quot {D : Type*} [CommRing D] [IsDedekindDomain D] (Q : (Ideal D)⁰) :
    Nat.card (D ⧸ (Q : Ideal D)) = Ideal.absNorm (Q : Ideal D) := by
  rw [Ideal.absNorm_of_ne_bot (ideal_ne_bot Q), Submodule.cardQuot_apply]

private lemma natCard_crt_fiber {A B C : Type*} (e : A ≃ B × C) (π : A → B)
    (hπ : ∀ a, (e a).1 = π a) (b : B) : Nat.card {a : A // π a = b} = Nat.card C :=
  Nat.card_congr
    { toFun := fun a ↦ (e a.1).2
      invFun := fun c ↦ ⟨e.symm (b, c), by rw [← hπ, e.apply_symm_apply]⟩
      left_inv := fun ⟨a, ha⟩ ↦ Subtype.ext
        (by calc e.symm (b, (e a).2) = e.symm ((e a).1, (e a).2) := by rw [hπ, ha]
              _ = a := e.symm_apply_apply a)
      right_inv := fun _ ↦ by simp }

private lemma sum_fiberwise_ite {α β : Type*} [Fintype α] [Fintype β]
    (g : α → β) (f : α → ℝ) :
    ∑ a : α, f a = ∑ b : β, ∑ a : α, @ite ℝ (g a = b) (Classical.propDecidable _) (f a) 0 := by
  classical
  rw [← Fintype.sum_fiberwise g f]; refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [← Finset.sum_subtype (Finset.univ.filter fun a ↦ g a = b)
    (fun _ ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and]) f, Finset.sum_filter]

private lemma sum_ite_const {α : Type*} [Fintype α] (P : α → Prop) (c : ℝ) :
    (∑ a : α, @ite ℝ (P a) (Classical.propDecidable _) c 0) =
      (Nat.card {a : α // P a} : ℝ) * c := by
  classical rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul]

end Helpers

section PrimeStages

variable {D Λ : Type*} [CommRing D] [IsDedekindDomain D] [Fintype Λ]

/-- The list of nonzero prime ideals dividing `coveringLcm I`, sorted by nondecreasing norm. -/
noncomputable def stagePrimeList (I : Λ → (Ideal D)⁰) : List (HeightOneSpectrum D) := by
  classical
  let hQ : (coveringLcm I : Ideal D) ≠ ⊥ := by
    simpa only [Submodule.zero_eq_bot] using nonZeroDivisors.ne_zero (coveringLcm I).2
  let m := UniqueFactorizationMonoid.normalizedFactors (coveringLcm I : Ideal D)
  exact (m.toFinset.toList.pmap
    (fun p (hp : p.IsPrime ∧ p ≠ ⊥) ↦ (⟨p, hp.1, hp.2⟩ : HeightOneSpectrum D)) fun p hp ↦ by
      have hm := Multiset.mem_toFinset.mp (Finset.mem_toList.mp hp)
      exact ⟨((Ideal.mem_normalizedFactors_iff hQ).mp hm).1, by
        simpa only [Submodule.zero_eq_bot] using
          UniqueFactorizationMonoid.ne_zero_of_mem_normalizedFactors hm⟩).mergeSort
    (fun p q ↦ decide (p.asIdeal.absNorm ≤ q.asIdeal.absNorm))

/-- Definitional expansion of `Papers.arxiv_2610_35139.stagePrimeList`. -/
theorem stagePrimeList_def (I : Λ → (Ideal D)⁰) :
    stagePrimeList I = by
      classical
      let hQ : (coveringLcm I : Ideal D) ≠ ⊥ := by
        simpa only [Submodule.zero_eq_bot] using nonZeroDivisors.ne_zero (coveringLcm I).2
      let m := UniqueFactorizationMonoid.normalizedFactors (coveringLcm I : Ideal D)
      exact (m.toFinset.toList.pmap
        (fun p (hp : p.IsPrime ∧ p ≠ ⊥) ↦ (⟨p, hp.1, hp.2⟩ : HeightOneSpectrum D)) fun p hp ↦ by
          have hm := Multiset.mem_toFinset.mp (Finset.mem_toList.mp hp)
          exact ⟨((Ideal.mem_normalizedFactors_iff hQ).mp hm).1, by
            simpa only [Submodule.zero_eq_bot] using
              UniqueFactorizationMonoid.ne_zero_of_mem_normalizedFactors hm⟩).mergeSort
        (fun p q ↦ decide (p.asIdeal.absNorm ≤ q.asIdeal.absNorm)) := rfl

/-- The number of distinct prime ideals dividing `coveringLcm I`. -/
noncomputable def stageCount (I : Λ → (Ideal D)⁰) : ℕ := (stagePrimeList I).length

/-- Definitional expansion of `Papers.arxiv_2610_35139.stageCount`. -/
theorem stageCount_def (I : Λ → (Ideal D)⁰) : stageCount I = (stagePrimeList I).length := rfl

/-- The `i`-th prime ideal in the norm-sorted prime filtration of `coveringLcm I`. -/
noncomputable def stagePrime (I : Λ → (Ideal D)⁰) (i : Fin (stageCount I)) :
    HeightOneSpectrum D := (stagePrimeList I)[i.1]'(i.2)

/-- Definitional expansion of `Papers.arxiv_2610_35139.stagePrime`. -/
theorem stagePrime_def (I : Λ → (Ideal D)⁰) (i : Fin (stageCount I)) :
    stagePrime I i = (stagePrimeList I)[i.1]'(i.2) := rfl

/-- `stagePrime I` is injective. -/
theorem stagePrime_injective (I : Λ → (Ideal D)⁰) : Function.Injective (stagePrime I) := by
  have hnd : (stagePrimeList I).Nodup := by
    classical rw [stagePrimeList_def]
    exact (List.mergeSort_perm _ _).nodup_iff.mpr
      ((Finset.nodup_toList _).pmap fun _ _ _ _ h ↦ congrArg HeightOneSpectrum.asIdeal h)
  exact fun _ _ h ↦ Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp h)

/-- `stagePrime I` has nondecreasing absolute norms. -/
theorem stagePrime_monotone (I : Λ → (Ideal D)⁰) :
    Monotone (fun i ↦ (stagePrime I i).asIdeal.absNorm) := by
  have hp : (stagePrimeList I).Pairwise (fun p q ↦ p.asIdeal.absNorm ≤ q.asIdeal.absNorm) := by
    classical rw [stagePrimeList_def]
    exact (List.pairwise_mergeSort
      (le := fun p q : HeightOneSpectrum D ↦ decide (p.asIdeal.absNorm ≤ q.asIdeal.absNorm))
      (fun _ _ _ h1 h2 ↦ decide_eq_true (Nat.le_trans (of_decide_eq_true h1)
        (of_decide_eq_true h2)))
      (fun _ _ ↦ by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact Nat.le_total _ _) _).imp
      (fun {a b} h ↦ of_decide_eq_true h)
  intro i j hij; rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact (List.pairwise_iff_getElem.mp hp) i.1 j.1 i.2 j.2 hlt

/-- A nonzero prime ideal divides `coveringLcm I` iff it lies in the range of `stagePrime I`. -/
theorem mem_range_stagePrime_iff (I : Λ → (Ideal D)⁰) (p : HeightOneSpectrum D) :
    p ∈ Set.range (stagePrime I) ↔ p.asIdeal ∣ (coveringLcm I : Ideal D) := by
  classical
  have hmem : p ∈ stagePrimeList I ↔ p.asIdeal ∣ (coveringLcm I : Ideal D) := by
    rw [stagePrimeList_def, (List.mergeSort_perm _ _).mem_iff, List.mem_pmap]
    refine ⟨fun ⟨q, hq, hqp⟩ ↦ hqp ▸ Ideal.dvd_iff_le.mpr ((Ideal.mem_normalizedFactors_iff
        (ideal_ne_bot (coveringLcm I))).mp (Multiset.mem_toFinset.mp (Finset.mem_toList.mp hq))).2,
      fun hd ↦ ⟨p.asIdeal, Finset.mem_toList.mpr (Multiset.mem_toFinset.mpr
        ((Ideal.mem_normalizedFactors_iff (ideal_ne_bot (coveringLcm I))).mpr
          ⟨p.isPrime, Ideal.dvd_iff_le.mp hd⟩)), rfl⟩⟩
  rw [← hmem]
  exact ⟨fun ⟨_, hi⟩ ↦ hi ▸ List.getElem_mem _,
    fun hp ↦ let ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hp; ⟨⟨k, hk⟩, hget⟩⟩

/-- Each `stagePrime I i` divides `coveringLcm I`. -/
theorem stagePrime_dvd_coveringLcm (I : Λ → (Ideal D)⁰) (i : Fin (stageCount I)) :
    (stagePrime I i).asIdeal ∣ (coveringLcm I : Ideal D) :=
  (mem_range_stagePrime_iff I _).mp ⟨i, rfl⟩

/-- In a Dedekind domain with finite quotients, every stage prime has norm `> 1`. -/
theorem one_lt_absNorm_stagePrime [Ring.HasFiniteQuotients D] (I : Λ → (Ideal D)⁰)
    (i : Fin (stageCount I)) : 1 < (stagePrime I i).asIdeal.absNorm := by
  have hpos : 0 < (stagePrime I i).asIdeal.absNorm := by
    rw [Ideal.absNorm_pos_iff_mem_nonZeroDivisors, mem_nonZeroDivisors_iff_ne_zero,
      Submodule.zero_eq_bot]; exact (stagePrime I i).ne_bot
  have hne1 : (stagePrime I i).asIdeal.absNorm ≠ 1 := by
    rw [ne_eq, Ideal.absNorm_eq_one_iff]; exact (stagePrime I i).isPrime.ne_top
  omega

/-- The exponent `v_i` of `stagePrime I i` in the prime factorization of `coveringLcm I`. -/
noncomputable def stageExp (I : Λ → (Ideal D)⁰) (i : Fin (stageCount I)) : ℕ :=
  Multiset.count (stagePrime I i).asIdeal
    (UniqueFactorizationMonoid.normalizedFactors (coveringLcm I : Ideal D))

/-- Definitional expansion of `Papers.arxiv_2610_35139.stageExp`. -/
theorem stageExp_def (I : Λ → (Ideal D)⁰) (i : Fin (stageCount I)) :
    stageExp I i = Multiset.count (stagePrime I i).asIdeal
      (UniqueFactorizationMonoid.normalizedFactors (coveringLcm I : Ideal D)) := rfl

/-- Every stage exponent satisfies `1 ≤ stageExp I i`. -/
theorem one_le_stageExp (I : Λ → (Ideal D)⁰) (i : Fin (stageCount I)) : 1 ≤ stageExp I i :=
  Nat.succ_le_of_lt (Multiset.count_pos.mpr
    ((Ideal.mem_normalizedFactors_iff (ideal_ne_bot (coveringLcm I))).mpr
      ⟨(stagePrime I i).isPrime, Ideal.dvd_iff_le.mp (stagePrime_dvd_coveringLcm I i)⟩))

/-- Prime-power factorization of any divisor `J ∣ coveringLcm I` over `stagePrime I`. -/
theorem prod_stagePrime_pow_count_eq (I : Λ → (Ideal D)⁰) {J : (Ideal D)⁰}
    (hJ : (J : Ideal D) ∣ (coveringLcm I : Ideal D)) :
    ∏ i : Fin (stageCount I), (stagePrime I i).asIdeal ^
      Multiset.count (stagePrime I i).asIdeal
        (UniqueFactorizationMonoid.normalizedFactors (J : Ideal D)) = (J : Ideal D) := by
  classical
  let m := UniqueFactorizationMonoid.normalizedFactors (J : Ideal D)
  let s := Finset.univ.image (fun i : Fin (stageCount I) ↦ (stagePrime I i).asIdeal)
  have hsub : m.toFinset ⊆ s := fun p hp ↦ by
    have hm := Multiset.mem_toFinset.mp hp
    have hpi := (Ideal.mem_normalizedFactors_iff (ideal_ne_bot J)).mp hm
    have hp0 : p ≠ ⊥ := by
      simpa only [Submodule.zero_eq_bot] using
        UniqueFactorizationMonoid.ne_zero_of_mem_normalizedFactors hm
    obtain ⟨i, hi⟩ := (mem_range_stagePrime_iff I ⟨p, hpi.1, hp0⟩).mpr
      (dvd_trans (Ideal.dvd_iff_le.mpr hpi.2) hJ)
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, congrArg HeightOneSpectrum.asIdeal hi⟩
  exact (Finset.prod_image fun _ _ _ _ hij ↦
    HeightOneSpectrum.asIdeal_injective.comp (stagePrime_injective I) hij).symm.trans
    ((Finset.prod_multiset_count_of_subset m s hsub).symm.trans
      (Ideal.prod_normalizedFactors_eq_self (ideal_ne_bot J)))

/-- The product of `stagePrime I i ^ stageExp I i` over all stages equals `coveringLcm I`. -/
theorem prod_stagePrime_pow_stageExp (I : Λ → (Ideal D)⁰) :
    ∏ i : Fin (stageCount I), (stagePrime I i).asIdeal ^ stageExp I i =
      (coveringLcm I : Ideal D) := prod_stagePrime_pow_count_eq I dvd_rfl

/-- The `k`-th stage modulus `Q_k = ∏_{i < k} p_i^{v_i}` packaged in `(Ideal D)⁰`. -/
noncomputable def stageModulus (I : Λ → (Ideal D)⁰) (k : ℕ) : (Ideal D)⁰ :=
  ⟨∏ i : Fin (stageCount I) with i.1 < k, (stagePrime I i).asIdeal ^ stageExp I i, by
    rw [mem_nonZeroDivisors_iff_ne_zero, Finset.prod_ne_zero_iff]
    intro i _; rw [Submodule.zero_eq_bot]; exact pow_ne_zero _ (stagePrime I i).ne_bot⟩

/-- Coercion of `stageModulus I k` to `Ideal D`. -/
@[simp, grind =] theorem coe_stageModulus (I : Λ → (Ideal D)⁰) (k : ℕ) :
    ((stageModulus I k : (Ideal D)⁰) : Ideal D) =
      ∏ i : Fin (stageCount I) with i.1 < k, (stagePrime I i).asIdeal ^ stageExp I i := rfl

/-- At stage `0`, `stageModulus I 0` is `1` (`⊤`). -/
@[simp] theorem stageModulus_zero (I : Λ → (Ideal D)⁰) : stageModulus I 0 = 1 :=
  Subtype.ext (by simp)

/-- At stage `stageCount I`, `stageModulus I (stageCount I) = coveringLcm I`. -/
@[simp] theorem stageModulus_stageCount (I : Λ → (Ideal D)⁰) :
    stageModulus I (stageCount I) = coveringLcm I := by
  apply Subtype.ext
  have hfilt : (Finset.univ.filter fun i : Fin (stageCount I) ↦ i.1 < stageCount I) =
      Finset.univ := by ext i; simp
  rw [coe_stageModulus, hfilt, prod_stagePrime_pow_stageExp]

/-- Monotonicity of `stageModulus` with respect to ideal divisibility. -/
theorem stageModulus_dvd_of_le (I : Λ → (Ideal D)⁰) {k k' : ℕ} (hkk' : k ≤ k') :
    (stageModulus I k : Ideal D) ∣ (stageModulus I k' : Ideal D) := by
  rw [coe_stageModulus, coe_stageModulus]
  exact Finset.prod_dvd_prod_of_subset _ _ _ fun _ hi ↦ Finset.mem_filter.mpr
    ⟨(Finset.mem_filter.mp hi).1, lt_of_lt_of_le (Finset.mem_filter.mp hi).2 hkk'⟩

/-- One-step divisibility `Q_k ∣ Q_{k+1}`. -/
theorem stageModulus_dvd_succ (I : Λ → (Ideal D)⁰) (k : ℕ) :
    (stageModulus I k : Ideal D) ∣ (stageModulus I (k + 1) : Ideal D) :=
  stageModulus_dvd_of_le I (Nat.le_succ k)

/-- Every stage modulus divides `coveringLcm I`. -/
theorem stageModulus_dvd_coveringLcm (I : Λ → (Ideal D)⁰) (k : ℕ) :
    (stageModulus I k : Ideal D) ∣ (coveringLcm I : Ideal D) := by
  rw [← stageModulus_stageCount I, coe_stageModulus, coe_stageModulus]
  exact Finset.prod_dvd_prod_of_subset _ _ _ fun i _ ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩

/-- Stage recurrence `Q_{i+1} = Q_i * p_i^{v_i}` as ideals. -/
theorem stageModulus_succ (I : Λ → (Ideal D)⁰) (i : Fin (stageCount I)) :
    (stageModulus I (i.1 + 1) : Ideal D) =
      (stageModulus I i.1 : Ideal D) * (stagePrime I i).asIdeal ^ stageExp I i := by
  have hfilt : (Finset.univ.filter fun j : Fin (stageCount I) ↦ j.1 < i.1 + 1) =
      insert i (Finset.univ.filter fun j : Fin (stageCount I) ↦ j.1 < i.1) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Nat.lt_succ_iff_lt_or_eq, Fin.ext_iff]; tauto
  rw [coe_stageModulus, coe_stageModulus, hfilt, Finset.prod_insert (by simp), mul_comm]

/-- `stageModulus I i.1` and `(stagePrime I i).asIdeal ^ stageExp I i` are coprime. -/
theorem isCoprime_stageModulus_stagePrime_pow (I : Λ → (Ideal D)⁰) (i : Fin (stageCount I)) :
    IsCoprime (stageModulus I i.1 : Ideal D) ((stagePrime I i).asIdeal ^ stageExp I i) := by
  rw [coe_stageModulus]
  exact IsCoprime.prod_left fun j hj ↦ HeightOneSpectrum.isCoprime_pow_of_ne _ _
    (fun h ↦ (Finset.mem_filter.mp hj).2.ne (congrArg Fin.val (stagePrime_injective I h))) _ _

/-- The complementary tail modulus `∏_{k ≤ i} p_i^{v_i}` packaged in `(Ideal D)⁰`. -/
noncomputable def tailModulus (I : Λ → (Ideal D)⁰) (k : ℕ) : (Ideal D)⁰ :=
  ⟨∏ i : Fin (stageCount I) with k ≤ i.1, (stagePrime I i).asIdeal ^ stageExp I i, by
    rw [mem_nonZeroDivisors_iff_ne_zero, Finset.prod_ne_zero_iff]
    intro i _; rw [Submodule.zero_eq_bot]; exact pow_ne_zero _ (stagePrime I i).ne_bot⟩

/-- Coercion of `tailModulus I k` to `Ideal D`. -/
@[simp, grind =] theorem coe_tailModulus (I : Λ → (Ideal D)⁰) (k : ℕ) :
    ((tailModulus I k : (Ideal D)⁰) : Ideal D) =
      ∏ i : Fin (stageCount I) with k ≤ i.1, (stagePrime I i).asIdeal ^ stageExp I i := rfl

/-- `stageModulus I k * tailModulus I k = coveringLcm I`. -/
theorem stageModulus_mul_tailModulus (I : Λ → (Ideal D)⁰) (k : ℕ) :
    stageModulus I k * tailModulus I k = coveringLcm I := by
  apply Subtype.ext
  have hnot : (Finset.univ.filter fun i : Fin (stageCount I) ↦ ¬ i.1 < k) =
      Finset.univ.filter fun i : Fin (stageCount I) ↦ k ≤ i.1 := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
  rw [Submonoid.coe_mul, coe_stageModulus, coe_tailModulus, ← hnot,
    Finset.prod_filter_mul_prod_filter_not (p := fun i : Fin (stageCount I) ↦ i.1 < k),
    prod_stagePrime_pow_stageExp]

/-- `stageModulus I k` and `tailModulus I k` are coprime. -/
theorem isCoprime_stageModulus_tailModulus (I : Λ → (Ideal D)⁰) (k : ℕ) :
    IsCoprime (stageModulus I k : Ideal D) (tailModulus I k : Ideal D) := by
  rw [coe_stageModulus, coe_tailModulus]
  exact IsCoprime.prod_left fun j hj ↦ IsCoprime.prod_right fun i hi ↦
    HeightOneSpectrum.isCoprime_pow_of_ne _ _ (fun h ↦
      (lt_of_lt_of_le (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hi).2).ne
        (congrArg Fin.val (stagePrime_injective I h))) _ _

/-- One-step tail recurrence: `tailModulus I i.1 = p_i^{v_i} * tailModulus I (i.1 + 1)`. -/
theorem coe_tailModulus_eq_mul_succ (I : Λ → (Ideal D)⁰) (i : Fin (stageCount I)) :
    (tailModulus I i.1 : Ideal D) =
      (stagePrime I i).asIdeal ^ stageExp I i * (tailModulus I (i.1 + 1) : Ideal D) := by
  have hfilt : (Finset.univ.filter fun j : Fin (stageCount I) ↦ i.1 ≤ j.1) =
      insert i (Finset.univ.filter fun j : Fin (stageCount I) ↦ i.1 + 1 ≤ j.1) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.ext_iff]; omega
  rw [coe_tailModulus, coe_tailModulus, hfilt, Finset.prod_insert (by simp)]

/-- Indices `λ ∈ Λ_i` exposed at stage `i`, i.e. `I_λ ∣ Q_{i+1}` and `¬ I_λ ∣ Q_i`. -/
noncomputable def stageIndices (I : Λ → (Ideal D)⁰) (i : Fin (stageCount I)) : Finset Λ := by
  classical exact Finset.univ.filter fun l ↦
    (I l : Ideal D) ∣ (stageModulus I (i.1 + 1) : Ideal D) ∧
      ¬ (I l : Ideal D) ∣ (stageModulus I i.1 : Ideal D)

/-- Membership characterization for `Papers.arxiv_2610_35139.stageIndices`. -/
@[simp, grind =] theorem mem_stageIndices_iff (I : Λ → (Ideal D)⁰) (i : Fin (stageCount I))
    (l : Λ) : l ∈ stageIndices I i ↔ (I l : Ideal D) ∣ (stageModulus I (i.1 + 1) : Ideal D) ∧
      ¬ (I l : Ideal D) ∣ (stageModulus I i.1 : Ideal D) := by
  classical rw [stageIndices, Finset.mem_filter]; simp

/-- The index sets `stageIndices I i` are pairwise disjoint across stages. -/
theorem stageIndices_disjoint (I : Λ → (Ideal D)⁰) {i j : Fin (stageCount I)} (hij : i ≠ j) :
    Disjoint (stageIndices I i) (stageIndices I j) := by
  rw [Finset.disjoint_left]; intro l hli hlj; rw [mem_stageIndices_iff] at hli hlj
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
  · exact hlj.2 (dvd_trans hli.1 (stageModulus_dvd_of_le I (Nat.succ_le_of_lt hlt)))
  · exact hli.2 (dvd_trans hlj.1 (stageModulus_dvd_of_le I (Nat.succ_le_of_lt hgt)))

/-- Every proper modulus index `l` belongs to a unique stage `i`. -/
theorem exists_unique_mem_stageIndices (I : Λ → (Ideal D)⁰) {l : Λ}
    (hl : (I l : Ideal D) ≠ ⊤) : ∃! i : Fin (stageCount I), l ∈ stageIndices I i := by
  classical
  have hex : ∃ k : ℕ, (I l : Ideal D) ∣ (stageModulus I k : Ideal D) :=
    ⟨stageCount I, by rw [stageModulus_stageCount]; exact coveringLcm_dvd I l⟩
  let k := Nat.find hex; have hk := Nat.find_spec hex
  have hk0 : k ≠ 0 := fun h0 ↦ by
    dsimp only [k] at h0; rw [h0, stageModulus_zero] at hk
    exact hl (Ideal.isUnit_iff.mp (isUnit_of_dvd_one hk))
  have hk_le : k ≤ stageCount I :=
    Nat.find_le (by rw [stageModulus_stageCount]; exact coveringLcm_dvd I l)
  let i : Fin (stageCount I) := ⟨k - 1, by omega⟩
  have hi_mem : l ∈ stageIndices I i := (mem_stageIndices_iff I i l).mpr
    ⟨by simpa only [i, Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)] using hk,
      Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero hk0) Nat.zero_lt_one)⟩
  refine ⟨i, hi_mem, fun j hj ↦ ?_⟩
  by_contra hji; exact Finset.disjoint_left.mp (stageIndices_disjoint I hji) hj hi_mem

/-- When every modulus is proper, `stageIndices I` partitions `Finset.univ : Finset Λ`. -/
theorem disjiUnion_stageIndices_eq_univ (I : Λ → (Ideal D)⁰) (hI : ∀ l : Λ, (I l : Ideal D) ≠ ⊤) :
    Finset.univ.disjiUnion (stageIndices I)
      (fun _ _ _ _ h ↦ stageIndices_disjoint I h) = Finset.univ := by
  refine (Finset.eq_univ_iff_forall).mpr fun l ↦ Finset.mem_disjiUnion.mpr ?_
  obtain ⟨i, hi, _⟩ := exists_unique_mem_stageIndices I (hI l); exact ⟨i, Finset.mem_univ _, hi⟩

/-- The union `B_i = ⋃_{λ ∈ Λ_i} (a_λ + I_λ)` of residue classes exposed at stage `i`. -/
def stageSet (a : Λ → D) (I : Λ → (Ideal D)⁰) (i : Fin (stageCount I)) : Set D :=
  ⋃ l ∈ stageIndices I i, coset (a l) (I l : Ideal D)

/-- Definitional expansion of `Papers.arxiv_2610_35139.stageSet`. -/
theorem stageSet_def (a : Λ → D) (I : Λ → (Ideal D)⁰) (i : Fin (stageCount I)) :
    stageSet a I i = ⋃ l ∈ stageIndices I i, coset (a l) (I l : Ideal D) := rfl

/-- Membership characterization for `Papers.arxiv_2610_35139.stageSet`. -/
@[simp, grind =] theorem mem_stageSet_iff (a : Λ → D) (I : Λ → (Ideal D)⁰)
    (i : Fin (stageCount I)) (x : D) :
    x ∈ stageSet a I i ↔ ∃ l ∈ stageIndices I i, x ∈ coset (a l) (I l : Ideal D) := by
  simp [stageSet_def]

/-- `stageSet a I i` is periodic modulo `stageModulus I (i.1 + 1)`. -/
theorem isPeriodicMod_stageSet (a : Λ → D) (I : Λ → (Ideal D)⁰) (i : Fin (stageCount I)) :
    IsPeriodicMod (stageModulus I (i.1 + 1)) (stageSet a I i) := by
  have hiu : stageSet a I i = ⋃ l : stageIndices I i, coset (a l.1) (I l.1 : Ideal D) := by
    ext x; simp
  rw [hiu]; exact isPeriodicMod_iUnion fun l ↦
    isPeriodicMod_mono (Ideal.dvd_iff_le.mp ((mem_stageIndices_iff I i l.1).mp l.2).1)
      (isPeriodicMod_coset (a l.1) (I l.1))

/-- When every modulus is proper, `uncoveredSet a I = (⋃ i, stageSet a I i)ᶜ`. -/
theorem uncoveredSet_eq_compl_iUnion_stageSet (a : Λ → D) (I : Λ → (Ideal D)⁰)
    (hI : ∀ l : Λ, (I l : Ideal D) ≠ ⊤) :
    uncoveredSet a I = (⋃ i : Fin (stageCount I), stageSet a I i)ᶜ := by
  rw [uncoveredSet_eq_compl_iUnion]; congr 1; ext x; simp only [Set.mem_iUnion, mem_stageSet_iff]
  refine ⟨fun ⟨l, hx⟩ ↦ ?_, fun ⟨_, l, _, hx⟩ ↦ ⟨l, hx⟩⟩
  obtain ⟨i, hi, _⟩ := exists_unique_mem_stageIndices I (hI l); exact ⟨i, l, hi, hx⟩

/-- The natural projection `π_i : D / Q_{i+1} →+* D / Q_i`. -/
noncomputable def stageProj (I : Λ → (Ideal D)⁰) (i : Fin (stageCount I)) :
    D ⧸ (stageModulus I (i.1 + 1) : Ideal D) →+* D ⧸ (stageModulus I i.1 : Ideal D) :=
  Ideal.Quotient.factor (Ideal.dvd_iff_le.mp (stageModulus_dvd_succ I i.1))

/-- Evaluation of `stageProj` on quotient classes. -/
theorem stageProj_mk (I : Λ → (Ideal D)⁰) (i : Fin (stageCount I)) (x : D) :
    stageProj I i (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ x := rfl

/-- The natural projection `D / Q →+* D / Q_k`. -/
noncomputable def quotProj (I : Λ → (Ideal D)⁰) (k : ℕ) :
    D ⧸ (coveringLcm I : Ideal D) →+* D ⧸ (stageModulus I k : Ideal D) :=
  Ideal.Quotient.factor (Ideal.dvd_iff_le.mp (stageModulus_dvd_coveringLcm I k))

/-- Evaluation of `quotProj` on quotient classes. -/
theorem quotProj_mk (I : Λ → (Ideal D)⁰) (k : ℕ) (x : D) :
    quotProj I k (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ x := rfl

/-- Compatibility of `stageProj` and `quotProj`. -/
theorem stageProj_quotProj (I : Λ → (Ideal D)⁰) (i : Fin (stageCount I))
    (z : D ⧸ (coveringLcm I : Ideal D)) :
    stageProj I i (quotProj I (i.1 + 1) z) = quotProj I i.1 z := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z; rfl

/-- Chinese remainder equivalence `D / Q_{i+1} ≃+* (D / Q_i) × (D / p_i^{v_i})`. -/
noncomputable def stageCrtEquiv (I : Λ → (Ideal D)⁰) (i : Fin (stageCount I)) :
    D ⧸ (stageModulus I (i.1 + 1) : Ideal D) ≃+*
      (D ⧸ (stageModulus I i.1 : Ideal D)) × (D ⧸ ((stagePrime I i).asIdeal ^ stageExp I i)) :=
  (Ideal.quotEquivOfEq (stageModulus_succ I i)).trans
    (Ideal.quotientMulEquivQuotientProd _ _ (isCoprime_stageModulus_stagePrime_pow I i))

/-- First coordinate of `stageCrtEquiv` is `stageProj`. -/
theorem stageCrtEquiv_fst (I : Λ → (Ideal D)⁰) (i : Fin (stageCount I))
    (y : D ⧸ (stageModulus I (i.1 + 1) : Ideal D)) :
    (stageCrtEquiv I i y).1 = stageProj I i y := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y; rfl

/-- Chinese remainder equivalence `D / Q ≃+* (D / Q_k) × (D / tailModulus I k)`. -/
noncomputable def quotCrtEquiv (I : Λ → (Ideal D)⁰) (k : ℕ) :
    D ⧸ (coveringLcm I : Ideal D) ≃+*
      (D ⧸ (stageModulus I k : Ideal D)) × (D ⧸ (tailModulus I k : Ideal D)) :=
  (Ideal.quotEquivOfEq (by
    simpa only [Submonoid.coe_mul] using
      congrArg Subtype.val (stageModulus_mul_tailModulus I k).symm)).trans
    (Ideal.quotientMulEquivQuotientProd _ _ (isCoprime_stageModulus_tailModulus I k))

/-- First coordinate of `quotCrtEquiv` is `quotProj`. -/
theorem quotCrtEquiv_fst (I : Λ → (Ideal D)⁰) (k : ℕ)
    (z : D ⧸ (coveringLcm I : Ideal D)) : (quotCrtEquiv I k z).1 = quotProj I k z := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z; rfl

/-- Evaluation of `quotCrtEquiv` on quotient classes. -/
theorem quotCrtEquiv_mk (I : Λ → (Ideal D)⁰) (k : ℕ) (x : D) :
    quotCrtEquiv I k (Ideal.Quotient.mk _ x) = (Ideal.Quotient.mk _ x, Ideal.Quotient.mk _ x) := rfl

/-- Each fiber `F_i(x)` of `stageProj I i` has cardinality `N(p_i)^{v_i}`. -/
theorem card_stageFiber (I : Λ → (Ideal D)⁰) (i : Fin (stageCount I))
    (x : D ⧸ (stageModulus I i.1 : Ideal D)) :
    Nat.card {y : D ⧸ (stageModulus I (i.1 + 1) : Ideal D) // stageProj I i y = x} =
      (stagePrime I i).asIdeal.absNorm ^ stageExp I i := by
  rw [natCard_crt_fiber (stageCrtEquiv I i).toEquiv (stageProj I i) (stageCrtEquiv_fst I i) x]
  let P₀ : (Ideal D)⁰ := ⟨(stagePrime I i).asIdeal ^ stageExp I i, by
    rw [mem_nonZeroDivisors_iff_ne_zero, Submodule.zero_eq_bot]
    exact pow_ne_zero _ (stagePrime I i).ne_bot⟩
  change Nat.card (D ⧸ (P₀ : Ideal D)) = _
  rw [natCard_quot P₀, show (P₀ : Ideal D) = (stagePrime I i).asIdeal ^ stageExp I i from rfl,
    map_pow]

/-- Each fiber of `quotProj I k` has cardinality `N(tailModulus I k)`. -/
theorem card_quotFiber (I : Λ → (Ideal D)⁰) (k : ℕ) (x : D ⧸ (stageModulus I k : Ideal D)) :
    Nat.card {z : D ⧸ (coveringLcm I : Ideal D) // quotProj I k z = x} =
      Ideal.absNorm (tailModulus I k : Ideal D) := by
  rw [natCard_crt_fiber (quotCrtEquiv I k).toEquiv (quotProj I k) (quotCrtEquiv_fst I k) x,
    natCard_quot (tailModulus I k)]

end PrimeStages

section DistortionMeasures

variable {D Λ : Type*} [CommRing D] [IsDedekindDomain D] [Fintype Λ]

/-- The stage density `α_i(x) = |F_i(x) ∩ B_i| / |F_i(x)|` on `D / Q_i`. -/
noncomputable def stageAlpha (a : Λ → D) (I : Λ → (Ideal D)⁰) (i : Fin (stageCount I))
    (x : D ⧸ (stageModulus I i.1 : Ideal D)) : ℝ := by
  classical exact (Nat.card {y : D ⧸ (stageModulus I (i.1 + 1) : Ideal D) //
    stageProj I i y = x ∧
      y ∈ Ideal.Quotient.mk (stageModulus I (i.1 + 1) : Ideal D) '' stageSet a I i} : ℝ) /
    ((stagePrime I i).asIdeal.absNorm ^ stageExp I i : ℝ)

/-- Definitional expansion of `Papers.arxiv_2610_35139.stageAlpha`. -/
theorem stageAlpha_def (a : Λ → D) (I : Λ → (Ideal D)⁰) (i : Fin (stageCount I))
    (x : D ⧸ (stageModulus I i.1 : Ideal D)) :
    stageAlpha a I i x =
      (Nat.card {y : D ⧸ (stageModulus I (i.1 + 1) : Ideal D) //
        stageProj I i y = x ∧
          y ∈ Ideal.Quotient.mk (stageModulus I (i.1 + 1) : Ideal D) '' stageSet a I i} : ℝ) /
        ((stagePrime I i).asIdeal.absNorm ^ stageExp I i : ℝ) := rfl

/-- `stageAlpha` is nonnegative. -/
theorem stageAlpha_nonneg (a : Λ → D) (I : Λ → (Ideal D)⁰) (i : Fin (stageCount I))
    (x : D ⧸ (stageModulus I i.1 : Ideal D)) : 0 ≤ stageAlpha a I i x := by
  rw [stageAlpha_def]; positivity

/-- Pointwise multiplicative distortion factor `g_i(y)` at stage `i`. -/
noncomputable def stageFactor (a : Λ → D) (I : Λ → (Ideal D)⁰)
    (θ : Fin (stageCount I) → ℝ) (i : Fin (stageCount I))
    (y : D ⧸ (stageModulus I (i.1 + 1) : Ideal D)) : ℝ := by
  classical exact if stageAlpha a I i (stageProj I i y) ≤ θ i then
    (if y ∈ Ideal.Quotient.mk (stageModulus I (i.1 + 1) : Ideal D) '' stageSet a I i then 0
      else (1 - stageAlpha a I i (stageProj I i y))⁻¹)
  else (if y ∈ Ideal.Quotient.mk (stageModulus I (i.1 + 1) : Ideal D) '' stageSet a I i then
    (stageAlpha a I i (stageProj I i y) - θ i) /
      (stageAlpha a I i (stageProj I i y) * (1 - θ i)) else (1 - θ i)⁻¹)

/-- Definitional expansion of `Papers.arxiv_2610_35139.stageFactor`. -/
theorem stageFactor_def (a : Λ → D) (I : Λ → (Ideal D)⁰) (θ : Fin (stageCount I) → ℝ)
    (i : Fin (stageCount I)) (y : D ⧸ (stageModulus I (i.1 + 1) : Ideal D)) :
    stageFactor a I θ i y =
      @ite ℝ (stageAlpha a I i (stageProj I i y) ≤ θ i) (Classical.propDecidable _)
        (@ite ℝ (y ∈ Ideal.Quotient.mk (stageModulus I (i.1 + 1) : Ideal D) '' stageSet a I i)
          (Classical.propDecidable _) 0 (1 - stageAlpha a I i (stageProj I i y))⁻¹)
        (@ite ℝ (y ∈ Ideal.Quotient.mk (stageModulus I (i.1 + 1) : Ideal D) '' stageSet a I i)
          (Classical.propDecidable _)
          ((stageAlpha a I i (stageProj I i y) - θ i) /
            (stageAlpha a I i (stageProj I i y) * (1 - θ i)))
          (1 - θ i)⁻¹) := by
  classical rfl

/-- Bounds `0 ≤ stageFactor a I θ i y ≤ (1 - θ i)⁻¹` for `θ i ∈ [0, 1/2]`. -/
theorem stageFactor_bounds (a : Λ → D) (I : Λ → (Ideal D)⁰) {θ : Fin (stageCount I) → ℝ}
    {i : Fin (stageCount I)} (hθi : θ i ∈ Set.Icc 0 (1 / 2))
    (y : D ⧸ (stageModulus I (i.1 + 1) : Ideal D)) :
    0 ≤ stageFactor a I θ i y ∧ stageFactor a I θ i y ≤ (1 - θ i)⁻¹ := by
  classical rw [stageFactor_def]; have h1θ : 0 < 1 - θ i := by linarith [hθi.2]
  split_ifs with hle
  · exact ⟨le_rfl, inv_nonneg.mpr h1θ.le⟩
  · exact ⟨inv_nonneg.mpr (by linarith [hθi.2]), inv_anti₀ h1θ (by linarith)⟩
  · have hαpos : 0 < stageAlpha a I i (stageProj I i y) := lt_of_le_of_lt hθi.1 (not_le.mp hle)
    refine ⟨div_nonneg (by linarith) (mul_pos hαpos h1θ).le, ?_⟩
    rw [div_le_iff₀ (mul_pos hαpos h1θ)]
    have hmul : (1 - θ i)⁻¹ * (stageAlpha a I i (stageProj I i y) * (1 - θ i)) =
        stageAlpha a I i (stageProj I i y) := by field_simp [h1θ.ne']
    linarith [hθi.1]
  · exact ⟨inv_nonneg.mpr h1θ.le, le_rfl⟩

/-- The distorted probability mass function `P_k` on `D / Q_k`. -/
noncomputable def distortMeas (a : Λ → D) (I : Λ → (Ideal D)⁰) (θ : Fin (stageCount I) → ℝ) :
    ∀ k : Fin (stageCount I + 1), D ⧸ (stageModulus I k.1 : Ideal D) → ℝ :=
  Fin.induction (fun _ ↦ 1) (fun i prev y ↦ stageFactor a I θ i y *
    (prev (stageProj I i y) / ((stagePrime I i).asIdeal.absNorm ^ stageExp I i : ℝ)))

/-- At stage `0`, `distortMeas a I θ 0 x = 1`. -/
@[simp] theorem distortMeas_zero (a : Λ → D) (I : Λ → (Ideal D)⁰)
    (θ : Fin (stageCount I) → ℝ) (x : D ⧸ (stageModulus I 0 : Ideal D)) :
    distortMeas a I θ 0 x = 1 := rfl

/-- Recurrence equation for `distortMeas` at successor stages. -/
@[simp] theorem distortMeas_succ (a : Λ → D) (I : Λ → (Ideal D)⁰)
    (θ : Fin (stageCount I) → ℝ) (i : Fin (stageCount I))
    (y : D ⧸ (stageModulus I (i.1 + 1) : Ideal D)) :
    distortMeas a I θ i.succ y = stageFactor a I θ i y *
      (distortMeas a I θ i.castSucc (stageProj I i y) /
        ((stagePrime I i).asIdeal.absNorm ^ stageExp I i : ℝ)) := rfl

/-- Uniform extension `P_k^{ext}` of `P_k` to `D / coveringLcm I`. -/
noncomputable def distortExtMeas (a : Λ → D) (I : Λ → (Ideal D)⁰)
    (θ : Fin (stageCount I) → ℝ) (k : Fin (stageCount I + 1))
    (z : D ⧸ (coveringLcm I : Ideal D)) : ℝ :=
  distortMeas a I θ k (quotProj I k.1 z) / (Ideal.absNorm (tailModulus I k.1 : Ideal D) : ℝ)

/-- Definitional expansion of `Papers.arxiv_2610_35139.distortExtMeas`. -/
theorem distortExtMeas_def (a : Λ → D) (I : Λ → (Ideal D)⁰)
    (θ : Fin (stageCount I) → ℝ) (k : Fin (stageCount I + 1))
    (z : D ⧸ (coveringLcm I : Ideal D)) :
    distortExtMeas a I θ k z =
      distortMeas a I θ k (quotProj I k.1 z) /
        (Ideal.absNorm (tailModulus I k.1 : Ideal D) : ℝ) := rfl

/-- At stage `0`, `distortExtMeas` is the uniform probability measure `N(Q)⁻¹`. -/
@[simp] theorem distortExtMeas_zero (a : Λ → D) (I : Λ → (Ideal D)⁰)
    (θ : Fin (stageCount I) → ℝ) (z : D ⧸ (coveringLcm I : Ideal D)) :
    distortExtMeas a I θ 0 z = (Ideal.absNorm (coveringLcm I : Ideal D) : ℝ)⁻¹ := by
  have htz : tailModulus I 0 = coveringLcm I := by
    apply Subtype.ext
    have hfilt : (Finset.univ.filter fun i : Fin (stageCount I) ↦ 0 ≤ i.1) = Finset.univ := by
      ext i; simp
    rw [coe_tailModulus, hfilt, prod_stagePrime_pow_stageExp]
  change distortMeas a I θ 0 (quotProj I 0 z) /
    (Ideal.absNorm (tailModulus I 0 : Ideal D) : ℝ) = _
  rw [distortMeas_zero, htz, one_div]

/-- Successor recurrence for `distortExtMeas`. -/
theorem distortExtMeas_succ (a : Λ → D) (I : Λ → (Ideal D)⁰) (θ : Fin (stageCount I) → ℝ)
    (i : Fin (stageCount I)) (z : D ⧸ (coveringLcm I : Ideal D)) :
    distortExtMeas a I θ i.succ z =
      stageFactor a I θ i (quotProj I (i.1 + 1) z) * distortExtMeas a I θ i.castSucc z := by
  rw [distortExtMeas_def, distortMeas_succ, distortExtMeas_def]
  dsimp only [Fin.val_succ, Fin.val_castSucc]
  rw [stageProj_quotProj, coe_tailModulus_eq_mul_succ I i, map_mul, map_pow, Nat.cast_mul,
    Nat.cast_pow]; ring

/-- Telescoping product representation of `distortExtMeas` in terms of `stageFactor`. -/
theorem distortExtMeas_eq_prod_stageFactor (a : Λ → D) (I : Λ → (Ideal D)⁰)
    (θ : Fin (stageCount I) → ℝ) (k : Fin (stageCount I + 1))
    (z : D ⧸ (coveringLcm I : Ideal D)) :
    distortExtMeas a I θ k z =
      (∏ j : Fin (stageCount I) with j.1 < k.1, stageFactor a I θ j (quotProj I (j.1 + 1) z)) *
        distortExtMeas a I θ 0 z := by
  induction k using Fin.induction with
  | zero => simp
  | succ i ih =>
    have hfilt : (Finset.univ.filter fun j : Fin (stageCount I) ↦ j.1 < i.1 + 1) =
        insert i (Finset.univ.filter fun j : Fin (stageCount I) ↦ j.1 < i.1) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Nat.lt_succ_iff_lt_or_eq, Fin.ext_iff]; tauto
    rw [distortExtMeas_succ, ih, Fin.val_succ, hfilt, Finset.prod_insert (by simp), mul_assoc]; rfl

/-- Membership equivalence in quotient images for `stageModulus I k`-periodic sets. -/
theorem mem_mk_image_iff_quotProj (I : Λ → (Ideal D)⁰) (k : ℕ) {S : Set D}
    (hS : IsPeriodicMod (stageModulus I k) S) (z : D ⧸ (coveringLcm I : Ideal D)) :
    z ∈ Ideal.Quotient.mk (coveringLcm I : Ideal D) '' S ↔
      quotProj I k z ∈ Ideal.Quotient.mk (stageModulus I k : Ideal D) '' S := by
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective z; rw [quotProj_mk]
  refine ⟨fun ⟨x, hxS, hxw⟩ ↦ ⟨x, hxS, ?_⟩, fun ⟨_, hxS, hxw⟩ ↦ ⟨w, ?_, rfl⟩⟩
  · have h := congrArg (quotProj I k) hxw; rwa [quotProj_mk, quotProj_mk] at h
  · exact (hS.mem_iff_of_mk_eq hxw).mp hxS

section WithFiniteQuotients

variable [Ring.HasFiniteQuotients D]

private lemma stageFiber_norm_pos (I : Λ → (Ideal D)⁰) (i : Fin (stageCount I)) :
    (0 : ℝ) < ((stagePrime I i).asIdeal.absNorm ^ stageExp I i : ℝ) := by
  have h1 := one_lt_absNorm_stagePrime I i; positivity

/-- `stageAlpha` is at most `1`. -/
theorem stageAlpha_le_one (a : Λ → D) (I : Λ → (Ideal D)⁰) (i : Fin (stageCount I))
    (x : D ⧸ (stageModulus I i.1 : Ideal D)) : stageAlpha a I i x ≤ 1 := by
  have hfin : Finite (D ⧸ (stageModulus I (i.1 + 1) : Ideal D)) := quot_finite _
  rw [stageAlpha_def, div_le_one (stageFiber_norm_pos I i), ← Nat.cast_pow, Nat.cast_le,
    ← card_stageFiber I i x]
  exact Nat.card_le_card_of_injective (fun y : {y // stageProj I i y = x ∧
      y ∈ Ideal.Quotient.mk (stageModulus I (i.1 + 1) : Ideal D) '' stageSet a I i} ↦
      (⟨y.1, y.2.1⟩ : {y // stageProj I i y = x}))
    (by rintro ⟨y₁, _⟩ ⟨y₂, _⟩ h; cases h; rfl)

/-- On `B_i`, `stageFactor a I θ i y ≤ 1`. -/
theorem stageFactor_le_one_of_mem (a : Λ → D) (I : Λ → (Ideal D)⁰)
    {θ : Fin (stageCount I) → ℝ} {i : Fin (stageCount I)} (hθi : θ i ∈ Set.Icc 0 (1 / 2))
    {y : D ⧸ (stageModulus I (i.1 + 1) : Ideal D)}
    (hy : y ∈ Ideal.Quotient.mk (stageModulus I (i.1 + 1) : Ideal D) '' stageSet a I i) :
    stageFactor a I θ i y ≤ 1 := by
  classical rw [stageFactor_def]; have h1θ : 0 < 1 - θ i := by linarith [hθi.2]
  by_cases hle : stageAlpha a I i (stageProj I i y) ≤ θ i
  · simp only [hle, ↓reduceIte, hy]; exact zero_le_one
  · have hαpos : 0 < stageAlpha a I i (stageProj I i y) := lt_of_le_of_lt hθi.1 (not_le.mp hle)
    simp only [hle, ↓reduceIte, hy]; rw [div_le_one (mul_pos hαpos h1θ)]
    nlinarith [hθi.1, stageAlpha_le_one a I i (stageProj I i y)]

/-- Fiber counts of `F_i(x) ∩ B_i` and `F_i(x) \ B_i` in terms of `stageAlpha a I i x`. -/
theorem card_stageFiber_inter_and_compl (a : Λ → D) (I : Λ → (Ideal D)⁰)
    (i : Fin (stageCount I)) (x : D ⧸ (stageModulus I i.1 : Ideal D)) :
    (Nat.card {y : D ⧸ (stageModulus I (i.1 + 1) : Ideal D) // stageProj I i y = x ∧
        y ∈ Ideal.Quotient.mk (stageModulus I (i.1 + 1) : Ideal D) '' stageSet a I i} : ℝ) =
      stageAlpha a I i x * ((stagePrime I i).asIdeal.absNorm ^ stageExp I i : ℝ) ∧
    (Nat.card {y : D ⧸ (stageModulus I (i.1 + 1) : Ideal D) // stageProj I i y = x ∧
        y ∉ Ideal.Quotient.mk (stageModulus I (i.1 + 1) : Ideal D) '' stageSet a I i} : ℝ) =
      (1 - stageAlpha a I i x) * ((stagePrime I i).asIdeal.absNorm ^ stageExp I i : ℝ) := by
  classical
  have hft1 : Fintype (D ⧸ (stageModulus I (i.1 + 1) : Ideal D)) :=
    @Fintype.ofFinite _ (quot_finite _)
  let B := Ideal.Quotient.mk (stageModulus I (i.1 + 1) : Ideal D) '' stageSet a I i
  have hB : (Nat.card {y // stageProj I i y = x ∧ y ∈ B} : ℝ) =
      stageAlpha a I i x * ((stagePrime I i).asIdeal.absNorm ^ stageExp I i : ℝ) := by
    rw [stageAlpha_def, div_mul_cancel₀ _ (stageFiber_norm_pos I i).ne']
  have hnat : Nat.card {y // stageProj I i y = x ∧ y ∈ B} +
      Nat.card {y // stageProj I i y = x ∧ y ∉ B} =
      (stagePrime I i).asIdeal.absNorm ^ stageExp I i := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
      Fintype.card_subtype, ← card_stageFiber I i x, Nat.card_eq_fintype_card, Fintype.card_subtype]
    have h1 : (Finset.univ.filter fun y ↦ stageProj I i y = x ∧ y ∈ B) =
        (Finset.univ.filter fun y ↦ stageProj I i y = x).filter (· ∈ B) := by
      ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have h2 : (Finset.univ.filter fun y ↦ stageProj I i y = x ∧ y ∉ B) =
        (Finset.univ.filter fun y ↦ stageProj I i y = x).filter (· ∉ B) := by
      ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [h1, h2, Finset.card_filter_add_card_filter_not]
  have hsplit : (Nat.card {y // stageProj I i y = x ∧ y ∈ B} : ℝ) +
      (Nat.card {y // stageProj I i y = x ∧ y ∉ B} : ℝ) =
      ((stagePrime I i).asIdeal.absNorm ^ stageExp I i : ℝ) := by
    exact_mod_cast (by simpa only [Nat.cast_pow] using hnat)
  exact ⟨hB, by linarith⟩

private lemma sum_stageFactor_fiber (a : Λ → D) (I : Λ → (Ideal D)⁰)
    {θ : Fin (stageCount I) → ℝ} {i : Fin (stageCount I)} (hθi : θ i ∈ Set.Icc 0 (1 / 2))
    (x : D ⧸ (stageModulus I i.1 : Ideal D))
    [Fintype (D ⧸ (stageModulus I (i.1 + 1) : Ideal D))] :
    ∑ y : D ⧸ (stageModulus I (i.1 + 1) : Ideal D),
      @ite ℝ (stageProj I i y = x) (Classical.propDecidable _) (stageFactor a I θ i y) 0 =
      ((stagePrime I i).asIdeal.absNorm ^ stageExp I i : ℝ) := by
  classical
  obtain ⟨hB, hC⟩ := card_stageFiber_inter_and_compl a I i x
  let B := Ideal.Quotient.mk (stageModulus I (i.1 + 1) : Ideal D) '' stageSet a I i
  have hcnt : ∀ (P : D ⧸ (stageModulus I (i.1 + 1) : Ideal D) → Prop) (c : ℝ),
      (∀ y, stageProj I i y = x → P y → stageFactor a I θ i y = c) →
      (∑ y : D ⧸ (stageModulus I (i.1 + 1) : Ideal D),
        @ite ℝ (stageProj I i y = x ∧ P y) (Classical.propDecidable _) (stageFactor a I θ i y) 0) =
        (Nat.card {y // stageProj I i y = x ∧ P y} : ℝ) * c := fun P c hc ↦ by
    rw [← sum_ite_const (fun y ↦ stageProj I i y = x ∧ P y) c]
    exact Finset.sum_congr rfl fun y _ ↦ by split_ifs with h <;> [exact hc y h.1 h.2; rfl]
  have hsplit : ∑ y : D ⧸ (stageModulus I (i.1 + 1) : Ideal D),
      (if stageProj I i y = x then stageFactor a I θ i y else 0) =
      (∑ y : D ⧸ (stageModulus I (i.1 + 1) : Ideal D),
        @ite ℝ (stageProj I i y = x ∧ y ∈ B) (Classical.propDecidable _)
          (stageFactor a I θ i y) 0) +
      (∑ y : D ⧸ (stageModulus I (i.1 + 1) : Ideal D),
        @ite ℝ (stageProj I i y = x ∧ y ∉ B) (Classical.propDecidable _)
          (stageFactor a I θ i y) 0) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hyx : stageProj I i y = x <;> by_cases hyB : y ∈ B <;>
      simp only [hyx, hyB, and_self, and_true, and_false, ↓reduceIte,
        not_true_eq_false, not_false_eq_true, add_zero, zero_add]
  rw [hsplit]; by_cases hle : stageAlpha a I i x ≤ θ i
  · have h1α : 1 - stageAlpha a I i x ≠ 0 := by linarith [hθi.2]
    have hsB := hcnt (· ∈ B) 0 fun y hyx _ ↦ by
      rw [stageFactor_def]; split_ifs <;> first | rfl | exact absurd (hyx ▸ hle) ‹_›
    have hsC := hcnt (· ∉ B) (1 - stageAlpha a I i x)⁻¹ fun y hyx _ ↦ by
      rw [stageFactor_def]; split_ifs <;> first | rw [hyx] | exact absurd (hyx ▸ hle) ‹_›
    rw [hsB, hsC, mul_zero, zero_add, hC]; field_simp [h1α]
  · have hαpos : 0 < stageAlpha a I i x := lt_of_le_of_lt hθi.1 (not_le.mp hle)
    have h1θ : 1 - θ i ≠ 0 := by linarith [hθi.2]
    have hsB := hcnt (· ∈ B) ((stageAlpha a I i x - θ i) / (stageAlpha a I i x * (1 - θ i)))
        fun y hyx _ ↦ by
      rw [stageFactor_def]; split_ifs <;> first | rw [hyx] | exact absurd (hyx ▸ ‹_›) hle
    have hsC := hcnt (· ∉ B) (1 - θ i)⁻¹ fun y hyx _ ↦ by
      rw [stageFactor_def]; split_ifs <;> first | rfl | exact absurd (hyx ▸ ‹_›) hle
    rw [hsB, hsC, hB, hC]; field_simp [hαpos.ne', h1θ]; ring

/-- `distortMeas` is nonnegative whenever `θ i ∈ [0, 1/2]` for all `i`. -/
theorem distortMeas_nonneg (a : Λ → D) (I : Λ → (Ideal D)⁰) {θ : Fin (stageCount I) → ℝ}
    (hθ : ∀ i, θ i ∈ Set.Icc 0 (1 / 2)) (k : Fin (stageCount I + 1))
    (x : D ⧸ (stageModulus I k.1 : Ideal D)) : 0 ≤ distortMeas a I θ k x := by
  induction k using Fin.induction with
  | zero => exact zero_le_one
  | succ i ih =>
    rw [distortMeas_succ]
    exact mul_nonneg (stageFactor_bounds a I (hθ i) x).1
      (div_nonneg (ih (stageProj I i x)) (stageFiber_norm_pos I i).le)

/-- Fiber mass preservation: `∑_{y ∈ F_i(x)} P_{i+1}(y) = P_i(x)`. -/
theorem sum_distortMeas_stageFiber (a : Λ → D) (I : Λ → (Ideal D)⁰)
    {θ : Fin (stageCount I) → ℝ} (hθ : ∀ j, θ j ∈ Set.Icc 0 (1 / 2))
    (i : Fin (stageCount I)) (x : D ⧸ (stageModulus I i.1 : Ideal D))
    [Fintype (D ⧸ (stageModulus I (i.1 + 1) : Ideal D))] :
    ∑ y : D ⧸ (stageModulus I (i.1 + 1) : Ideal D),
      @ite ℝ (stageProj I i y = x) (Classical.propDecidable _) (distortMeas a I θ i.succ y) 0 =
      distortMeas a I θ i.castSucc x := by
  classical
  have hcongr : ∑ y : D ⧸ (stageModulus I (i.1 + 1) : Ideal D),
      (if stageProj I i y = x then distortMeas a I θ i.succ y else 0) =
      (∑ y : D ⧸ (stageModulus I (i.1 + 1) : Ideal D),
        if stageProj I i y = x then stageFactor a I θ i y else 0) *
        (distortMeas a I θ i.castSucc x /
          ((stagePrime I i).asIdeal.absNorm ^ stageExp I i : ℝ)) := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun y _ ↦ ?_
    split_ifs with h <;> [rw [distortMeas_succ, h]; rw [zero_mul]]
  rw [hcongr, sum_stageFactor_fiber a I (hθ i) x, mul_div_cancel₀ _ (stageFiber_norm_pos I i).ne']

/-- `distortExtMeas` is nonnegative whenever `θ i ∈ [0, 1/2]` for all `i`. -/
theorem distortExtMeas_nonneg (a : Λ → D) (I : Λ → (Ideal D)⁰) {θ : Fin (stageCount I) → ℝ}
    (hθ : ∀ i, θ i ∈ Set.Icc 0 (1 / 2)) (k : Fin (stageCount I + 1))
    (z : D ⧸ (coveringLcm I : Ideal D)) : 0 ≤ distortExtMeas a I θ k z :=
  div_nonneg (distortMeas_nonneg a I hθ k _) (Nat.cast_nonneg _)

/-- At stage `0`, `distortExtMeas` is strictly positive. -/
theorem distortExtMeas_zero_pos (a : Λ → D) (I : Λ → (Ideal D)⁰) (θ : Fin (stageCount I) → ℝ)
    (z : D ⧸ (coveringLcm I : Ideal D)) : 0 < distortExtMeas a I θ 0 z := by
  rw [distortExtMeas_zero]; have hpos := Ideal.absNorm_pos_of_nonZeroDivisors (coveringLcm I)
  positivity

/-- Fiber sum of `distortExtMeas a I θ k` over `quotProj I k.1 z = x` equals `distortMeas`. -/
theorem sum_distortExtMeas_quotFiber_eq (a : Λ → D) (I : Λ → (Ideal D)⁰)
    (θ : Fin (stageCount I) → ℝ) (k : Fin (stageCount I + 1))
    (x : D ⧸ (stageModulus I k.1 : Ideal D)) [Fintype (D ⧸ (coveringLcm I : Ideal D))] :
    ∑ z : D ⧸ (coveringLcm I : Ideal D),
      @ite ℝ (quotProj I k.1 z = x) (Classical.propDecidable _) (distortExtMeas a I θ k z) 0 =
      distortMeas a I θ k x := by
  classical
  have hpos : (Ideal.absNorm (tailModulus I k.1 : Ideal D) : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Ideal.absNorm_pos_of_nonZeroDivisors (tailModulus I k.1))).ne'
  have hcard : (Nat.card {z : D ⧸ (coveringLcm I : Ideal D) // quotProj I k.1 z = x} : ℝ) =
      (Ideal.absNorm (tailModulus I k.1 : Ideal D) : ℝ) := by
    exact_mod_cast card_quotFiber I k.1 x
  have hcongr : (∑ z : D ⧸ (coveringLcm I : Ideal D),
      if quotProj I k.1 z = x then distortExtMeas a I θ k z else 0) =
      ∑ z : D ⧸ (coveringLcm I : Ideal D),
        if quotProj I k.1 z = x then
          distortMeas a I θ k x / (Ideal.absNorm (tailModulus I k.1 : Ideal D) : ℝ) else 0 :=
    Finset.sum_congr rfl fun z _ ↦ by split_ifs with h <;> [rw [distortExtMeas_def, h]; rfl]
  rw [hcongr, sum_ite_const, hcard, mul_div_cancel₀ _ hpos]

private lemma sum_distortExtMeas_quotFiber_succ (a : Λ → D) (I : Λ → (Ideal D)⁰)
    {θ : Fin (stageCount I) → ℝ} (hθ : ∀ j, θ j ∈ Set.Icc 0 (1 / 2))
    (i : Fin (stageCount I)) (u : D ⧸ (stageModulus I i.1 : Ideal D))
    [Fintype (D ⧸ (coveringLcm I : Ideal D))] :
    ∑ z : D ⧸ (coveringLcm I : Ideal D),
      @ite ℝ (quotProj I i.1 z = u) (Classical.propDecidable _) (distortExtMeas a I θ i.succ z) 0 =
      distortMeas a I θ i.castSucc u := by
  classical
  have hft1 : Fintype (D ⧸ (stageModulus I (i.1 + 1) : Ideal D)) :=
    @Fintype.ofFinite _ (quot_finite _)
  rw [sum_fiberwise_ite (quotProj I (i.1 + 1))]
  have h1 : ∀ y : D ⧸ (stageModulus I (i.1 + 1) : Ideal D),
      (∑ z : D ⧸ (coveringLcm I : Ideal D),
        if quotProj I (i.1 + 1) z = y then
          (if quotProj I i.1 z = u then distortExtMeas a I θ i.succ z else 0) else 0) =
      if stageProj I i y = u then distortMeas a I θ i.succ y else 0 := fun y ↦ by
    have hcongr : ∑ z : D ⧸ (coveringLcm I : Ideal D),
        (if quotProj I (i.1 + 1) z = y then
          (if quotProj I i.1 z = u then distortExtMeas a I θ i.succ z else 0) else 0) =
        if stageProj I i y = u then
          ∑ z : D ⧸ (coveringLcm I : Ideal D),
            if quotProj I (i.1 + 1) z = y then distortExtMeas a I θ i.succ z else 0 else 0 := by
      by_cases hy : stageProj I i y = u
      · simp only [hy, ↓reduceIte]; refine Finset.sum_congr rfl fun z _ ↦ ?_
        split_ifs with h1 h2 <;>
          first | rfl | exact absurd (by rw [← stageProj_quotProj, h1, hy]) h2
      · simp only [hy, ↓reduceIte]; exact Finset.sum_eq_zero fun z _ ↦ by
          split_ifs with h1 h2
          · exact absurd (by rw [← stageProj_quotProj, h1] at h2; exact h2) hy
          · rfl
          · rfl
    rw [hcongr]; split_ifs
    · simpa only [Fin.val_succ] using sum_distortExtMeas_quotFiber_eq a I θ i.succ y
    · rfl
  simp_rw [h1]; exact sum_distortMeas_stageFiber a I hθ i u

/-- For `k ≤ m`, the fiber sum of `distortExtMeas a I θ m` over `quotProj I k.1 z = x` equals
`distortMeas a I θ k x`. -/
theorem sum_distortExtMeas_quotFiber_of_le (a : Λ → D) (I : Λ → (Ideal D)⁰)
    {θ : Fin (stageCount I) → ℝ} (hθ : ∀ j, θ j ∈ Set.Icc 0 (1 / 2))
    {k m : Fin (stageCount I + 1)} (hkm : k.1 ≤ m.1)
    (x : D ⧸ (stageModulus I k.1 : Ideal D)) [Fintype (D ⧸ (coveringLcm I : Ideal D))] :
    ∑ z : D ⧸ (coveringLcm I : Ideal D),
      @ite ℝ (quotProj I k.1 z = x) (Classical.propDecidable _) (distortExtMeas a I θ m z) 0 =
      distortMeas a I θ k x := by
  classical
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hkm
  induction d generalizing m with
  | zero =>
    have hmk : m = k := Fin.ext (by omega)
    subst hmk; exact sum_distortExtMeas_quotFiber_eq a I θ m x
  | succ d ih =>
    let i : Fin (stageCount I) := ⟨m.1 - 1, by omega⟩
    have hi_succ : i.succ = m := Fin.ext (by dsimp [i]; omega)
    have hki : k.1 ≤ i.1 := by dsimp [i]; omega
    have hft0 : Fintype (D ⧸ (stageModulus I i.1 : Ideal D)) := @Fintype.ofFinite _ (quot_finite _)
    let f0 := Ideal.Quotient.factor (Ideal.dvd_iff_le.mp (stageModulus_dvd_of_le I hki))
    have hq : ∀ z, f0 (quotProj I i.1 z) = quotProj I k.1 z := fun z ↦ by
      obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective z; rfl
    have hstep : ∀ (t : Fin (stageCount I + 1)),
        (∑ z : D ⧸ (coveringLcm I : Ideal D),
          if quotProj I k.1 z = x then distortExtMeas a I θ t z else 0) =
        ∑ u : D ⧸ (stageModulus I i.1 : Ideal D),
          if f0 u = x then
            ∑ z : D ⧸ (coveringLcm I : Ideal D),
              (if quotProj I i.1 z = u then distortExtMeas a I θ t z else 0) else 0 := fun t ↦ by
      rw [sum_fiberwise_ite (quotProj I i.1)]; refine Finset.sum_congr rfl fun u _ ↦ ?_
      by_cases hu : f0 u = x
      · simp only [hu, ↓reduceIte]; refine Finset.sum_congr rfl fun z _ ↦ ?_
        split_ifs with h1 h2 <;> first | rfl | exact absurd (by rw [← hq, h1, hu]) h2
      · simp only [hu, ↓reduceIte]; exact Finset.sum_eq_zero fun z _ ↦ by
          split_ifs with h1 h2
          · exact absurd (by rw [← hq, h1] at h2; exact h2) hu
          · rfl
          · rfl
    have heq_cs : ∀ u : D ⧸ (stageModulus I i.1 : Ideal D),
        (∑ z : D ⧸ (coveringLcm I : Ideal D),
          if quotProj I i.1 z = u then distortExtMeas a I θ i.castSucc z else 0) =
        distortMeas a I θ i.castSucc u := fun u ↦ by
      change (∑ z : D ⧸ (coveringLcm I : Ideal D),
        if quotProj I i.castSucc.1 z = u then distortExtMeas a I θ i.castSucc z else 0) = _
      exact sum_distortExtMeas_quotFiber_eq a I θ i.castSucc u
    rw [← hi_succ, hstep i.succ]
    simp_rw [sum_distortExtMeas_quotFiber_succ a I hθ i, ← heq_cs]
    rw [← hstep i.castSucc]; exact ih (m := i.castSucc) hki (by dsimp [i]; omega)

/-- The distorted measure `P_k^{ext}(S)` of a subset `S ⊆ D`. -/
noncomputable def distortSetMeas (a : Λ → D) (I : Λ → (Ideal D)⁰)
    (θ : Fin (stageCount I) → ℝ) (k : Fin (stageCount I + 1)) (S : Set D) : ℝ := by
  classical
  have hfin : Finite (D ⧸ (coveringLcm I : Ideal D)) :=
    Ring.HasFiniteQuotients.finiteQuotient
      (by simpa only [Submodule.zero_eq_bot] using nonZeroDivisors.ne_zero (coveringLcm I).2)
  have hft : Fintype (D ⧸ (coveringLcm I : Ideal D)) := Fintype.ofFinite _
  exact ∑ z : D ⧸ (coveringLcm I : Ideal D),
    if z ∈ Ideal.Quotient.mk (coveringLcm I : Ideal D) '' S then
      distortExtMeas a I θ k z else 0

/-- Sum formula for `Papers.arxiv_2610_35139.distortSetMeas` with an arbitrary `Fintype`
instance. -/
theorem distortSetMeas_eq_sum (a : Λ → D) (I : Λ → (Ideal D)⁰) (θ : Fin (stageCount I) → ℝ)
    (k : Fin (stageCount I + 1)) (S : Set D) [Fintype (D ⧸ (coveringLcm I : Ideal D))] :
    distortSetMeas a I θ k S =
      ∑ z : D ⧸ (coveringLcm I : Ideal D),
        @ite ℝ (z ∈ Ideal.Quotient.mk (coveringLcm I : Ideal D) '' S)
          (Classical.propDecidable _) (distortExtMeas a I θ k z) 0 := by
  classical rw [distortSetMeas]; convert Fintype.sum_congr _ _ (fun _ ↦ rfl)

/-- `distortSetMeas` of the empty set is `0`. -/
@[simp] theorem distortSetMeas_empty (a : Λ → D) (I : Λ → (Ideal D)⁰)
    (θ : Fin (stageCount I) → ℝ) (k : Fin (stageCount I + 1)) :
    distortSetMeas a I θ k ∅ = 0 := by
  classical
  have hft : Fintype (D ⧸ (coveringLcm I : Ideal D)) := @Fintype.ofFinite _ (quot_finite _)
  rw [distortSetMeas_eq_sum]
  exact Finset.sum_eq_zero fun z _ ↦ by
    split_ifs with h
    · exfalso; rw [Set.image_empty] at h; exact h
    · rfl

/-- `distortSetMeas` of `Set.univ` is `1`. -/
theorem distortSetMeas_univ (a : Λ → D) (I : Λ → (Ideal D)⁰)
    {θ : Fin (stageCount I) → ℝ} (hθ : ∀ i, θ i ∈ Set.Icc 0 (1 / 2))
    (k : Fin (stageCount I + 1)) : distortSetMeas a I θ k Set.univ = 1 := by
  classical
  have hftQ : Fintype (D ⧸ (coveringLcm I : Ideal D)) := @Fintype.ofFinite _ (quot_finite _)
  have h0 : ∀ z : D ⧸ (coveringLcm I : Ideal D), quotProj I 0 z = 0 := fun z ↦ by
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [quotProj_mk, Ideal.Quotient.eq_zero_iff_mem, stageModulus_zero, Submonoid.coe_one,
      Ideal.one_eq_top]; trivial
  rw [distortSetMeas_eq_sum]
  have hcongr : (∑ z : D ⧸ (coveringLcm I : Ideal D),
      if z ∈ Ideal.Quotient.mk (coveringLcm I : Ideal D) '' Set.univ then
        distortExtMeas a I θ k z else 0) =
      ∑ z : D ⧸ (coveringLcm I : Ideal D),
        if quotProj I 0 z = 0 then distortExtMeas a I θ k z else 0 := by
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    split_ifs with h1 h2
    · rfl
    · exact absurd (h0 z) h2
    · exfalso; rw [Set.image_univ, Ideal.Quotient.mk_surjective.range_eq] at h1
      exact h1 (Set.mem_univ z)
    · rfl
  have hsum := sum_distortExtMeas_quotFiber_of_le a I hθ (k := 0) (m := k) (Nat.zero_le k.1)
    (0 : D ⧸ (stageModulus I 0 : Ideal D))
  rw [distortMeas_zero] at hsum; exact hcongr.trans hsum

/-- At stage `0`, `distortSetMeas` equals `periodicDensityMod (coveringLcm I)`. -/
@[simp] theorem distortSetMeas_zero (a : Λ → D) (I : Λ → (Ideal D)⁰)
    (θ : Fin (stageCount I) → ℝ) (S : Set D) :
    distortSetMeas a I θ 0 S = periodicDensityMod (coveringLcm I) S := by
  classical
  have hft : Fintype (D ⧸ (coveringLcm I : Ideal D)) := @Fintype.ofFinite _ (quot_finite _)
  rw [distortSetMeas_eq_sum, periodicDensityMod_def, div_eq_mul_inv]
  have hcongr : (∑ z : D ⧸ (coveringLcm I : Ideal D),
      if z ∈ Ideal.Quotient.mk (coveringLcm I : Ideal D) '' S then
        distortExtMeas a I θ 0 z else 0) =
      ∑ z : D ⧸ (coveringLcm I : Ideal D),
        if z ∈ Ideal.Quotient.mk (coveringLcm I : Ideal D) '' S then
          (Ideal.absNorm (coveringLcm I : Ideal D) : ℝ)⁻¹ else 0 :=
    Finset.sum_congr rfl fun z _ ↦ by split_ifs <;> [exact distortExtMeas_zero a I θ z; rfl]
  rw [hcongr, sum_ite_const]

/-- Complement identity for `Q`-periodic sets under `distortSetMeas`. -/
theorem distortSetMeas_compl (a : Λ → D) (I : Λ → (Ideal D)⁰) {θ : Fin (stageCount I) → ℝ}
    (hθ : ∀ i, θ i ∈ Set.Icc 0 (1 / 2)) (k : Fin (stageCount I + 1)) {S : Set D}
    (hS : IsPeriodicMod (coveringLcm I) S) :
    distortSetMeas a I θ k Sᶜ = 1 - distortSetMeas a I θ k S := by
  classical
  have hft : Fintype (D ⧸ (coveringLcm I : Ideal D)) := @Fintype.ofFinite _ (quot_finite _)
  have hcomp : Ideal.Quotient.mk (coveringLcm I : Ideal D) '' Sᶜ =
      (Ideal.Quotient.mk (coveringLcm I : Ideal D) '' S)ᶜ := by
    ext z; obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    simp only [Set.mem_image, Set.mem_compl_iff]
    exact ⟨fun ⟨_, hyS, hyx⟩ ⟨_, hwS, hwx⟩ ↦
      hyS ((hS.mem_iff_of_mk_eq (hyx.trans hwx.symm)).mpr hwS),
      fun hx ↦ ⟨x, fun hxS ↦ hx ⟨x, hxS, rfl⟩, rfl⟩⟩
  rw [eq_sub_iff_add_eq, distortSetMeas_eq_sum, distortSetMeas_eq_sum, ← Finset.sum_add_distrib]
  have huniv := distortSetMeas_univ a I hθ k
  rw [distortSetMeas_eq_sum] at huniv; rw [← huniv]
  refine Finset.sum_congr rfl fun z _ ↦ ?_; rw [hcomp]
  have hu : z ∈ Ideal.Quotient.mk (coveringLcm I : Ideal D) '' Set.univ := by
    rw [Set.image_univ, Ideal.Quotient.mk_surjective.range_eq]; exact Set.mem_univ z
  split_ifs <;> first | exact add_zero _ | exact zero_add _ | contradiction

/-- Finite union bound for `distortSetMeas`. -/
theorem distortSetMeas_iUnion_le {ι : Type*} [Fintype ι] (a : Λ → D) (I : Λ → (Ideal D)⁰)
    {θ : Fin (stageCount I) → ℝ} (hθ : ∀ i, θ i ∈ Set.Icc 0 (1 / 2))
    (k : Fin (stageCount I + 1)) (S : ι → Set D) :
    distortSetMeas a I θ k (⋃ j : ι, S j) ≤ ∑ j : ι, distortSetMeas a I θ k (S j) := by
  classical
  have hft : Fintype (D ⧸ (coveringLcm I : Ideal D)) := @Fintype.ofFinite _ (quot_finite _)
  rw [distortSetMeas_eq_sum]; simp_rw [distortSetMeas_eq_sum]; rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun z _ ↦ ?_; rw [Set.image_iUnion, Set.mem_iUnion]
  split_ifs with h
  · obtain ⟨j₀, hj₀⟩ := h
    have hle := Finset.single_le_sum
      (f := fun j : ι ↦ if z ∈ Ideal.Quotient.mk (coveringLcm I : Ideal D) '' S j then
        distortExtMeas a I θ k z else 0)
      (fun j _ ↦ by split_ifs <;> [exact distortExtMeas_nonneg a I hθ k z; exact le_rfl])
      (Finset.mem_univ j₀)
    by_cases hmem : z ∈ Ideal.Quotient.mk (coveringLcm I : Ideal D) '' S j₀
    · simp only [hmem, ↓reduceIte] at hle; exact hle
    · exact absurd hj₀ hmem
  · exact Finset.sum_nonneg fun j _ ↦ by
      split_ifs <;> [exact distortExtMeas_nonneg a I hθ k z; exact le_rfl]

/-- For a `Q_k`-periodic set `S`, `distortSetMeas m S = distortSetMeas k S` whenever `k ≤ m`. -/
theorem distortSetMeas_eq_of_isPeriodicMod_of_le (a : Λ → D) (I : Λ → (Ideal D)⁰)
    {θ : Fin (stageCount I) → ℝ} (hθ : ∀ i, θ i ∈ Set.Icc 0 (1 / 2))
    {k m : Fin (stageCount I + 1)} (hkm : k.1 ≤ m.1) {S : Set D}
    (hS : IsPeriodicMod (stageModulus I k.1) S) :
    distortSetMeas a I θ m S = distortSetMeas a I θ k S := by
  classical
  have hftQ : Fintype (D ⧸ (coveringLcm I : Ideal D)) := @Fintype.ofFinite _ (quot_finite _)
  have hftK : Fintype (D ⧸ (stageModulus I k.1 : Ideal D)) := @Fintype.ofFinite _ (quot_finite _)
  have heq : ∀ s : Fin (stageCount I + 1),
      (∑ z : D ⧸ (coveringLcm I : Ideal D),
        if z ∈ Ideal.Quotient.mk (coveringLcm I : Ideal D) '' S then
          distortExtMeas a I θ s z else 0) =
      ∑ x : D ⧸ (stageModulus I k.1 : Ideal D),
        if x ∈ Ideal.Quotient.mk (stageModulus I k.1 : Ideal D) '' S then
          ∑ z : D ⧸ (coveringLcm I : Ideal D),
            (if quotProj I k.1 z = x then distortExtMeas a I θ s z else 0) else 0 := fun s ↦ by
    rw [sum_fiberwise_ite (quotProj I k.1)]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : x ∈ Ideal.Quotient.mk (stageModulus I k.1 : Ideal D) '' S
    · simp only [hx, ↓reduceIte]; refine Finset.sum_congr rfl fun z _ ↦ ?_
      split_ifs with h1 h2 <;>
        first | rfl | exact absurd ((mem_mk_image_iff_quotProj I k.1 hS z).mpr (h1.symm ▸ hx)) h2
    · simp only [hx, ↓reduceIte]; exact Finset.sum_eq_zero fun z _ ↦ by
        split_ifs with h1 h2
        · exact absurd ((mem_mk_image_iff_quotProj I k.1 hS z).mp h2) (h1.symm ▸ hx)
        · rfl
        · rfl
  rw [distortSetMeas_eq_sum, distortSetMeas_eq_sum, heq m, heq k]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  split_ifs
  · rw [sum_distortExtMeas_quotFiber_of_le a I hθ hkm x, sum_distortExtMeas_quotFiber_eq]
  · rfl

/-- Periodicity invariance: if `S` is `Q_i`-periodic, then `P_{i+1}(S) = P_i(S)`. -/
theorem distortSetMeas_succ_eq_of_isPeriodicMod (a : Λ → D) (I : Λ → (Ideal D)⁰)
    {θ : Fin (stageCount I) → ℝ} (hθ : ∀ j, θ j ∈ Set.Icc 0 (1 / 2))
    (i : Fin (stageCount I)) {S : Set D} (hS : IsPeriodicMod (stageModulus I i.1) S) :
    distortSetMeas a I θ i.succ S = distortSetMeas a I θ i.castSucc S :=
  distortSetMeas_eq_of_isPeriodicMod_of_le a I hθ (Nat.le_succ i.1) hS

/-- Stage distortion upper bound: for arbitrary `S ⊆ D`, `P_{i+1}(S) ≤ (1 - θ_i)⁻¹ * P_i(S)`. -/
theorem distortSetMeas_succ_le (a : Λ → D) (I : Λ → (Ideal D)⁰)
    {θ : Fin (stageCount I) → ℝ} (hθ : ∀ j, θ j ∈ Set.Icc 0 (1 / 2))
    (i : Fin (stageCount I)) (S : Set D) :
    distortSetMeas a I θ i.succ S ≤ (1 - θ i)⁻¹ * distortSetMeas a I θ i.castSucc S := by
  classical
  have hft : Fintype (D ⧸ (coveringLcm I : Ideal D)) := @Fintype.ofFinite _ (quot_finite _)
  rw [distortSetMeas_eq_sum, distortSetMeas_eq_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ ↦ ?_; split_ifs with hz
  · rw [distortExtMeas_succ]
    exact mul_le_mul_of_nonneg_right (stageFactor_bounds a I (hθ i) _).2
      (distortExtMeas_nonneg a I hθ i.castSucc z)
  · rw [mul_zero]

/-- Stage-set contraction: if `S ⊆ stageSet a I i`, then `P_{i+1}(S) ≤ P_i(S)`. -/
theorem distortSetMeas_succ_le_of_subset (a : Λ → D) (I : Λ → (Ideal D)⁰)
    {θ : Fin (stageCount I) → ℝ} (hθ : ∀ j, θ j ∈ Set.Icc 0 (1 / 2))
    (i : Fin (stageCount I)) {S : Set D} (hS : S ⊆ stageSet a I i) :
    distortSetMeas a I θ i.succ S ≤ distortSetMeas a I θ i.castSucc S := by
  classical
  have hft : Fintype (D ⧸ (coveringLcm I : Ideal D)) := @Fintype.ofFinite _ (quot_finite _)
  rw [distortSetMeas_eq_sum, distortSetMeas_eq_sum]
  refine Finset.sum_le_sum fun z _ ↦ ?_; split_ifs with hz
  · obtain ⟨x, hxS, rfl⟩ := hz; rw [distortExtMeas_succ]
    exact mul_le_of_le_one_left (distortExtMeas_nonneg a I hθ i.castSucc _)
      (stageFactor_le_one_of_mem a I (hθ i) (by rw [quotProj_mk]; exact ⟨x, hS hxS, rfl⟩))
  · exact le_rfl

end WithFiniteQuotients

end DistortionMeasures

end Papers.arxiv_2610_35139
