module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Miller, "Primary decompositions via
   exponent matrices", arXiv:2609.25409, https://arxiv.org/abs/2609.25409. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.MvPolynomial.AssociatedPrimes

import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# The Quotient Algorithm and Primary Characterization of Monomial Ideals

This module formalizes Section 2.2 (the quotient algorithm for primary decomposition of monomial
ideals) and Example `\ref{exm-quotient}` from Jacob Miller's *Primary decompositions via exponent
matrices* (`arXiv:2609.25409`), under standard Lean axioms over
`PaperLib.RingTheory.MvPolynomial.AssociatedPrimes`.

## Main declarations

- **Sufficient primarity criterion**: `isPPrimary_of_forall_exists_X_pow_mem` and
  `isPrimary_of_forall_exists_X_pow_mem`.
- **Primary monomial ideal characterization and radical identification**:
  `isPPrimary_of_forall_minimalMonomialExponents`, `isPrimary_isMonomialIdeal_iff`,
  `isPPrimary_coordVarIdeal_of_isPrimary`, `iDegree_ne_zero_iff_exists_minimalMonomialExponents`,
  and `isPrimary_isMonomialIdeal_iff_iDegree`.
- **Quotient-algorithm splitting and termination**: `quotient_step_eq_inf`,
  `quotient_step_eq_inf_iDegree`, `iDegree_colon_monomial_eq_zero`,
  `iDegree_colon_X_pow_eq_zero`, and `exists_primaryDecomposition_via_quotient`.
- **Worked example**: `exm_quotient`.

## Source correspondence

- Section 2.2 (`Primary_decompositions_via_exponent_matrices.tex:154-162`):
  `isPPrimary_of_forall_exists_X_pow_mem`, `isPrimary_of_forall_exists_X_pow_mem`,
  `isPPrimary_of_forall_minimalMonomialExponents`, `isPrimary_isMonomialIdeal_iff`,
  `isPPrimary_coordVarIdeal_of_isPrimary`, `isPrimary_isMonomialIdeal_iff_iDegree`,
  `quotient_step_eq_inf`, `quotient_step_eq_inf_iDegree`, `iDegree_colon_monomial_eq_zero`,
  `iDegree_colon_X_pow_eq_zero`, `exists_primaryDecomposition_via_quotient`.
- Section 2.2, `\label{exm-quotient}`
  (`Primary_decompositions_via_exponent_matrices.tex:164-173`): `exm_quotient`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_25409

open MvPolynomial

/-! ### 1. Private monomial and polynomial-filtration helpers -/

section Helpers

private lemma support_monomial_one {V K : Type*} [CommSemiring K] [Nontrivial K] (α : V →₀ ℕ) :
    (monomial α (1 : K)).support = {α} := by
  classical rw [support_monomial, ite_eq_right one_ne_zero]

private lemma monomial_one_mem_span_monomial_image_iff {V K : Type*} [CommSemiring K]
    [Nontrivial K] {S : Set (V →₀ ℕ)} {β : V →₀ ℕ} :
    monomial β (1 : K) ∈ Ideal.span ((fun α : V →₀ ℕ ↦ monomial α (1 : K)) '' S) ↔
      ∃ α ∈ S, α ≤ β := by
  rw [mem_ideal_span_monomial_image, support_monomial_one]; simp

private lemma isMonomialIdeal_span_singleton_monomial {V K : Type*} [CommSemiring K]
    (a : V →₀ ℕ) :
    IsMonomialIdeal (Ideal.span ({monomial a (1 : K)} : Set (MvPolynomial V K))) := by
  rw [← Set.image_singleton (f := fun α : V →₀ ℕ ↦ monomial α (1 : K))]
  exact isMonomialIdeal_span_monomial_image {a}

private lemma monomial_one_mem_span_singleton_iff {V K : Type*} [CommSemiring K] [Nontrivial K]
    {a m : V →₀ ℕ} :
    monomial m (1 : K) ∈ Ideal.span ({monomial a (1 : K)} : Set (MvPolynomial V K)) ↔ a ≤ m := by
  rw [← Set.image_singleton (f := fun α : V →₀ ℕ ↦ monomial α (1 : K)),
    monomial_one_mem_span_monomial_image_iff]; simp

private lemma coeff_filter_sum {V K : Type*} [CommRing K] [DecidableEq V] (f : MvPolynomial V K)
    (T : Finset V) (u m : V →₀ ℕ) :
    (∑ d ∈ f.support with d.filter (· ∈ T) = u, monomial d (f.coeff d)).coeff m =
      if m.filter (· ∈ T) = u then f.coeff m else 0 := by
  rw [coeff_sum]
  split_ifs with hmu
  · by_cases hm : m ∈ f.support
    · rw [Finset.sum_eq_single m]
      · simp
      · intro d _ hdm; rw [coeff_monomial, ite_eq_right hdm]
      · exact fun hnot ↦ False.elim (hnot (Finset.mem_filter.mpr ⟨hm, hmu⟩))
    · rw [notMem_support_iff.mp hm]
      refine Finset.sum_eq_zero fun d hd ↦ ?_
      rw [coeff_monomial]
      exact ite_eq_right fun heq : d = m ↦ hm (heq ▸ (Finset.mem_filter.mp hd).1)
  · refine Finset.sum_eq_zero fun d hd ↦ ?_
    rw [coeff_monomial]
    exact ite_eq_right fun heq : d = m ↦ hmu (heq ▸ (Finset.mem_filter.mp hd).2)

private lemma filter_add_finset {V : Type*} [DecidableEq V] (T : Finset V) (a b : V →₀ ℕ) :
    (a + b).filter (· ∈ T) = a.filter (· ∈ T) + b.filter (· ∈ T) :=
  Finsupp.ext fun i ↦ by
    by_cases hi : i ∈ T <;> simp [Finsupp.filter_apply_pos, Finsupp.filter_apply_neg, hi]

private lemma filter_eq_zero_of_forall {V : Type*} [DecidableEq V] {T : Finset V} {m : V →₀ ℕ}
    (h : ∀ i ∈ T, m i = 0) : m.filter (· ∈ T) = 0 :=
  Finsupp.ext fun i ↦ by
    by_cases hi : i ∈ T
    · rw [Finsupp.filter_apply_pos _ _ hi, Finsupp.zero_apply, h i hi]
    · rw [Finsupp.filter_apply_neg _ _ hi, Finsupp.zero_apply]

end Helpers

/-! ### 2. Sufficient primarity criterion from pure variable powers -/

section SufficientCriterion

/-- Over an integral domain `K`, every proper monomial ideal in `MvPolynomial V K` containing a
power `X i ^ d` of every variable `i : V` is `(coordVarIdeal K Set.univ)`-primary. -/
theorem isPPrimary_of_forall_exists_X_pow_mem {V K : Type*} [CommRing K] [IsDomain K]
    {I : Ideal (MvPolynomial V K)} (hI : IsMonomialIdeal I) (hne : I ≠ ⊤)
    (hpow : ∀ i : V, ∃ d : ℕ, X i ^ d ∈ I) :
    I.IsPPrimary (coordVarIdeal K (Set.univ : Set V)) := by
  have hle_coord : I ≤ coordVarIdeal K (Set.univ : Set V) := by
    rw [hI.eq_span_monomial, Ideal.span_le]
    rintro _ ⟨α, hα, rfl⟩
    have hα0 : α ≠ 0 := by rintro rfl; apply hne; rw [Ideal.eq_top_iff_one, one_def]; exact hα
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hα0
    rw [SetLike.mem_coe, mem_coordVarIdeal_iff, support_monomial_one]
    intro m hm; rw [Finset.mem_singleton.mp hm]
    exact ⟨i, Set.mem_univ i, Finsupp.mem_support_iff.mp hi⟩
  have hrad : I.radical = coordVarIdeal K (Set.univ : Set V) := by
    refine le_antisymm ((Ideal.radical_mono hle_coord).trans
      (isSquarefreeMonomialIdeal_coordVarIdeal K Set.univ).isRadical.radical.le) ?_
    rw [coordVarIdeal_def, Ideal.span_le]
    rintro _ ⟨i, _, rfl⟩; obtain ⟨d, hd⟩ := hpow i; exact Ideal.mem_radical_iff.mpr ⟨d, hd⟩
  refine ⟨Ideal.isPrimary_iff.mpr ⟨hne, fun {f g} hfg ↦ ?_⟩, hrad⟩
  rw [hrad, or_iff_not_imp_left]
  intro hf; by_contra hg; classical
  have hg0 : g.coeff 0 ≠ 0 := by
    rw [mem_coordVarIdeal_iff] at hg; push Not at hg; obtain ⟨m, hm, hm0⟩ := hg
    have hm_zero : m = 0 := Finsupp.ext fun i ↦ hm0 i (Set.mem_univ i)
    exact hm_zero ▸ mem_support_iff.mp hm
  have hnot_all : ¬ ∀ m ∈ f.support, monomial m (1 : K) ∈ I := fun hall ↦ hf (hI.mem_iff.mpr hall)
  push Not at hnot_all; obtain ⟨m₁, hm₁_supp, hm₁_notI⟩ := hnot_all
  obtain ⟨m₀, _, hm₀_min⟩ :=
    exists_minimal_le_of_wellFoundedLT (fun m ↦ m ∈ f.support ∧ monomial m (1 : K) ∉ I) m₁
      ⟨hm₁_supp, hm₁_notI⟩
  have hcoeff : (f * g).coeff m₀ = f.coeff m₀ * g.coeff 0 := by
    rw [coeff_mul, Finset.sum_eq_single (m₀, 0)]
    · intro pq hpq hpq_ne
      rw [Finset.mem_antidiagonal] at hpq
      by_cases hp : pq.1 ∈ f.support
      · have hp_notI : monomial pq.1 (1 : K) ∉ I :=
          fun hpI ↦ hm₀_min.prop.2 (monomial_one_mem_of_le (hpq ▸ le_self_add) hpI)
        have heq1 : pq.1 = m₀ := hm₀_min.eq_of_le ⟨hp, hp_notI⟩ (hpq ▸ le_self_add)
        have heq2 : pq.2 = 0 := add_left_cancel ((heq1 ▸ hpq).trans (add_zero m₀).symm)
        exact absurd (Prod.ext heq1 heq2) hpq_ne
      · rw [notMem_support_iff.mp hp, zero_mul]
    · exact fun hnot ↦ False.elim (hnot (Finset.mem_antidiagonal.mpr (add_zero m₀)))
  have hm₀_supp : m₀ ∈ (f * g).support :=
    mem_support_iff.mpr (hcoeff ▸ mul_ne_zero (mem_support_iff.mp hm₀_min.prop.1) hg0)
  exact hm₀_min.prop.2 (hI.mem_iff.mp hfg m₀ hm₀_supp)

/-- **Quotient-algorithm primarity criterion.** Over an integral domain `K`, if a proper monomial
ideal `I` in `MvPolynomial V K` contains a power `X i ^ d` of each variable `i : V`, then `I` is
primary. -/
theorem isPrimary_of_forall_exists_X_pow_mem {V K : Type*} [CommRing K] [IsDomain K]
    {I : Ideal (MvPolynomial V K)} (hI : IsMonomialIdeal I) (hne : I ≠ ⊤)
    (hpow : ∀ i : V, ∃ d : ℕ, X i ^ d ∈ I) : I.IsPrimary :=
  (isPPrimary_of_forall_exists_X_pow_mem hI hne hpow).isPrimary

end SufficientCriterion

/-! ### 3. Complete characterization of primary monomial ideals -/

section PrimaryCharacterization

private lemma monomial_filter_mem_iff_of_support_subset {V K : Type*} [CommSemiring K]
    [DecidableEq V] {I : Ideal (MvPolynomial V K)} {T : Finset V}
    (hT : ∀ α ∈ minimalMonomialExponents I, ∀ i ∈ α.support, i ∈ T) (β : V →₀ ℕ) :
    monomial β (1 : K) ∈ I ↔ monomial (β.filter (· ∈ T)) (1 : K) ∈ I := by
  refine ⟨fun hmem ↦ ?_, fun hmem ↦ monomial_one_mem_of_le (fun i ↦ ?_) hmem⟩
  · obtain ⟨α, hα, hαβ⟩ := exists_minimalMonomialExponents_le (mem_monomialUpperSet_iff.mpr hmem)
    refine monomial_one_mem_of_le (fun i ↦ ?_) hα.prop
    by_cases hi : i ∈ α.support
    · rw [Finsupp.filter_apply_pos (· ∈ T) β (hT α hα i hi)]; exact hαβ i
    · rw [Finsupp.notMem_support_iff.mp hi]; exact Nat.zero_le _
  · by_cases hi : i ∈ T
    · rw [Finsupp.filter_apply_pos (· ∈ T) β hi]
    · rw [Finsupp.filter_apply_neg (· ∈ T) β hi]; exact Nat.zero_le _

private lemma mul_mem_contradiction_of_support_vars {V K : Type*} [CommRing K] [IsDomain K]
    [Finite V] {I : Ideal (MvPolynomial V K)} (hI : IsMonomialIdeal I)
    {f g : MvPolynomial V K} (hfg : f * g ∈ I) (hf : f ∉ I)
    (hg : g ∉ coordVarIdeal K {i : V | ∃ α ∈ minimalMonomialExponents I, i ∈ α.support}) :
    False := by
  classical
  let S₀ : Set V := {i : V | ∃ α ∈ minimalMonomialExponents I, i ∈ α.support}
  let T : Finset V := (Set.toFinite S₀).toFinset
  have hT : ∀ i, i ∈ T ↔ i ∈ S₀ := fun i ↦ Set.Finite.mem_toFinset _
  have hT_supp : ∀ α ∈ minimalMonomialExponents I, ∀ i ∈ α.support, i ∈ T :=
    fun α hα i hi ↦ (hT i).mpr ⟨α, hα, hi⟩
  let B : Finset (V →₀ ℕ) := {m ∈ f.support | monomial m (1 : K) ∉ I}
  have hB_nonempty : B.Nonempty := by
    have hnot : ¬ ∀ m ∈ f.support, monomial m (1 : K) ∈ I := fun hall ↦ hf (hI.mem_iff.mpr hall)
    push Not at hnot; obtain ⟨m, hm, hmI⟩ := hnot; exact ⟨m, Finset.mem_filter.mpr ⟨hm, hmI⟩⟩
  let tDeg : (V →₀ ℕ) → ℕ := fun m ↦ ∑ i ∈ T, m i
  obtain ⟨m₀, hm₀B, hm₀_min⟩ := B.exists_min_image tDeg hB_nonempty
  let u₀ : V →₀ ℕ := m₀.filter (· ∈ T)
  have hu₀_notI : monomial u₀ (1 : K) ∉ I :=
    mt (monomial_filter_mem_iff_of_support_subset hT_supp m₀).mpr (Finset.mem_filter.mp hm₀B).2
  let f₀ := ∑ m ∈ f.support with m.filter (· ∈ T) = u₀, monomial m (f.coeff m)
  let g₀ := ∑ n ∈ g.support with n.filter (· ∈ T) = 0, monomial n (g.coeff n)
  have hf₀_ne : f₀ ≠ 0 := fun h0 ↦ by
    have hc : f₀.coeff m₀ = 0 := congrArg (fun p : MvPolynomial V K ↦ p.coeff m₀) h0
    rw [coeff_filter_sum, ite_eq_left rfl] at hc
    exact mem_support_iff.mp (Finset.mem_filter.mp hm₀B).1 hc
  have hg₀_ne : g₀ ≠ 0 := by
    rw [mem_coordVarIdeal_iff] at hg; push Not at hg; obtain ⟨n₀, hn₀, hn₀_zero⟩ := hg
    have hn₀_filt : n₀.filter (· ∈ T) = 0 :=
      filter_eq_zero_of_forall fun i hi ↦ hn₀_zero i ((hT i).mp hi)
    intro h0
    have hc : g₀.coeff n₀ = 0 := congrArg (fun p : MvPolynomial V K ↦ p.coeff n₀) h0
    rw [coeff_filter_sum, ite_eq_left hn₀_filt] at hc; exact mem_support_iff.mp hn₀ hc
  obtain ⟨c, hc_supp⟩ :=
    Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp (mul_ne_zero hf₀_ne hg₀_ne))
  have hc_filt : c.filter (· ∈ T) = u₀ := by
    obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := Finset.mem_add.mp (support_mul f₀ g₀ hc_supp)
    have hm₁_f : m₁.filter (· ∈ T) = u₀ := by
      by_contra hne; have hc1 := mem_support_iff.mp hm₁
      rw [coeff_filter_sum, ite_eq_right hne] at hc1; exact hc1 rfl
    have hm₂_f : m₂.filter (· ∈ T) = 0 := by
      by_contra hne; have hc2 := mem_support_iff.mp hm₂
      rw [coeff_filter_sum, ite_eq_right hne] at hc2; exact hc2 rfl
    rw [filter_add_finset, hm₁_f, hm₂_f, add_zero]
  have hcoeff_eq : (f * g).coeff c = (f₀ * g₀).coeff c := by
    rw [coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun pq hpq ↦ ?_
    have hpq_eq : pq.1 + pq.2 = c := Finset.mem_antidiagonal.mp hpq
    by_cases hp0 : f.coeff pq.1 = 0
    · change f.coeff pq.1 * g.coeff pq.2 = f₀.coeff pq.1 * g₀.coeff pq.2
      rw [coeff_filter_sum, hp0, zero_mul]; split_ifs <;> exact (zero_mul _).symm
    by_cases hq0 : g.coeff pq.2 = 0
    · change f.coeff pq.1 * g.coeff pq.2 = f₀.coeff pq.1 * g₀.coeff pq.2
      rw [coeff_filter_sum (f := g), hq0, mul_zero]; split_ifs <;> exact (mul_zero _).symm
    have hp1_le_u₀ : pq.1.filter (· ∈ T) ≤ u₀ := by
      rw [← hc_filt, ← hpq_eq, filter_add_finset]; exact le_self_add
    have hp_notI : monomial pq.1 (1 : K) ∉ I := fun hmem ↦
      hu₀_notI (monomial_one_mem_of_le hp1_le_u₀
        ((monomial_filter_mem_iff_of_support_subset hT_supp pq.1).mp hmem))
    have hdeg_min : tDeg m₀ ≤ tDeg pq.1 :=
      hm₀_min pq.1 (Finset.mem_filter.mpr ⟨mem_support_iff.mpr hp0, hp_notI⟩)
    have hdeg_sum : tDeg pq.1 + tDeg pq.2 = tDeg m₀ :=
      (Finset.sum_add_distrib.symm.trans (Finset.sum_congr rfl fun i _ ↦ congrArg (· i) hpq_eq))
        |>.trans ((Finset.sum_congr rfl fun i hi ↦ by
            have hc' := congrArg (· i) hc_filt
            rwa [Finsupp.filter_apply_pos _ _ hi] at hc').trans
          (Finset.sum_congr rfl fun i hi ↦ Finsupp.filter_apply_pos _ _ hi))
    have hzero : ∀ i ∈ T, pq.2 i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Nat.zero_le _).mp (by omega : tDeg pq.2 = 0)
    have hpq2_filt : pq.2.filter (· ∈ T) = 0 := filter_eq_zero_of_forall hzero
    have hpq1_filt : pq.1.filter (· ∈ T) = u₀ := by
      have hadd := congrArg (Finsupp.filter (· ∈ T)) hpq_eq
      rwa [filter_add_finset, hpq2_filt, add_zero, hc_filt] at hadd
    change f.coeff pq.1 * g.coeff pq.2 = f₀.coeff pq.1 * g₀.coeff pq.2
    rw [coeff_filter_sum, coeff_filter_sum, ite_eq_left hpq1_filt, ite_eq_left hpq2_filt]
  have hc_memI : monomial c (1 : K) ∈ I :=
    hI.mem_iff.mp hfg c (mem_support_iff.mpr (hcoeff_eq ▸ mem_support_iff.mp hc_supp))
  exact hu₀_notI (hc_filt ▸ (monomial_filter_mem_iff_of_support_subset hT_supp c).mp hc_memI)

/-- Over an integral domain `K` and a finite variable set `V`, if a proper monomial ideal `I`
contains a power `X i ^ d` of every variable `i` occurring in the support of a minimal monomial
exponent of `I`, then `I` is primary with radical
`coordVarIdeal K {i : V | ∃ α ∈ minimalMonomialExponents I, i ∈ α.support}`. -/
theorem isPPrimary_of_forall_minimalMonomialExponents
    {V K : Type*} [CommRing K] [IsDomain K] [Finite V]
    {I : Ideal (MvPolynomial V K)} (hI : IsMonomialIdeal I) (hne : I ≠ ⊤)
    (hpow : ∀ α ∈ minimalMonomialExponents I, ∀ i ∈ α.support, ∃ d : ℕ, X i ^ d ∈ I) :
    I.IsPPrimary
      (coordVarIdeal K {i : V | ∃ α ∈ minimalMonomialExponents I, i ∈ α.support}) := by
  let S₀ : Set V := {i : V | ∃ α ∈ minimalMonomialExponents I, i ∈ α.support}
  have hle_coord : I ≤ coordVarIdeal K S₀ := by
    rw [hI.eq_span_minimalMonomialExponents, Ideal.span_le]
    rintro _ ⟨α, hα, rfl⟩
    have hα0 : α ≠ 0 := by rintro rfl; apply hne; rw [Ideal.eq_top_iff_one, one_def]; exact hα.prop
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hα0
    rw [SetLike.mem_coe, mem_coordVarIdeal_iff, support_monomial_one]
    intro m hm; rw [Finset.mem_singleton.mp hm]
    exact ⟨i, ⟨α, hα, hi⟩, Finsupp.mem_support_iff.mp hi⟩
  have hrad : I.radical = coordVarIdeal K S₀ := by
    refine le_antisymm ((Ideal.radical_mono hle_coord).trans
      (isSquarefreeMonomialIdeal_coordVarIdeal K S₀).isRadical.radical.le) ?_
    rw [coordVarIdeal_def, Ideal.span_le]
    rintro _ ⟨i, ⟨α, hα, hi⟩, rfl⟩
    obtain ⟨d, hd⟩ := hpow α hα i hi; exact Ideal.mem_radical_iff.mpr ⟨d, hd⟩
  refine ⟨Ideal.isPrimary_iff.mpr ⟨hne, fun {f g} hfg ↦ ?_⟩, hrad⟩
  rw [hrad, or_iff_not_imp_left]; intro hf; by_contra hg
  exact mul_mem_contradiction_of_support_vars hI hfg hf hg

/-- **Characterization of primary monomial ideals.** Over an integral domain `K` and a finite
variable set `V`, a monomial ideal `I` in `MvPolynomial V K` is primary if and only if `I ≠ ⊤`
and `I` contains a power `X i ^ d` of every variable `i` occurring in the support of a minimal
monomial exponent of `I`. -/
theorem isPrimary_isMonomialIdeal_iff
    {V K : Type*} [CommRing K] [IsDomain K] [Finite V]
    {I : Ideal (MvPolynomial V K)} (hI : IsMonomialIdeal I) :
    I.IsPrimary ↔
      I ≠ ⊤ ∧ ∀ α ∈ minimalMonomialExponents I, ∀ i ∈ α.support, ∃ d : ℕ, X i ^ d ∈ I := by
  constructor
  · intro hprim
    obtain ⟨hne, hmem_or⟩ := Ideal.isPrimary_iff.mp hprim
    refine ⟨hne, fun α hα i hi ↦ ?_⟩
    let u : V →₀ ℕ := α - Finsupp.single i (α i)
    let v : V →₀ ℕ := Finsupp.single i (α i)
    have huv : u + v = α := tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr le_rfl)
    have hmul : monomial u (1 : K) * monomial v (1 : K) ∈ I := by
      rw [monomial_mul_monomial, mul_one, huv]; exact hα.prop
    have hu_notI : monomial u (1 : K) ∉ I := fun hu ↦ by
      have hi_eq := congrArg (· i) (hα.eq_of_le (mem_monomialUpperSet_iff.mpr hu) tsub_le_self).symm
      simp only [u, Finsupp.tsub_apply, Finsupp.single_eq_same, tsub_self] at hi_eq
      exact Finsupp.mem_support_iff.mp hi hi_eq
    obtain ⟨m, hm⟩ := Ideal.mem_radical_iff.mp ((hmem_or hmul).resolve_left hu_notI)
    exact ⟨α i * m, by rwa [pow_mul, X_pow_eq_monomial]⟩
  · rintro ⟨hne, hpow⟩
    exact (isPPrimary_of_forall_minimalMonomialExponents hI hne hpow).isPrimary

/-- Every primary monomial ideal `I` in `MvPolynomial V K` over an integral domain `K` and a
finite variable set `V` is `P`-primary for
`P = coordVarIdeal K {i : V | ∃ α ∈ minimalMonomialExponents I, i ∈ α.support}`. -/
theorem isPPrimary_coordVarIdeal_of_isPrimary
    {V K : Type*} [CommRing K] [IsDomain K] [Finite V]
    {I : Ideal (MvPolynomial V K)} (hI : IsMonomialIdeal I) (hprim : I.IsPrimary) :
    I.IsPPrimary
      (coordVarIdeal K {i : V | ∃ α ∈ minimalMonomialExponents I, i ∈ α.support}) := by
  obtain ⟨hne, hpow⟩ := (isPrimary_isMonomialIdeal_iff hI).mp hprim
  exact isPPrimary_of_forall_minimalMonomialExponents hI hne hpow

/-- Over `[Finite V]`, `iDegree I i ≠ 0` if and only if `i` lies in the support of some minimal
monomial exponent of `I`. -/
theorem iDegree_ne_zero_iff_exists_minimalMonomialExponents
    {V K : Type*} [CommSemiring K] [Finite V] {I : Ideal (MvPolynomial V K)} {i : V} :
    iDegree I i ≠ 0 ↔ ∃ α ∈ minimalMonomialExponents I, i ∈ α.support := by
  constructor
  · intro hne
    have hfin_ne : (minimalMonomialFinset I).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp; apply hne; rw [iDegree_def, hemp, Finset.sup_empty, bot_eq_zero]
    obtain ⟨α, hα, hsup⟩ :=
      Finset.exists_mem_eq_sup (minimalMonomialFinset I) hfin_ne (fun β ↦ β i)
    exact ⟨α, mem_minimalMonomialFinset_iff.mp hα,
      Finsupp.mem_support_iff.mpr (hsup ▸ iDegree_def I i ▸ hne)⟩
  · rintro ⟨α, hα, hi⟩
    have hle := le_iDegree_of_mem_minimalMonomialExponents hα i
    have hne0 := Finsupp.mem_support_iff.mp hi; omega

/-- Reformulation of `isPrimary_isMonomialIdeal_iff` in terms of `iDegree`: over an integral
domain `K` and a finite variable set `V`, a monomial ideal `I` is primary if and only if `I ≠ ⊤`
and `I` contains a power of every variable `i` with `iDegree I i ≠ 0`. -/
theorem isPrimary_isMonomialIdeal_iff_iDegree
    {V K : Type*} [CommRing K] [IsDomain K] [Finite V]
    {I : Ideal (MvPolynomial V K)} (hI : IsMonomialIdeal I) :
    I.IsPrimary ↔ I ≠ ⊤ ∧ ∀ i : V, iDegree I i ≠ 0 → ∃ d : ℕ, X i ^ d ∈ I := by
  rw [isPrimary_isMonomialIdeal_iff hI]
  refine and_congr_right fun _ ↦ ⟨fun h i hi ↦ ?_, fun h α hα i hi ↦
    h i (iDegree_ne_zero_iff_exists_minimalMonomialExponents.mpr ⟨α, hα, hi⟩)⟩
  obtain ⟨α, hα, hiα⟩ := iDegree_ne_zero_iff_exists_minimalMonomialExponents.mp hi
  exact h α hα i hiα

end PrimaryCharacterization

/-! ### 4. Quotient-algorithm splitting identity and recursive termination -/

section QuotientAlgorithm

/-- **Quotient-algorithm splitting identity.** For any monomial ideal `I` over
`[CommSemiring K] [Finite V]`, if `iDegree I j ≤ d`, then
`I = (I ⊔ Ideal.span {X j ^ d}) ⊓ I.colon {X j ^ d}`. -/
theorem quotient_step_eq_inf {V K : Type*} [CommSemiring K] [Finite V]
    {I : Ideal (MvPolynomial V K)} (hI : IsMonomialIdeal I) {j : V} {d : ℕ}
    (hd : iDegree I j ≤ d) :
    I = (I ⊔ Ideal.span {X j ^ d}) ⊓ I.colon {X j ^ d} := by
  rcases subsingleton_or_nontrivial K with _ | _
  · exact Subsingleton.elim _ _
  refine le_antisymm (le_inf le_sup_left Ideal.le_colon) ?_
  have hXjd_eq : (X j : MvPolynomial V K) ^ d = monomial (Finsupp.single j d) 1 :=
    X_pow_eq_monomial
  have hspan_mon : IsMonomialIdeal (Ideal.span ({X j ^ d} : Set (MvPolynomial V K))) :=
    hXjd_eq ▸ isMonomialIdeal_span_singleton_monomial (Finsupp.single j d)
  have hcol_mon : IsMonomialIdeal (I.colon ({X j ^ d} : Set (MvPolynomial V K))) :=
    hXjd_eq ▸ hI.isMonomialIdeal_colon_singleton_monomial (Finsupp.single j d)
  intro f ⟨hf1, hf2⟩
  rw [hI.mem_iff]; intro m hm
  have hm1 := (hI.sup hspan_mon).mem_iff.mp hf1 m hm
  have hm2 := hcol_mon.mem_iff.mp hf2 m hm
  rcases (hI.monomial_mem_sup_iff hspan_mon).mp hm1 with hmI | hms
  · exact hmI
  · rw [hXjd_eq, monomial_one_mem_span_singleton_iff] at hms
    rw [Submodule.mem_colon_singleton, smul_eq_mul, hXjd_eq, monomial_mul_monomial, mul_one] at hm2
    obtain ⟨b, hb, hble⟩ := exists_minimalMonomialExponents_le (mem_monomialUpperSet_iff.mpr hm2)
    refine monomial_one_mem_of_le (fun i ↦ ?_) hb.prop
    by_cases hij : i = j
    · subst hij
      exact (le_iDegree_of_mem_minimalMonomialExponents hb i).trans
        (hd.trans (by simpa using hms i))
    · have hbi := hble i; rwa [Finsupp.add_apply, Finsupp.single_eq_of_ne hij, add_zero] at hbi

/-- Specialization of `quotient_step_eq_inf` at the maximal minimal-generator degree
`d = iDegree I j`: `I = (I ⊔ Ideal.span {X j ^ iDegree I j}) ⊓ I.colon {X j ^ iDegree I j}`. -/
theorem quotient_step_eq_inf_iDegree {V K : Type*} [CommSemiring K] [Finite V]
    {I : Ideal (MvPolynomial V K)} (hI : IsMonomialIdeal I) (j : V) :
    I = (I ⊔ Ideal.span {X j ^ iDegree I j}) ⊓ I.colon {X j ^ iDegree I j} :=
  quotient_step_eq_inf hI le_rfl

/-- Dividing an ideal `I` by a monic monomial `monomial β 1` whose `i`-th exponent satisfies
`iDegree I i ≤ β i` eliminates `X i` from all minimal monomial generators of the colon ideal:
`iDegree (I.colon {monomial β 1}) i = 0`. -/
theorem iDegree_colon_monomial_eq_zero {V K : Type*} [CommSemiring K] [Finite V]
    {I : Ideal (MvPolynomial V K)} {β : V →₀ ℕ} {i : V} (hβ : iDegree I i ≤ β i) :
    iDegree (I.colon ({monomial β (1 : K)} : Set (MvPolynomial V K))) i = 0 := by
  rw [iDegree_def]
  refine Nat.eq_zero_of_le_zero (Finset.sup_le fun γ hγ_fin ↦ ?_)
  have hγ := mem_minimalMonomialFinset_iff.mp hγ_fin
  have hmem : monomial γ (1 : K) ∈ I.colon ({monomial β (1 : K)} : Set (MvPolynomial V K)) :=
    hγ.prop
  rw [Submodule.mem_colon_singleton, smul_eq_mul, monomial_mul_monomial, mul_one] at hmem
  obtain ⟨α, hα, hα_le⟩ := exists_minimalMonomialExponents_le (mem_monomialUpperSet_iff.mpr hmem)
  let γ' : V →₀ ℕ := γ - Finsupp.single i (γ i)
  have hα_le' : α ≤ γ' + β := fun k ↦ by
    by_cases hki : k = i
    · subst hki; rw [Finsupp.add_apply]
      exact (le_iDegree_of_mem_minimalMonomialExponents hα k).trans (hβ.trans (Nat.le_add_left _ _))
    · have hk : α k ≤ (γ + β) k := hα_le k
      rw [Finsupp.add_apply] at hk; simpa [γ', Finsupp.single_eq_of_ne hki] using hk
  have hγ'_mem :
      γ' ∈ monomialUpperSet (I.colon ({monomial β (1 : K)} : Set (MvPolynomial V K))) := by
    rw [mem_monomialUpperSet_iff, Submodule.mem_colon_singleton, smul_eq_mul,
      monomial_mul_monomial, mul_one]
    exact monomial_one_mem_of_le hα_le' hα.prop
  have hi_eq := congrArg (· i) (hγ.eq_of_le hγ'_mem tsub_le_self).symm
  simp only [γ', Finsupp.tsub_apply, Finsupp.single_eq_same, tsub_self] at hi_eq
  exact Nat.le_of_eq hi_eq

/-- Dividing an ideal `I` by `X j ^ d` with `iDegree I j ≤ d` eliminates `X j` from all minimal
monomial generators: `iDegree (I.colon {X j ^ d}) j = 0`. -/
theorem iDegree_colon_X_pow_eq_zero {V K : Type*} [CommSemiring K] [Finite V]
    {I : Ideal (MvPolynomial V K)} {j : V} {d : ℕ} (hd : iDegree I j ≤ d) :
    iDegree (I.colon ({X j ^ d} : Set (MvPolynomial V K))) j = 0 := by
  rw [X_pow_eq_monomial]; exact iDegree_colon_monomial_eq_zero (by simpa using hd)

private noncomputable def quotientBadFinset {V K : Type*} [CommSemiring K] [Finite V]
    (I : Ideal (MvPolynomial V K)) : Finset V :=
  (Set.toFinite {i : V | iDegree I i ≠ 0 ∧ ¬ ∃ d : ℕ, X i ^ d ∈ I}).toFinset

private lemma mem_quotientBadFinset_iff {V K : Type*} [CommSemiring K] [Finite V]
    {I : Ideal (MvPolynomial V K)} {i : V} :
    i ∈ quotientBadFinset I ↔ iDegree I i ≠ 0 ∧ ¬ ∃ d : ℕ, X i ^ d ∈ I :=
  Set.Finite.mem_toFinset _

/-- **Recursive quotient-algorithm termination and primary decomposition.** Over an integral
domain `K` and a finite variable set `V`, repeated application of `quotient_step_eq_inf_iDegree`
to any proper monomial ideal `I` terminates after finitely many steps, yielding a nonempty finite
family `s` of primary monomial ideals whose intersection equals `I`. -/
theorem exists_primaryDecomposition_via_quotient
    {V K : Type*} [CommRing K] [IsDomain K] [Finite V]
    {I : Ideal (MvPolynomial V K)} (hI : IsMonomialIdeal I) (hne : I ≠ ⊤) :
    ∃ s : Finset (Ideal (MvPolynomial V K)),
      s.Nonempty ∧ s.inf id = I ∧ ∀ Q ∈ s, IsMonomialIdeal Q ∧ Q.IsPrimary := by
  classical
  suffices hrec : ∀ n : ℕ, ∀ I : Ideal (MvPolynomial V K),
      IsMonomialIdeal I → I ≠ ⊤ → (quotientBadFinset I).card = n →
      ∃ s : Finset (Ideal (MvPolynomial V K)),
        s.Nonempty ∧ s.inf id = I ∧ ∀ Q ∈ s, IsMonomialIdeal Q ∧ Q.IsPrimary from
    hrec (quotientBadFinset I).card I hI hne rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro I hI hne hcard
    by_cases hbad : (quotientBadFinset I).Nonempty
    · obtain ⟨j, hj⟩ := hbad
      obtain ⟨hd0, hj_nopow⟩ := mem_quotientBadFinset_iff.mp hj
      set d := iDegree I j
      set I₁ := I ⊔ Ideal.span ({X j ^ d} : Set (MvPolynomial V K))
      set I₂ := I.colon ({X j ^ d} : Set (MvPolynomial V K))
      have hXjd_eq : (X j : MvPolynomial V K) ^ d = monomial (Finsupp.single j d) 1 :=
        X_pow_eq_monomial
      have hspan_mon : IsMonomialIdeal (Ideal.span ({X j ^ d} : Set (MvPolynomial V K))) :=
        hXjd_eq ▸ isMonomialIdeal_span_singleton_monomial (Finsupp.single j d)
      have hI₁_mon : IsMonomialIdeal I₁ := hI.sup hspan_mon
      have hI₂_mon : IsMonomialIdeal I₂ := by
        dsimp only [I₂]; exact hXjd_eq ▸ hI.isMonomialIdeal_colon_singleton_monomial _
      have hI₁_ne : I₁ ≠ ⊤ := fun htop ↦ by
        have h0 : monomial 0 (1 : K) ∈ I₁ := by
          rw [← one_def]; exact (Ideal.eq_top_iff_one I₁).mp htop
        rcases (hI.monomial_mem_sup_iff hspan_mon).mp h0 with h0I | h0s
        · exact hne ((Ideal.eq_top_iff_one I).mpr (by rwa [one_def]))
        · rw [hXjd_eq, monomial_one_mem_span_singleton_iff] at h0s
          exact hd0 (Nat.le_zero.mp (by simpa using h0s j))
      have hI₂_ne : I₂ ≠ ⊤ := fun htop ↦ hj_nopow ⟨d, by
        have h1 := (Ideal.eq_top_iff_one I₂).mp htop
        rwa [Submodule.mem_colon_singleton, one_smul] at h1⟩
      have hj_not_bad₁ : j ∉ quotientBadFinset I₁ := fun h ↦
        (mem_quotientBadFinset_iff.mp h).2
          ⟨d, Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton _))⟩
      have hj_not_bad₂ : j ∉ quotientBadFinset I₂ := fun h ↦
        (mem_quotientBadFinset_iff.mp h).1 (iDegree_colon_X_pow_eq_zero (le_rfl : iDegree I j ≤ d))
      have hsub₁ : quotientBadFinset I₁ ⊂ quotientBadFinset I := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨fun i hi ↦ ?_, fun heq ↦ hj_not_bad₁ (heq ▸ hj)⟩
        obtain ⟨hi_deg₁, hi_nopow₁⟩ := mem_quotientBadFinset_iff.mp hi
        have hij : i ≠ j := fun heq ↦ hj_not_bad₁ (heq ▸ hi)
        refine mem_quotientBadFinset_iff.mpr
          ⟨?_, fun ⟨m, hm⟩ ↦ hi_nopow₁ ⟨m, Ideal.mem_sup_left hm⟩⟩
        obtain ⟨γ, hγ, hiγ⟩ := iDegree_ne_zero_iff_exists_minimalMonomialExponents.mp hi_deg₁
        rcases (hI.monomial_mem_sup_iff hspan_mon).mp hγ.prop with hγI | hγs
        · obtain ⟨α, hα, hαγ⟩ :=
            exists_minimalMonomialExponents_le (mem_monomialUpperSet_iff.mpr hγI)
          have heq_γα : γ = α := (hγ.eq_of_le (Ideal.mem_sup_left hα.prop) hαγ).symm
          exact iDegree_ne_zero_iff_exists_minimalMonomialExponents.mpr ⟨α, hα, heq_γα ▸ hiγ⟩
        · rw [hXjd_eq, monomial_one_mem_span_singleton_iff] at hγs
          have hsingle_mem₁ : Finsupp.single j d ∈ monomialUpperSet I₁ :=
            mem_monomialUpperSet_iff.mpr
              (hXjd_eq ▸ Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton _)))
          have heq_γ : γ = Finsupp.single j d := (hγ.eq_of_le hsingle_mem₁ hγs).symm
          exact absurd (heq_γ ▸ hiγ)
            (by simp [Finsupp.mem_support_iff, Finsupp.single_eq_of_ne hij])
      have hsub₂ : quotientBadFinset I₂ ⊂ quotientBadFinset I := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨fun i hi ↦ ?_, fun heq ↦ hj_not_bad₂ (heq ▸ hj)⟩
        obtain ⟨hi_deg₂, hi_nopow₂⟩ := mem_quotientBadFinset_iff.mp hi
        refine mem_quotientBadFinset_iff.mpr ⟨fun hi0 ↦ hi_deg₂ ?_,
          fun ⟨m, hm⟩ ↦ hi_nopow₂ ⟨m, Ideal.le_colon hm⟩⟩
        dsimp only [I₂]; rw [hXjd_eq]; exact iDegree_colon_monomial_eq_zero (hi0 ▸ Nat.zero_le _)
      obtain ⟨s₁, hs₁_ne, hs₁_inf, hs₁_prim⟩ :=
        ih (quotientBadFinset I₁).card (hcard ▸ Finset.card_lt_card hsub₁) I₁ hI₁_mon hI₁_ne rfl
      obtain ⟨s₂, _, hs₂_inf, hs₂_prim⟩ :=
        ih (quotientBadFinset I₂).card (hcard ▸ Finset.card_lt_card hsub₂) I₂ hI₂_mon hI₂_ne rfl
      refine ⟨s₁ ∪ s₂, hs₁_ne.mono Finset.subset_union_left, ?_, fun Q hQ ↦ ?_⟩
      · rw [Finset.inf_union, hs₁_inf, hs₂_inf]; exact (quotient_step_eq_inf_iDegree hI j).symm
      · exact (Finset.mem_union.mp hQ).elim (hs₁_prim Q) (hs₂_prim Q)
    · rw [Finset.not_nonempty_iff_eq_empty] at hbad
      have hprim : I.IsPrimary := (isPrimary_isMonomialIdeal_iff_iDegree hI).mpr ⟨hne, fun i hi ↦ by
        by_contra hnopow
        exact Finset.notMem_empty i (hbad ▸ mem_quotientBadFinset_iff.mpr ⟨hi, hnopow⟩)⟩
      exact ⟨{I}, Finset.singleton_nonempty I, Finset.inf_singleton,
        fun Q hQ ↦ Finset.mem_singleton.mp hQ ▸ ⟨hI, hprim⟩⟩

end QuotientAlgorithm

/-! ### 5. Worked quotient-algorithm example -/

section QuotientExample

private noncomputable def vec3 (a b c : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c

private lemma vec3_apply_zero (a b c : ℕ) : vec3 a b c 0 = a := by simp [vec3]
private lemma vec3_apply_one (a b c : ℕ) : vec3 a b c 1 = b := by simp [vec3]
private lemma vec3_apply_two (a b c : ℕ) : vec3 a b c 2 = c := by simp [vec3]

private lemma vec3_le_iff {a b c : ℕ} {β : Fin 3 →₀ ℕ} :
    vec3 a b c ≤ β ↔ a ≤ β 0 ∧ b ≤ β 1 ∧ c ≤ β 2 := by
  refine ⟨fun h ↦ ⟨vec3_apply_zero a b c ▸ h 0, vec3_apply_one a b c ▸ h 1,
    vec3_apply_two a b c ▸ h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ ?_⟩
  fin_cases i <;> simp [vec3, h0, h1, h2]

private lemma le_vec3_iff {a b c : ℕ} {β : Fin 3 →₀ ℕ} :
    β ≤ vec3 a b c ↔ β 0 ≤ a ∧ β 1 ≤ b ∧ β 2 ≤ c := by
  refine ⟨fun h ↦ ⟨vec3_apply_zero a b c ▸ h 0, vec3_apply_one a b c ▸ h 1,
    vec3_apply_two a b c ▸ h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ ?_⟩
  fin_cases i <;> simp [vec3, h0, h1, h2]

private lemma monomial_vec3_one {K : Type*} [CommSemiring K] (a b c : ℕ) :
    monomial (vec3 a b c) (1 : K) = X 0 ^ a * X 1 ^ b * X 2 ^ c := by
  rw [X_pow_eq_monomial, X_pow_eq_monomial, X_pow_eq_monomial,
    monomial_mul_monomial, monomial_mul_monomial, mul_one, mul_one, vec3]

private lemma quotient_example_step {K : Type*} [Field K]
    {J L Q : Ideal (MvPolynomial (Fin 3) K)} {S T U : Set (Fin 3 →₀ ℕ)}
    {v w : Fin 3 →₀ ℕ} {j : Fin 3} {d : ℕ} (hd : d ≠ 0) (hvj : v j = d)
    (hw : (X j : MvPolynomial (Fin 3) K) ^ d = monomial w 1)
    (hJ : J = Ideal.span ((fun α : Fin 3 →₀ ℕ ↦ monomial α (1 : K)) '' S))
    (hL : L = Ideal.span ((fun α : Fin 3 →₀ ℕ ↦ monomial α (1 : K)) '' T))
    (hQ : Q = Ideal.span ((fun α : Fin 3 →₀ ℕ ↦ monomial α (1 : K)) '' U))
    (hvS : v ∈ S) (hmin : ∀ β : Fin 3 →₀ ℕ, (∃ α ∈ S, α ≤ β) → β ≤ v → v ≤ β)
    (hmax : ∀ α ∈ S, α j ≤ d) (hnopow : ∀ m : ℕ, ¬ ∃ α ∈ S, α ≤ Finsupp.single j m)
    (hsup : ∀ β : Fin 3 →₀ ℕ, ((∃ α ∈ S, α ≤ β) ∨ w ≤ β) ↔ ∃ α ∈ T, α ≤ β)
    (hcol : ∀ β : Fin 3 →₀ ℕ, (∃ α ∈ S, α ≤ β + w) ↔ ∃ α ∈ U, α ≤ β) :
    ¬ J.IsPrimary ∧ iDegree J j = d ∧ J = (J ⊔ Ideal.span {X j ^ d}) ⊓ J.colon {X j ^ d} ∧
      J ⊔ Ideal.span {X j ^ d} = L ∧ J.colon {X j ^ d} = Q ∧ J = L ⊓ Q := by
  have hJ_mon : IsMonomialIdeal J := hJ ▸ isMonomialIdeal_span_monomial_image S
  have hw_mon : IsMonomialIdeal (Ideal.span {(X j : MvPolynomial (Fin 3) K) ^ d}) :=
    hw ▸ isMonomialIdeal_span_singleton_monomial w
  have hcol_mon : IsMonomialIdeal (J.colon {(X j : MvPolynomial (Fin 3) K) ^ d}) :=
    hw ▸ hJ_mon.isMonomialIdeal_colon_singleton_monomial w
  have hv_min : v ∈ minimalMonomialExponents J := by
    refine ⟨mem_monomialUpperSet_iff.mpr (hJ ▸ Ideal.subset_span ⟨v, hvS, rfl⟩), fun β hβ hle ↦ ?_⟩
    change monomial β (1 : K) ∈ J at hβ
    rw [hJ, monomial_one_mem_span_monomial_image_iff] at hβ; exact hmin β hβ hle
  have hdeg : iDegree J j = d := le_antisymm
    (iDegree_def J j ▸ Finset.sup_le fun α hα ↦
      hmax α (IsMonomialIdeal.minimalMonomialExponents_subset_of_eq_span hJ
        (mem_minimalMonomialFinset_iff.mp hα)))
    (hvj ▸ le_iDegree_of_mem_minimalMonomialExponents hv_min j)
  have hnot_prim : ¬ J.IsPrimary := fun hp ↦ by
    obtain ⟨m, hm⟩ := ((isPrimary_isMonomialIdeal_iff hJ_mon).mp hp).2 v hv_min j
      (Finsupp.mem_support_iff.mpr (hvj ▸ hd))
    rw [X_pow_eq_monomial, hJ, monomial_one_mem_span_monomial_image_iff] at hm; exact hnopow m hm
  have hstep : J = (J ⊔ Ideal.span {X j ^ d}) ⊓ J.colon {X j ^ d} :=
    hdeg ▸ quotient_step_eq_inf_iDegree hJ_mon j
  have hsup_eq : J ⊔ Ideal.span {X j ^ d} = L := by
    refine ((hJ_mon.sup hw_mon).ext_iff (hL ▸ isMonomialIdeal_span_monomial_image T)).mpr fun β ↦ ?_
    rw [hJ_mon.monomial_mem_sup_iff hw_mon, hJ, hL, hw, monomial_one_mem_span_singleton_iff,
      monomial_one_mem_span_monomial_image_iff, monomial_one_mem_span_monomial_image_iff]
    exact hsup β
  have hcol_eq : J.colon {X j ^ d} = Q := by
    refine (hcol_mon.ext_iff (hQ ▸ isMonomialIdeal_span_monomial_image U)).mpr fun β ↦ ?_
    rw [Submodule.mem_colon_singleton, smul_eq_mul, hw, monomial_mul_monomial, mul_one,
      hJ, hQ, monomial_one_mem_span_monomial_image_iff, monomial_one_mem_span_monomial_image_iff]
    exact hcol β
  exact ⟨hnot_prim, hdeg, hstep, hsup_eq, hcol_eq, hsup_eq ▸ hcol_eq ▸ hstep⟩

private lemma isPrimary_span_two_X_pow {K : Type*} [Field K] {i j : Fin 3} {a b : ℕ}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    (Ideal.span {(X i : MvPolynomial (Fin 3) K) ^ a, X j ^ b}).IsPrimary := by
  set Q := Ideal.span {(X i : MvPolynomial (Fin 3) K) ^ a, X j ^ b}
  have hQ_eq : Q = Ideal.span ((fun α : Fin 3 →₀ ℕ ↦ monomial α (1 : K)) ''
      {Finsupp.single i a, Finsupp.single j b}) := by
    rw [Set.image_pair, ← X_pow_eq_monomial, ← X_pow_eq_monomial]
  have hQ_mon : IsMonomialIdeal Q := hQ_eq ▸ isMonomialIdeal_span_monomial_image _
  refine (isPrimary_isMonomialIdeal_iff hQ_mon).mpr ⟨fun htop ↦ ?_, fun α hα k hk ↦ ?_⟩
  · have h0 : monomial 0 (1 : K) ∈ Q := by rw [← one_def]; exact (Ideal.eq_top_iff_one Q).mp htop
    rw [hQ_eq, monomial_one_mem_span_monomial_image_iff] at h0
    rcases h0 with ⟨_, rfl | rfl, hle⟩
    · exact ha (Nat.le_zero.mp (by simpa using hle i))
    · exact hb (Nat.le_zero.mp (by simpa using hle j))
  · rcases IsMonomialIdeal.minimalMonomialExponents_subset_of_eq_span hQ_eq hα with rfl | rfl
    · have hki : k = i := by
        by_contra hne; exact Finsupp.mem_support_iff.mp hk (Finsupp.single_eq_of_ne hne)
      exact ⟨a, hki ▸ Ideal.subset_span (Or.inl rfl)⟩
    · have hkj : k = j := by
        by_contra hne; exact Finsupp.mem_support_iff.mp hk (Finsupp.single_eq_of_ne hne)
      exact ⟨b, hkj ▸ Ideal.subset_span (Or.inr rfl)⟩

/-- Worked quotient-algorithm decomposition in `K[x, y, z]`: for
`I = ⟨x^2 y, x y^3, x^2 z, y z^2⟩`, splitting successively at the maximal variable powers `x^2`,
`y^3`, and `z^2` yields `I = ⟨x^2, y^3, z^2⟩ ⊓ ⟨x^2, y⟩ ⊓ ⟨x, z^2⟩ ⊓ ⟨y, z⟩` with all four
components primary. -/
theorem exm_quotient (K : Type*) [Field K] :
    let I : Ideal (MvPolynomial (Fin 3) K) :=
      Ideal.span {X 0 ^ 2 * X 1, X 0 * X 1 ^ 3, X 0 ^ 2 * X 2, X 1 * X 2 ^ 2}
    let I₁ : Ideal (MvPolynomial (Fin 3) K) := Ideal.span {X 0 ^ 2, X 0 * X 1 ^ 3, X 1 * X 2 ^ 2}
    let I₂ : Ideal (MvPolynomial (Fin 3) K) := Ideal.span {X 0 ^ 2, X 1 ^ 3, X 1 * X 2 ^ 2}
    let Q₁ : Ideal (MvPolynomial (Fin 3) K) := Ideal.span {X 0 ^ 2, X 1 ^ 3, X 2 ^ 2}
    let Q₂ : Ideal (MvPolynomial (Fin 3) K) := Ideal.span {X 0 ^ 2, X 1}
    let Q₃ : Ideal (MvPolynomial (Fin 3) K) := Ideal.span {X 0, X 2 ^ 2}
    let Q₄ : Ideal (MvPolynomial (Fin 3) K) := Ideal.span {X 1, X 2}
    ¬ I.IsPrimary ∧ iDegree I 0 = 2 ∧
      I = (I ⊔ Ideal.span {X 0 ^ 2}) ⊓ I.colon {X 0 ^ 2} ∧
      I ⊔ Ideal.span {X 0 ^ 2} = I₁ ∧ I.colon {X 0 ^ 2} = Q₄ ∧
      ¬ I₁.IsPrimary ∧ iDegree I₁ 1 = 3 ∧
      I₁ = (I₁ ⊔ Ideal.span {X 1 ^ 3}) ⊓ I₁.colon {X 1 ^ 3} ∧
      I₁ ⊔ Ideal.span {X 1 ^ 3} = I₂ ∧ I₁.colon {X 1 ^ 3} = Q₃ ∧
      I₁ = I₂ ⊓ Q₃ ∧
      ¬ I₂.IsPrimary ∧ iDegree I₂ 2 = 2 ∧
      I₂ = (I₂ ⊔ Ideal.span {X 2 ^ 2}) ⊓ I₂.colon {X 2 ^ 2} ∧
      I₂ ⊔ Ideal.span {X 2 ^ 2} = Q₁ ∧ I₂.colon {X 2 ^ 2} = Q₂ ∧
      I₂ = Q₁ ⊓ Q₂ ∧
      I = Q₁ ⊓ Q₂ ⊓ Q₃ ⊓ Q₄ ∧
      Q₁.IsPrimary ∧ Q₂.IsPrimary ∧ Q₃.IsPrimary ∧ Q₄.IsPrimary := by
  intro I I₁ I₂ Q₁ Q₂ Q₃ Q₄
  have hI_eq : I = Ideal.span ((fun α : Fin 3 →₀ ℕ ↦ monomial α (1 : K)) ''
      {vec3 2 1 0, vec3 1 3 0, vec3 2 0 1, vec3 0 1 2}) := by
    rw [Set.image_insert_eq, Set.image_insert_eq, Set.image_pair]; simp [I, monomial_vec3_one]
  have hI₁_eq : I₁ = Ideal.span ((fun α : Fin 3 →₀ ℕ ↦ monomial α (1 : K)) ''
      {vec3 2 0 0, vec3 1 3 0, vec3 0 1 2}) := by
    rw [Set.image_insert_eq, Set.image_pair]; simp [I₁, monomial_vec3_one]
  have hI₂_eq : I₂ = Ideal.span ((fun α : Fin 3 →₀ ℕ ↦ monomial α (1 : K)) ''
      {vec3 2 0 0, vec3 0 3 0, vec3 0 1 2}) := by
    rw [Set.image_insert_eq, Set.image_pair]; simp [I₂, monomial_vec3_one]
  have hQ₁_eq : Q₁ = Ideal.span ((fun α : Fin 3 →₀ ℕ ↦ monomial α (1 : K)) ''
      {vec3 2 0 0, vec3 0 3 0, vec3 0 0 2}) := by
    rw [Set.image_insert_eq, Set.image_pair]; simp [Q₁, monomial_vec3_one]
  have hQ₂_eq : Q₂ = Ideal.span ((fun α : Fin 3 →₀ ℕ ↦ monomial α (1 : K)) ''
      {vec3 2 0 0, vec3 0 1 0}) := by rw [Set.image_pair]; simp [Q₂, monomial_vec3_one]
  have hQ₃_eq : Q₃ = Ideal.span ((fun α : Fin 3 →₀ ℕ ↦ monomial α (1 : K)) ''
      {vec3 1 0 0, vec3 0 0 2}) := by rw [Set.image_pair]; simp [Q₃, monomial_vec3_one]
  have hQ₄_eq : Q₄ = Ideal.span ((fun α : Fin 3 →₀ ℕ ↦ monomial α (1 : K)) ''
      {vec3 0 1 0, vec3 0 0 1}) := by rw [Set.image_pair]; simp [Q₄, monomial_vec3_one]
  obtain ⟨hnot_primI, hdegI_eq, hstep1, hsup1, hcol1, hI_decomp1⟩ :=
    quotient_example_step (j := 0) (d := 2) (by decide) (vec3_apply_zero 2 1 0)
      (by simp [monomial_vec3_one] : (X (0 : Fin 3) : MvPolynomial (Fin 3) K) ^ 2 =
        monomial (vec3 2 0 0) 1) hI_eq hI₁_eq hQ₄_eq (Or.inl rfl)
      (fun β hβ hle ↦ by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left,
          vec3_le_iff, le_vec3_iff] at hβ hle ⊢; omega)
      (by rintro _ (rfl | rfl | rfl | rfl) <;> simp [vec3])
      (fun m hm ↦ by
        have hs : Finsupp.single (0 : Fin 3) m = vec3 m 0 0 := by simp [vec3]
        rw [hs] at hm; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp,
          exists_eq_left, vec3_le_iff, vec3_apply_zero, vec3_apply_one, vec3_apply_two] at hm
        omega)
      (fun β ↦ by simp only [Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp,
        exists_eq_left, vec3_le_iff]; omega)
      (fun β ↦ by simp only [Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp,
        exists_eq_left, vec3_le_iff, Finsupp.add_apply, vec3_apply_zero, vec3_apply_one,
        vec3_apply_two]; omega)
  obtain ⟨hnot_primI₁, hdegI₁_eq, hstep2, hsup2, hcol2, hI₁_decomp⟩ :=
    quotient_example_step (j := 1) (d := 3) (by decide) (vec3_apply_one 1 3 0)
      (by simp [monomial_vec3_one] : (X (1 : Fin 3) : MvPolynomial (Fin 3) K) ^ 3 =
        monomial (vec3 0 3 0) 1) hI₁_eq hI₂_eq hQ₃_eq (Or.inr (Or.inl rfl))
      (fun β hβ hle ↦ by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left,
          vec3_le_iff, le_vec3_iff] at hβ hle ⊢; omega)
      (by rintro _ (rfl | rfl | rfl) <;> simp [vec3])
      (fun m hm ↦ by
        have hs : Finsupp.single (1 : Fin 3) m = vec3 0 m 0 := by simp [vec3]
        rw [hs] at hm; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp,
          exists_eq_left, vec3_le_iff, vec3_apply_zero, vec3_apply_one, vec3_apply_two] at hm
        omega)
      (fun β ↦ by simp only [Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp,
        exists_eq_left, vec3_le_iff]; omega)
      (fun β ↦ by simp only [Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp,
        exists_eq_left, vec3_le_iff, Finsupp.add_apply, vec3_apply_zero, vec3_apply_one,
        vec3_apply_two]; omega)
  obtain ⟨hnot_primI₂, hdegI₂_eq, hstep3, hsup3, hcol3, hI₂_decomp⟩ :=
    quotient_example_step (j := 2) (d := 2) (by decide) (vec3_apply_two 0 1 2)
      (by simp [monomial_vec3_one] : (X (2 : Fin 3) : MvPolynomial (Fin 3) K) ^ 2 =
        monomial (vec3 0 0 2) 1) hI₂_eq hQ₁_eq hQ₂_eq (Or.inr (Or.inr rfl))
      (fun β hβ hle ↦ by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left,
          vec3_le_iff, le_vec3_iff] at hβ hle ⊢; omega)
      (by rintro _ (rfl | rfl | rfl) <;> simp [vec3])
      (fun m hm ↦ by
        have hs : Finsupp.single (2 : Fin 3) m = vec3 0 0 m := by simp [vec3]
        rw [hs] at hm; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp,
          exists_eq_left, vec3_le_iff, vec3_apply_zero, vec3_apply_one, vec3_apply_two] at hm
        omega)
      (fun β ↦ by simp only [Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp,
        exists_eq_left, vec3_le_iff]; omega)
      (fun β ↦ by simp only [Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp,
        exists_eq_left, vec3_le_iff, Finsupp.add_apply, vec3_apply_zero, vec3_apply_one,
        vec3_apply_two]; omega)
  have hI_decomp : I = Q₁ ⊓ Q₂ ⊓ Q₃ ⊓ Q₄ := by rw [← hI₂_decomp, ← hI₁_decomp]; exact hI_decomp1
  have hQ₁_prim : Q₁.IsPrimary := by
    refine isPrimary_of_forall_exists_X_pow_mem
      (hQ₁_eq ▸ isMonomialIdeal_span_monomial_image _) (fun htop ↦ ?_) fun i ↦ ?_
    · have h0 : monomial 0 (1 : K) ∈ Q₁ := by
        rw [← one_def]; exact (Ideal.eq_top_iff_one Q₁).mp htop
      rw [hQ₁_eq, monomial_one_mem_span_monomial_image_iff] at h0
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left,
        vec3_le_iff, Finsupp.zero_apply] at h0; omega
    · fin_cases i
      · exact ⟨2, Ideal.subset_span (Or.inl rfl)⟩
      · exact ⟨3, Ideal.subset_span (Or.inr (Or.inl rfl))⟩
      · exact ⟨2, Ideal.subset_span (Or.inr (Or.inr rfl))⟩
  have hQ₂_prim : Q₂.IsPrimary := by
    dsimp only [Q₂]; rw [← pow_one (X 1)]; exact isPrimary_span_two_X_pow (by decide) (by decide)
  have hQ₃_prim : Q₃.IsPrimary := by
    dsimp only [Q₃]; rw [← pow_one (X 0)]; exact isPrimary_span_two_X_pow (by decide) (by decide)
  have hQ₄_prim : Q₄.IsPrimary := by
    dsimp only [Q₄]; rw [← pow_one (X 1), ← pow_one (X 2)]
    exact isPrimary_span_two_X_pow (by decide) (by decide)
  exact ⟨hnot_primI, hdegI_eq, hstep1, hsup1, hcol1,
    hnot_primI₁, hdegI₁_eq, hstep2, hsup2, hcol2, hI₁_decomp,
    hnot_primI₂, hdegI₂_eq, hstep3, hsup3, hcol3, hI₂_decomp,
    hI_decomp, hQ₁_prim, hQ₂_prim, hQ₃_prim, hQ₄_prim⟩

end QuotientExample

end Papers.arxiv_2609_25409

end
