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
import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Irreducible Decompositions and the Splitting Algorithm for Monomial Ideals

This module formalizes Section 2.1 (irreducible decompositions) and Section 2.1.1 (the splitting
algorithm and Example `\ref{exm-splitting}`) from Jacob Miller's *Primary decompositions via
exponent matrices* (`arXiv:2609.25409`), under standard Lean axioms over
`PaperLib.RingTheory.MvPolynomial.AssociatedPrimes`.

## Main declarations

- **Irreducible decompositions**: `IsMinimalIrreducibleDecomposition`,
  `IsMinimalIrreducibleDecomposition.isPrimary`, `exists_isMinimalIrreducibleDecomposition`,
  `infIrred_purePowerIdeal`, `isMonomialIdeal_infIrred_iff_exists_purePowerIdeal`,
  `purePowerIdeal_le_purePowerIdeal_iff`, `purePowerIdeal_inj`, `inf_le_purePowerIdeal_iff`,
  `finsetInf_le_purePowerIdeal_iff`, `primary_not_infIrred_example`, and
  `irred_decomp_not_unique_counterexample`.
- **Splitting algorithm**: `splitting_eq_inf` and `exm_splitting`.

## Source correspondence

- Section 2.1 (`Primary_decompositions_via_exponent_matrices.tex:96-101`):
  `IsMinimalIrreducibleDecomposition`, `IsMinimalIrreducibleDecomposition.isPrimary`,
  `exists_isMinimalIrreducibleDecomposition`, `primary_not_infIrred_example`,
  `irred_decomp_not_unique_counterexample`.
- Section 2.1.1 and `\label{exm-splitting}`
  (`Primary_decompositions_via_exponent_matrices.tex:102-112`):
  `infIrred_purePowerIdeal`, `isMonomialIdeal_infIrred_iff_exists_purePowerIdeal`,
  `splitting_eq_inf`, `exm_splitting`.

## Formalization Notes

Section 2.1 (`Primary_decompositions_via_exponent_matrices.tex:100-101`) states, citing Atiyah and
Macdonald Exercise 7.19, that any minimal irreducible decomposition in a commutative Noetherian
ring is unique up to permuting its irreducible factors. Exercise 7.19 of Atiyah and Macdonald
establishes uniqueness of the *number* of irreducible factors (and their associated primes),
whereas the irreducible ideals themselves need not be unique when non-monomial irreducible ideals
are permitted: `irred_decomp_not_unique_counterexample` exhibits two distinct minimal irreducible
decompositions `⟨x^2, y⟩ ⊓ ⟨x, y^2⟩` and `⟨x^2, x + y⟩ ⊓ ⟨x, y^2⟩` of `⟨x^2, x y, y^2⟩` in
`ℚ[x, y]`. Uniqueness of monomial (pure variable-power) minimal irreducible decompositions is
proved in `Papers.arxiv_2609_25409.MaximalStandardMonomials`.
-/

@[expose] public section

namespace Papers.arxiv_2609_25409

open MvPolynomial

/-! ### 1. Private monomial and ring-equivalence helpers -/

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
    monomial_one_mem_span_monomial_image_iff]
  simp

private lemma isMonomialIdeal_finsetInf {ι V K : Type*} [CommSemiring K] {s : Finset ι}
    {f : ι → Ideal (MvPolynomial V K)} (hf : ∀ i ∈ s, IsMonomialIdeal (f i)) :
    IsMonomialIdeal (s.inf f) := by
  rw [Finset.inf_eq_iInf]
  exact isMonomialIdeal_iInf fun i ↦ isMonomialIdeal_iInf (hf i)

private lemma infIrred_map_ringEquiv {R S : Type*} [CommSemiring R] [CommSemiring S]
    (e : R ≃+* S) {I : Ideal R} (hI : InfIrred I) : InfIrred (I.map e.toRingHom) := by
  refine ⟨fun hmax ↦ hI.1 ?_, fun J₁ J₂ hJ ↦ ?_⟩
  · have htop : I.map e.toRingHom = ⊤ := isMax_iff_eq_top.mp hmax
    have hc := congrArg (Ideal.map e.symm.toRingHom) htop
    rw [Ideal.map_map, RingEquiv.toRingHom_eq_coe, RingEquiv.toRingHom_eq_coe,
      RingEquiv.symm_comp, Ideal.map_id, Ideal.map_top] at hc
    exact hc ▸ isMax_top
  · have hc := congrArg (Ideal.comap e.toRingHom) hJ
    rw [Ideal.comap_inf, Ideal.comap_map_of_bijective e.toRingHom e.bijective] at hc
    rcases hI.2 hc with h1 | h2
    · left
      have hm := congrArg (Ideal.map e.toRingHom) h1
      rwa [Ideal.map_comap_of_surjective e.toRingHom e.surjective] at hm
    · right
      have hm := congrArg (Ideal.map e.toRingHom) h2
      rwa [Ideal.map_comap_of_surjective e.toRingHom e.surjective] at hm

private lemma purePowerIdeal_single_add_single {V K : Type*} [CommSemiring K]
    {i j : V} (hij : i ≠ j) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    purePowerIdeal K (Finsupp.single i m + Finsupp.single j n) =
      Ideal.span {X i ^ m, X j ^ n} := by
  classical
  have hs : (Finsupp.single i m + Finsupp.single j n).support = {i, j} := by
    ext k
    simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finset.mem_insert, Finset.mem_singleton]
    by_cases hki : k = i <;> by_cases hkj : k = j <;> simp_all
  rw [purePowerIdeal_def, hs, Finset.coe_insert, Finset.coe_singleton, Set.image_pair]
  simp [Finsupp.single_eq_of_ne hij, Finsupp.single_eq_of_ne hij.symm]

private lemma coeff_filter_sum {V K : Type*} [CommSemiring K]
    (f : MvPolynomial V K) (p : (V →₀ ℕ) → Prop) [DecidablePred p] (m : V →₀ ℕ) :
    (∑ d ∈ f.support with p d, monomial d (f.coeff d)).coeff m =
      if p m then f.coeff m else 0 := by
  classical
  rw [coeff_sum]
  split_ifs with hm
  · by_cases hms : m ∈ f.support
    · rw [Finset.sum_eq_single m]
      · rw [coeff_monomial, ite_eq_left rfl]
      · intro d _ hdm; rw [coeff_monomial, ite_eq_right hdm]
      · exact fun hnot ↦ False.elim (hnot (Finset.mem_filter.mpr ⟨hms, hm⟩))
    · rw [notMem_support_iff.mp hms]
      refine Finset.sum_eq_zero fun d hd ↦ ?_
      rw [coeff_monomial]
      exact ite_eq_right fun heq : d = m ↦ hms (heq ▸ (Finset.mem_filter.mp hd).1)
  · refine Finset.sum_eq_zero fun d hd ↦ ?_
    rw [coeff_monomial]
    exact ite_eq_right fun heq : d = m ↦ hm (heq ▸ (Finset.mem_filter.mp hd).2)

private lemma mem_support_filter_sum_iff {V K : Type*} [CommSemiring K]
    (f : MvPolynomial V K) (p : (V →₀ ℕ) → Prop) [DecidablePred p] (m : V →₀ ℕ) :
    m ∈ (∑ d ∈ f.support with p d, monomial d (f.coeff d)).support ↔ m ∈ f.support ∧ p m := by
  rw [mem_support_iff, coeff_filter_sum, mem_support_iff]
  split_ifs with hm <;> simp [hm]

end Helpers

/-! ### 2. Irreducible decompositions in Noetherian and polynomial rings -/

section IrreducibleDecompositions

/-- A finite set `t` of ideals is a minimal irreducible decomposition of `I` when `t` intersects
to `I`, every member of `t` is inf-irreducible (`InfIrred`), and no member of `t` can be omitted
without strictly enlarging the intersection. -/
def IsMinimalIrreducibleDecomposition {R : Type*} [CommSemiring R]
    (I : Ideal R) (t : Finset (Ideal R)) : Prop :=
  t.inf id = I ∧ (∀ ⦃Q⦄, Q ∈ t → InfIrred Q) ∧ (∀ ⦃Q⦄, Q ∈ t → ¬ (t.erase Q).inf id ≤ Q)

/-- Definitional unfolding of `IsMinimalIrreducibleDecomposition`. -/
lemma isMinimalIrreducibleDecomposition_def {R : Type*} [CommSemiring R]
    (I : Ideal R) (t : Finset (Ideal R)) :
    IsMinimalIrreducibleDecomposition I t =
      (t.inf id = I ∧ (∀ ⦃Q⦄, Q ∈ t → InfIrred Q) ∧
        (∀ ⦃Q⦄, Q ∈ t → ¬ (t.erase Q).inf id ≤ Q)) := rfl

/-- Characterization of `IsMinimalIrreducibleDecomposition`. -/
@[simp, grind =] lemma isMinimalIrreducibleDecomposition_iff {R : Type*} [CommSemiring R]
    {I : Ideal R} {t : Finset (Ideal R)} :
    IsMinimalIrreducibleDecomposition I t ↔
      t.inf id = I ∧ (∀ ⦃Q⦄, Q ∈ t → InfIrred Q) ∧
        (∀ ⦃Q⦄, Q ∈ t → ¬ (t.erase Q).inf id ≤ Q) := Iff.rfl

/-- In a commutative Noetherian ring, every component of a minimal irreducible decomposition is a
primary ideal (Sharp, Proposition 4.34). -/
theorem IsMinimalIrreducibleDecomposition.isPrimary {R : Type*} [CommRing R] [IsNoetherianRing R]
    {I Q : Ideal R} {t : Finset (Ideal R)} (ht : IsMinimalIrreducibleDecomposition I t)
    (hQ : Q ∈ t) : Q.IsPrimary :=
  (ht.2.1 hQ).isPrimary

/-- Every ideal `I` in a commutative Noetherian ring admits a minimal irreducible decomposition
(nonempty whenever `I ≠ ⊤`; Sharp, Proposition 4.33). -/
theorem exists_isMinimalIrreducibleDecomposition {R : Type*} [CommRing R] [IsNoetherianRing R]
    (I : Ideal R) :
    ∃ t : Finset (Ideal R), IsMinimalIrreducibleDecomposition I t ∧ (I ≠ ⊤ → t.Nonempty) := by
  obtain ⟨s, hs_inf, hs_irr⟩ := exists_infIrred_decomposition I
  obtain ⟨t, hts, ht_inf, ht_min⟩ := Submodule.decomposition_erase_inf hs_inf
  refine ⟨t, ⟨ht_inf, fun _ hQ ↦ hs_irr (hts hQ), ht_min⟩, fun hne ↦ ?_⟩
  exact Finset.nonempty_iff_ne_empty.mpr fun hemp ↦ hne (by simpa [hemp] using ht_inf.symm)

private lemma purePowerIdeal_inf_contradiction {V K : Type*} [CommRing K] [IsDomain K]
    (a : V →₀ ℕ) {I₁ I₂ : Ideal (MvPolynomial V K)} (heq : I₁ ⊓ I₂ = purePowerIdeal K a)
    (hfI₁ : ∃ f ∈ I₁, f ∉ purePowerIdeal K a) (hgI₂ : ∃ g ∈ I₂, g ∉ purePowerIdeal K a) :
    False := by
  classical
  let Q := purePowerIdeal K a
  have hQ₁ : Q ≤ I₁ := heq.symm.trans_le inf_le_left
  have hQ₂ : Q ≤ I₂ := heq.symm.trans_le inf_le_right
  set S : Finset V := a.support
  let ltBound : (V →₀ ℕ) → Prop := fun m ↦ ∀ i ∈ S, m i < a i
  let sliceLt : MvPolynomial V K → MvPolynomial V K := fun p ↦
    ∑ m ∈ p.support with ltBound m, monomial m (p.coeff m)
  have sub_sliceLt_mem (p : MvPolynomial V K) : p - sliceLt p ∈ Q := by
    have hsplit : p = sliceLt p +
        ∑ m ∈ p.support with ¬ ltBound m, monomial m (p.coeff m) := by
      conv_lhs => rw [p.as_sum]
      exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    rw [sub_eq_of_eq_add' hsplit]
    refine Ideal.sum_mem Q fun m hm ↦ ?_
    have hnot := (Finset.mem_filter.mp hm).2
    simp only [ltBound] at hnot; push Not at hnot
    obtain ⟨i, hi, hai⟩ := hnot
    have hmul : monomial m (p.coeff m) = C (p.coeff m) * monomial m (1 : K) := by
      rw [C_mul_monomial, mul_one]
    exact hmul ▸ Q.mul_mem_left _ (mem_monomialUpperSet_purePowerIdeal_iff.mpr ⟨i, hi, hai⟩)
  have sliceLt_ne_zero {p : MvPolynomial V K} (hp : p ∉ Q) : sliceLt p ≠ 0 := by
    rw [mem_purePowerIdeal_iff] at hp; push Not at hp
    obtain ⟨m, hm, hlt⟩ := hp
    intro h0
    have hc := congrArg (fun q : MvPolynomial V K ↦ q.coeff m) h0
    rw [coeff_filter_sum, ite_eq_left hlt, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
    exact mem_support_iff.mp hm hc
  let bS : V →₀ ℕ := a.mapRange (· - 1) rfl
  have hbS_apply (i : V) : bS i = a i - 1 := Finsupp.mapRange_apply
  have extract {p : MvPolynomial V K} {I : Ideal (MvPolynomial V K)} (hQI : Q ≤ I)
      (hpI : p ∈ I) (hpQ : p ∉ Q) :
      ∃ h : MvPolynomial V K, h ≠ 0 ∧ (∀ n ∈ h.support, ∀ i ∈ S, n i = 0) ∧
        monomial bS (1 : K) * h ∈ I := by
    let p' := sliceLt p
    have hp'_mem : p' ∈ I :=
      (show p' = p - (p - p') by ring) ▸ I.sub_mem hpI (hQI (sub_sliceLt_mem p))
    let sDeg : (V →₀ ℕ) → ℕ := fun m ↦ ∑ i ∈ S, m i
    obtain ⟨m₀, hm₀_supp, hm₀_min⟩ :=
      p'.support.exists_min_image sDeg (support_nonempty.mpr (sliceLt_ne_zero hpQ))
    have hm₀_lt : ltBound m₀ := (mem_support_filter_sum_iff p ltBound m₀).mp hm₀_supp |>.2
    let m₀S : V →₀ ℕ := m₀.filter (· ∈ S)
    have hm₀S_le : m₀S ≤ bS := fun i ↦ by
      rw [hbS_apply]
      by_cases hi : i ∈ S
      · rw [Finsupp.filter_apply_pos _ _ hi]; have := hm₀_lt i hi; omega
      · rw [Finsupp.filter_apply_neg _ _ hi]; exact Nat.zero_le _
    let u : V →₀ ℕ := bS - m₀S
    have hu_add : m₀S + u = bS := add_tsub_cancel_of_le hm₀S_le
    let pMatch := ∑ m ∈ p'.support with m.filter (· ∈ S) = m₀S, monomial m (p'.coeff m)
    let pRest := ∑ m ∈ p'.support with m.filter (· ∈ S) ≠ m₀S, monomial m (p'.coeff m)
    have hp'_split : p' = pMatch + pRest := by
      conv_lhs => rw [p'.as_sum]
      exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have hpRest_mul_mem : pRest * monomial u (1 : K) ∈ Q := by
      dsimp only [pRest]; rw [Finset.sum_mul]
      refine Ideal.sum_mem Q fun m hm ↦ ?_
      obtain ⟨hm_supp, hm_ne⟩ := Finset.mem_filter.mp hm
      have hex_gt : ∃ i ∈ S, m₀ i < m i := by
        by_contra! hle
        have hge_sum : sDeg m₀ ≤ sDeg m := hm₀_min m hm_supp
        have heq_on : ∀ i ∈ S, m i = m₀ i := fun i hi ↦ by
          by_contra hne
          have hsum_lt : sDeg m < sDeg m₀ :=
            Finset.sum_lt_sum (fun j hj ↦ hle j hj) ⟨i, hi, lt_of_le_of_ne (hle i hi) hne⟩
          omega
        apply hm_ne; ext i
        by_cases hi : i ∈ S
        · simp only [Finsupp.filter_apply_pos _ _ hi, m₀S, heq_on i hi]
        · simp only [Finsupp.filter_apply_neg _ _ hi, m₀S]
      obtain ⟨i, hi, hlt_i⟩ := hex_gt
      have hm₀_i_lt : m₀ i < a i := hm₀_lt i hi
      have hge_ai : a i ≤ (m + u) i := by
        have hui : u i = (a i - 1) - m₀ i := by
          simp only [u, Finsupp.tsub_apply, hbS_apply, m₀S, Finsupp.filter_apply_pos _ _ hi]
        rw [Finsupp.add_apply, hui]; omega
      have hmul_eq : monomial m (p'.coeff m) * monomial u (1 : K) =
          C (p'.coeff m) * monomial (m + u) (1 : K) := by
        rw [monomial_mul_monomial, mul_one, C_mul_monomial, mul_one]
      exact hmul_eq ▸ Q.mul_mem_left _ (mem_monomialUpperSet_purePowerIdeal_iff.mpr ⟨i, hi, hge_ai⟩)
    let h := ∑ m ∈ p'.support with m.filter (· ∈ S) = m₀S,
      monomial (m.filter (· ∉ S)) (p'.coeff m)
    have hmul_eq : pMatch * monomial u (1 : K) = monomial bS (1 : K) * h := by
      dsimp only [pMatch, h]; rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm_eq : m.filter (· ∈ S) = m₀S := (Finset.mem_filter.mp hm).2
      rw [monomial_mul_monomial, mul_one, monomial_mul_monomial, one_mul]
      refine congrArg (fun e ↦ monomial e (p'.coeff m)) ?_
      have hm_decomp := (m.filter_add_filter_not (· ∈ S)).symm
      calc
        m + u = m.filter (· ∈ S) + m.filter (· ∉ S) + u := by rw [← hm_decomp]
        _ = m₀S + u + m.filter (· ∉ S) := by rw [hm_eq]; abel
        _ = bS + m.filter (· ∉ S) := by rw [hu_add]
    have h_mem : monomial bS (1 : K) * h ∈ I := by
      have hsub : pMatch * monomial u (1 : K) =
          p' * monomial u (1 : K) - pRest * monomial u (1 : K) := by
        rw [hp'_split, add_mul, add_sub_cancel_right]
      exact hmul_eq ▸ hsub ▸ I.sub_mem (I.mul_mem_right _ hp'_mem) (hQI hpRest_mul_mem)
    have h_ne : h ≠ 0 := by
      intro hh0
      have hc := congrArg (fun q : MvPolynomial V K ↦ q.coeff (m₀.filter (· ∉ S))) hh0
      rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
      dsimp only [h] at hc
      rw [coeff_sum, Finset.sum_eq_single m₀] at hc
      · rw [coeff_monomial, ite_eq_left rfl] at hc; exact mem_support_iff.mp hm₀_supp hc
      · intro m hm hm_ne
        have hm_f := (Finset.mem_filter.mp hm).2
        rw [coeff_monomial]
        refine ite_eq_right fun heq : m.filter (· ∉ S) = m₀.filter (· ∉ S) ↦ hm_ne ?_
        calc
          m = m.filter (· ∈ S) + m.filter (· ∉ S) := (m.filter_add_filter_not (· ∈ S)).symm
          _ = m₀.filter (· ∈ S) + m₀.filter (· ∉ S) := by rw [hm_f, heq]
          _ = m₀ := m₀.filter_add_filter_not (· ∈ S)
      · exact fun hnot ↦ False.elim (hnot (Finset.mem_filter.mpr ⟨hm₀_supp, rfl⟩))
    have h_supp : ∀ n ∈ h.support, ∀ i ∈ S, n i = 0 := by
      intro n hn i hi
      have hne0 : h.coeff n ≠ 0 := mem_support_iff.mp hn
      rw [coeff_sum] at hne0
      obtain ⟨m, _, hm_n⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne0
      rw [coeff_monomial] at hm_n
      split_ifs at hm_n with hmn
      · subst hmn; exact Finsupp.filter_apply_neg (· ∉ S) m (not_not.mpr hi)
      · exact absurd rfl hm_n
    exact ⟨h, h_ne, h_supp, h_mem⟩
  obtain ⟨f, hfI₁, hfQ⟩ := hfI₁
  obtain ⟨g, hgI₂, hgQ⟩ := hgI₂
  obtain ⟨h₁, hh₁_ne, hh₁_supp, hh₁_mem⟩ := extract hQ₁ hfI₁ hfQ
  obtain ⟨h₂, hh₂_ne, hh₂_supp, hh₂_mem⟩ := extract hQ₂ hgI₂ hgQ
  have hprod_mem : monomial bS (1 : K) * (h₁ * h₂) ∈ Q := by
    change monomial bS (1 : K) * (h₁ * h₂) ∈ purePowerIdeal K a
    rw [← heq]
    refine ⟨mul_assoc (monomial bS (1 : K)) h₁ h₂ ▸ I₁.mul_mem_right h₂ hh₁_mem, ?_⟩
    have hcomm : monomial bS (1 : K) * (h₁ * h₂) = h₁ * (monomial bS (1 : K) * h₂) := by ring
    exact hcomm ▸ I₂.mul_mem_left h₁ hh₂_mem
  obtain ⟨n, hn_supp⟩ := support_nonempty.mpr (mul_ne_zero hh₁_ne hh₂_ne)
  have hn_zero : ∀ i ∈ S, n i = 0 := by
    obtain ⟨n₁, hn₁, n₂, hn₂, rfl⟩ := Finset.mem_add.mp (support_mul h₁ h₂ hn_supp)
    intro i hi; rw [Finsupp.add_apply, hh₁_supp n₁ hn₁ i hi, hh₂_supp n₂ hn₂ i hi]
  have hbn_supp : bS + n ∈ (monomial bS (1 : K) * (h₁ * h₂)).support := by
    rw [mem_support_iff, coeff_monomial_mul, one_mul]; exact mem_support_iff.mp hn_supp
  obtain ⟨i, hi, hai⟩ := monomial_one_mem_purePowerIdeal_iff.mp
    ((isMonomialIdeal_purePowerIdeal K a).mem_iff.mp hprod_mem _ hbn_supp)
  have hai_pos : 0 < a i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
  rw [Finsupp.add_apply, hbS_apply, hn_zero i hi, add_zero] at hai
  omega

/-- Over any integral domain `K`, every pure variable-power ideal `purePowerIdeal K a` is
inf-irreducible (`InfIrred`) in `Ideal (MvPolynomial V K)`. -/
theorem infIrred_purePowerIdeal {V K : Type*} [CommRing K] [IsDomain K] (a : V →₀ ℕ) :
    InfIrred (purePowerIdeal K a) := by
  refine ⟨fun hmax ↦ purePowerIdeal_ne_top K a (isMax_iff_eq_top.mp hmax), fun I₁ I₂ heq ↦ ?_⟩
  by_contra! hne
  have hQ₁ : purePowerIdeal K a ≤ I₁ := heq.symm.trans_le inf_le_left
  have hQ₂ : purePowerIdeal K a ≤ I₂ := heq.symm.trans_le inf_le_right
  obtain ⟨f, hfI₁, hfQ⟩ := IsConcreteLE.not_le_iff_exists.mp fun h ↦ hne.1 (le_antisymm h hQ₁)
  obtain ⟨g, hgI₂, hgQ⟩ := IsConcreteLE.not_le_iff_exists.mp fun h ↦ hne.2 (le_antisymm h hQ₂)
  exact purePowerIdeal_inf_contradiction a heq ⟨f, hfI₁, hfQ⟩ ⟨g, hgI₂, hgQ⟩

/-- Over `[CommRing K] [IsDomain K]` and `[Finite V]`, a monomial ideal is inf-irreducible
(`InfIrred`) if and only if it is a pure variable-power ideal `purePowerIdeal K a`. -/
theorem isMonomialIdeal_infIrred_iff_exists_purePowerIdeal {V K : Type*} [CommRing K] [IsDomain K]
    [Finite V] {Q : Ideal (MvPolynomial V K)} :
    IsMonomialIdeal Q ∧ InfIrred Q ↔ ∃ a : V →₀ ℕ, Q = purePowerIdeal K a := by
  refine ⟨fun ⟨hQ_mon, hQ_irr⟩ ↦ ?_, fun ⟨a, hQa⟩ ↦ hQa ▸
    ⟨isMonomialIdeal_purePowerIdeal K a, infIrred_purePowerIdeal a⟩⟩
  have hne : Q ≠ ⊤ := fun htop ↦ hQ_irr.1 (htop ▸ isMax_top)
  obtain ⟨s, _, hs⟩ := hQ_mon.exists_finset_inf_purePowerIdeal hne
  obtain ⟨a, _, ha⟩ := hQ_irr.finset_inf_eq hs.symm
  exact ⟨a, ha.symm⟩

/-- Over `[Nontrivial K]`, `purePowerIdeal K a ≤ purePowerIdeal K b` iff every nonzero entry of `a`
is dominated by a nonzero entry of `b` at the same variable. -/
theorem purePowerIdeal_le_purePowerIdeal_iff {V K : Type*} [CommSemiring K] [Nontrivial K]
    {a b : V →₀ ℕ} :
    purePowerIdeal K a ≤ purePowerIdeal K b ↔ ∀ i : V, a i ≠ 0 → b i ≠ 0 ∧ b i ≤ a i := by
  refine ⟨fun hle i hai ↦ ?_, fun hle ↦ ?_⟩
  · have hmem : monomial (Finsupp.single i (a i)) (1 : K) ∈ purePowerIdeal K b := by
      apply hle; rw [purePowerIdeal_def, ← X_pow_eq_monomial]
      exact Ideal.subset_span ⟨i, Finsupp.mem_support_iff.mpr hai, rfl⟩
    obtain ⟨j, hj, hji⟩ := monomial_one_mem_purePowerIdeal_iff.mp hmem
    have hji_eq : j = i := by
      by_contra hne; rw [Finsupp.single_eq_of_ne hne] at hji
      exact Finsupp.mem_support_iff.mp hj (Nat.le_zero.mp hji)
    subst hji_eq; rw [Finsupp.single_eq_same] at hji
    exact ⟨Finsupp.mem_support_iff.mp hj, hji⟩
  · rw [purePowerIdeal_def, Ideal.span_le]
    rintro _ ⟨i, hi, rfl⟩
    obtain ⟨hbi_ne, hbi_le⟩ := hle i (Finsupp.mem_support_iff.mp hi)
    dsimp only; rw [SetLike.mem_coe, X_pow_eq_monomial, monomial_one_mem_purePowerIdeal_iff]
    exact ⟨i, Finsupp.mem_support_iff.mpr hbi_ne, by rw [Finsupp.single_eq_same]; exact hbi_le⟩

/-- Over `[Nontrivial K]`, `purePowerIdeal K` is injective on `V →₀ ℕ`. -/
theorem purePowerIdeal_inj {V K : Type*} [CommSemiring K] [Nontrivial K] {a b : V →₀ ℕ} :
    purePowerIdeal K a = purePowerIdeal K b ↔ a = b := by
  refine ⟨fun heq ↦ Finsupp.ext fun i ↦ ?_, fun h ↦ h ▸ rfl⟩
  have h1 := purePowerIdeal_le_purePowerIdeal_iff.mp heq.le i
  have h2 := purePowerIdeal_le_purePowerIdeal_iff.mp heq.ge i
  by_cases ha : a i = 0
  · by_cases hb : b i = 0
    · exact ha.trans hb.symm
    · exact absurd ha (h2 hb).1
  · obtain ⟨hb, hba⟩ := h1 ha; exact le_antisymm (h2 hb).2 hba

/-- Over `[Nontrivial K]`, every `purePowerIdeal K a` is meet-prime among monomial ideals. -/
theorem inf_le_purePowerIdeal_iff {V K : Type*} [CommSemiring K] [Nontrivial K]
    {I₁ I₂ : Ideal (MvPolynomial V K)} (h₁ : IsMonomialIdeal I₁) (h₂ : IsMonomialIdeal I₂)
    {a : V →₀ ℕ} :
    I₁ ⊓ I₂ ≤ purePowerIdeal K a ↔ I₁ ≤ purePowerIdeal K a ∨ I₂ ≤ purePowerIdeal K a := by
  refine ⟨fun hle ↦ ?_, fun h ↦ h.elim inf_le_left.trans inf_le_right.trans⟩
  by_contra! hnot
  obtain ⟨m₁, hm₁, hm₁_not⟩ := Set.not_subset.mp fun hsub ↦
    hnot.1 (h₁.monomialUpperSet_subset_iff.mp hsub)
  obtain ⟨m₂, hm₂, hm₂_not⟩ := Set.not_subset.mp fun hsub ↦
    hnot.2 (h₂.monomialUpperSet_subset_iff.mp hsub)
  have hsup_mem : m₁ ⊔ m₂ ∈ monomialUpperSet (purePowerIdeal K a) := by
    apply monomialUpperSet_subset_of_le hle; rw [monomialUpperSet_inf]
    exact ⟨(monomialUpperSet I₁).upper le_sup_left hm₁,
      (monomialUpperSet I₂).upper le_sup_right hm₂⟩
  obtain ⟨i, hi, hai⟩ := mem_monomialUpperSet_purePowerIdeal_iff.mp hsup_mem
  rw [Finsupp.sup_apply] at hai
  rcases le_max_iff.mp hai with hle1 | hle2
  · exact hm₁_not (mem_monomialUpperSet_purePowerIdeal_iff.mpr ⟨i, hi, hle1⟩)
  · exact hm₂_not (mem_monomialUpperSet_purePowerIdeal_iff.mpr ⟨i, hi, hle2⟩)

/-- Over `[Nontrivial K]`, if a finite intersection of monomial ideals is contained in
`purePowerIdeal K a`, then at least one factor is contained in `purePowerIdeal K a`. -/
theorem finsetInf_le_purePowerIdeal_iff {ι V K : Type*} [CommSemiring K] [Nontrivial K]
    {s : Finset ι} {f : ι → Ideal (MvPolynomial V K)} (hf : ∀ i ∈ s, IsMonomialIdeal (f i))
    {a : V →₀ ℕ} :
    s.inf f ≤ purePowerIdeal K a ↔ ∃ i ∈ s, f i ≤ purePowerIdeal K a := by
  classical
  refine ⟨fun hle ↦ ?_, fun ⟨i, hi, hfi⟩ ↦ (Finset.inf_le hi).trans hfi⟩
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.inf_empty] at hle
    exact False.elim (purePowerIdeal_ne_top K a (top_unique hle))
  | @insert j s' hj ih =>
    rw [Finset.inf_insert] at hle
    have hj_mon : IsMonomialIdeal (f j) := hf j (Finset.mem_insert_self j s')
    have hs'_mon : IsMonomialIdeal (s'.inf f) :=
      isMonomialIdeal_finsetInf fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rcases (inf_le_purePowerIdeal_iff hj_mon hs'_mon).mp hle with hfj | hs'
    · exact ⟨j, Finset.mem_insert_self j s', hfj⟩
    · obtain ⟨i, hi, hfi⟩ := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) hs'
      exact ⟨i, Finset.mem_insert_of_mem hi, hfi⟩

/-- Section 2.1 example: in `K[x, y]` over any `[Field K]`, the intersection
`⟨x^2, y⟩ ⊓ ⟨x, y^2⟩` is primary (`(coordVarIdeal K Set.univ)`-primary), but not irreducible
(`¬ InfIrred`). -/
theorem primary_not_infIrred_example (K : Type*) [Field K] :
    let Q₁ : Ideal (MvPolynomial (Fin 2) K) := Ideal.span {X 0 ^ 2, X 1}
    let Q₂ : Ideal (MvPolynomial (Fin 2) K) := Ideal.span {X 0, X 1 ^ 2}
    (Q₁ ⊓ Q₂).IsPrimary ∧ ¬ InfIrred (Q₁ ⊓ Q₂) := by
  intro Q₁ Q₂
  have hQ₁ : Q₁ = purePowerIdeal K (Finsupp.single 0 2 + Finsupp.single 1 1) := by
    rw [purePowerIdeal_single_add_single (by decide : (0 : Fin 2) ≠ 1) (by decide) (by decide)]
    simp [Q₁]
  have hQ₂ : Q₂ = purePowerIdeal K (Finsupp.single 0 1 + Finsupp.single 1 2) := by
    rw [purePowerIdeal_single_add_single (by decide : (0 : Fin 2) ≠ 1) (by decide) (by decide)]
    simp [Q₂]
  have hs₁ : ((Finsupp.single (0 : Fin 2) 2 + Finsupp.single 1 1).support : Set (Fin 2)) =
      Set.univ := by
    ext i; fin_cases i <;> simp
  have hs₂ : ((Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 2).support : Set (Fin 2)) =
      Set.univ := by
    ext i; fin_cases i <;> simp
  have hp₁ : Q₁.IsPPrimary (coordVarIdeal K Set.univ) := by
    rw [hQ₁, ← hs₁]; exact isPPrimary_purePowerIdeal K _
  have hp₂ : Q₂.IsPPrimary (coordVarIdeal K Set.univ) := by
    rw [hQ₂, ← hs₂]; exact isPPrimary_purePowerIdeal K _
  refine ⟨(hp₁.inf hp₂).isPrimary, fun hirr ↦ ?_⟩
  rcases hirr.2 rfl with h1 | h2
  · have hX₁ : (X (1 : Fin 2) : MvPolynomial (Fin 2) K) ∈ Q₂ :=
      (le_inf_iff.mp h1.le).2 (Ideal.subset_span (Or.inr rfl))
    rw [hQ₂, X, monomial_one_mem_purePowerIdeal_iff] at hX₁
    obtain ⟨i, hi, hle⟩ := hX₁; fin_cases i <;> simp at hi hle
  · have hX₀ : (X (0 : Fin 2) : MvPolynomial (Fin 2) K) ∈ Q₁ :=
      (le_inf_iff.mp h2.le).1 (Ideal.subset_span (Or.inl rfl))
    rw [hQ₁, X, monomial_one_mem_purePowerIdeal_iff] at hX₀
    obtain ⟨i, hi, hle⟩ := hX₀; fin_cases i <;> simp at hi hle

/-- **Counterexample to uniqueness of minimal irreducible decompositions in Noetherian rings.**
In `ℚ[x, y]`, the ideal `⟨x^2, x y, y^2⟩` admits two distinct minimal irreducible decompositions:
`⟨x^2, y⟩ ⊓ ⟨x, y^2⟩` and `⟨x^2, x + y⟩ ⊓ ⟨x, y^2⟩`. -/
theorem irred_decomp_not_unique_counterexample :
    let I : Ideal (MvPolynomial (Fin 2) ℚ) :=
      Ideal.span {X 0 ^ 2, X 0 * X 1, X 1 ^ 2}
    let Q₁ : Ideal (MvPolynomial (Fin 2) ℚ) := Ideal.span {X 0 ^ 2, X 1}
    let Q₂ : Ideal (MvPolynomial (Fin 2) ℚ) := Ideal.span {X 0, X 1 ^ 2}
    let Q₃ : Ideal (MvPolynomial (Fin 2) ℚ) := Ideal.span {X 0 ^ 2, X 0 + X 1}
    I = Q₁ ⊓ Q₂ ∧ I = Q₃ ⊓ Q₂ ∧ InfIrred Q₁ ∧ InfIrred Q₂ ∧ InfIrred Q₃ ∧
      Q₁ ≠ Q₃ ∧ ({Q₁, Q₂} : Finset (Ideal (MvPolynomial (Fin 2) ℚ))) ≠ {Q₃, Q₂} ∧
      IsMinimalIrreducibleDecomposition I {Q₁, Q₂} ∧
      IsMinimalIrreducibleDecomposition I {Q₃, Q₂} := by
  classical
  intro I Q₁ Q₂ Q₃
  have hQ₁_pure : Q₁ = purePowerIdeal ℚ (Finsupp.single 0 2 + Finsupp.single 1 1) := by
    rw [purePowerIdeal_single_add_single (by decide : (0 : Fin 2) ≠ 1) (by decide) (by decide)]
    simp [Q₁]
  have hQ₂_pure : Q₂ = purePowerIdeal ℚ (Finsupp.single 0 1 + Finsupp.single 1 2) := by
    rw [purePowerIdeal_single_add_single (by decide : (0 : Fin 2) ≠ 1) (by decide) (by decide)]
    simp [Q₂]
  have hQ₁_irr : InfIrred Q₁ := hQ₁_pure ▸ infIrred_purePowerIdeal _
  have hQ₂_irr : InfIrred Q₂ := hQ₂_pure ▸ infIrred_purePowerIdeal _
  let shear : MvPolynomial (Fin 2) ℚ ≃ₐ[ℚ] MvPolynomial (Fin 2) ℚ :=
    AlgEquiv.ofAlgHom
      (aeval (Fin.cons (X 0) fun _ ↦ X 0 + X 1))
      (aeval (Fin.cons (X 0) fun _ ↦ X 1 - X 0))
      (algHom_ext (Fin.forall_fin_two.mpr ⟨by simp, by simp⟩))
      (algHom_ext (Fin.forall_fin_two.mpr ⟨by simp, by simp⟩))
  have hQ₁_map : Q₁.map shear.toRingEquiv.toRingHom = Q₃ := by
    have hs0 : shear.toRingEquiv.toRingHom (X (0 : Fin 2)) = X 0 := by
      change shear _ = _; simp [shear]
    have hs1 : shear.toRingEquiv.toRingHom (X (1 : Fin 2)) = X 0 + X 1 := by
      change shear _ = _; simp [shear]
    rw [show Q₁ = Ideal.span {X 0 ^ 2, X 1} from rfl, Ideal.map_span, Set.image_pair,
      map_pow, hs0, hs1]
  have hQ₃_irr : InfIrred Q₃ := hQ₁_map ▸ infIrred_map_ringEquiv shear.toRingEquiv hQ₁_irr
  have hI_eq_span : I = Ideal.span ((fun α : Fin 2 →₀ ℕ ↦ monomial α (1 : ℚ)) ''
      {Finsupp.single 0 2, Finsupp.single 0 1 + Finsupp.single 1 1, Finsupp.single 1 2}) := by
    dsimp only [I]; congr 1; ext p
    have hmul : (X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) * X 1 =
        monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 := by
      rw [X, X, monomial_mul_monomial, mul_one]
    rw [X_pow_eq_monomial, X_pow_eq_monomial, hmul]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_image]
    exact ⟨fun h ↦ h.elim (fun hp ↦ hp ▸ ⟨_, Or.inl rfl, rfl⟩) fun h2 ↦
      h2.elim (fun hp ↦ hp ▸ ⟨_, Or.inr (Or.inl rfl), rfl⟩)
        (fun hp ↦ hp ▸ ⟨_, Or.inr (Or.inr rfl), rfl⟩),
      by rintro ⟨_, (rfl | rfl | rfl), rfl⟩ <;> simp⟩
  have hI_mon : IsMonomialIdeal I := hI_eq_span ▸ isMonomialIdeal_span_monomial_image _
  have hI_12 : I = Q₁ ⊓ Q₂ := by
    refine (hI_mon.ext_iff ((hQ₁_pure ▸ isMonomialIdeal_purePowerIdeal ℚ _).inf
      (hQ₂_pure ▸ isMonomialIdeal_purePowerIdeal ℚ _))).mpr fun m ↦ ?_
    rw [hI_eq_span, monomial_one_mem_span_monomial_image_iff, Submodule.mem_inf,
      hQ₁_pure, hQ₂_pure, monomial_one_mem_purePowerIdeal_iff, monomial_one_mem_purePowerIdeal_iff]
    have hs1 : (Finsupp.single (0 : Fin 2) 2 + Finsupp.single 1 1).support = {0, 1} := by
      ext i; fin_cases i <;> simp
    have hs2 : (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 2).support = {0, 1} := by
      ext i; fin_cases i <;> simp
    rw [hs1, hs2]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left,
      Finset.mem_insert, Finset.mem_singleton, Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero, zero_add]
    constructor
    · rintro (h20 | h11 | h02)
      · have hm0 : 2 ≤ m 0 := by simpa using h20 0
        exact ⟨Or.inl hm0, Or.inl (by omega)⟩
      · exact ⟨Or.inr (by simpa using h11 1), Or.inl (by simpa using h11 0)⟩
      · have hm1 : 2 ≤ m 1 := by simpa using h02 1
        exact ⟨Or.inr (by omega), Or.inr hm1⟩
    · rintro ⟨(h20 | h11), (h10 | h02)⟩
      · exact Or.inl (fun i ↦ by fin_cases i <;> simp [h20])
      · exact Or.inl (fun i ↦ by fin_cases i <;> simp [h20])
      · exact Or.inr (Or.inl (fun i ↦ by fin_cases i <;> simp [h11, h10]))
      · exact Or.inr (Or.inr (fun i ↦ by fin_cases i <;> simp [h02]))
  have hI_le_Q₃ : I ≤ Q₃ := by
    rw [show I = Ideal.span {X 0 ^ 2, X 0 * X 1, X 1 ^ 2} from rfl, Ideal.span_le]
    rintro p (rfl | rfl | rfl)
    · exact Ideal.subset_span (Set.mem_insert _ _)
    · rw [SetLike.mem_coe, show (X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) * X 1 =
          X 0 * (X 0 + X 1) - X 0 ^ 2 by ring]
      exact Q₃.sub_mem (Q₃.mul_mem_left (X 0) (Ideal.subset_span (Or.inr rfl)))
        (Ideal.subset_span (Or.inl rfl))
    · rw [SetLike.mem_coe, show (X (1 : Fin 2) : MvPolynomial (Fin 2) ℚ) ^ 2 =
          (X 1 - X 0) * (X 0 + X 1) + X 0 ^ 2 by ring]
      exact Q₃.add_mem (Q₃.mul_mem_left _ (Ideal.subset_span (Or.inr rfl)))
        (Ideal.subset_span (Or.inl rfl))
  let φ : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] Polynomial ℚ :=
    aeval (Fin.cons Polynomial.X fun _ ↦ -Polynomial.X)
  have hφ_coeff0 (p : MvPolynomial (Fin 2) ℚ) : (φ p).coeff 0 = constantCoeff p := by
    induction p using MvPolynomial.induction_on with
    | C c => simp [φ, constantCoeff_C]
    | add f g hf hg => simp [map_add, hf, hg]
    | mul_X p i hp =>
      fin_cases i
      · simp [φ, map_mul, constantCoeff_X]
      · simp [φ, map_mul, mul_neg, constantCoeff_X]
  have hI_32 : I = Q₃ ⊓ Q₂ := by
    refine le_antisymm (le_inf hI_le_Q₃ (hI_12.trans_le inf_le_right)) fun f ⟨hf3, hf2⟩ ↦ ?_
    obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.mp hf2
    have haX0 : a * X 0 ∈ Q₃ := by
      have hX1sq : (X (1 : Fin 2) : MvPolynomial (Fin 2) ℚ) ^ 2 ∈ Q₃ :=
        hI_le_Q₃ (Ideal.subset_span (Or.inr (Or.inr rfl)))
      exact (show a * X 0 = (a * X 0 + b * X 1 ^ 2) - b * X 1 ^ 2 by ring) ▸
        Q₃.sub_mem hf3 (Q₃.mul_mem_left b hX1sq)
    obtain ⟨c, d, hcd⟩ := Ideal.mem_span_pair.mp haX0
    have hφ := congrArg (fun p ↦ (φ p).coeff 1) hcd
    simp only [φ, map_add, map_mul, map_pow, aeval_X, Fin.cons_zero, Fin.cons_one,
      add_neg_cancel, mul_zero, add_zero, Polynomial.coeff_mul_X,
      Polynomial.coeff_mul_X_pow'] at hφ
    have ha0 : a.coeff 0 = 0 := by rw [← constantCoeff_eq, ← hφ_coeff0 a, ← hφ]; simp
    have ha_vars : a ∈ Ideal.span {X (0 : Fin 2), X 1} := by
      rw [a.as_sum]
      refine Ideal.sum_mem _ fun m hm ↦ ?_
      have hm0 : m ≠ 0 := fun h0 ↦ mem_support_iff.mp hm (h0 ▸ ha0)
      have hex : 1 ≤ m 0 ∨ 1 ≤ m 1 := by
        by_contra! hlt
        have hm0' : m 0 = 0 := by omega
        have hm1' : m 1 = 0 := by omega
        apply hm0; ext i; fin_cases i <;> simp [hm0', hm1']
      rw [show monomial m (a.coeff m) = C (a.coeff m) * monomial m 1 by
        rw [C_mul_monomial, mul_one]]
      exact Ideal.mul_mem_left _ _ <| hex.elim
        (fun h0 ↦ monomial_one_mem_of_le (Finsupp.single_le_iff.mpr h0)
          (by rw [← X]; exact Ideal.subset_span (Or.inl rfl)))
        (fun h1 ↦ monomial_one_mem_of_le (Finsupp.single_le_iff.mpr h1)
          (by rw [← X]; exact Ideal.subset_span (Or.inr rfl)))
    obtain ⟨u, v, huv⟩ := Ideal.mem_span_pair.mp ha_vars
    have haX0_I : a * X 0 ∈ I := by
      rw [show a * X 0 = u * X 0 ^ 2 + v * (X 0 * X 1) by rw [← huv]; ring]
      exact I.add_mem (I.mul_mem_left u (Ideal.subset_span (Or.inl rfl)))
        (I.mul_mem_left v (Ideal.subset_span (Or.inr (Or.inl rfl))))
    exact I.add_mem haX0_I (I.mul_mem_left b (Ideal.subset_span (Or.inr (Or.inr rfl))))
  have hX1_not_Q₂ : X (1 : Fin 2) ∉ Q₂ := by
    rw [hQ₂_pure, X, monomial_one_mem_purePowerIdeal_iff]
    rintro ⟨i, hi, hle⟩; fin_cases i <;> simp at hi hle
  have hX0_not_Q₁ : X (0 : Fin 2) ∉ Q₁ := by
    rw [hQ₁_pure, X, monomial_one_mem_purePowerIdeal_iff]
    rintro ⟨i, hi, hle⟩; fin_cases i <;> simp at hi hle
  have hX0_not_Q₃ : X (0 : Fin 2) ∉ Q₃ := fun hmem ↦ by
    obtain ⟨c, d, hcd⟩ := Ideal.mem_span_pair.mp hmem
    have hφ := congrArg (fun p ↦ (φ p).coeff 1) hcd
    simp only [φ, map_add, map_mul, map_pow, aeval_X, Fin.cons_zero, Fin.cons_one,
      add_neg_cancel, mul_zero, add_zero, Polynomial.coeff_X_one,
      Polynomial.coeff_mul_X_pow'] at hφ
    norm_num at hφ
  have hX01_not_Q₂ : X (0 : Fin 2) + X 1 ∉ Q₂ := fun hmem ↦
    hX1_not_Q₂ (by simpa using Q₂.sub_mem hmem (Ideal.subset_span (Or.inl rfl)))
  have hQ₁_ne_Q₂ : Q₁ ≠ Q₂ := fun heq ↦ hX1_not_Q₂ (heq ▸ Ideal.subset_span (Or.inr rfl))
  have hQ₃_ne_Q₂ : Q₃ ≠ Q₂ := fun heq ↦ hX01_not_Q₂ (heq ▸ Ideal.subset_span (Or.inr rfl))
  have hQ₁_ne_Q₃ : Q₁ ≠ Q₃ := fun heq ↦ hX0_not_Q₃ <| by
    have hX1_Q₃ : X (1 : Fin 2) ∈ Q₃ := heq ▸ Ideal.subset_span (Or.inr rfl)
    simpa using Q₃.sub_mem (Ideal.subset_span (Or.inr rfl)) hX1_Q₃
  have hset_ne : ({Q₁, Q₂} : Finset (Ideal (MvPolynomial (Fin 2) ℚ))) ≠ {Q₃, Q₂} := fun heq ↦ by
    rcases Finset.mem_insert.mp (heq ▸ Finset.mem_insert_self Q₁ {Q₂}) with h13 | h12
    · exact hQ₁_ne_Q₃ h13
    · exact hQ₁_ne_Q₂ (Finset.mem_singleton.mp h12)
  refine ⟨hI_12, hI_32, hQ₁_irr, hQ₂_irr, hQ₃_irr, hQ₁_ne_Q₃, hset_ne, ?_, ?_⟩
  · refine isMinimalIrreducibleDecomposition_iff.mpr ⟨by simp [hI_12], ?_, ?_⟩
    · intro Q hQ; rcases Finset.mem_insert.mp hQ with rfl | hQ'
      · exact hQ₁_irr
      · exact Finset.mem_singleton.mp hQ' ▸ hQ₂_irr
    · intro Q hQ hle; rcases Finset.mem_insert.mp hQ with rfl | hQ'
      · rw [Finset.erase_insert (Finset.notMem_singleton.mpr hQ₁_ne_Q₂), Finset.inf_singleton,
          id_eq] at hle
        exact hX0_not_Q₁ (hle (Ideal.subset_span (Or.inl rfl)))
      · rw [Finset.mem_singleton.mp hQ', Finset.erase_insert_of_ne hQ₁_ne_Q₂,
          Finset.erase_singleton, Finset.insert_empty, Finset.inf_singleton, id_eq] at hle
        exact hX1_not_Q₂ (hle (Ideal.subset_span (Or.inr rfl)))
  · refine isMinimalIrreducibleDecomposition_iff.mpr ⟨by simp [hI_32], ?_, ?_⟩
    · intro Q hQ; rcases Finset.mem_insert.mp hQ with rfl | hQ'
      · exact hQ₃_irr
      · exact Finset.mem_singleton.mp hQ' ▸ hQ₂_irr
    · intro Q hQ hle; rcases Finset.mem_insert.mp hQ with rfl | hQ'
      · rw [Finset.erase_insert (Finset.notMem_singleton.mpr hQ₃_ne_Q₂), Finset.inf_singleton,
          id_eq] at hle
        exact hX0_not_Q₃ (hle (Ideal.subset_span (Or.inl rfl)))
      · rw [Finset.mem_singleton.mp hQ', Finset.erase_insert_of_ne hQ₃_ne_Q₂,
          Finset.erase_singleton, Finset.insert_empty, Finset.inf_singleton, id_eq] at hle
        exact hX01_not_Q₂ (hle (Ideal.subset_span (Or.inr rfl)))

end IrreducibleDecompositions

/-! ### 3. Splitting algorithm and Example `\label{exm-splitting}` (Section 2.1.1) -/

section SplittingAlgorithm

/-- **Splitting lemma for monomial ideals.** If `I` is a monomial ideal containing
`monomial (a + b) 1` where `a` and `b` have disjoint supports (coprime monomials), then
`I = (I ⊔ Ideal.span {monomial a 1}) ⊓ (I ⊔ Ideal.span {monomial b 1})`. -/
theorem splitting_eq_inf {V K : Type*} [CommSemiring K] {I : Ideal (MvPolynomial V K)}
    (hI : IsMonomialIdeal I) {a b : V →₀ ℕ} (hdisj : Disjoint a.support b.support)
    (hmem : monomial (a + b) (1 : K) ∈ I) :
    I = (I ⊔ Ideal.span {monomial a (1 : K)}) ⊓ (I ⊔ Ideal.span {monomial b (1 : K)}) := by
  rcases subsingleton_or_nontrivial K with _ | _
  · exact Subsingleton.elim _ _
  refine le_antisymm (le_inf le_sup_left le_sup_left) ?_
  have hmonA := hI.sup (isMonomialIdeal_span_singleton_monomial (K := K) a)
  have hmonB := hI.sup (isMonomialIdeal_span_singleton_monomial (K := K) b)
  intro f ⟨hfA, hfB⟩
  rw [hI.mem_iff]
  intro m hm
  have hmA := hmonA.mem_iff.mp hfA m hm
  have hmB := hmonB.mem_iff.mp hfB m hm
  rw [hI.monomial_mem_sup_iff (isMonomialIdeal_span_singleton_monomial a)] at hmA
  rw [hI.monomial_mem_sup_iff (isMonomialIdeal_span_singleton_monomial b)] at hmB
  rcases hmA with hmI | hma
  · exact hmI
  · rcases hmB with hmI | hmb
    · exact hmI
    · rw [monomial_one_mem_span_singleton_iff] at hma hmb
      have hle : a + b ≤ m := fun i ↦ by
        rw [Finsupp.add_apply]
        by_cases hai : i ∈ a.support
        · rw [Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp hdisj hai), add_zero]
          exact hma i
        · rw [Finsupp.notMem_support_iff.mp hai, zero_add]; exact hmb i
      exact monomial_one_mem_of_le hle hmem

private noncomputable def splitVec3 (a b c : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c

private lemma splitVec3_le_iff {a b c : ℕ} {β : Fin 3 →₀ ℕ} :
    splitVec3 a b c ≤ β ↔ a ≤ β 0 ∧ b ≤ β 1 ∧ c ≤ β 2 := by
  refine ⟨fun h ↦ ⟨by simpa [splitVec3] using h 0, by simpa [splitVec3] using h 1,
    by simpa [splitVec3] using h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ ?_⟩
  fin_cases i <;> simp [splitVec3, h0, h1, h2]

private lemma monomial_splitVec3_one {K : Type*} [CommSemiring K] (a b c : ℕ) :
    monomial (splitVec3 a b c) (1 : K) = X 0 ^ a * X 1 ^ b * X 2 ^ c := by
  rw [X_pow_eq_monomial, X_pow_eq_monomial, X_pow_eq_monomial,
    monomial_mul_monomial, monomial_mul_monomial, mul_one, mul_one, splitVec3]

/-- Worked splitting-algorithm example in `K[x, y, z]`:
for `I = ⟨x y^2, z^3⟩`, `I = (I ⊔ ⟨x⟩) ⊓ (I ⊔ ⟨y^2⟩) = ⟨x, z^3⟩ ⊓ ⟨y^2, z^3⟩`, with both
components inf-irreducible and primary. -/
theorem exm_splitting (K : Type*) [Field K] :
    let I : Ideal (MvPolynomial (Fin 3) K) := Ideal.span {X 0 * X 1 ^ 2, X 2 ^ 3}
    I = (I ⊔ Ideal.span {X 0}) ⊓ (I ⊔ Ideal.span {X 1 ^ 2}) ∧
      I ⊔ Ideal.span {X 0} = Ideal.span {X 0, X 2 ^ 3} ∧
      I ⊔ Ideal.span {X 1 ^ 2} = Ideal.span {X 1 ^ 2, X 2 ^ 3} ∧
      I = Ideal.span {X 0, X 2 ^ 3} ⊓ Ideal.span {X 1 ^ 2, X 2 ^ 3} ∧
      InfIrred (Ideal.span {(X (0 : Fin 3) : MvPolynomial (Fin 3) K), X 2 ^ 3}) ∧
      InfIrred (Ideal.span {(X (1 : Fin 3) : MvPolynomial (Fin 3) K) ^ 2, X 2 ^ 3}) := by
  intro I
  have hX0_eq : (X (0 : Fin 3) : MvPolynomial (Fin 3) K) = monomial (splitVec3 1 0 0) 1 := by
    simpa [splitVec3] using (monomial_splitVec3_one (K := K) 1 0 0).symm
  have hX1sq_eq : (X (1 : Fin 3) : MvPolynomial (Fin 3) K) ^ 2 = monomial (splitVec3 0 2 0) 1 := by
    simpa [splitVec3] using (monomial_splitVec3_one (K := K) 0 2 0).symm
  have hX2cb_eq : (X (2 : Fin 3) : MvPolynomial (Fin 3) K) ^ 3 = monomial (splitVec3 0 0 3) 1 := by
    simpa [splitVec3] using (monomial_splitVec3_one (K := K) 0 0 3).symm
  have hI_eq : I = Ideal.span ((fun α : Fin 3 →₀ ℕ ↦ monomial α (1 : K)) ''
      {splitVec3 1 2 0, splitVec3 0 0 3}) := by
    dsimp only [I]
    have hg1 : (X (0 : Fin 3) : MvPolynomial (Fin 3) K) * X 1 ^ 2 =
        monomial (splitVec3 1 2 0) 1 := by
      simpa [splitVec3] using (monomial_splitVec3_one (K := K) 1 2 0).symm
    rw [hg1, hX2cb_eq, Set.image_pair]
  have hI_mon : IsMonomialIdeal I := hI_eq ▸ isMonomialIdeal_span_monomial_image _
  have hdisj : Disjoint (splitVec3 1 0 0).support (splitVec3 0 2 0).support := by
    rw [Finset.disjoint_left]; intro i hi1 hi2
    rw [Finsupp.mem_support_iff] at hi1 hi2; fin_cases i <;> simp [splitVec3] at hi1 hi2
  have hmem : monomial (splitVec3 1 0 0 + splitVec3 0 2 0) (1 : K) ∈ I := by
    have hadd : splitVec3 1 0 0 + splitVec3 0 2 0 = splitVec3 1 2 0 := by
      ext i; fin_cases i <;> simp [splitVec3]
    exact hadd ▸ hI_eq ▸ Ideal.subset_span ⟨splitVec3 1 2 0, Or.inl rfl, rfl⟩
  have hsplit : I = (I ⊔ Ideal.span {X 0}) ⊓ (I ⊔ Ideal.span {X 1 ^ 2}) := by
    simpa [hX0_eq, hX1sq_eq] using splitting_eq_inf hI_mon hdisj hmem
  have hsup1 : I ⊔ Ideal.span {X 0} = Ideal.span {X 0, X 2 ^ 3} := by
    have hR_eq : Ideal.span {(X (0 : Fin 3) : MvPolynomial (Fin 3) K), X 2 ^ 3} =
        Ideal.span ((fun α : Fin 3 →₀ ℕ ↦ monomial α (1 : K)) ''
          {splitVec3 1 0 0, splitVec3 0 0 3}) := by rw [hX0_eq, hX2cb_eq, Set.image_pair]
    have hX0_mon : IsMonomialIdeal (Ideal.span {(X (0 : Fin 3) : MvPolynomial (Fin 3) K)}) :=
      hX0_eq ▸ isMonomialIdeal_span_singleton_monomial _
    refine ((hI_mon.sup hX0_mon).ext_iff
      (hR_eq ▸ isMonomialIdeal_span_monomial_image _)).mpr fun β ↦ ?_
    rw [hI_mon.monomial_mem_sup_iff hX0_mon, hI_eq, hR_eq, hX0_eq,
      monomial_one_mem_span_singleton_iff, monomial_one_mem_span_monomial_image_iff,
      monomial_one_mem_span_monomial_image_iff]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left,
      splitVec3_le_iff]; omega
  have hsup2 : I ⊔ Ideal.span {X 1 ^ 2} = Ideal.span {X 1 ^ 2, X 2 ^ 3} := by
    have hR_eq : Ideal.span {(X (1 : Fin 3) : MvPolynomial (Fin 3) K) ^ 2, X 2 ^ 3} =
        Ideal.span ((fun α : Fin 3 →₀ ℕ ↦ monomial α (1 : K)) ''
          {splitVec3 0 2 0, splitVec3 0 0 3}) := by rw [hX1sq_eq, hX2cb_eq, Set.image_pair]
    have hX1_mon : IsMonomialIdeal (Ideal.span {(X (1 : Fin 3) : MvPolynomial (Fin 3) K) ^ 2}) :=
      hX1sq_eq ▸ isMonomialIdeal_span_singleton_monomial _
    refine ((hI_mon.sup hX1_mon).ext_iff
      (hR_eq ▸ isMonomialIdeal_span_monomial_image _)).mpr fun β ↦ ?_
    rw [hI_mon.monomial_mem_sup_iff hX1_mon, hI_eq, hR_eq, hX1sq_eq,
      monomial_one_mem_span_singleton_iff, monomial_one_mem_span_monomial_image_iff,
      monomial_one_mem_span_monomial_image_iff]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left,
      splitVec3_le_iff]; omega
  have hpure1 : Ideal.span {(X (0 : Fin 3) : MvPolynomial (Fin 3) K), X 2 ^ 3} =
      purePowerIdeal K (Finsupp.single 0 1 + Finsupp.single 2 3) := by
    rw [purePowerIdeal_single_add_single (by decide : (0 : Fin 3) ≠ 2) (by decide) (by decide),
      pow_one]
  have hpure2 : Ideal.span {(X (1 : Fin 3) : MvPolynomial (Fin 3) K) ^ 2, X 2 ^ 3} =
      purePowerIdeal K (Finsupp.single 1 2 + Finsupp.single 2 3) := by
    rw [purePowerIdeal_single_add_single (by decide : (1 : Fin 3) ≠ 2) (by decide) (by decide)]
  exact ⟨hsplit, hsup1, hsup2, hsup1 ▸ hsup2 ▸ hsplit, hpure1 ▸ infIrred_purePowerIdeal _,
    hpure2 ▸ infIrred_purePowerIdeal _⟩

end SplittingAlgorithm

end Papers.arxiv_2609_25409

end
