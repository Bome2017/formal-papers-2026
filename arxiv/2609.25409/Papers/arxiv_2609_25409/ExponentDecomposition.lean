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
# Exponent-Mask Primary Decomposition of Monomial Ideals

Formalization of the non-recursive exponent-mask primary decomposition theorem from Jacob
Miller, *"Primary decompositions via exponent matrices"*
(`arXiv:2609.25409`), under standard Lean axioms.

Given a monomial ideal `I` in `MvPolynomial V K` over a finite variable set `V`, let `iDegree I i`
(`m_i`) denote the largest exponent of `X i` among minimal monomial generators of `I`. For each
subset `S : Set V`, `maskedDegree I S` (`m(S)`) equals `iDegree I i` on `S` and `0` outside `S`, and
`componentIdeal I S = I.colon {monomial (maskedDegree I S) 1} ⊔`
`Ideal.span ((fun i ↦ X i ^ iDegree I i) '' Sᶜ)`. Every `componentIdeal I S` is either
`(coordVarIdeal K Sᶜ)`-primary or `⊤`, and when `I ≠ ⊥` and `V` is nonempty, `I` equals the
intersection of `componentIdeal I (S : Set V)` over all proper subsets `S ≠ Finset.univ`.

## Main declarations

- `maskedDegree`, `maskedDegree_def`, `maskedDegree_apply`: masked degree vector `m(S)`.
- `componentIdeal`, `componentIdeal_def`, `isMonomialIdeal_componentIdeal`,
  `monomial_mem_componentIdeal_iff`: component ideal `I_S`, monomiality, and monomial membership.
- `componentIdeal_eq_top_iff`, `radical_componentIdeal_of_ne_top`,
  `componentIdeal_isPPrimary_of_ne_top`, `componentIdeal_isPrimary_or_eq_top`: unit-ideal
  criterion, radical identification, and primary / unit dichotomy.
- `eq_iInf_componentIdeal`, `eq_iInf_componentIdeal_field`, `eq_iInf_componentIdeal_fin`:
  non-recursive primary decomposition over domains, fields, and `Fin n` (`0 < n`).
- `properComponentFinset`, `exists_subset_isMinimalPrimaryDecomposition_of_componentIdeal`,
  `exists_componentIdeal_ne_top`, `associatedPrimes_subset_coordVarIdeal_compl`: finite primary
  decomposition, minimal reduction, existence of a proper component, and associated primes.
- `witnessIdeal_fin3_rat`, `witnessIdeal_fin3_rat_isMinimalPrimaryDecomposition`: concrete
  non-vacuity witness in `ℚ[X_0, X_1, X_2]`.

## Source correspondence

Formalizes Section 3 and exercises Example `\label{exm-exponent}` of
`Primary_decompositions_via_exponent_matrices.tex`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_25409

open MvPolynomial

/-! ### 1. Masked degree vectors and component ideals -/

private lemma support_monomial_one {σ R : Type*} [CommSemiring R] [Nontrivial R] (β : σ →₀ ℕ) :
    (monomial β (1 : R)).support = {β} := by
  classical
  rw [support_monomial, ite_eq_right one_ne_zero]

section Definitions

variable {V K : Type*} [Finite V] [CommSemiring K]

/-- Masked coordinatewise degree vector `m(S)` of an ideal `I : Ideal (MvPolynomial V K)` on a
variable subset `S : Set V`, taking value `iDegree I i` for `i ∈ S` and `0` for `i ∉ S`. -/
noncomputable def maskedDegree (I : Ideal (MvPolynomial V K)) (S : Set V) : V →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (S.indicator (iDegree I))

/-- Definitional unfolding of `maskedDegree`. -/
lemma maskedDegree_def (I : Ideal (MvPolynomial V K)) (S : Set V) :
    maskedDegree I S = Finsupp.equivFunOnFinite.symm (S.indicator (iDegree I)) := rfl

/-- Coordinatewise evaluation of `maskedDegree I S` at `i : V`. -/
@[simp, grind =]
lemma maskedDegree_apply (I : Ideal (MvPolynomial V K)) (S : Set V) (i : V)
    [Decidable (i ∈ S)] :
    maskedDegree I S i = if i ∈ S then iDegree I i else 0 := by
  rw [maskedDegree_def, Finsupp.coe_equivFunOnFinite_symm, Set.indicator_apply]

/-- Evaluation of `maskedDegree I S` at a variable `i ∈ S`. -/
lemma maskedDegree_apply_of_mem {I : Ideal (MvPolynomial V K)} {S : Set V} {i : V} (hi : i ∈ S) :
    maskedDegree I S i = iDegree I i := by
  rw [maskedDegree_def, Finsupp.coe_equivFunOnFinite_symm, Set.indicator_of_mem hi]

/-- Evaluation of `maskedDegree I S` at a variable `i ∉ S`. -/
lemma maskedDegree_apply_of_notMem {I : Ideal (MvPolynomial V K)} {S : Set V} {i : V}
    (hi : i ∉ S) : maskedDegree I S i = 0 := by
  rw [maskedDegree_def, Finsupp.coe_equivFunOnFinite_symm, Set.indicator_of_notMem hi]

/-- Every coordinate of `maskedDegree I S` is bounded by `iDegree I`. -/
lemma maskedDegree_le_iDegree (I : Ideal (MvPolynomial V K)) (S : Set V) (i : V) :
    maskedDegree I S i ≤ iDegree I i := by
  classical
  rw [maskedDegree_apply]
  split_ifs
  · exact le_rfl
  · exact Nat.zero_le _

/-- Component ideal `I_S := (I : x^{m(S)}) + ⟨x_i^{m_i} : i ∉ S⟩` associated to a subset
`S : Set V`. When `i ∉ S` and `iDegree I i = 0`, the generator `X i ^ 0 = 1` makes
`componentIdeal I S = ⊤`. -/
noncomputable def componentIdeal (I : Ideal (MvPolynomial V K)) (S : Set V) :
    Ideal (MvPolynomial V K) :=
  I.colon {monomial (maskedDegree I S) (1 : K)} ⊔
    Ideal.span ((fun i : V ↦ X i ^ iDegree I i) '' Sᶜ)

/-- Definitional unfolding of `componentIdeal`. -/
lemma componentIdeal_def (I : Ideal (MvPolynomial V K)) (S : Set V) :
    componentIdeal I S =
      I.colon {monomial (maskedDegree I S) (1 : K)} ⊔
        Ideal.span ((fun i : V ↦ X i ^ iDegree I i) '' Sᶜ) := rfl

private lemma span_pow_compl_eq_span_monomial (I : Ideal (MvPolynomial V K)) (S : Set V) :
    Ideal.span ((fun i : V ↦ (X i : MvPolynomial V K) ^ iDegree I i) '' Sᶜ) =
      Ideal.span ((fun α : V →₀ ℕ ↦ monomial α (1 : K)) ''
        ((fun i : V ↦ Finsupp.single i (iDegree I i)) '' Sᶜ)) := by
  rw [Set.image_image]
  congr 1
  ext p
  simp [X_pow_eq_monomial]

/-- If `I` is a monomial ideal, then every `componentIdeal I S` is a monomial ideal. -/
theorem isMonomialIdeal_componentIdeal {I : Ideal (MvPolynomial V K)} (hI : IsMonomialIdeal I)
    (S : Set V) : IsMonomialIdeal (componentIdeal I S) := by
  rw [componentIdeal_def, span_pow_compl_eq_span_monomial]
  exact (hI.isMonomialIdeal_colon_singleton_monomial _).sup (isMonomialIdeal_span_monomial_image _)

/-- Monomial membership criterion for `componentIdeal I S` over `[Nontrivial K]`. -/
theorem monomial_mem_componentIdeal_iff [Nontrivial K] {I : Ideal (MvPolynomial V K)}
    (hI : IsMonomialIdeal I) {S : Set V} {β : V →₀ ℕ} :
    monomial β (1 : K) ∈ componentIdeal I S ↔
      monomial (β + maskedDegree I S) (1 : K) ∈ I ∨ ∃ i ∉ S, iDegree I i ≤ β i := by
  have hcol_mon : IsMonomialIdeal (I.colon {monomial (maskedDegree I S) (1 : K)}) :=
    hI.isMonomialIdeal_colon_singleton_monomial (maskedDegree I S)
  have hpow_mon : IsMonomialIdeal
      (Ideal.span ((fun i : V ↦ (X i : MvPolynomial V K) ^ iDegree I i) '' Sᶜ)) := by
    rw [span_pow_compl_eq_span_monomial]
    exact isMonomialIdeal_span_monomial_image _
  rw [componentIdeal_def, hcol_mon.monomial_mem_sup_iff hpow_mon, Submodule.mem_colon_singleton,
    smul_eq_mul, monomial_mul_monomial, one_mul, span_pow_compl_eq_span_monomial,
    mem_ideal_span_monomial_image, support_monomial_one (R := K)]
  simp only [Finset.mem_singleton, forall_eq, Set.mem_image, Set.mem_compl_iff,
    exists_exists_and_eq_and, Finsupp.single_le_iff]

end Definitions

/-! ### 2. Unit-ideal criterion, radicals, and primarity -/

section Dichotomy

variable {V K : Type*} [Finite V]

section NontrivialSemiring

variable [CommSemiring K]

/-- Characterization of when `componentIdeal I S` equals the unit ideal `⊤`. -/
theorem componentIdeal_eq_top_iff [Nontrivial K] {I : Ideal (MvPolynomial V K)}
    (hI : IsMonomialIdeal I) (S : Set V) :
    componentIdeal I S = ⊤ ↔
      (∃ α ∈ minimalMonomialExponents I, α ≤ maskedDegree I S) ∨
        ∃ i ∉ S, iDegree I i = 0 := by
  rw [Ideal.eq_top_iff_one, one_def, monomial_mem_componentIdeal_iff hI, zero_add]
  refine or_congr ⟨fun h ↦ exists_minimalMonomialExponents_le (mem_monomialUpperSet_iff.mpr h),
    fun ⟨α, hα, hle⟩ ↦ monomial_one_mem_of_le hle hα.prop⟩ ?_
  simp only [Finsupp.zero_apply, Nat.le_zero]

/-- If `componentIdeal I S ≠ ⊤`, then `componentIdeal I S ≤ coordVarIdeal K Sᶜ`. -/
theorem componentIdeal_le_coordVarIdeal_of_ne_top
    {I : Ideal (MvPolynomial V K)} (hI : IsMonomialIdeal I) {S : Set V}
    (hne : componentIdeal I S ≠ ⊤) :
    componentIdeal I S ≤ coordVarIdeal K Sᶜ := by
  rcases subsingleton_or_nontrivial K with _ | _
  · exact absurd (Subsingleton.elim _ _) hne
  rw [(isMonomialIdeal_componentIdeal hI S).eq_span_monomial, Ideal.span_le]
  rintro _ ⟨β, hβ, rfl⟩
  rw [SetLike.mem_coe, mem_coordVarIdeal_iff, support_monomial_one (R := K)]
  simp only [Finset.mem_singleton, forall_eq, Set.mem_compl_iff]
  rcases (monomial_mem_componentIdeal_iff hI).mp hβ with hmemI | ⟨i, hiS, hle⟩
  · by_contra! hzero
    obtain ⟨α, hα, hα_le⟩ :=
      exists_minimalMonomialExponents_le (mem_monomialUpperSet_iff.mpr hmemI)
    have hα_mask : α ≤ maskedDegree I S := fun i ↦ by
      by_cases hi : i ∈ S
      · rw [maskedDegree_apply_of_mem hi]
        exact le_iDegree_of_mem_minimalMonomialExponents hα i
      · have hbi : β i = 0 := hzero i hi
        have hmi : maskedDegree I S i = 0 := maskedDegree_apply_of_notMem hi
        have hi_le := hα_le i
        rw [Finsupp.add_apply, hbi, hmi] at hi_le
        exact hi_le.trans (Nat.le_of_eq hmi.symm)
    exact hne ((componentIdeal_eq_top_iff hI S).mpr (Or.inl ⟨α, hα, hα_mask⟩))
  · refine ⟨i, hiS, fun hβ0 ↦ hne ((componentIdeal_eq_top_iff hI S).mpr (Or.inr ⟨i, hiS, ?_⟩))⟩
    omega

end NontrivialSemiring

section ReducedRing

variable [CommRing K] [IsReduced K]

/-- Over `[CommRing K] [IsReduced K]`, every proper `componentIdeal I S` has radical
`coordVarIdeal K Sᶜ`. -/
theorem radical_componentIdeal_of_ne_top {I : Ideal (MvPolynomial V K)}
    (hI : IsMonomialIdeal I) {S : Set V} (hne : componentIdeal I S ≠ ⊤) :
    (componentIdeal I S).radical = coordVarIdeal K Sᶜ := by
  refine le_antisymm ?_ ?_
  · exact (Ideal.radical_mono (componentIdeal_le_coordVarIdeal_of_ne_top hI hne)).trans
      (isSquarefreeMonomialIdeal_coordVarIdeal K Sᶜ).isRadical.radical.le
  · rw [coordVarIdeal_def, Ideal.span_le]
    rintro _ ⟨i, hi, rfl⟩
    refine Ideal.mem_radical_iff.mpr ⟨iDegree I i, ?_⟩
    rw [componentIdeal_def]
    exact Ideal.mem_sup_right (Ideal.subset_span ⟨i, hi, rfl⟩)

end ReducedRing

private lemma coeff_filter_sum {σ R : Type*} [CommRing R] [DecidableEq σ] (f : MvPolynomial σ R)
    (T : Finset σ) (u m : σ →₀ ℕ) :
    (∑ d ∈ f.support with d.filter (· ∈ T) = u, monomial d (f.coeff d)).coeff m =
      if m.filter (· ∈ T) = u then f.coeff m else 0 := by
  rw [coeff_sum]
  split_ifs with hmu
  · by_cases hm : m ∈ f.support
    · rw [Finset.sum_eq_single m]
      · simp
      · intro d _ hdm
        rw [coeff_monomial, ite_eq_right hdm]
      · exact fun hnot ↦ False.elim (hnot (Finset.mem_filter.mpr ⟨hm, hmu⟩))
    · rw [notMem_support_iff.mp hm]
      refine Finset.sum_eq_zero fun d hd ↦ ?_
      rw [coeff_monomial]
      exact ite_eq_right fun heq : d = m ↦ hm (heq ▸ (Finset.mem_filter.mp hd).1)
  · refine Finset.sum_eq_zero fun d hd ↦ ?_
    rw [coeff_monomial]
    exact ite_eq_right fun heq : d = m ↦ hmu (heq ▸ (Finset.mem_filter.mp hd).2)

section Domain

variable [CommRing K] [IsDomain K]

private lemma monomial_filter_mem_componentIdeal_iff [DecidableEq V]
    {I : Ideal (MvPolynomial V K)} (hI : IsMonomialIdeal I)
    {S : Set V} {T : Finset V} (hT : ∀ i, i ∈ T ↔ i ∉ S) (β : V →₀ ℕ) :
    monomial β (1 : K) ∈ componentIdeal I S ↔
      monomial (β.filter (· ∈ T)) (1 : K) ∈ componentIdeal I S := by
  constructor
  · intro hmem
    rw [monomial_mem_componentIdeal_iff hI] at hmem ⊢
    rcases hmem with hmemI | ⟨i, hiS, hle⟩
    · left
      obtain ⟨α, hα, hα_le⟩ :=
        exists_minimalMonomialExponents_le (mem_monomialUpperSet_iff.mpr hmemI)
      refine monomial_one_mem_of_le (fun i ↦ ?_) hα.prop
      rw [Finsupp.add_apply]
      by_cases hiS : i ∈ S
      · rw [maskedDegree_apply_of_mem hiS]
        exact (le_iDegree_of_mem_minimalMonomialExponents hα i).trans (Nat.le_add_left _ _)
      · have hiT : i ∈ T := (hT i).mpr hiS
        rw [Finsupp.filter_apply_pos (· ∈ T) β hiT]
        exact hα_le i
    · right
      refine ⟨i, hiS, ?_⟩
      rwa [Finsupp.filter_apply_pos (· ∈ T) β ((hT i).mpr hiS)]
  · intro hmem
    refine monomial_one_mem_of_le (fun i ↦ ?_) hmem
    by_cases hiT : i ∈ T
    · rw [Finsupp.filter_apply_pos (· ∈ T) β hiT]
    · rw [Finsupp.filter_apply_neg (· ∈ T) β hiT]
      exact Nat.zero_le _

private lemma componentIdeal_mul_mem_contradiction {I : Ideal (MvPolynomial V K)}
    (hI : IsMonomialIdeal I) {S : Set V} {f g : MvPolynomial V K}
    (hfg : f * g ∈ componentIdeal I S) (hf : f ∉ componentIdeal I S)
    (hg : g ∉ coordVarIdeal K Sᶜ) : False := by
  classical
  let T : Finset V := (Set.toFinite Sᶜ).toFinset
  have hT : ∀ i, i ∈ T ↔ i ∉ S := fun i ↦ Set.Finite.mem_toFinset _
  let Q := componentIdeal I S
  have hQ_mon : IsMonomialIdeal Q := isMonomialIdeal_componentIdeal hI S
  let B : Finset (V →₀ ℕ) := {m ∈ f.support | monomial m (1 : K) ∉ Q}
  have hB_nonempty : B.Nonempty := by
    have hnot : ¬ ∀ m ∈ f.support, monomial m (1 : K) ∈ Q :=
      fun hall ↦ hf (hQ_mon.mem_iff.mpr hall)
    push Not at hnot
    obtain ⟨m, hm, hmQ⟩ := hnot
    exact ⟨m, Finset.mem_filter.mpr ⟨hm, hmQ⟩⟩
  let tDeg : (V →₀ ℕ) → ℕ := fun m ↦ ∑ i ∈ T, m i
  obtain ⟨m₀, hm₀B, hm₀_min⟩ := B.exists_min_image tDeg hB_nonempty
  let u₀ : V →₀ ℕ := m₀.filter (· ∈ T)
  have hu₀_notQ : monomial u₀ (1 : K) ∉ Q :=
    mt (monomial_filter_mem_componentIdeal_iff hI hT m₀).mpr (Finset.mem_filter.mp hm₀B).2
  let f₀ := ∑ m ∈ f.support with m.filter (· ∈ T) = u₀, monomial m (f.coeff m)
  let g₀ := ∑ n ∈ g.support with n.filter (· ∈ T) = 0, monomial n (g.coeff n)
  have hf₀_ne : f₀ ≠ 0 := fun h0 ↦ by
    have hc : f₀.coeff m₀ = 0 := congrArg (fun p : MvPolynomial V K ↦ p.coeff m₀) h0
    rw [coeff_filter_sum, ite_eq_left rfl] at hc
    exact mem_support_iff.mp (Finset.mem_filter.mp hm₀B).1 hc
  have hg₀_ne : g₀ ≠ 0 := by
    rw [mem_coordVarIdeal_iff] at hg
    push Not at hg
    obtain ⟨n₀, hn₀, hn₀_zero⟩ := hg
    have hn₀_filt : n₀.filter (· ∈ T) = 0 := Finsupp.ext fun i ↦ by
      by_cases hi : i ∈ T
      · rw [Finsupp.filter_apply_pos _ _ hi, Finsupp.zero_apply]
        exact hn₀_zero i ((hT i).mp hi)
      · rw [Finsupp.filter_apply_neg _ _ hi, Finsupp.zero_apply]
    intro h0
    have hc : g₀.coeff n₀ = 0 := congrArg (fun p : MvPolynomial V K ↦ p.coeff n₀) h0
    rw [coeff_filter_sum, ite_eq_left hn₀_filt] at hc
    exact mem_support_iff.mp hn₀ hc
  obtain ⟨c, hc_supp⟩ :=
    Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp (mul_ne_zero hf₀_ne hg₀_ne))
  have hc_filt : c.filter (· ∈ T) = u₀ := by
    obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := Finset.mem_add.mp (support_mul f₀ g₀ hc_supp)
    have hm₁_f : m₁.filter (· ∈ T) = u₀ := by
      by_contra hne
      have hc1 := mem_support_iff.mp hm₁
      rw [coeff_filter_sum, ite_eq_right hne] at hc1
      exact hc1 rfl
    have hm₂_f : m₂.filter (· ∈ T) = 0 := by
      by_contra hne
      have hc2 := mem_support_iff.mp hm₂
      rw [coeff_filter_sum, ite_eq_right hne] at hc2
      exact hc2 rfl
    ext i
    by_cases hi : i ∈ T
    · have h1 := congrArg (· i) hm₁_f
      have h2 := congrArg (· i) hm₂_f
      simp only [Finsupp.filter_apply_pos _ _ hi, Finsupp.add_apply, Finsupp.zero_apply] at h1 h2 ⊢
      omega
    · simp [Finsupp.filter_apply_neg _ _ hi, u₀]
  have hcoeff_eq : (f * g).coeff c = (f₀ * g₀).coeff c := by
    rw [coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun pq hpq ↦ ?_
    have hpq_eq : pq.1 + pq.2 = c := Finset.mem_antidiagonal.mp hpq
    by_cases hp0 : f.coeff pq.1 = 0
    · change f.coeff pq.1 * g.coeff pq.2 = f₀.coeff pq.1 * g₀.coeff pq.2
      rw [coeff_filter_sum, hp0, zero_mul]
      split_ifs <;> exact (zero_mul _).symm
    by_cases hq0 : g.coeff pq.2 = 0
    · change f.coeff pq.1 * g.coeff pq.2 = f₀.coeff pq.1 * g₀.coeff pq.2
      rw [coeff_filter_sum (f := g), hq0, mul_zero]
      split_ifs <;> exact (mul_zero _).symm
    have hp_supp : pq.1 ∈ f.support := mem_support_iff.mpr hp0
    have hp1_le_u₀ : pq.1.filter (· ∈ T) ≤ u₀ := fun i ↦ by
      by_cases hi : i ∈ T
      · rw [Finsupp.filter_apply_pos _ _ hi]
        have hsum : pq.1 i + pq.2 i = c i := congrArg (· i) hpq_eq
        have hci : c i = u₀ i := by
          have hc' := congrArg (· i) hc_filt
          rwa [Finsupp.filter_apply_pos _ _ hi] at hc'
        omega
      · rw [Finsupp.filter_apply_neg _ _ hi]
        exact Nat.zero_le _
    have hp_notQ : monomial pq.1 (1 : K) ∉ Q := fun hmem ↦
      hu₀_notQ (monomial_one_mem_of_le hp1_le_u₀
        ((monomial_filter_mem_componentIdeal_iff hI hT pq.1).mp hmem))
    have hp_B : pq.1 ∈ B := Finset.mem_filter.mpr ⟨hp_supp, hp_notQ⟩
    have hdeg_min : tDeg m₀ ≤ tDeg pq.1 := hm₀_min pq.1 hp_B
    have hdeg_sum : tDeg pq.1 + tDeg pq.2 = tDeg m₀ :=
      (Finset.sum_add_distrib.symm.trans (Finset.sum_congr rfl fun i _ ↦ congrArg (· i) hpq_eq))
        |>.trans ((Finset.sum_congr rfl fun i hi ↦ by
            have hc' := congrArg (· i) hc_filt
            rwa [Finsupp.filter_apply_pos _ _ hi] at hc').trans
          (Finset.sum_congr rfl fun i hi ↦ Finsupp.filter_apply_pos _ _ hi))
    have hzero : ∀ i ∈ T, pq.2 i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Nat.zero_le _).mp (by omega : tDeg pq.2 = 0)
    have hpq2_filt : pq.2.filter (· ∈ T) = 0 := Finsupp.ext fun i ↦ by
      by_cases hi : i ∈ T
      · rw [Finsupp.filter_apply_pos _ _ hi, Finsupp.zero_apply]
        exact hzero i hi
      · rw [Finsupp.filter_apply_neg _ _ hi, Finsupp.zero_apply]
    have hpq1_filt : pq.1.filter (· ∈ T) = u₀ := Finsupp.ext fun i ↦ by
      by_cases hi : i ∈ T
      · have hsum := congrArg (· i) hpq_eq
        have hc_i := congrArg (· i) hc_filt
        have hz := hzero i hi
        simp only [Finsupp.add_apply, Finsupp.filter_apply_pos _ _ hi] at hsum hc_i ⊢
        omega
      · simp [Finsupp.filter_apply_neg _ _ hi, u₀]
    change f.coeff pq.1 * g.coeff pq.2 = f₀.coeff pq.1 * g₀.coeff pq.2
    rw [coeff_filter_sum, coeff_filter_sum, ite_eq_left hpq1_filt, ite_eq_left hpq2_filt]
  have hc_memQ : monomial c (1 : K) ∈ Q :=
    hQ_mon.mem_iff.mp hfg c (mem_support_iff.mpr (hcoeff_eq ▸ mem_support_iff.mp hc_supp))
  exact hu₀_notQ (hc_filt ▸ (monomial_filter_mem_componentIdeal_iff hI hT c).mp hc_memQ)

/-- Over `[CommRing K] [IsDomain K]`, every proper `componentIdeal I S` is
`(coordVarIdeal K Sᶜ)`-primary. -/
theorem componentIdeal_isPPrimary_of_ne_top {I : Ideal (MvPolynomial V K)}
    (hI : IsMonomialIdeal I) {S : Set V} (hne : componentIdeal I S ≠ ⊤) :
    (componentIdeal I S).IsPPrimary (coordVarIdeal K Sᶜ) := by
  have hrad := radical_componentIdeal_of_ne_top hI hne
  refine ⟨Ideal.isPrimary_iff.mpr ⟨hne, fun {f g} hfg ↦ ?_⟩, hrad⟩
  rw [hrad, or_iff_not_imp_left]
  intro hf
  by_contra hg
  exact componentIdeal_mul_mem_contradiction hI hfg hf hg

/-- Over `[CommRing K] [IsDomain K]`, every `componentIdeal I S` of a monomial ideal `I` is
either primary or the unit ideal `⊤`. -/
theorem componentIdeal_isPrimary_or_eq_top {I : Ideal (MvPolynomial V K)}
    (hI : IsMonomialIdeal I) (S : Set V) :
    (componentIdeal I S).IsPrimary ∨ componentIdeal I S = ⊤ := by
  by_cases h : componentIdeal I S = ⊤
  · exact Or.inr h
  · exact Or.inl (componentIdeal_isPPrimary_of_ne_top hI h).isPrimary

end Domain

end Dichotomy

/-! ### 3. Main decomposition theorem and minimal primary decomposition -/

section MainTheorem

private lemma X_mem_coordVarIdeal_iff {V K : Type*} [CommSemiring K] [Nontrivial K]
    {S : Set V} {i : V} :
    (X i : MvPolynomial V K) ∈ coordVarIdeal K S ↔ i ∈ S := by
  classical
  rw [mem_coordVarIdeal_iff, ← pow_one (X i : MvPolynomial V K), X_pow_eq_monomial,
    support_monomial, ite_eq_right one_ne_zero]
  simp only [Finset.mem_singleton, forall_eq]
  refine ⟨fun ⟨j, hjS, hj⟩ ↦ ?_, fun hi ↦ ⟨i, hi, by simp⟩⟩
  by_cases hij : i = j
  · exact hij ▸ hjS
  · exact absurd (Finsupp.single_eq_of_ne (Ne.symm hij)) hj

private lemma coordVarIdeal_injective {V K : Type*} [CommSemiring K] [Nontrivial K] :
    Function.Injective (coordVarIdeal K : Set V → Ideal (MvPolynomial V K)) := by
  intro S T h
  ext i
  rw [← X_mem_coordVarIdeal_iff (K := K), ← X_mem_coordVarIdeal_iff (K := K), h]

/-- Over `[Fintype V] [Nonempty V] [CommSemiring K] [Nontrivial K]`, any nonzero monomial ideal `I`
equals the intersection of `componentIdeal I (S : Set V)` over all proper subsets `S ≠ univ`. -/
theorem iInf_componentIdeal_eq {V K : Type*} [Fintype V] [Nonempty V] [CommSemiring K]
    [Nontrivial K] {I : Ideal (MvPolynomial V K)} (hI : IsMonomialIdeal I) (hne : I ≠ ⊥) :
    I = ⨅ S : {S : Finset V // S ≠ Finset.univ}, componentIdeal I (S.1 : Set V) := by
  have hinf_mon : IsMonomialIdeal
      (⨅ S : {S : Finset V // S ≠ Finset.univ}, componentIdeal I (S.1 : Set V)) :=
    isMonomialIdeal_iInf fun S ↦ isMonomialIdeal_componentIdeal hI (S.1 : Set V)
  refine (hI.ext_iff hinf_mon).mpr fun c ↦ ⟨fun hc ↦ ?_, fun hc ↦ ?_⟩
  · rw [Ideal.mem_iInf]
    intro S
    rw [componentIdeal_def]
    exact Ideal.mem_sup_left (Submodule.mem_colon_singleton.mpr (I.mul_mem_right _ hc))
  · by_contra hc_notI
    classical
    let S : Finset V := Finset.univ.filter (fun i : V ↦ iDegree I i ≤ c i)
    have hS_ne_univ : S ≠ Finset.univ := by
      intro hSuniv
      obtain ⟨v₀⟩ := ‹Nonempty V›
      obtain ⟨α, hα, _⟩ := exists_mem_minimalMonomialExponents_iDegree_eq hI hne v₀
      have hα_le_c : α ≤ c := fun i ↦ by
        have hiS : i ∈ S := hSuniv ▸ Finset.mem_univ i
        have hic : iDegree I i ≤ c i := (Finset.mem_filter.mp hiS).2
        exact (le_iDegree_of_mem_minimalMonomialExponents hα i).trans hic
      exact hc_notI (monomial_one_mem_of_le hα_le_c hα.prop)
    have hmemS : monomial c (1 : K) ∈ componentIdeal I (S : Set V) :=
      Ideal.mem_iInf.mp hc ⟨S, hS_ne_univ⟩
    rcases (monomial_mem_componentIdeal_iff hI).mp hmemS with hmemI | ⟨i, hiS, hle⟩
    · obtain ⟨α, hα, hα_le⟩ :=
        exists_minimalMonomialExponents_le (mem_monomialUpperSet_iff.mpr hmemI)
      have hα_le_c : α ≤ c := fun i ↦ by
        by_cases hi : i ∈ S
        · exact (le_iDegree_of_mem_minimalMonomialExponents hα i).trans (Finset.mem_filter.mp hi).2
        · have hi' : i ∉ (S : Set V) := hi
          have hmi : maskedDegree I (S : Set V) i = 0 := maskedDegree_apply_of_notMem hi'
          have hi_le := hα_le i
          rw [Finsupp.add_apply, hmi, add_zero] at hi_le
          exact hi_le
      exact hc_notI (monomial_one_mem_of_le hα_le_c hα.prop)
    · exact hiS (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hle⟩))

/-- **Exponent-mask primary decomposition theorem.** Over `[Fintype V] [Nonempty V] [CommRing K]`
`[IsDomain K]`, every nonzero monomial ideal `I` equals the intersection of `componentIdeal I S`
over all proper subsets `S ≠ Finset.univ`, and each component is primary or `⊤`. -/
theorem eq_iInf_componentIdeal {V K : Type*} [Fintype V] [Nonempty V] [CommRing K] [IsDomain K]
    {I : Ideal (MvPolynomial V K)} (hI : IsMonomialIdeal I) (hne : I ≠ ⊥) :
    I = (⨅ S : {S : Finset V // S ≠ Finset.univ}, componentIdeal I (S.1 : Set V)) ∧
      ∀ S : {S : Finset V // S ≠ Finset.univ},
        (componentIdeal I (S.1 : Set V)).IsPrimary ∨
          componentIdeal I (S.1 : Set V) = ⊤ :=
  ⟨iInf_componentIdeal_eq hI hne, fun S ↦ componentIdeal_isPrimary_or_eq_top hI (S.1 : Set V)⟩

/-- Field specialization of `eq_iInf_componentIdeal`. -/
theorem eq_iInf_componentIdeal_field {V K : Type*} [Fintype V] [Nonempty V] [Field K]
    {I : Ideal (MvPolynomial V K)} (hI : IsMonomialIdeal I) (hne : I ≠ ⊥) :
    I = (⨅ S : {S : Finset V // S ≠ Finset.univ}, componentIdeal I (S.1 : Set V)) ∧
      ∀ S : {S : Finset V // S ≠ Finset.univ},
        (componentIdeal I (S.1 : Set V)).IsPrimary ∨
          componentIdeal I (S.1 : Set V) = ⊤ :=
  eq_iInf_componentIdeal hI hne

/-- Concrete polynomial-ring `K[x_1, ..., x_n]` (`0 < n`) specialization of
`eq_iInf_componentIdeal`. -/
theorem eq_iInf_componentIdeal_fin {n : ℕ} (hn : 0 < n) {K : Type*} [Field K]
    {I : Ideal (MvPolynomial (Fin n) K)} (hI : IsMonomialIdeal I) (hne : I ≠ ⊥) :
    I = (⨅ S : {S : Finset (Fin n) // S ≠ Finset.univ}, componentIdeal I (S.1 : Set (Fin n))) ∧
      ∀ S : {S : Finset (Fin n) // S ≠ Finset.univ},
        (componentIdeal I (S.1 : Set (Fin n))).IsPrimary ∨
          componentIdeal I (S.1 : Set (Fin n)) = ⊤ := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact eq_iInf_componentIdeal hI hne

/-- Finiteness of the set of proper component ideals `{componentIdeal I S | S ≠ Finset.univ}`. -/
theorem finite_properComponents {V K : Type*} [Fintype V] [CommSemiring K]
    (I : Ideal (MvPolynomial V K)) :
    {Q : Ideal (MvPolynomial V K) |
      Q ≠ ⊤ ∧ ∃ S : Finset V, S ≠ Finset.univ ∧ componentIdeal I (S : Set V) = Q}.Finite :=
  (Set.finite_range (fun S : Finset V ↦ componentIdeal I (S : Set V))).subset
    fun _ ⟨_, S, _, hS⟩ ↦ ⟨S, hS⟩

/-- Finite set of proper component ideals `componentIdeal I (S : Set V)` (`S ≠ Finset.univ`). -/
noncomputable def properComponentFinset {V K : Type*} [Fintype V] [CommSemiring K]
    (I : Ideal (MvPolynomial V K)) : Finset (Ideal (MvPolynomial V K)) :=
  (finite_properComponents I).toFinset

/-- Definitional unfolding of `properComponentFinset`. -/
lemma properComponentFinset_def {V K : Type*} [Fintype V] [CommSemiring K]
    (I : Ideal (MvPolynomial V K)) :
    properComponentFinset I = (finite_properComponents I).toFinset := rfl

/-- Membership characterization for `properComponentFinset I`. -/
@[simp, grind =]
lemma mem_properComponentFinset_iff {V K : Type*} [Fintype V] [CommSemiring K]
    {I Q : Ideal (MvPolynomial V K)} :
    Q ∈ properComponentFinset I ↔
      Q ≠ ⊤ ∧ ∃ S : Finset V, S ≠ Finset.univ ∧ componentIdeal I (S : Set V) = Q :=
  Set.Finite.mem_toFinset _

/-- Every ideal in `properComponentFinset I` lies in the image of proper subsets of `Finset.univ`
under `fun S ↦ componentIdeal I (S : Set V)`. -/
theorem properComponentFinset_subset_image {V K : Type*} [Fintype V] [CommSemiring K]
    [DecidableEq V] [DecidableEq (Ideal (MvPolynomial V K))] (I : Ideal (MvPolynomial V K)) :
    properComponentFinset I ⊆
      ((Finset.univ : Finset (Finset V)).filter (· ≠ Finset.univ)).image
        (fun S : Finset V ↦ componentIdeal I (S : Set V)) := by
  intro Q hQ
  obtain ⟨_, S, hS, rfl⟩ := mem_properComponentFinset_iff.mp hQ
  exact Finset.mem_image.mpr ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩, rfl⟩

/-- Every ideal in `properComponentFinset I` is primary over an integral domain `K`. -/
theorem isPrimary_of_mem_properComponentFinset {V K : Type*} [Fintype V] [CommRing K] [IsDomain K]
    {I Q : Ideal (MvPolynomial V K)} (hI : IsMonomialIdeal I)
    (hQ : Q ∈ properComponentFinset I) : Q.IsPrimary := by
  obtain ⟨hne, S, _, rfl⟩ := mem_properComponentFinset_iff.mp hQ
  exact (componentIdeal_isPPrimary_of_ne_top hI hne).isPrimary

/-- The proper component ideals in `properComponentFinset I` already have pairwise distinct
radicals over `[CommRing K] [IsReduced K]`. -/
theorem pairwise_ne_radical_properComponentFinset {V K : Type*} [Fintype V] [CommRing K]
    [IsReduced K] {I : Ideal (MvPolynomial V K)} (hI : IsMonomialIdeal I) :
    (properComponentFinset I : Set (Ideal (MvPolynomial V K))).Pairwise
      (Function.onFun (· ≠ ·) Ideal.radical) := by
  rcases subsingleton_or_nontrivial K with _ | _
  · intro Q₁ hQ₁
    obtain ⟨hne, _⟩ := mem_properComponentFinset_iff.mp (Finset.mem_coe.mp hQ₁)
    exact absurd (Subsingleton.elim _ _) hne
  intro Q₁ hQ₁ Q₂ hQ₂ hne hrad
  obtain ⟨hne₁, S₁, _, rfl⟩ := mem_properComponentFinset_iff.mp (Finset.mem_coe.mp hQ₁)
  obtain ⟨hne₂, S₂, _, rfl⟩ := mem_properComponentFinset_iff.mp (Finset.mem_coe.mp hQ₂)
  rw [radical_componentIdeal_of_ne_top hI hne₁,
    radical_componentIdeal_of_ne_top hI hne₂] at hrad
  have hcompl := coordVarIdeal_injective hrad
  have hS_eq : (S₁ : Set V) = (S₂ : Set V) := compl_injective hcompl
  exact hne (congrArg (componentIdeal I) hS_eq)

/-- Over `[Fintype V] [Nonempty V] [CommSemiring K] [Nontrivial K]`, the intersection of
`properComponentFinset I` equals `I` whenever `I` is a nonzero monomial ideal. -/
theorem inf_properComponentFinset {V K : Type*} [Fintype V] [Nonempty V] [CommSemiring K]
    [Nontrivial K] {I : Ideal (MvPolynomial V K)} (hI : IsMonomialIdeal I) (hne : I ≠ ⊥) :
    (properComponentFinset I).inf id = I := by
  conv_rhs => rw [iInf_componentIdeal_eq hI hne]
  refine le_antisymm ?_ ?_
  · refine le_iInf fun S ↦ ?_
    by_cases htop : componentIdeal I (S.1 : Set V) = ⊤
    · exact htop ▸ le_top
    · exact Finset.inf_le (mem_properComponentFinset_iff.mpr ⟨htop, S.1, S.2, rfl⟩)
  · refine Finset.le_inf fun Q hQ ↦ ?_
    obtain ⟨_, S, hS, rfl⟩ := mem_properComponentFinset_iff.mp hQ
    exact iInf_le (fun T : {S : Finset V // S ≠ Finset.univ} ↦ componentIdeal I (T.1 : Set V))
      ⟨S, hS⟩

/-- For a nonzero proper monomial ideal `I`, `properComponentFinset I` is nonempty, intersects to
`I` with all components primary, and contains a subset `t ⊆ properComponentFinset I` forming a
minimal primary decomposition of `I`. -/
theorem exists_subset_isMinimalPrimaryDecomposition_of_componentIdeal
    {V K : Type*} [Fintype V] [Nonempty V] [CommRing K] [IsDomain K]
    {I : Ideal (MvPolynomial V K)} (hI : IsMonomialIdeal I)
    (hne_bot : I ≠ ⊥) (hne_top : I ≠ ⊤) :
    (properComponentFinset I).Nonempty ∧
      (properComponentFinset I).inf id = I ∧
      (∀ ⦃Q⦄, Q ∈ properComponentFinset I → Q.IsPrimary) ∧
      ∃ t ⊆ properComponentFinset I, t.Nonempty ∧ I.IsMinimalPrimaryDecomposition t := by
  have hinf : (properComponentFinset I).inf id = I := inf_properComponentFinset hI hne_bot
  have hne_s : (properComponentFinset I).Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr fun hemp ↦ hne_top (by simpa [hemp] using hinf.symm)
  have hprim : ∀ ⦃Q⦄, Q ∈ properComponentFinset I → Q.IsPrimary :=
    fun _ hQ ↦ isPrimary_of_mem_properComponentFinset hI hQ
  obtain ⟨t, hts, ht_inf, ht_min⟩ := Submodule.decomposition_erase_inf hinf
  have hne_t : t.Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr fun hemp ↦ hne_top (by simpa [hemp] using ht_inf.symm)
  have ht_decomp : I.IsMinimalPrimaryDecomposition t :=
    Ideal.isMinimalPrimaryDecomposition_iff_ideal.mpr
      ⟨ht_inf, fun _ hQ ↦ hprim (hts hQ),
        (pairwise_ne_radical_properComponentFinset hI).mono hts, ht_min⟩
  exact ⟨hne_s, hinf, hprim, t, hts, hne_t, ht_decomp⟩

/-- Not all proper-subset components can equal `⊤` when `I ≠ ⊥` and `I ≠ ⊤` (the parenthetical
remark at the end of the proof of `\label{thm-exponent}`). -/
theorem exists_componentIdeal_ne_top {V K : Type*} [Fintype V] [Nonempty V] [CommRing K]
    [IsDomain K] {I : Ideal (MvPolynomial V K)} (hI : IsMonomialIdeal I)
    (hne_bot : I ≠ ⊥) (hne_top : I ≠ ⊤) :
    ∃ S : {S : Finset V // S ≠ Finset.univ},
      componentIdeal I (S.1 : Set V) ≠ ⊤ ∧ (componentIdeal I (S.1 : Set V)).IsPrimary := by
  obtain ⟨hne_s, _, _, _⟩ :=
    exists_subset_isMinimalPrimaryDecomposition_of_componentIdeal hI hne_bot hne_top
  obtain ⟨Q, hQ⟩ := hne_s
  obtain ⟨hQ_ne, S, hS, rfl⟩ := mem_properComponentFinset_iff.mp hQ
  exact ⟨⟨S, hS⟩, hQ_ne, (componentIdeal_isPPrimary_of_ne_top hI hQ_ne).isPrimary⟩

/-- Every associated prime of a nonzero proper monomial ideal `I` over `[CommRing K] [IsDomain K]`
has the form `coordVarIdeal K (S : Set V)ᶜ` for some proper subset `S ≠ Finset.univ` with
`componentIdeal I (S : Set V) ≠ ⊤`. -/
theorem associatedPrimes_subset_coordVarIdeal_compl {V K : Type*} [Fintype V] [Nonempty V]
    [CommRing K] [IsDomain K] {I : Ideal (MvPolynomial V K)} (hI : IsMonomialIdeal I)
    (hne_bot : I ≠ ⊥) (hne_top : I ≠ ⊤) {P : Ideal (MvPolynomial V K)}
    (hP : P ∈ I.associatedPrimes) :
    ∃ S : Finset V, S ≠ Finset.univ ∧ componentIdeal I (S : Set V) ≠ ⊤ ∧
      P = coordVarIdeal K (S : Set V)ᶜ := by
  obtain ⟨_, _, _, t, hts, _, ht⟩ :=
    exists_subset_isMinimalPrimaryDecomposition_of_componentIdeal hI hne_bot hne_top
  rw [← Ideal.image_radical_eq_associatedPrimes_ideal ht] at hP
  obtain ⟨Q, hQt, rfl⟩ := hP
  obtain ⟨hQ_ne, S, hS, rfl⟩ := mem_properComponentFinset_iff.mp (hts hQt)
  exact ⟨S, hS, hQ_ne, radical_componentIdeal_of_ne_top hI hQ_ne⟩

end MainTheorem

/-! ### 4. Concrete non-vacuity witness in `ℚ[X_0, X_1, X_2]` -/

section Witness

private noncomputable def witnessExp₁ : Fin 3 →₀ ℕ := Finsupp.single 0 2 + Finsupp.single 1 1

private noncomputable def witnessExp₂ : Fin 3 →₀ ℕ := Finsupp.single 1 2 + Finsupp.single 2 1

/-- The monomial ideal `(X 0 ^ 2 * X 1, X 1 ^ 2 * X 2)` in `ℚ[X_0, X_1, X_2]`. -/
noncomputable def witnessIdeal_fin3_rat : Ideal (MvPolynomial (Fin 3) ℚ) :=
  Ideal.span {X 0 ^ 2 * X 1, X 1 ^ 2 * X 2}

/-- Definitional unfolding of `witnessIdeal_fin3_rat`. -/
lemma witnessIdeal_fin3_rat_def :
    witnessIdeal_fin3_rat =
      Ideal.span ({X (0 : Fin 3) ^ 2 * X 1, X 1 ^ 2 * X 2} : Set (MvPolynomial (Fin 3) ℚ)) := rfl

private lemma witnessIdeal_eq_span_monomial :
    witnessIdeal_fin3_rat =
      Ideal.span ((fun α : Fin 3 →₀ ℕ ↦ monomial α (1 : ℚ)) '' {witnessExp₁, witnessExp₂}) := by
  have h1 : (X (0 : Fin 3) : MvPolynomial (Fin 3) ℚ) ^ 2 * X 1 = monomial witnessExp₁ 1 := by
    rw [← pow_one (X (1 : Fin 3)), X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial,
      mul_one, witnessExp₁]
  have h2 : (X (1 : Fin 3) : MvPolynomial (Fin 3) ℚ) ^ 2 * X 2 = monomial witnessExp₂ 1 := by
    rw [← pow_one (X (2 : Fin 3)), X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial,
      mul_one, witnessExp₂]
  rw [witnessIdeal_fin3_rat, h1, h2, Set.image_pair]

private lemma isMonomialIdeal_witnessIdeal : IsMonomialIdeal witnessIdeal_fin3_rat :=
  witnessIdeal_eq_span_monomial ▸ isMonomialIdeal_span_monomial_image _

private lemma minimalMonomialExponents_witnessIdeal :
    minimalMonomialExponents witnessIdeal_fin3_rat = {witnessExp₁, witnessExp₂} := by
  refine (isMonomialIdeal_witnessIdeal.eq_minimalMonomialExponents_iff.mpr
    ⟨?_, witnessIdeal_eq_span_monomial⟩).symm
  intro α hα β hβ hne hle
  rcases hα with rfl | rfl <;> rcases hβ with rfl | rfl
  · exact hne rfl
  · have h0 := hle 0; simp [witnessExp₁, witnessExp₂] at h0
  · have h2 := hle 2; simp [witnessExp₁, witnessExp₂] at h2
  · exact hne rfl

private lemma minimalMonomialFinset_witnessIdeal :
    minimalMonomialFinset witnessIdeal_fin3_rat = {witnessExp₁, witnessExp₂} := by
  ext α; rw [mem_minimalMonomialFinset_iff, minimalMonomialExponents_witnessIdeal]; simp

private lemma iDegree_witnessIdeal (i : Fin 3) :
    iDegree witnessIdeal_fin3_rat i = ![2, 2, 1] i := by
  rw [iDegree_def, minimalMonomialFinset_witnessIdeal, Finset.sup_insert, Finset.sup_singleton]
  fin_cases i <;> simp [witnessExp₁, witnessExp₂]

/-- Non-vacuity and separation witness on `(X 0 ^ 2 * X 1, X 1 ^ 2 * X 2)` in `ℚ[X_0, X_1, X_2]`:
`componentIdeal` produces both unit ideals (`S = {0, 1}`) and proper `(X 1)`-primary components
(`S = {0, 2}` equal to `Ideal.span {X 1}`), and `properComponentFinset` reduces to a nonempty
minimal primary decomposition. -/
theorem witnessIdeal_fin3_rat_isMinimalPrimaryDecomposition :
    IsMonomialIdeal witnessIdeal_fin3_rat ∧
      witnessIdeal_fin3_rat ≠ ⊥ ∧
      witnessIdeal_fin3_rat ≠ ⊤ ∧
      componentIdeal witnessIdeal_fin3_rat ({0, 1} : Set (Fin 3)) = ⊤ ∧
      componentIdeal witnessIdeal_fin3_rat ({0, 2} : Set (Fin 3)) = Ideal.span {X 1} ∧
      (Ideal.span {(X (1 : Fin 3) : MvPolynomial (Fin 3) ℚ)}).IsPPrimary
        (coordVarIdeal ℚ ({1} : Set (Fin 3))) ∧
      ∃ t ⊆ properComponentFinset witnessIdeal_fin3_rat,
        t.Nonempty ∧ witnessIdeal_fin3_rat.IsMinimalPrimaryDecomposition t := by
  have hne_bot : witnessIdeal_fin3_rat ≠ ⊥ := fun hbot ↦ by
    have hm : witnessExp₁ ∈ monomialUpperSet witnessIdeal_fin3_rat :=
      (mem_minimalMonomialExponents_iff.mp
        (minimalMonomialExponents_witnessIdeal ▸ Set.mem_insert _ _)).prop
    rw [hbot, monomialUpperSet_bot] at hm; exact UpperSet.notMem_top hm
  have hne_top : witnessIdeal_fin3_rat ≠ ⊤ := fun htop ↦ by
    have h0 : (0 : Fin 3 →₀ ℕ) ∈ monomialUpperSet witnessIdeal_fin3_rat :=
      mem_monomialUpperSet_iff.mpr (htop ▸ Submodule.mem_top)
    obtain ⟨α, hα, hle⟩ := exists_minimalMonomialExponents_le h0
    rw [minimalMonomialExponents_witnessIdeal] at hα
    rcases hα with rfl | rfl
    · have h1 := hle 1; simp [witnessExp₁] at h1
    · have h2 := hle 2; simp [witnessExp₂] at h2
  have htop01 : componentIdeal witnessIdeal_fin3_rat ({0, 1} : Set (Fin 3)) = ⊤ := by
    rw [componentIdeal_eq_top_iff (I := witnessIdeal_fin3_rat) isMonomialIdeal_witnessIdeal]
    refine Or.inl ⟨witnessExp₁, minimalMonomialExponents_witnessIdeal ▸ Set.mem_insert _ _,
      fun i ↦ ?_⟩
    fin_cases i <;> [rw [maskedDegree_apply_of_mem (by simp), iDegree_witnessIdeal];
      rw [maskedDegree_apply_of_mem (by simp), iDegree_witnessIdeal];
      rw [maskedDegree_apply_of_notMem (by simp)]] <;> simp [witnessExp₁]
  have hcomp02 :
      componentIdeal witnessIdeal_fin3_rat ({0, 2} : Set (Fin 3)) = Ideal.span {X 1} := by
    have hspan_eq : Ideal.span {(X (1 : Fin 3) : MvPolynomial (Fin 3) ℚ)} =
        Ideal.span ((fun α : Fin 3 →₀ ℕ ↦ monomial α (1 : ℚ)) '' {Finsupp.single 1 1}) := by
      rw [Set.image_singleton, ← pow_one (X (1 : Fin 3) : MvPolynomial (Fin 3) ℚ),
        X_pow_eq_monomial]
    refine ((isMonomialIdeal_componentIdeal (I := witnessIdeal_fin3_rat)
      isMonomialIdeal_witnessIdeal _).ext_iff
      (hspan_eq ▸ isMonomialIdeal_span_monomial_image _)).mpr fun β ↦ ?_
    rw [monomial_mem_componentIdeal_iff (I := witnessIdeal_fin3_rat) isMonomialIdeal_witnessIdeal,
      hspan_eq, mem_ideal_span_monomial_image, support_monomial_one (R := ℚ)]
    simp only [Finset.mem_singleton, forall_eq, Set.mem_singleton_iff, exists_eq_left,
      Finsupp.single_le_iff]
    constructor
    · rintro (hmemI | ⟨i, hi, hle⟩)
      · rw [witnessIdeal_eq_span_monomial, mem_ideal_span_monomial_image,
          support_monomial_one (R := ℚ)] at hmemI
        obtain ⟨α, hα, hα_le⟩ := hmemI _ (Finset.mem_singleton_self _)
        rcases hα with rfl | rfl <;>
          (have h1 := hα_le 1; rw [Finsupp.add_apply, maskedDegree_apply_of_notMem (by simp)] at h1
           simp [witnessExp₁, witnessExp₂] at h1; omega)
      · fin_cases i <;> [simp at hi; (rw [iDegree_witnessIdeal] at hle; simp at hle; omega);
          simp at hi]
    · intro hβ1
      have hmem₁ : monomial witnessExp₁ (1 : ℚ) ∈ witnessIdeal_fin3_rat := by
        rw [witnessIdeal_eq_span_monomial]
        exact Ideal.subset_span ⟨witnessExp₁, Set.mem_insert _ _, rfl⟩
      refine Or.inl (monomial_one_mem_of_le (fun i ↦ ?_) hmem₁)
      fin_cases i
      · rw [Finsupp.add_apply, maskedDegree_apply_of_mem (by simp), iDegree_witnessIdeal]
        simp [witnessExp₁]
      · rw [Finsupp.add_apply, maskedDegree_apply_of_notMem (by simp)]
        simpa [witnessExp₁] using hβ1
      · rw [Finsupp.add_apply, maskedDegree_apply_of_mem (by simp), iDegree_witnessIdeal]
        simp [witnessExp₁]
  have hprim02 :
      (Ideal.span {(X (1 : Fin 3) : MvPolynomial (Fin 3) ℚ)}).IsPPrimary
        (coordVarIdeal ℚ ({1} : Set (Fin 3))) := by
    have hne02 : componentIdeal witnessIdeal_fin3_rat ({0, 2} : Set (Fin 3)) ≠ ⊤ := by
      rw [hcomp02]
      intro htop
      rw [Ideal.eq_top_iff_one, one_def, ← pow_one (X (1 : Fin 3) : MvPolynomial (Fin 3) ℚ),
        X_pow_eq_monomial, ← Set.image_singleton (f := fun α : Fin 3 →₀ ℕ ↦ monomial α (1 : ℚ)),
        mem_ideal_span_monomial_image, support_monomial_one (R := ℚ)] at htop
      obtain ⟨_, rfl, hle⟩ := htop _ (Finset.mem_singleton_self _)
      have h1 := hle 1; simp at h1
    have hcompl02 : ({0, 2} : Set (Fin 3))ᶜ = ({1} : Set (Fin 3)) := by ext i; fin_cases i <;> simp
    rw [← hcomp02, ← hcompl02]
    exact componentIdeal_isPPrimary_of_ne_top isMonomialIdeal_witnessIdeal hne02
  obtain ⟨_, _, _, t, hts, hne_t, ht⟩ :=
    exists_subset_isMinimalPrimaryDecomposition_of_componentIdeal
      isMonomialIdeal_witnessIdeal hne_bot hne_top
  exact ⟨isMonomialIdeal_witnessIdeal, hne_bot, hne_top, htop01, hcomp02, hprim02,
    t, hts, hne_t, ht⟩

end Witness

end Papers.arxiv_2609_25409

end
