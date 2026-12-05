module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jae Oh Woo, "Rényi stability of $B_h$ sets:
   a two-order phase diagram and sharp deletion principles", arXiv:2609.23922,
   https://arxiv.org/abs/2609.23922. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_23922.RemovalPrinciple
public import Papers.arxiv_2609_23922.BlockDeficits

import Mathlib.Data.Finset.Sym

/-!
# Moments of the Representation Function and Additive Energy Identities

Formalization of finite representation-moment quantities $r_h(z)$, $E^{(\alpha)}_h(A)$,
$\mathcal{E}^{(\alpha)}_h(n)$, $E_h(A)$, $\mathcal{E}_2(n) = 2n^2 - n$,
$\mathcal{R}^{[1]}_{\alpha,h}(A) = |\mathcal{E}^{(\alpha)}_h(n) - E^{(\alpha)}_h(A)|$, the
$g$-split representation ambiguity $\mathcal{C}_{h,g}(A)$, and Propositions `prop:alphaenergy` and
`prop:energy` of Jae Oh Woo (*"Rényi stability of $B_h$ sets: a two-order
phase diagram and sharp deletion principles"*, `arXiv:2609.23922`).

## Main declarations

* `Papers.arxiv_2609_23922.orderedRepCount`, `Papers.arxiv_2609_23922.repMoment`,
  `Papers.arxiv_2609_23922.multisetMultiplicityMoment`,
  `Papers.arxiv_2609_23922.additiveEnergy`, `Papers.arxiv_2609_23922.splitRepAmbiguity`,
  `Papers.arxiv_2609_23922.splitMomentDeficit_one_eq`.
* `Papers.arxiv_2609_23922.toReal_renyiEntropy_sumLaw_uniformFinsetPMF`,
  `Papers.arxiv_2609_23922.toReal_renyiEntropy_multisetLaw_uniformFinsetPMF`,
  `Papers.arxiv_2609_23922.listSidonDeficit_one_uniformFinsetPMF`,
  `Papers.arxiv_2609_23922.repMoment_le_multisetMultiplicityMoment_of_lt_one`,
  `Papers.arxiv_2609_23922.multisetMultiplicityMoment_le_repMoment_of_one_lt`:
  entropy identities and $B_h$ equality characterization (`prop:alphaenergy`).
* `Papers.arxiv_2609_23922.toReal_renyiEntropy_two_sumLaw_uniformFinsetPMF`,
  `Papers.arxiv_2609_23922.toReal_renyiEntropy_two_multisetLaw_uniformFinsetPMF`,
  `Papers.arxiv_2609_23922.listSidonDeficit_one_two_uniformFinsetPMF`,
  `Papers.arxiv_2609_23922.multisetMultiplicityMoment_two_le_additiveEnergy`:
  order-2 additive-energy identities (`prop:energy`).

## Source correspondence

* `\label{sec:energy}`,
  and `\label{eq:ambiguity}` of `arXiv:2609.23922`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2609_23922

/-! ### Ordered Representation Counts, Moments, and Additive Energy -/

section RepresentationMoments

/-- The ordered $h$-representation count
$r_h(z) = \#\{(a_1, \dots, a_h) \in A^h : \sum_i a_i = z\}$ on a finite subset `A : Finset G`. -/
noncomputable def orderedRepCount (h : ℕ) {G : Type*} [AddCommMonoid G] (A : Finset G)
    (z : G) : ℕ :=
  Nat.card { a : Fin h → G // (∀ i, a i ∈ A) ∧ (∑ i, a i) = z }

/-- Definitional unfolding of `orderedRepCount`. -/
theorem orderedRepCount_def (h : ℕ) {G : Type*} [AddCommMonoid G] (A : Finset G) (z : G) :
    orderedRepCount h A z = Nat.card { a : Fin h → G // (∀ i, a i ∈ A) ∧ (∑ i, a i) = z } := by
  rfl

private lemma tupleFiber_card_eq_tupleMultiplicity {G : Type*} [DecidableEq G] {h : ℕ}
    (A : Finset G) (u : Sym G h) (hu : u ∈ A.sym h) :
    ((Fintype.piFinset fun _ : Fin h ↦ A).filter fun a ↦ tupleToSym h a = u).card =
      tupleMultiplicity u := by
  let T := (Fintype.piFinset fun _ : Fin h ↦ A).filter fun a ↦ tupleToSym h a = u
  let e : ↥T ≃ { a : Fin h → G // tupleToSym h a = u } :=
    ⟨fun a ↦ ⟨a.1, (Finset.mem_filter.mp a.2).2⟩,
     fun a ↦ ⟨a.1, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ by
       have hi : a.1 i ∈ tupleToSym h a.1 := (mem_tupleToSym_iff a.1 (a.1 i)).mpr ⟨i, rfl⟩
       rw [a.2] at hi
       exact Finset.mem_sym_iff.mp hu (a.1 i) hi, a.2⟩⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [tupleMultiplicity_def, ← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

private lemma sum_tupleMultiplicity_sym {G : Type*} [DecidableEq G] (h : ℕ) (A : Finset G) :
    ∑ u ∈ A.sym h, tupleMultiplicity u = A.card ^ h := by
  let T := Fintype.piFinset fun _ : Fin h ↦ A
  have hT_card : T.card = A.card ^ h := by
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hmaps : ∀ a ∈ T, tupleToSym h a ∈ A.sym h := fun a ha ↦
    Finset.mem_sym_iff.mpr fun x hx ↦ by
      obtain ⟨i, rfl⟩ := (mem_tupleToSym_iff a x).mp hx
      exact Fintype.mem_piFinset.mp ha i
  rw [← hT_card, Finset.card_eq_sum_card_fiberwise hmaps]
  exact Finset.sum_congr rfl fun u hu ↦ (tupleFiber_card_eq_tupleMultiplicity A u hu).symm

/-- Explicit `Finset.filter` cardinality formula for `orderedRepCount`. -/
theorem orderedRepCount_eq_card_filter {G : Type*} [AddCommMonoid G] [DecidableEq G]
    (h : ℕ) (A : Finset G) (z : G) :
    orderedRepCount h A z =
      ((Fintype.piFinset fun _ : Fin h ↦ A).filter fun a ↦ (∑ i, a i) = z).card := by
  let S := (Fintype.piFinset fun _ : Fin h ↦ A).filter fun a ↦ (∑ i, a i) = z
  let e : { a : Fin h → G // (∀ i, a i ∈ A) ∧ (∑ i, a i) = z } ≃ ↥S :=
    ⟨fun a ↦ ⟨a.1, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr a.2.1, a.2.2⟩⟩,
     fun a ↦ ⟨a.1, Fintype.mem_piFinset.mp (Finset.mem_filter.mp a.2).1,
       (Finset.mem_filter.mp a.2).2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [orderedRepCount_def, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- Fibrewise decomposition $r_h(z) = \sum_{u \in \mathcal{U}_h(A),\, s(u) = z} \nu_u$. -/
theorem orderedRepCount_eq_sum_tupleMultiplicity {G : Type*} [AddCommMonoid G] [DecidableEq G]
    (h : ℕ) (A : Finset G) (z : G) :
    orderedRepCount h A z = ∑ u ∈ A.sym h with symSum h u = z, tupleMultiplicity u := by
  rw [orderedRepCount_eq_card_filter]
  let T := (Fintype.piFinset fun _ : Fin h ↦ A).filter fun a ↦ (∑ i, a i) = z
  let U := (A.sym h).filter fun u ↦ symSum h u = z
  have hmaps : ∀ a ∈ T, tupleToSym h a ∈ U := fun a ha ↦ by
    obtain ⟨haA, haz⟩ := Finset.mem_filter.mp ha
    refine Finset.mem_filter.mpr ⟨Finset.mem_sym_iff.mpr fun x hx ↦ ?_, ?_⟩
    · obtain ⟨i, rfl⟩ := (mem_tupleToSym_iff a x).mp hx; exact Fintype.mem_piFinset.mp haA i
    · rw [symSum_tupleToSym]; exact haz
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have huA : u ∈ A.sym h := (Finset.mem_filter.mp hu).1
  have huz : symSum h u = z := (Finset.mem_filter.mp hu).2
  have hfilt : T.filter (fun a ↦ tupleToSym h a = u) =
      (Fintype.piFinset fun _ : Fin h ↦ A).filter fun a ↦ tupleToSym h a = u := by
    ext a; simp only [T, Finset.mem_filter]
    refine ⟨fun ⟨⟨ha, _⟩, hua⟩ ↦ ⟨ha, hua⟩, fun ⟨ha, hua⟩ ↦ ⟨⟨ha, ?_⟩, hua⟩⟩
    rw [← symSum_tupleToSym, hua, huz]
  rw [hfilt, tupleFiber_card_eq_tupleMultiplicity A u huA]

/-- Vanishing of `orderedRepCount h A z` outside the sumset `(A.sym h).image (symSum h)`. -/
theorem orderedRepCount_eq_zero_of_notMem_image {G : Type*} [AddCommMonoid G] [DecidableEq G]
    (h : ℕ) (A : Finset G) {z : G} (hz : z ∉ (A.sym h).image (symSum h)) :
    orderedRepCount h A z = 0 := by
  rw [orderedRepCount_eq_sum_tupleMultiplicity]
  exact Finset.sum_eq_zero fun u hu ↦ False.elim (hz (Finset.mem_image.mpr
    ⟨u, (Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hu).2⟩))

/-- Total sum of ordered $h$-representation counts equals $|A|^h$. -/
theorem sum_orderedRepCount {G : Type*} [AddCommMonoid G] [DecidableEq G] (h : ℕ)
    (A : Finset G) :
    ∑ z ∈ (A.sym h).image (symSum h), orderedRepCount h A z = A.card ^ h := by
  have hcongr : ∑ z ∈ (A.sym h).image (symSum h), orderedRepCount h A z =
      ∑ z ∈ (A.sym h).image (symSum h),
        ∑ u ∈ A.sym h with symSum h u = z, tupleMultiplicity u :=
    Finset.sum_congr rfl fun z _ ↦ orderedRepCount_eq_sum_tupleMultiplicity h A z
  rw [hcongr, Finset.sum_fiberwise_of_maps_to (fun u hu ↦ Finset.mem_image_of_mem (symSum h) hu),
    sum_tupleMultiplicity_sym]

/-- Pointwise mass formula $q_z = r_h(z) / |A|^h$ for the sum law of the uniform distribution
on a nonempty finite set `A`. -/
theorem sumLaw_uniformFinsetPMF_apply {G : Type*} [AddCommMonoid G] (h : ℕ)
    (A : Finset G) (hA : A.Nonempty) (z : G) :
    sumLaw (uniformFinsetPMF A hA) h z =
      (orderedRepCount h A z : ℝ≥0∞) / (A.card : ℝ≥0∞) ^ h := by
  classical
  let X := uniformFinsetPMF A hA
  let T := (Fintype.piFinset fun _ : Fin h ↦ A).filter fun a ↦ (∑ i, a i) = z
  have hT_card : T.card = orderedRepCount h A z := (orderedRepCount_eq_card_filter h A z).symm
  rw [sumLaw_eq_map_iidTuplePMF, PMF.map_apply]
  have hrew : (∑' a : Fin h → G, if z = ∑ i, a i then iidTuplePMF X h a else 0) =
      ∑ a ∈ T, ((A.card : ℝ≥0∞) ^ h)⁻¹ := by
    refine (tsum_eq_sum (s := T) fun a ha ↦ ?_).trans (Finset.sum_congr rfl fun a ha ↦ ?_)
    · by_cases haz : z = ∑ i, a i
      · rw [ite_eq_left haz]
        have hnot : ¬ ∀ i, a i ∈ A := fun hall ↦ ha (Finset.mem_filter.mpr
          ⟨Fintype.mem_piFinset.mpr hall, haz.symm⟩)
        push Not at hnot; obtain ⟨i₀, hi₀⟩ := hnot
        rw [iidTuplePMF_apply]
        exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by
          simp [X, uniformFinsetPMF_apply, Set.indicator_of_notMem (Finset.mem_coe.not.mpr hi₀)])
      · exact ite_eq_right haz
    · obtain ⟨haA, haz⟩ := Finset.mem_filter.mp ha
      rw [ite_eq_left haz.symm, iidTuplePMF_apply]
      have hprod : (∏ i : Fin h, X (a i)) = ∏ _i : Fin h, (A.card : ℝ≥0∞)⁻¹ :=
        Finset.prod_congr rfl fun i _ ↦ by
          simp [X, uniformFinsetPMF_apply, Set.indicator_of_mem
            (Finset.mem_coe.mpr (Fintype.mem_piFinset.mp haA i))]
      rw [hprod, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.inv_pow]
  rw [hrew, Finset.sum_const, nsmul_eq_mul, hT_card, div_eq_mul_inv]

/-- Pointwise mass formula $w_u = \nu_u / |A|^h$ for the multiset law of the uniform distribution
on a nonempty finite set `A`. -/
theorem multisetLaw_uniformFinsetPMF_apply {G : Type*} [DecidableEq G] (h : ℕ)
    (A : Finset G) (hA : A.Nonempty) (u : Sym G h) :
    multisetLaw (uniformFinsetPMF A hA) h u =
      if u ∈ A.sym h then (tupleMultiplicity u : ℝ≥0∞) / (A.card : ℝ≥0∞) ^ h else 0 := by
  let X := uniformFinsetPMF A hA
  rw [multisetLaw_apply]; by_cases hu : u ∈ A.sym h
  · rw [ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hu)]
    have hmap : (u : Multiset G).map X = Multiset.replicate h (A.card : ℝ≥0∞)⁻¹ := by
      have hconst : ∀ a ∈ (u : Multiset G), X a = (A.card : ℝ≥0∞)⁻¹ := fun a ha ↦ by
        rw [uniformFinsetPMF_apply, Set.indicator_of_mem]
        exact Finset.mem_coe.mpr (Finset.mem_sym_iff.mp hu a (Sym.mem_coe.mp ha))
      rw [Multiset.map_congr rfl hconst, Multiset.map_const', Sym.card_coe]
    rw [hmap, Multiset.prod_replicate, ← ENNReal.inv_pow, div_eq_mul_inv]
  · rw [ite_eq_right_iff.mpr fun hm ↦ False.elim (hu hm)]
    have hnot : ¬ ∀ a ∈ u, a ∈ A := fun hall ↦ hu (Finset.mem_sym_iff.mpr hall)
    push Not at hnot; obtain ⟨a, hau, haA⟩ := hnot
    have hprod0 : ((u : Multiset G).map X).prod = 0 :=
      Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨a, Sym.mem_coe.mpr hau, by
        rw [uniformFinsetPMF_apply, Set.indicator_of_notMem (Finset.mem_coe.not.mpr haA)]⟩)
    rw [hprod0, mul_zero]

/-- The $\alpha$-th ordered-representation moment
$E^{(\alpha)}_h(A) = \sum_z r_h(z)^\alpha$ of a finite subset `A : Finset G`. -/
noncomputable def repMoment (α : ℝ) (h : ℕ) {G : Type*} [AddCommMonoid G] (A : Finset G) : ℝ := by
  classical
  exact ∑ z ∈ (A.sym h).image (symSum h), (orderedRepCount h A z : ℝ) ^ α

/-- Definitional unfolding of `repMoment`. -/
theorem repMoment_def {G : Type*} [AddCommMonoid G] [DecidableEq G] (α : ℝ) (h : ℕ)
    (A : Finset G) :
    repMoment α h A = ∑ z ∈ (A.sym h).image (symSum h), (orderedRepCount h A z : ℝ) ^ α := by
  unfold repMoment
  obtain rfl : ‹DecidableEq G› = Classical.decEq G := Subsingleton.elim _ _; rfl

theorem repMoment_nonneg {G : Type*} [AddCommMonoid G] (α : ℝ) (h : ℕ) (A : Finset G) :
    0 ≤ repMoment α h A := by
  classical
  rw [repMoment_def]
  exact Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) α

/-- Infinite-sum representation of `repMoment α h A` for `0 < α`. -/
theorem repMoment_eq_tsum {G : Type*} [AddCommMonoid G] {α : ℝ} (hα : 0 < α) (h : ℕ)
    (A : Finset G) :
    repMoment α h A = ∑' z : G, (orderedRepCount h A z : ℝ) ^ α := by
  classical
  rw [repMoment_def]
  refine (tsum_eq_sum fun z hz ↦ ?_).symm
  rw [orderedRepCount_eq_zero_of_notMem_image h A hz, Nat.cast_zero, Real.zero_rpow hα.ne']

/-- Strict positivity of `repMoment α h A` when `A` is nonempty. -/
theorem repMoment_pos {G : Type*} [AddCommMonoid G] (α : ℝ) (h : ℕ) {A : Finset G}
    (hA : A.Nonempty) : 0 < repMoment α h A := by
  classical
  obtain ⟨a₀, ha₀⟩ := hA
  let u₀ : Sym G h := Sym.replicate h a₀
  have hu₀ : u₀ ∈ A.sym h := Finset.mem_sym_iff.mpr fun _ hx ↦ (Sym.mem_replicate.mp hx).2 ▸ ha₀
  have hrep_pos : 0 < orderedRepCount h A (symSum h u₀) := by
    rw [orderedRepCount_eq_sum_tupleMultiplicity]
    exact lt_of_lt_of_le (tupleMultiplicity_pos u₀) (Finset.single_le_sum (f := tupleMultiplicity)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_filter.mpr ⟨hu₀, rfl⟩))
  rw [repMoment_def]
  exact (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hrep_pos) α).trans_le (Finset.single_le_sum
    (fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) α) (Finset.mem_image_of_mem (symSum h) hu₀))

/-- Rényi moment identity $M_\alpha(S_h) = E^{(\alpha)}_h(A) / |A|^{h\alpha}$ for `A.Nonempty`
and `0 < α`. -/
theorem realRenyiMoment_sumLaw_uniformFinsetPMF {G : Type*} [AddCommMonoid G] {α : ℝ}
    (hα : 0 < α) (h : ℕ) {A : Finset G} (hA : A.Nonempty) :
    realRenyiMoment α (sumLaw (uniformFinsetPMF A hA) h) =
      repMoment α h A / (A.card : ℝ) ^ ((h : ℝ) * α) := by
  have hn_pos : (0 : ℝ) < A.card := Nat.cast_pos.mpr hA.card_pos
  have hpow_n : ((A.card : ℝ) ^ h) ^ α = (A.card : ℝ) ^ ((h : ℝ) * α) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
  rw [realRenyiMoment_eq_tsum_toReal_rpow _ hα, repMoment_eq_tsum hα, div_eq_mul_inv,
    ← tsum_mul_right]
  refine tsum_congr fun z ↦ ?_
  rw [sumLaw_uniformFinsetPMF_apply h A hA z, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_pow, ENNReal.toReal_natCast,
    Real.div_rpow (Nat.cast_nonneg _) (pow_nonneg hn_pos.le h), hpow_n, div_eq_mul_inv]

/-- The $\alpha$-th multiset-multiplicity moment
$\mathcal{E}^{(\alpha)}_h(n) = \sum_{u \in \mathcal{U}_h(A)} \nu_u^\alpha$
of a finite set `A : Finset G`, depending only on $|A|$ and $h$. -/
noncomputable def multisetMultiplicityMoment (α : ℝ) (h : ℕ) {G : Type*} (A : Finset G) : ℝ := by
  classical
  exact ∑ u ∈ A.sym h, (tupleMultiplicity u : ℝ) ^ α

/-- Definitional unfolding of `multisetMultiplicityMoment`. -/
theorem multisetMultiplicityMoment_def {G : Type*} [DecidableEq G] (α : ℝ) (h : ℕ)
    (A : Finset G) :
    multisetMultiplicityMoment α h A = ∑ u ∈ A.sym h, (tupleMultiplicity u : ℝ) ^ α := by
  unfold multisetMultiplicityMoment
  obtain rfl : ‹DecidableEq G› = Classical.decEq G := Subsingleton.elim _ _; rfl

theorem multisetMultiplicityMoment_nonneg {G : Type*} (α : ℝ) (h : ℕ) (A : Finset G) :
    0 ≤ multisetMultiplicityMoment α h A := by
  classical
  rw [multisetMultiplicityMoment_def]
  exact Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) α

/-- Strict positivity of `multisetMultiplicityMoment α h A` when `A` is nonempty. -/
theorem multisetMultiplicityMoment_pos {G : Type*} (α : ℝ) (h : ℕ) {A : Finset G}
    (hA : A.Nonempty) : 0 < multisetMultiplicityMoment α h A := by
  classical
  obtain ⟨a₀, ha₀⟩ := hA
  have hu₀ : Sym.replicate h a₀ ∈ A.sym h :=
    Finset.mem_sym_iff.mpr fun _ hx ↦ (Sym.mem_replicate.mp hx).2 ▸ ha₀
  rw [multisetMultiplicityMoment_def]
  exact (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (tupleMultiplicity_pos _)) α).trans_le
    (Finset.single_le_sum (fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) α) hu₀)

private lemma multisetMultiplicityMoment_empty {G : Type*} (α : ℝ) (h : ℕ) :
    multisetMultiplicityMoment α h (∅ : Finset G) = if h = 0 then 1 else 0 := by
  classical
  rw [multisetMultiplicityMoment_def]
  rcases eq_or_ne h 0 with rfl | hh0
  · have hsym : (∅ : Finset G).sym 0 = {Sym.nil} := by
      ext u; rw [Finset.mem_sym_iff, Finset.mem_singleton]
      exact ⟨fun _ ↦ Sym.eq_nil_of_card_zero u, fun hu x hx ↦ by subst hu; simp at hx⟩
    have : Unique { a : Fin 0 → G // tupleToSym 0 a = Sym.nil } :=
      ⟨⟨⟨Fin.elim0, Sym.eq_nil_of_card_zero _⟩⟩, fun a ↦ Subtype.ext (funext fun i ↦ Fin.elim0 i)⟩
    have hm : tupleMultiplicity (Sym.nil : Sym G 0) = 1 := by
      rw [tupleMultiplicity_def]; exact Nat.card_unique
    rw [hsym, Finset.sum_singleton, hm, Nat.cast_one, Real.one_rpow, ite_eq_left rfl]
  · have hsym : (∅ : Finset G).sym h = ∅ := by
      ext u; simp only [Finset.mem_sym_iff, Finset.notMem_empty]
      obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.mp (by rw [u.2]; omega)
      exact ⟨fun hall ↦ hall x (Sym.mem_coe.mp hx), False.elim⟩
    rw [hsym, Finset.sum_empty, ite_eq_right hh0]

/-- Size invariance of `multisetMultiplicityMoment α h A`: it depends only on `A.card` and `h`. -/
theorem multisetMultiplicityMoment_eq_of_card_eq {G₁ G₂ : Type*} (α : ℝ) (h : ℕ)
    {A : Finset G₁} {B : Finset G₂} (hcard : A.card = B.card) :
    multisetMultiplicityMoment α h A = multisetMultiplicityMoment α h B := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | hA
  · have hB0 : B = ∅ := Finset.card_eq_zero.mp (by simpa using hcard.symm)
    subst hB0; rw [multisetMultiplicityMoment_empty, multisetMultiplicityMoment_empty]
  · obtain ⟨b₀, hb₀⟩ := Finset.card_pos.mp (hcard ▸ hA.card_pos)
    let e : ↥A ≃ ↥B := Fintype.equivOfCardEq (by simpa using hcard)
    let f : G₁ → G₂ := fun x ↦ if hx : x ∈ A then (e ⟨x, hx⟩).1 else b₀
    have hf_mem : ∀ x ∈ A, f x ∈ B := fun x hx ↦ by
      dsimp only [f]; rw [dite_eq_left hx]; exact (e ⟨x, hx⟩).2
    have hf_inj : Set.InjOn f (A : Set G₁) := fun x hx y hy hxy ↦ by
      dsimp only [f] at hxy
      rw [dite_eq_left (Finset.mem_coe.mp hx), dite_eq_left (Finset.mem_coe.mp hy)] at hxy
      exact congrArg Subtype.val (e.injective (Subtype.ext hxy))
    have himg : (A.sym h).image (Sym.map f) = B.sym h := by
      ext v; simp only [Finset.mem_image, Finset.mem_sym_iff]
      refine ⟨?_, fun hv ↦ ?_⟩
      · rintro ⟨u, hu, rfl⟩ b hb
        obtain ⟨a, ha, rfl⟩ := Sym.mem_map.mp hb; exact hf_mem a (hu a ha)
      · obtain ⟨⟨b, hb_eq⟩, _⟩ :=
          (Nat.card_pos_iff (α := { b : Fin h → G₂ // tupleToSym h b = v })).mp
            (tupleMultiplicity_pos v)
        let a : Fin h → G₁ := fun i ↦
          (e.symm ⟨b i, hv (b i) (by rw [← hb_eq, mem_tupleToSym_iff]; exact ⟨i, rfl⟩)⟩).1
        refine ⟨tupleToSym h a, fun x hx ↦ ?_, ?_⟩
        · obtain ⟨i, rfl⟩ := (mem_tupleToSym_iff a x).mp hx; exact (e.symm _).2
        · apply Sym.ext; rw [Sym.coe_map, tupleToSym_coe, Multiset.map_coe, List.map_ofFn]
          have hfa : f ∘ a = b := funext fun i ↦ by
            dsimp only [Function.comp_apply, f, a]
            split_ifs with hmem
            · exact congrArg Subtype.val (e.apply_symm_apply _)
            · exact False.elim (hmem (e.symm _).2)
          rw [hfa, ← tupleToSym_coe, hb_eq]
    have hsym_inj : Set.InjOn (Sym.map f : Sym G₁ h → Sym G₂ h) (A.sym h : Set (Sym G₁ h)) :=
      fun u₁ hu₁ u₂ hu₂ ↦ sym_map_injOn hf_inj
        (fun a ha ↦ Finset.mem_sym_iff.mp hu₁ a ha) (fun a ha ↦ Finset.mem_sym_iff.mp hu₂ a ha)
    rw [multisetMultiplicityMoment_def, multisetMultiplicityMoment_def, ← himg,
      Finset.sum_image hsym_inj]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [tupleMultiplicity_map_of_injOn fun x hx y hy ↦
      hf_inj (Finset.mem_sym_iff.mp hu x hx) (Finset.mem_sym_iff.mp hu y hy)]

/-- Rényi moment identity $M_\alpha(U_h) = \mathcal{E}^{(\alpha)}_h(n) / |A|^{h\alpha}$ for
`A.Nonempty` and `0 < α`. -/
theorem realRenyiMoment_multisetLaw_uniformFinsetPMF {G : Type*} {α : ℝ} (hα : 0 < α) (h : ℕ)
    {A : Finset G} (hA : A.Nonempty) :
    realRenyiMoment α (multisetLaw (uniformFinsetPMF A hA) h) =
      multisetMultiplicityMoment α h A / (A.card : ℝ) ^ ((h : ℝ) * α) := by
  classical
  let X := uniformFinsetPMF A hA
  have hn_pos : (0 : ℝ) < A.card := Nat.cast_pos.mpr hA.card_pos
  have hpow_n : ((A.card : ℝ) ^ h) ^ α = (A.card : ℝ) ^ ((h : ℝ) * α) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
  have hmom_eq : renyiMoment α (multisetLaw X h) = ∑ u ∈ A.sym h, multisetLaw X h u ^ α := by
    rw [renyiMoment_def]; refine tsum_eq_sum fun u hu ↦ ?_
    rw [multisetLaw_uniformFinsetPMF_apply h A hA u,
      ite_eq_right_iff.mpr fun hm ↦ False.elim (hu hm), ENNReal.zero_rpow_of_pos hα]
  rw [realRenyiMoment_def, hmom_eq, multisetMultiplicityMoment_def,
    ENNReal.toReal_sum fun u _ ↦ ENNReal.rpow_ne_top_of_nonneg hα.le
      ((multisetLaw X h).apply_ne_top u), Finset.sum_div]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  rw [← ENNReal.toReal_rpow, multisetLaw_uniformFinsetPMF_apply h A hA u,
    ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hu), ENNReal.toReal_div,
    ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_natCast,
    Real.div_rpow (Nat.cast_nonneg _) (pow_nonneg hn_pos.le h), hpow_n]

/-- Exact closed form $\mathcal{E}_2(n) = 2n^2 - n$ for the second multiset-multiplicity
moment at $h = 2$. -/
theorem multisetMultiplicityMoment_two_eq {G : Type*} (A : Finset G) :
    multisetMultiplicityMoment 2 2 A = 2 * (A.card : ℝ) ^ 2 - A.card := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | hA
  · rw [multisetMultiplicityMoment_empty]; simp
  · let p := uniformFinsetPMF A hA
    have hn_pos : (0 : ℝ) < A.card := Nat.cast_pos.mpr hA.card_pos
    have hP2_ne_top : powerSum 2 p ≠ ⊤ :=
      ((powerSum_le_one_of_one_le p (by norm_num)).trans_lt ENNReal.one_lt_top).ne
    have hrealPower (r : ℝ) (hr : 0 < r) :
        realPowerSum r p = (A.card : ℝ) * ((A.card : ℝ)⁻¹) ^ r := by
      have hps : powerSum r p = ∑ a ∈ A, ((A.card : ℝ≥0∞)⁻¹) ^ r := by
        rw [powerSum_def]
        refine (tsum_eq_sum fun a ha ↦ ?_).trans (Finset.sum_congr rfl fun a ha ↦ ?_)
        · simp [p, uniformFinsetPMF_apply, Set.indicator_of_notMem (Finset.mem_coe.not.mpr ha),
            ENNReal.zero_rpow_of_pos hr]
        · simp [p, uniformFinsetPMF_apply, Set.indicator_of_mem (Finset.mem_coe.mpr ha)]
      rw [realPowerSum_def, hps, Finset.sum_const, nsmul_eq_mul, ENNReal.toReal_mul,
        ENNReal.toReal_natCast, ← ENNReal.toReal_rpow, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    have hP2 : realPowerSum 2 p = (A.card : ℝ)⁻¹ := by
      rw [hrealPower 2 two_pos, Real.rpow_two, inv_pow]; field_simp [hn_pos.ne']
    have hP4 : realPowerSum (2 * 2) p = ((A.card : ℝ) ^ 3)⁻¹ := by
      rw [hrealPower (2 * 2) (by norm_num), show (2 : ℝ) * 2 = ((4 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, inv_pow]; field_simp [hn_pos.ne']
    have htwo := realRenyiMoment_multisetLaw_two_eq p (by norm_num : (0 : ℝ) < 2) hP2_ne_top
    rw [realRenyiMoment_multisetLaw_uniformFinsetPMF (by norm_num : (0 : ℝ) < 2) 2 hA,
      hP2, hP4, show ((2 : ℕ) : ℝ) * 2 = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      show (2 : ℝ) ^ ((2 : ℝ) - 1) = 2 by norm_num] at htwo
    have hmul := congrArg (· * (A.card : ℝ) ^ 4) htwo
    rw [div_mul_cancel₀ _ (pow_ne_zero 4 hn_pos.ne')] at hmul
    rw [hmul]; field_simp [hn_pos.ne']; ring

/-- The $h$-fold additive energy $E_h(A)$ of a finite subset `A : Finset G`, counting pairs of
ordered $h$-tuples $(a, b) \in A^h \times A^h$ with $\sum_i a_i = \sum_i b_i$. -/
noncomputable def additiveEnergy (h : ℕ) {G : Type*} [AddCommMonoid G] (A : Finset G) : ℕ :=
  Nat.card { p : (Fin h → G) × (Fin h → G) //
    (∀ i, p.1 i ∈ A) ∧ (∀ i, p.2 i ∈ A) ∧ (∑ i, p.1 i) = ∑ i, p.2 i }

/-- Definitional unfolding of `additiveEnergy`. -/
theorem additiveEnergy_def (h : ℕ) {G : Type*} [AddCommMonoid G] (A : Finset G) :
    additiveEnergy h A = Nat.card { p : (Fin h → G) × (Fin h → G) //
      (∀ i, p.1 i ∈ A) ∧ (∀ i, p.2 i ∈ A) ∧ (∑ i, p.1 i) = ∑ i, p.2 i } := by rfl

/-- Second-moment identity $E_h(A) = \sum_z r_h(z)^2$. -/
theorem additiveEnergy_eq_sum_sq {G : Type*} [AddCommMonoid G] [DecidableEq G]
    (h : ℕ) (A : Finset G) :
    additiveEnergy h A = ∑ z ∈ (A.sym h).image (symSum h), orderedRepCount h A z ^ 2 := by
  let T := Fintype.piFinset fun _ : Fin h ↦ A
  let P := (T ×ˢ T).filter fun p ↦ (∑ i, p.1 i) = ∑ i, p.2 i
  let e : { p : (Fin h → G) × (Fin h → G) //
      (∀ i, p.1 i ∈ A) ∧ (∀ i, p.2 i ∈ A) ∧ (∑ i, p.1 i) = ∑ i, p.2 i } ≃ ↥P :=
    ⟨fun p ↦ ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Fintype.mem_piFinset.mpr p.2.1, Fintype.mem_piFinset.mpr p.2.2.1⟩, p.2.2.2⟩⟩,
     fun p ↦ ⟨p.1,
       Fintype.mem_piFinset.mp (Finset.mem_product.mp (Finset.mem_filter.mp p.2).1).1,
       Fintype.mem_piFinset.mp (Finset.mem_product.mp (Finset.mem_filter.mp p.2).1).2,
       (Finset.mem_filter.mp p.2).2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [additiveEnergy_def, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  have hmaps : ∀ p ∈ P, (∑ i, p.1 i) ∈ (A.sym h).image (symSum h) := fun p hp ↦ by
    have hp1 : p.1 ∈ T := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
    refine Finset.mem_image.mpr ⟨tupleToSym h p.1, Finset.mem_sym_iff.mpr fun x hx ↦ ?_,
      symSum_tupleToSym h p.1⟩
    obtain ⟨i, rfl⟩ := (mem_tupleToSym_iff p.1 x).mp hx; exact Fintype.mem_piFinset.mp hp1 i
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  have hfib : P.filter (fun p ↦ (∑ i, p.1 i) = z) =
      (T.filter fun a ↦ (∑ i, a i) = z) ×ˢ (T.filter fun b ↦ (∑ i, b i) = z) := by
    ext ⟨a, b⟩; simp only [P, Finset.mem_filter, Finset.mem_product]
    exact ⟨fun ⟨⟨⟨ha, hb⟩, hab⟩, haz⟩ ↦ ⟨⟨ha, haz⟩, hb, hab.symm.trans haz⟩,
      fun ⟨⟨ha, haz⟩, hb, hbz⟩ ↦ ⟨⟨⟨ha, hb⟩, haz.trans hbz.symm⟩, haz⟩⟩
  rw [hfib, Finset.card_product, ← orderedRepCount_eq_card_filter, sq]

/-- Real identity `(additiveEnergy h A : ℝ) = repMoment 2 h A`. -/
theorem additiveEnergy_cast_eq_repMoment {G : Type*} [AddCommMonoid G] (h : ℕ) (A : Finset G) :
    (additiveEnergy h A : ℝ) = repMoment 2 h A := by
  classical
  rw [additiveEnergy_eq_sum_sq, repMoment_def, Nat.cast_sum]
  exact Finset.sum_congr rfl fun z _ ↦ by rw [Nat.cast_pow, Real.rpow_two]

end RepresentationMoments

/-! ### Unsplit Moment Deficit and $g$-Split Representation Ambiguity -/

section UnsplitDeficitAndAmbiguity

/-- Specialization $\mathcal{R}^{[1]}_{\alpha,h}(A) = |\mathcal{E}^{(\alpha)}_h(n) -
E^{(\alpha)}_h(A)|$ of the $g$-split moment deficit at $g = 1$. -/
theorem splitMomentDeficit_one_eq {G : Type*} [AddCommMonoid G] (α : ℝ) (h : ℕ) (A : Finset G) :
    splitMomentDeficit 1 α h A = |multisetMultiplicityMoment α h A - repMoment α h A| := by
  classical
  rw [splitMomentDeficit_def, multisetMultiplicityMoment_def, repMoment_def]
  have hterm : ∀ χ : Sym G h → Fin 1,
      (∑ zc ∈ (A.sym h).image (fun u ↦ (symSum h u, χ u)),
        (∑ u ∈ A.sym h with symSum h u = zc.1 ∧ χ u = zc.2,
          (tupleMultiplicity u : ℝ)) ^ α) =
        ∑ z ∈ (A.sym h).image (symSum h), (orderedRepCount h A z : ℝ) ^ α := by
    intro χ
    have himg : (A.sym h).image (fun u ↦ (symSum h u, χ u)) =
        ((A.sym h).image (symSum h)).image (fun z ↦ (z, (0 : Fin 1))) := by
      rw [Finset.image_image]
      exact Finset.image_congr fun u _ ↦ Prod.ext rfl (Subsingleton.elim (χ u) 0)
    rw [himg, Finset.sum_image fun z₁ _ z₂ _ hz ↦ (Prod.mk.inj hz).1]
    refine Finset.sum_congr rfl fun z _ ↦ congrArg (· ^ α) ?_
    have hfilt : ((A.sym h).filter fun u ↦ symSum h u = z ∧ χ u = 0) =
        (A.sym h).filter fun u ↦ symSum h u = z := by
      ext u; simp [Subsingleton.elim (χ u) 0]
    rw [hfilt, ← Nat.cast_sum, orderedRepCount_eq_sum_tupleMultiplicity]
  have hset : { r : ℝ | ∃ χ : Sym G h → Fin 1,
      r = |(∑ u ∈ A.sym h, (tupleMultiplicity u : ℝ) ^ α) -
        ∑ zc ∈ (A.sym h).image (fun u ↦ (symSum h u, χ u)),
          (∑ u ∈ A.sym h with symSum h u = zc.1 ∧ χ u = zc.2,
            (tupleMultiplicity u : ℝ)) ^ α| } =
      {|(∑ u ∈ A.sym h, (tupleMultiplicity u : ℝ) ^ α) -
        ∑ z ∈ (A.sym h).image (symSum h), (orderedRepCount h A z : ℝ) ^ α|} := by
    ext r; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun ⟨χ, hr⟩ ↦ hr.trans (by rw [hterm χ]), fun hr ↦ ⟨fun _ ↦ 0, hr.trans (by rw [hterm])⟩⟩
  rw [hset, csInf_singleton]

/-- The $g$-split representation ambiguity
$\mathcal{C}_{h,g}(A) = \Lambda^{[g]}_h(A) / |A|^h$ of a finite subset `A : Finset G`. -/
noncomputable def splitRepAmbiguity (h g : ℕ) {G : Type*} [AddCommMonoid G] (A : Finset G) : ℝ :=
  splitShannonDeficit g h A / (A.card : ℝ) ^ h

/-- Definitional unfolding of `splitRepAmbiguity`. -/
theorem splitRepAmbiguity_def (h g : ℕ) {G : Type*} [AddCommMonoid G] (A : Finset G) :
    splitRepAmbiguity h g A = splitShannonDeficit g h A / (A.card : ℝ) ^ h := by rfl

theorem splitRepAmbiguity_nonneg (h g : ℕ) {G : Type*} [AddCommMonoid G] (A : Finset G) :
    0 ≤ splitRepAmbiguity h g A := by
  rw [splitRepAmbiguity_def]
  exact div_nonneg (splitShannonDeficit_nonneg g h A) (pow_nonneg (Nat.cast_nonneg _) h)

/-- Vanishing characterization: for `1 ≤ g`, $\mathcal{C}_{h,g}(A) = 0$ if and only if $A$ is
an additive $B_h[g]$ set. -/
theorem splitRepAmbiguity_eq_zero_iff {h g : ℕ} (hg : 1 ≤ g) {G : Type*} [AddCommMonoid G]
    (A : Finset G) :
    splitRepAmbiguity h g A = 0 ↔ Set.IsAddSidonOfOrder (A : Set G) h g := by
  rw [splitRepAmbiguity_def]
  rcases A.eq_empty_or_nonempty with rfl | hA
  · rcases eq_or_ne h 0 with rfl | hh0
    · simp [splitShannonDeficit_eq_zero_iff hg 0 (∅ : Finset G)]
    · simp only [Finset.card_empty, Nat.cast_zero, zero_pow hh0, div_zero, Finset.coe_empty,
        true_iff]
      exact Set.isAddSidonOfOrder_empty (Nat.pos_of_ne_zero hh0)
  · have hpow : ((A.card : ℝ) ^ h) ≠ 0 := (pow_pos (Nat.cast_pos.mpr hA.card_pos) h).ne'
    rw [div_eq_zero_iff, or_iff_left hpow, splitShannonDeficit_eq_zero_iff hg h A]

/-- Identification $\mathcal{C}_{h,g}(A) = \Delta^{[g]}_{1,h}(\mathrm{Unif}(A))$ for nonempty
`A`. -/
theorem splitRepAmbiguity_eq_listSidonDeficit (h g : ℕ) {G : Type*} [AddCommMonoid G]
    (A : Finset G) (hA : A.Nonempty) :
    splitRepAmbiguity h g A = listSidonDeficit g 1 h (uniformFinsetPMF A hA) := by
  rw [splitRepAmbiguity_def, listSidonDeficit_one_uniformFinsetPMF_eq]

/-- Unsplit logarithmic ambiguity formula
$\mathcal{C}_{h,1}(A) = \frac{1}{|A|^h} \sum_{u \in \mathcal{U}_h(A)} \nu_u
\log(r_h(s(u)) / \nu_u)$. -/
theorem splitRepAmbiguity_one_eq {G : Type*} [AddCommMonoid G] [DecidableEq G]
    (h : ℕ) (A : Finset G) :
    splitRepAmbiguity h 1 A =
      (1 / (A.card : ℝ) ^ h) * ∑ u ∈ A.sym h, (tupleMultiplicity u : ℝ) *
        Real.log ((orderedRepCount h A (symSum h u) : ℝ) / tupleMultiplicity u) := by
  rw [splitRepAmbiguity_def, splitShannonDeficit_def]
  have hterm : ∀ χ : Sym G h → Fin 1,
      (∑ u ∈ A.sym h, (tupleMultiplicity u : ℝ) *
        Real.log ((∑ u' ∈ A.sym h with symSum h u' = symSum h u ∧ χ u' = χ u,
          (tupleMultiplicity u' : ℝ)) / (tupleMultiplicity u : ℝ))) =
        ∑ u ∈ A.sym h, (tupleMultiplicity u : ℝ) *
          Real.log ((orderedRepCount h A (symSum h u) : ℝ) / tupleMultiplicity u) := by
    intro χ; refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hfilt : ((A.sym h).filter fun u' ↦ symSum h u' = symSum h u ∧ χ u' = χ u) =
        (A.sym h).filter fun u' ↦ symSum h u' = symSum h u := by
      ext u'; simp [Subsingleton.elim (χ u') (χ u)]
    rw [hfilt, ← Nat.cast_sum, ← orderedRepCount_eq_sum_tupleMultiplicity]
  have hset : { r : ℝ | ∃ χ : Sym G h → Fin 1,
      r = ∑ u ∈ A.sym h, (tupleMultiplicity u : ℝ) *
        Real.log ((∑ u' ∈ A.sym h with symSum h u' = symSum h u ∧ χ u' = χ u,
          (tupleMultiplicity u' : ℝ)) / (tupleMultiplicity u : ℝ)) } =
      {∑ u ∈ A.sym h, (tupleMultiplicity u : ℝ) *
        Real.log ((orderedRepCount h A (symSum h u) : ℝ) / tupleMultiplicity u)} := by
    ext r; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun ⟨χ, hr⟩ ↦ hr.trans (hterm χ), fun hr ↦ ⟨fun _ ↦ 0, hr.trans (hterm _).symm⟩⟩
  rw [hset, csInf_singleton, div_eq_mul_inv, mul_comm, one_div]

end UnsplitDeficitAndAmbiguity

/-! ### Representation-Moment and Additive-Energy Entropy Identities -/

section AlphaAndSecondOrderIdentities

/-- Finiteness of the $\alpha$-th Rényi moment of `multisetLaw (uniformFinsetPMF A hA) h`
for `0 < α`. -/
theorem renyiMoment_multisetLaw_uniformFinsetPMF_ne_top {G : Type*} {α : ℝ} (hα : 0 < α)
    (h : ℕ) {A : Finset G} (hA : A.Nonempty) :
    renyiMoment α (multisetLaw (uniformFinsetPMF A hA) h) ≠ ⊤ := by
  classical
  let X := uniformFinsetPMF A hA
  rw [renyiMoment_def]
  have hfin : (∑' u : Sym G h, multisetLaw X h u ^ α) = ∑ u ∈ A.sym h, multisetLaw X h u ^ α :=
    tsum_eq_sum fun u hu ↦ by
      rw [multisetLaw_uniformFinsetPMF_apply h A hA u,
        ite_eq_right_iff.mpr fun hm ↦ False.elim (hu hm), ENNReal.zero_rpow_of_pos hα]
  rw [hfin]
  exact ENNReal.sum_ne_top.mpr fun u _ ↦
    ENNReal.rpow_ne_top_of_nonneg hα.le ((multisetLaw X h).apply_ne_top u)

/-- Finiteness of the $\alpha$-th Rényi moment of `sumLaw (uniformFinsetPMF A hA) h`
for `0 < α`. -/
theorem renyiMoment_sumLaw_uniformFinsetPMF_ne_top {G : Type*} [AddCommMonoid G] {α : ℝ}
    (hα : 0 < α) (h : ℕ) {A : Finset G} (hA : A.Nonempty) :
    renyiMoment α (sumLaw (uniformFinsetPMF A hA) h) ≠ ⊤ := by
  classical
  let S := sumLaw (uniformFinsetPMF A hA) h
  rw [renyiMoment_def]
  have hfin : (∑' z : G, S z ^ α) = ∑ z ∈ (A.sym h).image (symSum h), S z ^ α :=
    tsum_eq_sum fun z hz ↦ by
      rw [sumLaw_uniformFinsetPMF_apply h A hA z, orderedRepCount_eq_zero_of_notMem_image h A hz,
        Nat.cast_zero, ENNReal.zero_div, ENNReal.zero_rpow_of_pos hα]
  rw [hfin]
  exact ENNReal.sum_ne_top.mpr fun z _ ↦
    ENNReal.rpow_ne_top_of_nonneg hα.le (S.apply_ne_top z)

private lemma log_eq_zero_iff_of_pos {x : ℝ} (hx : 0 < x) : Real.log x = 0 ↔ x = 1 :=
  ⟨fun h ↦ ((Real.log_eq_zero.mp h).resolve_left hx.ne').resolve_right (by linarith),
    fun h ↦ h ▸ Real.log_one⟩

/-- Proposition `prop:alphaenergy` (sum-law entropy):
$H_\alpha(S_h) = \bigl(h \alpha \log n - \log E^{(\alpha)}_h(A)\bigr) / (\alpha - 1)$
for $\alpha > 0$, $\alpha \ne 1$. -/
theorem toReal_renyiEntropy_sumLaw_uniformFinsetPMF {G : Type*} [AddCommMonoid G]
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) (h : ℕ) {A : Finset G} (hA : A.Nonempty) :
    (renyiEntropy α (sumLaw (uniformFinsetPMF A hA) h)).toReal =
      ((h : ℝ) * α * Real.log A.card - Real.log (repMoment α h A)) / (α - 1) := by
  have hfin := renyiMoment_sumLaw_uniformFinsetPMF_ne_top hα0 h hA
  obtain ⟨hE, hnn⟩ := renyiEntropy_eq_ofReal_of_ne_one _ hα0 hα1 hfin
  have hn_pos : (0 : ℝ) < A.card := Nat.cast_pos.mpr hA.card_pos
  have hpow_pos : 0 < (A.card : ℝ) ^ ((h : ℝ) * α) := Real.rpow_pos_of_pos hn_pos _
  have hrep_pos : 0 < repMoment α h A := repMoment_pos α h hA
  rw [hE, ENNReal.toReal_ofReal hnn, ← realRenyiMoment_def,
    realRenyiMoment_sumLaw_uniformFinsetPMF hα0 h hA,
    Real.log_div hrep_pos.ne' hpow_pos.ne', Real.log_rpow hn_pos]
  field_simp [sub_ne_zero.mpr hα1]; ring

/-- Proposition `prop:alphaenergy` (multiset-law entropy):
$H_\alpha(U_h) = \bigl(h \alpha \log n - \log \mathcal{E}^{(\alpha)}_h(n)\bigr) / (\alpha - 1)$
for $\alpha > 0$, $\alpha \ne 1$. -/
theorem toReal_renyiEntropy_multisetLaw_uniformFinsetPMF {G : Type*}
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) (h : ℕ) {A : Finset G} (hA : A.Nonempty) :
    (renyiEntropy α (multisetLaw (uniformFinsetPMF A hA) h)).toReal =
      ((h : ℝ) * α * Real.log A.card -
        Real.log (multisetMultiplicityMoment α h A)) / (α - 1) := by
  have hfin := renyiMoment_multisetLaw_uniformFinsetPMF_ne_top hα0 h hA
  obtain ⟨hE, hnn⟩ := renyiEntropy_eq_ofReal_of_ne_one _ hα0 hα1 hfin
  have hn_pos : (0 : ℝ) < A.card := Nat.cast_pos.mpr hA.card_pos
  have hpow_pos : 0 < (A.card : ℝ) ^ ((h : ℝ) * α) := Real.rpow_pos_of_pos hn_pos _
  have hmult_pos : 0 < multisetMultiplicityMoment α h A :=
    multisetMultiplicityMoment_pos α h hA
  rw [hE, ENNReal.toReal_ofReal hnn, ← realRenyiMoment_def,
    realRenyiMoment_multisetLaw_uniformFinsetPMF hα0 h hA,
    Real.log_div hmult_pos.ne' hpow_pos.ne', Real.log_rpow hn_pos]
  field_simp [sub_ne_zero.mpr hα1]; ring

/-- Proposition `prop:alphaenergy` (deficit formula):
$\Delta_{\alpha,h}(\mathrm{Unif}(A)) = (1 - \alpha)^{-1}
\log\bigl(\mathcal{E}^{(\alpha)}_h(n) / E^{(\alpha)}_h(A)\bigr)$. -/
theorem listSidonDeficit_one_uniformFinsetPMF {G : Type*} [AddCommMonoid G]
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) (h : ℕ) {A : Finset G} (hA : A.Nonempty) :
    listSidonDeficit 1 α h (uniformFinsetPMF A hA) =
      (1 - α)⁻¹ * Real.log (multisetMultiplicityMoment α h A / repMoment α h A) := by
  let X := uniformFinsetPMF A hA
  have hmap_ent : ∀ χ : Sym G h → Fin 1,
      renyiEntropy α ((multisetLaw X h).map fun u ↦ (symSum h u, χ u)) =
        renyiEntropy α (sumLaw X h) := by
    intro χ
    have hcomp : (multisetLaw X h).map (fun u ↦ (symSum h u, χ u)) =
        (sumLaw X h).map (fun z : G ↦ (z, (0 : Fin 1))) := by
      rw [sumLaw_def, PMF.map_comp]
      congr 1; funext u; exact Prod.ext rfl (Subsingleton.elim (χ u) 0)
    rw [hcomp, renyiEntropy_def,
      pmfRenyiEntropy_map_of_injOn (sumLaw X h) (fun _ _ _ _ hz ↦ (Prod.mk.inj hz).1),
      ← renyiEntropy_def]
  have hdef_val :
      (renyiEntropy α (multisetLaw X h)).toReal - (renyiEntropy α (sumLaw X h)).toReal =
        (1 - α)⁻¹ * Real.log (multisetMultiplicityMoment α h A / repMoment α h A) := by
    rw [toReal_renyiEntropy_multisetLaw_uniformFinsetPMF hα0 hα1 h hA,
      toReal_renyiEntropy_sumLaw_uniformFinsetPMF hα0 hα1 h hA,
      Real.log_div (multisetMultiplicityMoment_pos α h hA).ne' (repMoment_pos α h hA).ne']
    field_simp [sub_ne_zero.mpr hα1, sub_ne_zero.mpr hα1.symm]; ring
  have hset : { r : ℝ | ∃ χ : Sym G h → Fin 1,
      r = renyiDeficit α (fun u ↦ (symSum h u, χ u)) X } =
      {(1 - α)⁻¹ * Real.log (multisetMultiplicityMoment α h A / repMoment α h A)} := by
    ext r; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun ⟨χ, hr⟩ ↦ hr.trans (by rw [renyiDeficit_def, hmap_ent χ, hdef_val]),
      fun hr ↦ ⟨fun _ ↦ 0, hr.trans (by rw [renyiDeficit_def, hmap_ent _, hdef_val])⟩⟩
  rw [listSidonDeficit_def, listDeficit_def, hset, csInf_singleton]

/-- Proposition `prop:alphaenergy` ($\alpha < 1$ comparison):
$E^{(\alpha)}_h(A) \le \mathcal{E}^{(\alpha)}_h(n)$ with equality iff $A$ is a $B_h$ set. -/
theorem repMoment_le_multisetMultiplicityMoment_of_lt_one {G : Type*} [AddCommMonoid G]
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (h : ℕ) {A : Finset G} (hA : A.Nonempty) :
    repMoment α h A ≤ multisetMultiplicityMoment α h A ∧
      (repMoment α h A = multisetMultiplicityMoment α h A ↔
        Set.IsAddSidonOfOrder (A : Set G) h 1) := by
  let X := uniformFinsetPMF A hA
  have hwd : RenyiDeficitWellDefined α h X := by
    rw [renyiDeficitWellDefined_def, ite_eq_right hα1.ne]
    exact renyiMoment_multisetLaw_uniformFinsetPMF_ne_top hα0 h hA
  have hEM_pos : 0 < multisetMultiplicityMoment α h A :=
    multisetMultiplicityMoment_pos α h hA
  have hER_pos : 0 < repMoment α h A := repMoment_pos α h hA
  have hinv_pos : 0 < (1 - α)⁻¹ := inv_pos.mpr (sub_pos.mpr hα1)
  have hdef_nn := listDeficit_nonneg (le_rfl : 1 ≤ 1) hα0 (symSum h) X hwd
  rw [← listSidonDeficit_def, listSidonDeficit_one_uniformFinsetPMF hα0 hα1.ne h hA] at hdef_nn
  have hlog_nn : 0 ≤ Real.log (multisetMultiplicityMoment α h A / repMoment α h A) :=
    nonneg_of_mul_nonneg_right hdef_nn hinv_pos
  have hdiv_ge : 1 ≤ multisetMultiplicityMoment α h A / repMoment α h A :=
    (Real.log_nonneg_iff (div_pos hEM_pos hER_pos)).mp hlog_nn
  have hle : repMoment α h A ≤ multisetMultiplicityMoment α h A :=
    (one_le_div hER_pos).mp hdiv_ge
  refine ⟨hle, ?_⟩
  rw [eq_comm, ← div_eq_one_iff_eq hER_pos.ne',
    ← log_eq_zero_iff_of_pos (div_pos hEM_pos hER_pos),
    ← mul_eq_zero_iff_left hinv_pos.ne',
    ← listSidonDeficit_one_uniformFinsetPMF hα0 hα1.ne h hA,
    listSidonDeficit_eq_zero_iff le_rfl hα0 X hwd, support_uniformFinsetPMF]

/-- Proposition `prop:alphaenergy` ($\alpha > 1$ comparison):
$\mathcal{E}^{(\alpha)}_h(n) \le E^{(\alpha)}_h(A)$ with equality iff $A$ is a $B_h$ set. -/
theorem multisetMultiplicityMoment_le_repMoment_of_one_lt {G : Type*} [AddCommMonoid G]
    {α : ℝ} (hα : 1 < α) (h : ℕ) {A : Finset G} (hA : A.Nonempty) :
    multisetMultiplicityMoment α h A ≤ repMoment α h A ∧
      (repMoment α h A = multisetMultiplicityMoment α h A ↔
        Set.IsAddSidonOfOrder (A : Set G) h 1) := by
  let X := uniformFinsetPMF A hA
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hwd : RenyiDeficitWellDefined α h X := renyiDeficitWellDefined_of_one_lt hα h X
  have hEM_pos : 0 < multisetMultiplicityMoment α h A :=
    multisetMultiplicityMoment_pos α h hA
  have hER_pos : 0 < repMoment α h A := repMoment_pos α h hA
  have hinv_neg : (1 - α)⁻¹ < 0 := inv_lt_zero.mpr (sub_neg.mpr hα)
  have hdef_nn := listDeficit_nonneg (le_rfl : 1 ≤ 1) hα0 (symSum h) X hwd
  rw [← listSidonDeficit_def, listSidonDeficit_one_uniformFinsetPMF hα0 hα.ne' h hA] at hdef_nn
  have hlog_np : Real.log (multisetMultiplicityMoment α h A / repMoment α h A) ≤ 0 :=
    nonpos_of_mul_nonneg_right hdef_nn hinv_neg
  have hdiv_le : multisetMultiplicityMoment α h A / repMoment α h A ≤ 1 :=
    (Real.log_nonpos_iff (div_pos hEM_pos hER_pos).le).mp hlog_np
  have hle : multisetMultiplicityMoment α h A ≤ repMoment α h A :=
    (div_le_one hER_pos).mp hdiv_le
  refine ⟨hle, ?_⟩
  rw [eq_comm, ← div_eq_one_iff_eq hER_pos.ne',
    ← log_eq_zero_iff_of_pos (div_pos hEM_pos hER_pos),
    ← mul_eq_zero_iff_left hinv_neg.ne,
    ← listSidonDeficit_one_uniformFinsetPMF hα0 hα.ne' h hA,
    listSidonDeficit_eq_zero_iff le_rfl hα0 X hwd, support_uniformFinsetPMF]

/-- Proposition `prop:energy` (sum-law order-2 Rényi entropy):
$H_2(S_h) = 2h\log n - \log E_h(A)$. -/
theorem toReal_renyiEntropy_two_sumLaw_uniformFinsetPMF {G : Type*} [AddCommMonoid G]
    (h : ℕ) {A : Finset G} (hA : A.Nonempty) :
    (renyiEntropy 2 (sumLaw (uniformFinsetPMF A hA) h)).toReal =
      2 * (h : ℝ) * Real.log A.card - Real.log (additiveEnergy h A) := by
  rw [toReal_renyiEntropy_sumLaw_uniformFinsetPMF (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (2 : ℝ) ≠ 1) h hA, additiveEnergy_cast_eq_repMoment,
    show (2 : ℝ) - 1 = 1 by norm_num, div_one]; ring

/-- Proposition `prop:energy` (multiset-law order-2 Rényi entropy):
$H_2(U_h) = 2h\log n - \log \mathcal{E}_h(n)$. -/
theorem toReal_renyiEntropy_two_multisetLaw_uniformFinsetPMF {G : Type*}
    (h : ℕ) {A : Finset G} (hA : A.Nonempty) :
    (renyiEntropy 2 (multisetLaw (uniformFinsetPMF A hA) h)).toReal =
      2 * (h : ℝ) * Real.log A.card - Real.log (multisetMultiplicityMoment 2 h A) := by
  rw [toReal_renyiEntropy_multisetLaw_uniformFinsetPMF (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (2 : ℝ) ≠ 1) h hA,
    show (2 : ℝ) - 1 = 1 by norm_num, div_one]; ring

/-- Proposition `prop:energy` (order-2 deficit formula):
$\Delta_{2,h}(\mathrm{Unif}(A)) = \log\bigl(E_h(A) / \mathcal{E}_h(n)\bigr)$. -/
theorem listSidonDeficit_one_two_uniformFinsetPMF {G : Type*} [AddCommMonoid G]
    (h : ℕ) {A : Finset G} (hA : A.Nonempty) :
    listSidonDeficit 1 2 h (uniformFinsetPMF A hA) =
      Real.log ((additiveEnergy h A : ℝ) / multisetMultiplicityMoment 2 h A) := by
  rw [listSidonDeficit_one_uniformFinsetPMF (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (2 : ℝ) ≠ 1) h hA, additiveEnergy_cast_eq_repMoment,
    show ((1 : ℝ) - 2)⁻¹ = -1 by norm_num, neg_one_mul, ← Real.log_inv, inv_div]

/-- Proposition `prop:energy` (additive energy lower bound):
$\mathcal{E}_h(n) \le E_h(A)$ with equality iff $A$ is a $B_h$ set. -/
theorem multisetMultiplicityMoment_two_le_additiveEnergy {G : Type*} [AddCommMonoid G]
    (h : ℕ) {A : Finset G} (hA : A.Nonempty) :
    multisetMultiplicityMoment 2 h A ≤ (additiveEnergy h A : ℝ) ∧
      ((additiveEnergy h A : ℝ) = multisetMultiplicityMoment 2 h A ↔
        Set.IsAddSidonOfOrder (A : Set G) h 1) := by
  simpa [additiveEnergy_cast_eq_repMoment] using
    multisetMultiplicityMoment_le_repMoment_of_one_lt (by norm_num : (1 : ℝ) < 2) h hA

end AlphaAndSecondOrderIdentities

end Papers.arxiv_2609_23922
end
