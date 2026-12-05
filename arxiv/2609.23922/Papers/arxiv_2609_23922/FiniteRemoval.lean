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

public import Papers.arxiv_2609_23922.FiniteMoments

import Mathlib.Data.Finset.Sym

/-!
# Finite Removal Bounds, Critical-Order Sharpness, and Second-Moment Counting

Formalization of the finite moment removal corollary (`cor:finitemoment`), critical-order
sharpness on separated-block sets (`prop:momentsharp`), finite entropy removal
(`cor:finiteshannon`), and the second-moment additive-energy deletion bound (`cor:combin`) from
`\label{sec:intro}` and `\label{sec:energy}` of Jae Oh Woo (*"Rényi stability of $B_h$ sets: a
two-order phase diagram and sharp deletion principles"*, `arXiv:2609.23922`), using only
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_23922.card_sub_maxSidonSubcard_le_rpow_splitMomentDeficit`,
  `Papers.arxiv_2609_23922.mul_card_sub_maxSidonSubcard_rpow_le_splitMomentDeficit`,
  `Papers.arxiv_2609_23922.card_sub_maxSidonSubcard_le_critical_splitMomentDeficit`:
  finite moment removal bounds (`cor:finitemoment`) for $0 < \alpha \le 1 / h$ and $\alpha = 1/h$.
* `Papers.arxiv_2609_23922.card_sub_maxSidonSubcard_separatedBlockSet`,
  `Papers.arxiv_2609_23922.splitMomentDeficit_critical_separatedBlockSet`:
  critical-order sharpness on the separated-block sets $A_{F,N}$ (`prop:momentsharp`).
* `Papers.arxiv_2609_23922.pmfShannonEntropy_uniformFinsetPMF`,
  `Papers.arxiv_2609_23922.one_sub_maxSidonSubcard_div_le_of_shannon`:
  Shannon entropy of `uniformFinsetPMF` and finite entropy removal (`cor:finiteshannon`).
* `Papers.arxiv_2609_23922.exists_subset_isAddSidonOfOrder_card_sub_le_additiveEnergy`,
  `Papers.arxiv_2609_23922.card_sub_maxSidonSubcard_le_additiveEnergy`:
  second-moment additive-energy deletion bound (`cor:combin`).

## Source correspondence

* `\label{cor:finitemoment}`, and
  `\label{cor:combin}` of `arXiv:2609.23922`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2609_23922

/-! ### Finite Moment Removal (`cor:finitemoment`) -/

section FiniteMomentRemoval

/-- Moment removal for finite sets (`cor:finitemoment`): for `2 ≤ h`, `1 ≤ g`, and
`0 < α ≤ 1 / h`,
$|A| - b_{h,g}(A) \le (\mathcal{R}^{[g]}_{\alpha,h}(A) / |2 - 2^\alpha|)^{1/(h\alpha)}$. -/
theorem card_sub_maxSidonSubcard_le_rpow_splitMomentDeficit {G : Type*} [AddCommMonoid G]
    {h g : ℕ} (hh : 2 ≤ h) (hg : 1 ≤ g) {α : ℝ} (hα0 : 0 < α) (hhα : (h : ℝ) * α ≤ 1)
    (A : Finset G) :
    (A.card : ℝ) - maxSidonSubcard h g A ≤
      (splitMomentDeficit g α h A / |(2 : ℝ) - (2 : ℝ) ^ α|) ^ (1 / ((h : ℝ) * α)) := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · have hmax0 : maxSidonSubcard h g (∅ : Finset G) = 0 :=
      Nat.eq_zero_of_le_zero (maxSidonSubcard_le_card h g ∅)
    rw [Finset.card_empty, hmax0, Nat.cast_zero, sub_zero]
    exact Real.rpow_nonneg
      (div_nonneg (splitMomentDeficit_nonneg g α h ∅) (abs_nonneg _)) _
  · let X := uniformFinsetPMF A hA
    have hn_pos : (0 : ℝ) < A.card := Nat.cast_pos.mpr hA.card_pos
    have hs_pos : 0 < (h : ℝ) * α := mul_pos (Nat.cast_pos.mpr (by omega : 0 < h)) hα0
    have hdel := deletionCostOn_le_rpow_powerSumLoss hh hg (symSum h) X hα0 hhα
      (renyiMoment_multisetLaw_uniformFinsetPMF_ne_top hα0 h hA)
    rw [← sidonDeletionCost_def, sidonDeletionCost_uniformFinsetPMF,
      powerSumLoss_uniformFinsetPMF_eq g hα0 h A hA] at hdel
    have hpow_rpow : ((A.card : ℝ) ^ ((h : ℝ) * α)) ^ (1 / ((h : ℝ) * α)) = (A.card : ℝ) := by
      rw [← Real.rpow_mul hn_pos.le, mul_one_div_cancel hs_pos.ne', Real.rpow_one]
    have hdiv_rpow :
        (splitMomentDeficit g α h A / (A.card : ℝ) ^ ((h : ℝ) * α) /
            |(2 : ℝ) - (2 : ℝ) ^ α|) ^ (1 / ((h : ℝ) * α)) =
          (splitMomentDeficit g α h A / |(2 : ℝ) - (2 : ℝ) ^ α|) ^ (1 / ((h : ℝ) * α)) /
            (A.card : ℝ) := by
      rw [div_right_comm, Real.div_rpow
        (div_nonneg (splitMomentDeficit_nonneg g α h A) (abs_nonneg _))
        (Real.rpow_nonneg hn_pos.le _), hpow_rpow]
    have hfrac : ((A.card : ℝ) - maxSidonSubcard h g A) / (A.card : ℝ) ≤
        (splitMomentDeficit g α h A / |(2 : ℝ) - (2 : ℝ) ^ α|) ^ (1 / ((h : ℝ) * α)) /
          (A.card : ℝ) := by
      calc ((A.card : ℝ) - maxSidonSubcard h g A) / (A.card : ℝ)
          = 1 - (maxSidonSubcard h g A : ℝ) / A.card := by
            field_simp [hn_pos.ne']
        _ ≤ _ := hdel.trans_eq hdiv_rpow
    exact (div_le_div_iff_of_pos_right hn_pos).mp hfrac

/-- Moment removal for finite sets (`cor:finitemoment`, equivalent form):
$|2 - 2^\alpha| (|A| - b_{h,g}(A))^{h\alpha} \le \mathcal{R}^{[g]}_{\alpha,h}(A)$. -/
theorem mul_card_sub_maxSidonSubcard_rpow_le_splitMomentDeficit {G : Type*} [AddCommMonoid G]
    {h g : ℕ} (hh : 2 ≤ h) (hg : 1 ≤ g) {α : ℝ} (hα0 : 0 < α) (hhα : (h : ℝ) * α ≤ 1)
    (A : Finset G) :
    |(2 : ℝ) - (2 : ℝ) ^ α| * ((A.card : ℝ) - maxSidonSubcard h g A) ^ ((h : ℝ) * α) ≤
      splitMomentDeficit g α h A := by
  have hs_pos : 0 < (h : ℝ) * α := mul_pos (Nat.cast_pos.mpr (by omega : 0 < h)) hα0
  have hα_lt1 : α < 1 := by
    have hh2 : (2 : ℝ) ≤ h := by exact_mod_cast hh
    nlinarith
  have hd_pos : (0 : ℝ) < |(2 : ℝ) - (2 : ℝ) ^ α| :=
    abs_pos.mpr (sub_ne_zero.mpr fun heq ↦ hα_lt1.ne (by
      have h2 : (2 : ℝ) ^ α = (2 : ℝ) ^ (1 : ℝ) := by simpa using heq.symm
      exact (Real.rpow_right_inj zero_lt_two one_lt_two.ne').mp h2))
  have hdiff_nn : 0 ≤ (A.card : ℝ) - maxSidonSubcard h g A :=
    sub_nonneg.mpr (Nat.cast_le.mpr (maxSidonSubcard_le_card h g A))
  have hrpow := Real.rpow_le_rpow hdiff_nn
    (card_sub_maxSidonSubcard_le_rpow_splitMomentDeficit hh hg hα0 hhα A) hs_pos.le
  rw [one_div, Real.rpow_inv_rpow
    (div_nonneg (splitMomentDeficit_nonneg g α h A) hd_pos.le) hs_pos.ne'] at hrpow
  exact (le_div_iff₀' hd_pos).mp hrpow

/-- Critical-order linear removal bound (`cor:finitemoment` at $\alpha = 1 / h$):
$|A| - b_{h,g}(A) \le \mathcal{R}^{[g]}_{1/h,h}(A) / (2 - 2^{1/h})$. -/
theorem card_sub_maxSidonSubcard_le_critical_splitMomentDeficit {G : Type*} [AddCommMonoid G]
    {h g : ℕ} (hh : 2 ≤ h) (hg : 1 ≤ g) (A : Finset G) :
    (A.card : ℝ) - maxSidonSubcard h g A ≤
      splitMomentDeficit g (1 / (h : ℝ)) h A / (2 - (2 : ℝ) ^ (1 / (h : ℝ))) := by
  have hh_pos : (0 : ℝ) < h := Nat.cast_pos.mpr (by omega : 0 < h)
  have hα0 : (0 : ℝ) < 1 / (h : ℝ) := one_div_pos.mpr hh_pos
  have hhα : (h : ℝ) * (1 / (h : ℝ)) ≤ 1 := (mul_one_div_cancel hh_pos.ne').le
  have hlt1 : 1 / (h : ℝ) < 1 :=
    (div_lt_one hh_pos).mpr (by exact_mod_cast (by omega : 1 < h))
  have h2pow : (2 : ℝ) ^ (1 / (h : ℝ)) < 2 := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two hlt1
  have habs : |(2 : ℝ) - (2 : ℝ) ^ (1 / (h : ℝ))| = 2 - (2 : ℝ) ^ (1 / (h : ℝ)) :=
    abs_of_pos (sub_pos.mpr h2pow)
  have hbound := card_sub_maxSidonSubcard_le_rpow_splitMomentDeficit hh hg hα0 hhα A
  rwa [mul_one_div_cancel hh_pos.ne', div_one, Real.rpow_one, habs] at hbound

end FiniteMomentRemoval

/-! ### Critical-Order Sharpness on Separated-Block Sets (`prop:momentsharp`) -/

section CriticalOrderSharpness

/-- Critical-order deletion scaling on separated-block sets (`prop:momentsharp`):
$|A_{F,N}| - b_{h,g}(A_{F,N}) = \gamma_{h,g}(F)\, |A_{F,N}|$ with
$\gamma_{h,g}(F) > 0$. -/
theorem card_sub_maxSidonSubcard_separatedBlockSet {h g M : ℕ} (hh : 2 ≤ h) (hg : 1 ≤ g)
    {F : Finset ℤ} (hFM : ∀ a ∈ F, (1 : ℤ) ≤ a ∧ a ≤ M)
    (hFh1 : Set.IsAddSidonOfOrder (F : Set ℤ) (h - 1) 1)
    (hnot : ¬ Set.IsAddSidonOfOrder (F : Set ℤ) h g) {B : ℤ} (hB : (h * M : ℤ) < B)
    (N : ℕ) :
    ((separatedBlockSet F B N).card : ℝ) - maxSidonSubcard h g (separatedBlockSet F B N) =
      blockDeletionFrac h g F * (separatedBlockSet F B N).card ∧
      0 < blockDeletionFrac h g F := by
  have hF : F.Nonempty := nonempty_of_not_isAddSidonOfOrder (by omega) hnot
  have hF_pos : (0 : ℝ) < F.card := Nat.cast_pos.mpr hF.card_pos
  rw [card_separatedBlockSet hh hFM hB N,
    maxSidonSubcard_separatedBlockSet hh hg hF hFM hFh1 hB N, blockDeletionFrac_def]
  push_cast
  refine ⟨by field_simp [hF_pos.ne'], ?_⟩
  exact (blockDeletionFrac_def h g F) ▸
    (blockDeletionFrac_pos_iff_not_isAddSidonOfOrder hg hF).mpr hnot

/-- Critical-order moment-deficit scaling on separated-block sets (`prop:momentsharp`):
$\mathcal{R}^{[g]}_{1/h,h}(A_{F,N}) = (\mathcal{R}^{[g]}_{1/h,h}(F) / |F|)\, |A_{F,N}|$
with $\mathcal{R}^{[g]}_{1/h,h}(F) / |F| > 0$. -/
theorem splitMomentDeficit_critical_separatedBlockSet {h g M : ℕ} (hh : 2 ≤ h) (hg : 1 ≤ g)
    {F : Finset ℤ} (hFM : ∀ a ∈ F, (1 : ℤ) ≤ a ∧ a ≤ M)
    (hFh1 : Set.IsAddSidonOfOrder (F : Set ℤ) (h - 1) 1)
    (hnot : ¬ Set.IsAddSidonOfOrder (F : Set ℤ) h g) {B : ℤ} (hB : (h * M : ℤ) < B)
    (N : ℕ) :
    splitMomentDeficit g (1 / (h : ℝ)) h (separatedBlockSet F B N) =
      (splitMomentDeficit g (1 / (h : ℝ)) h F / F.card) * (separatedBlockSet F B N).card ∧
      0 < splitMomentDeficit g (1 / (h : ℝ)) h F / F.card := by
  have hF : F.Nonempty := nonempty_of_not_isAddSidonOfOrder (by omega) hnot
  have hF_pos : (0 : ℝ) < F.card := Nat.cast_pos.mpr hF.card_pos
  have hh_pos : (0 : ℝ) < h := Nat.cast_pos.mpr (by omega : 0 < h)
  have hα0 : (0 : ℝ) < 1 / (h : ℝ) := one_div_pos.mpr hh_pos
  have hα1 : (1 / (h : ℝ)) ≠ 1 :=
    ((div_lt_one hh_pos).mpr (by exact_mod_cast (by omega : 1 < h))).ne
  rw [splitMomentDeficit_separatedBlockSet hh hg hF hFM hFh1 hB N hα0,
    card_separatedBlockSet hh hFM hB N]
  push_cast
  exact ⟨by field_simp [hF_pos.ne'],
    div_pos ((splitMomentDeficit_pos_iff hg hα0 hα1 h F).mpr hnot) hF_pos⟩

end CriticalOrderSharpness

/-! ### Finite Entropy Removal (`cor:finiteshannon`) -/

section FiniteEntropyRemoval

/-- Exact Shannon entropy $H(\mathrm{Unif}(A)) = \log |A|$ for a nonempty finite set `A`. -/
theorem pmfShannonEntropy_uniformFinsetPMF {G : Type*} (A : Finset G) (hA : A.Nonempty) :
    InformationTheory.pmfShannonEntropy (uniformFinsetPMF A hA) =
      ENNReal.ofReal (Real.log A.card) := by
  classical
  let X := uniformFinsetPMF A hA
  have hfin : InformationTheory.pmfShannonEntropy X =
      ∑ a ∈ A, ENNReal.ofReal (-(X a).toReal * Real.log (X a).toReal) := by
    rw [InformationTheory.pmfShannonEntropy_def]
    refine tsum_eq_sum fun a ha ↦ ?_
    have h0 : X a = 0 := by
      rw [uniformFinsetPMF_apply, Set.indicator_of_notMem (Finset.mem_coe.not.mpr ha)]
    simp [h0]
  have hn_pos : (0 : ℝ) < A.card := Nat.cast_pos.mpr hA.card_pos
  have hterm : ∀ a ∈ A,
      ENNReal.ofReal (-(X a).toReal * Real.log (X a).toReal) =
        ENNReal.ofReal (Real.log A.card / A.card) := fun a ha ↦ by
    have hXa : (X a).toReal = (A.card : ℝ)⁻¹ := by
      rw [uniformFinsetPMF_apply, Set.indicator_of_mem (Finset.mem_coe.mpr ha),
        ENNReal.toReal_inv, ENNReal.toReal_natCast]
    rw [hXa, Real.log_inv]; congr 1; ring
  rw [hfin, Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast A.card, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    mul_div_cancel₀ _ hn_pos.ne']

/-- Entropy removal for finite sets (`cor:finiteshannon`): for `2 ≤ h`, `1 ≤ g`,
nonempty `A : Finset G`, and `τ ∈ Set.Ioo 0 1`,
$1 - b_{h,g}(A) / |A| \le \log |A| / \log(1/\tau) + \mathcal{C}_{h,g}(A) / (\tau^{h-1} \log 2)$.
-/
theorem one_sub_maxSidonSubcard_div_le_of_shannon {G : Type*} [AddCommMonoid G] {h g : ℕ}
    (hh : 2 ≤ h) (hg : 1 ≤ g) {A : Finset G} (hA : A.Nonempty) {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1) :
    1 - (maxSidonSubcard h g A : ℝ) / A.card ≤
      Real.log A.card / Real.log (1 / τ) +
        splitRepAmbiguity h g A / (τ ^ (h - 1 : ℕ) * Real.log 2) := by
  let X := uniformFinsetPMF A hA
  have hh1 : 1 ≤ h := by omega
  have h1_lt_h : (1 : ℝ) < (h : ℝ) * 1 := by
    rw [mul_one]; exact_mod_cast (by omega : 1 < h)
  have hD_nn : 0 ≤ Real.log A.card := Real.log_nonneg (by exact_mod_cast hA.card_pos)
  have hC : listDeficit g 1 (symSum h) X ≤ splitRepAmbiguity h g A := by
    rw [← listSidonDeficit_def, ← splitRepAmbiguity_eq_listSidonDeficit h g A hA]
  have hdel := deletionCostOn_le_of_shannon hh1 hg (le_rfl : (1 : ℝ) ≤ 1) h1_lt_h hD_nn
    (symSum h) X (pmfShannonEntropy_uniformFinsetPMF A hA).le hC hτ
  rw [← sidonDeletionCost_def, sidonDeletionCost_uniformFinsetPMF,
    excessBoundConst_of_eq_one,
    show -((h : ℝ) * 1 - 1) = -((h - 1 : ℕ) : ℝ) by
      rw [mul_one, Nat.cast_sub hh1, Nat.cast_one],
    Real.rpow_neg hτ.1.le, Real.rpow_natCast] at hdel
  exact hdel.trans_eq (by ring)

end FiniteEntropyRemoval

/-! ### Second-Moment Additive-Energy Deletion Bound (`cor:combin`) -/

section SecondMomentCombinatorialBound

/-- Second-moment deletion bound (`cor:combin`): for `1 ≤ h` and `1 ≤ g`, every finite
`A : Finset G` has a $B_h[g]$ subset $B \subseteq A$ with
$|A| - |B| \le (E_h(A) - \mathcal{E}_h(|A|)) / 2$. -/
theorem exists_subset_isAddSidonOfOrder_card_sub_le_additiveEnergy {G : Type*} [AddCommMonoid G]
    {h g : ℕ} (hh : 1 ≤ h) (hg : 1 ≤ g) (A : Finset G) :
    ∃ B ⊆ A, Set.IsAddSidonOfOrder (B : Set G) h g ∧
      (A.card : ℝ) - B.card ≤
        ((additiveEnergy h A : ℝ) - multisetMultiplicityMoment 2 h A) / 2 := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | hA
  · refine ⟨∅, Finset.Subset.rfl, ?_, ?_⟩
    · rw [Finset.coe_empty]; exact Set.isAddSidonOfOrder_empty hh
    · have hemp_E :
          IsEmpty { p : (Fin h → G) × (Fin h → G) //
            (∀ i, p.1 i ∈ (∅ : Finset G)) ∧ (∀ i, p.2 i ∈ (∅ : Finset G)) ∧
              (∑ i, p.1 i) = ∑ i, p.2 i } :=
        ⟨fun p ↦ Finset.notMem_empty _ (p.2.1 ⟨0, hh⟩)⟩
      have hE0 : additiveEnergy h (∅ : Finset G) = 0 := by
        rw [additiveEnergy_def, Nat.card_eq_zero.mpr (Or.inl hemp_E)]
      have hsym0 : (∅ : Finset G).sym h = ∅ := by
        ext u; simp only [Finset.mem_sym_iff, Finset.notMem_empty]
        obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.mp (by rw [u.2]; omega)
        exact ⟨fun hall ↦ hall x (Sym.mem_coe.mp hx), False.elim⟩
      have hM0 : multisetMultiplicityMoment 2 h (∅ : Finset G) = 0 := by
        rw [multisetMultiplicityMoment_def, hsym0, Finset.sum_empty]
      simp [hE0, hM0]
  · let X := uniformFinsetPMF A hA
    let q := multisetLaw X h
    have hn_pos : (0 : ℝ) < A.card := Nat.cast_pos.mpr hA.card_pos
    have : Countable { u : Sym G h // 0 < (q u).toReal } := countable_pos_multisetLaw X h
    obtain ⟨r, hr⟩ := Countable.exists_injective_nat { u : Sym G h // 0 < (q u).toReal }
    obtain ⟨Bset, hBset_sub, hBset_adm, _, hdiff⟩ :=
      exists_isAdmissible_subset_deletion hh g (symSum h) X (A : Set G) r hr
    have hB_subA : Bset ⊆ (A : Set G) := hBset_sub.trans Set.inter_subset_left
    have hB_fin : Bset.Finite := A.finite_toSet.subset hB_subA
    let B : Finset G := hB_fin.toFinset
    have hBA : B ⊆ A := Finset.coe_subset.mp (hB_fin.coe_toFinset.symm ▸ hB_subA)
    have hB_sid : Set.IsAddSidonOfOrder (B : Set G) h g :=
      hB_fin.coe_toFinset.symm ▸ isAdmissible_symSum_iff.mp hBset_adm
    let E_set := ExcessMultisetOn (symSum h) g X r (A : Set G)
    let J := { u : { x : Sym G h // 0 < (q x).toReal } //
      g ≤ fibreRank (fun x ↦ (q x).toReal) (symSum h) r u }
    let emb : E_set → J := fun u ↦ ⟨u.1, u.2.1⟩
    have hemb : Function.Injective emb := fun _ _ h12 ↦ Subtype.ext (Subtype.mk.inj h12)
    have hfin2 : renyiMoment 2 q ≠ ⊤ :=
      renyiMoment_multisetLaw_uniformFinsetPMF_ne_top (by norm_num : (0 : ℝ) < 2) h hA
    have hpow2 : Summable (fun u : Sym G h ↦ (q u).toReal ^ (2 : ℝ)) :=
      summable_pmf_toReal_rpow q hfin2
    have hJ_sum : Summable (fun u : J ↦ ((q u.1.1).toReal) ^ (2 : ℝ)) :=
      hpow2.comp_injective fun _ _ h12 ↦ Subtype.ext (Subtype.ext h12)
    have hm_eq (u : E_set) : minAtomProb X u.1.1 = (A.card : ℝ)⁻¹ := by
      obtain ⟨a, hau, ha_eq⟩ := exists_mem_eq_minAtomProb X hh u.1.1
      rw [← ha_eq, uniformFinsetPMF_apply, Set.indicator_of_mem (u.2.2 a hau),
        ENNReal.toReal_inv, ENNReal.toReal_natCast]
    have hpt (u : E_set) :
        minAtomProb X u.1.1 ≤ ((q (emb u).1.1).toReal) ^ (2 : ℝ) * (A.card : ℝ) ^ (2 * h - 1) := by
      have hm_pow : ((A.card : ℝ)⁻¹) ^ h ≤ (q (emb u).1.1).toReal :=
        (hm_eq u ▸ minAtomProb_pow_le_multisetLaw X hh u.1.1)
      have hm_sq : (((A.card : ℝ)⁻¹) ^ h) ^ (2 : ℝ) ≤ ((q (emb u).1.1).toReal) ^ (2 : ℝ) :=
        Real.rpow_le_rpow (pow_nonneg (inv_nonneg.mpr hn_pos.le) h) hm_pow zero_le_two
      have hid : (A.card : ℝ)⁻¹ =
          (((A.card : ℝ)⁻¹) ^ h) ^ (2 : ℝ) * (A.card : ℝ) ^ (2 * h - 1) := by
        rw [Real.rpow_two, ← pow_mul, inv_pow, ← div_eq_inv_mul,
          eq_div_iff (pow_ne_zero _ hn_pos.ne'), inv_mul_eq_iff_eq_mul₀ hn_pos.ne',
          ← pow_succ', show 2 * h - 1 + 1 = h * 2 by omega]
      rw [hm_eq u, hid]
      exact mul_le_mul_of_nonneg_right hm_sq (pow_nonneg hn_pos.le _)
    have hJ_mul : Summable
        (fun u : E_set ↦ ((q (emb u).1.1).toReal) ^ (2 : ℝ) * (A.card : ℝ) ^ (2 * h - 1)) :=
      (hJ_sum.comp_injective hemb).mul_right _
    have hsum_m : Summable (fun u : E_set ↦ minAtomProb X u.1.1) :=
      hJ_mul.of_nonneg_of_le (fun u ↦ minAtomProb_nonneg X u.1.1) hpt
    have htsum_m : (∑' u : E_set, minAtomProb X u.1.1) ≤
        excessFibrePowerSum (fun u ↦ (q u).toReal) (symSum h) 2 g *
          (A.card : ℝ) ^ (2 * h - 1) := by
      rw [excessFibrePowerSum_multisetLaw_eq_tsum X (symSum h)
        (by norm_num : (0 : ℝ) < 2) hpow2 g r hr]
      refine (hsum_m.tsum_le_tsum hpt hJ_mul).trans ?_
      rw [tsum_mul_right]
      exact mul_le_mul_of_nonneg_right
        (Summable.tsum_le_tsum_of_inj emb hemb
          (fun _ _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg 2) (fun _ ↦ le_rfl)
          (hJ_sum.comp_injective hemb) hJ_sum)
        (pow_nonneg hn_pos.le _)
    have hloss_le : powerSumLoss g 2 (symSum h) X ≤
        ((additiveEnergy h A : ℝ) - multisetMultiplicityMoment 2 h A) /
          (A.card : ℝ) ^ (2 * h) := by
      let χ₀ : Sym G h → Fin g := fun _ ↦ ⟨0, hg⟩
      have hmap_sum :
          realRenyiMoment 2 (q.map (fun u ↦ (symSum h u, χ₀ u))) =
            realRenyiMoment 2 (sumLaw X h) := by
        have hcomp : q.map (fun u ↦ (symSum h u, χ₀ u)) =
            (sumLaw X h).map (fun z : G ↦ (z, (⟨0, hg⟩ : Fin g))) := by
          rw [sumLaw_def, PMF.map_comp]; rfl
        rw [hcomp, realRenyiMoment_def,
          renyiMoment_map_of_injOn (sumLaw X h) (fun _ _ _ _ hz ↦ (Prod.mk.inj hz).1)
            (by norm_num : (0 : ℝ) < 2),
          ← realRenyiMoment_def]
      have hle_χ := powerSumLoss_le 2 (symSum h) X χ₀
      rw [hmap_sum, realRenyiMoment_multisetLaw_uniformFinsetPMF (by norm_num : (0 : ℝ) < 2) h hA,
        realRenyiMoment_sumLaw_uniformFinsetPMF (by norm_num : (0 : ℝ) < 2) h hA,
        ← additiveEnergy_cast_eq_repMoment, ← sub_div, abs_div,
        abs_of_pos (Real.rpow_pos_of_pos hn_pos _), abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr
          (multisetMultiplicityMoment_two_le_additiveEnergy h hA).1),
        show (h : ℝ) * 2 = ((2 * h : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast] at hle_χ
      exact hle_χ
    have hex_le : excessFibrePowerSum (fun u ↦ (q u).toReal) (symSum h) 2 g ≤
        ((additiveEnergy h A : ℝ) - multisetMultiplicityMoment 2 h A) /
          (2 * (A.card : ℝ) ^ (2 * h)) := by
      have hc := excessFibrePowerSum_le_powerSumLoss_div hg
        (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) (symSum h) X hfin2
      rw [show |(2 : ℝ) - (2 : ℝ) ^ (2 : ℝ)| = 2 by norm_num] at hc
      exact hc.trans ((div_le_div_of_nonneg_right hloss_le zero_le_two).trans_eq (by ring))
    have hmeasA : (X.toOuterMeasure (A : Set G)).toReal = 1 := by
      rw [(X.toOuterMeasure_apply_eq_one_iff (A : Set G)).mpr
        (support_uniformFinsetPMF A hA).le, ENNReal.toReal_one]
    have hmeasB : (X.toOuterMeasure Bset).toReal = (B.card : ℝ) / A.card := by
      rw [← hB_fin.coe_toFinset, X.toOuterMeasure_apply_finset,
        ENNReal.toReal_sum fun a _ ↦ X.apply_ne_top a]
      have hsum : ∑ a ∈ B, (X a).toReal = ∑ _a ∈ B, (A.card : ℝ)⁻¹ :=
        Finset.sum_congr rfl fun a ha ↦ by
          rw [uniformFinsetPMF_apply, Set.indicator_of_mem (Finset.mem_coe.mpr (hBA ha)),
            ENNReal.toReal_inv, ENNReal.toReal_natCast]
      rw [hsum, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
    have hfrac : 1 - (B.card : ℝ) / A.card ≤
        (((additiveEnergy h A : ℝ) - multisetMultiplicityMoment 2 h A) /
          (2 * (A.card : ℝ) ^ (2 * h))) * (A.card : ℝ) ^ (2 * h - 1) :=
      (hmeasA ▸ hmeasB ▸ hdiff hsum_m).trans
        (htsum_m.trans (mul_le_mul_of_nonneg_right hex_le (pow_nonneg hn_pos.le _)))
    have hmul := mul_le_mul_of_nonneg_left hfrac hn_pos.le
    have hlhs : (A.card : ℝ) * (1 - (B.card : ℝ) / A.card) = (A.card : ℝ) - B.card := by
      field_simp [hn_pos.ne']
    have hrhs : (A.card : ℝ) *
        ((((additiveEnergy h A : ℝ) - multisetMultiplicityMoment 2 h A) /
          (2 * (A.card : ℝ) ^ (2 * h))) * (A.card : ℝ) ^ (2 * h - 1)) =
        ((additiveEnergy h A : ℝ) - multisetMultiplicityMoment 2 h A) / 2 := by
      have hpow_eq : (A.card : ℝ) * (A.card : ℝ) ^ (2 * h - 1) = (A.card : ℝ) ^ (2 * h) := by
        rw [← pow_succ', show 2 * h - 1 + 1 = 2 * h by omega]
      have hpow_ne : (A.card : ℝ) ^ (2 * h) ≠ 0 := pow_ne_zero _ hn_pos.ne'
      calc (A.card : ℝ) *
            ((((additiveEnergy h A : ℝ) - multisetMultiplicityMoment 2 h A) /
              (2 * (A.card : ℝ) ^ (2 * h))) * (A.card : ℝ) ^ (2 * h - 1))
          = ((additiveEnergy h A : ℝ) - multisetMultiplicityMoment 2 h A) / 2 *
              (((A.card : ℝ) * (A.card : ℝ) ^ (2 * h - 1)) / (A.card : ℝ) ^ (2 * h)) := by
            ring
        _ = ((additiveEnergy h A : ℝ) - multisetMultiplicityMoment 2 h A) / 2 := by
            rw [hpow_eq, div_self hpow_ne, mul_one]
    exact ⟨B, hBA, hB_sid, by linarith⟩

/-- Second-moment deletion bound (`cor:combin`, `maxSidonSubcard` form):
$|A| - b_{h,g}(A) \le (E_h(A) - \mathcal{E}_h(|A|)) / 2$. -/
theorem card_sub_maxSidonSubcard_le_additiveEnergy {G : Type*} [AddCommMonoid G] {h g : ℕ}
    (hh : 1 ≤ h) (hg : 1 ≤ g) (A : Finset G) :
    (A.card : ℝ) - maxSidonSubcard h g A ≤
      ((additiveEnergy h A : ℝ) - multisetMultiplicityMoment 2 h A) / 2 := by
  obtain ⟨B, hBA, hBsid, hbound⟩ :=
    exists_subset_isAddSidonOfOrder_card_sub_le_additiveEnergy hh hg A
  have hle : (B.card : ℝ) ≤ maxSidonSubcard h g A :=
    Nat.cast_le.mpr (le_maxSidonSubcard hBA hBsid)
  linarith

end SecondMomentCombinatorialBound

end Papers.arxiv_2609_23922
end
