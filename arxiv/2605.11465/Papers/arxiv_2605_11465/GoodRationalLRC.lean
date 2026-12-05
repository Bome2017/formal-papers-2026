module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hengfeng Liu, Sihem Mesnager, Chunming
   Tang, Xuemin Zheng, "Beyond Polynomials: Optimal Locally Recoverable Codes from Good Rational
   Functions", arXiv:2605.11465 (v2), https://arxiv.org/abs/2605.11465. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.LocallyRepairableCode.BlockLocality
public import Papers.arxiv_2605_11465.EvalP1

import Mathlib.LinearAlgebra.Vandermonde
import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

/-!
# Good Rational Functions and Optimal LRC Construction

This module formalizes Section 3 (`LRCs from good rational functions`) of `arXiv:2605.11465v2`:
- `(r, l)`-good and good rational functions (`IsGoodRationalFor`, `IsGoodRational`, `IsGood`),
  fiber rigidity, and equivalence with `l ≤ #T¹_split(h)`;
- the pigeonhole lemma over finite fields (`exists_not_mem_range_ratEval_or_inv`) and invariance
  under inversion `h ↦ h⁻¹`;
- the optimal `(n, k, r)`-LRC construction (`goodRationalEncode`, `goodRationalCode`) in both
  cases (`none ∉ A` and `none ∈ A e`), proving injectivity, exact dimension `r * t`, minimum
  distance `(r + 1) * l - r * t - t + 2`, `r`-locality, and `TauCeti.IsOptimalLRC`.

## Main declarations

* `Papers.arxiv_2605_11465.IsGoodRationalFor`, `IsGoodRational`, `IsGood`
* `Papers.arxiv_2605_11465.isGoodRationalFor_values_injective`,
  `Papers.arxiv_2605_11465.isGoodRational_iff_le_ncard_tSplitOne`
* `Papers.arxiv_2605_11465.isGood_inv_iff`,
  `Papers.arxiv_2605_11465.isGoodRationalFor_inv_iff`,
  `Papers.arxiv_2605_11465.exists_not_mem_range_ratEval_or_inv`
* `Papers.arxiv_2605_11465.denomB`, `evalIndex`, `blockVal`, `blockParam`,
  `goodRationalEncode`, `goodRationalCode`
* `Papers.arxiv_2605_11465.injective_goodRationalEncode`, `finrank_goodRationalCode`,
  `hammingMinDist_goodRationalCode_ge`, `hasLocality_goodRationalCode`,
  `hammingMinDist_goodRationalCode`, `isOptimalLRC_goodRationalCode`

## Source correspondence

* `maina.tex` (`arXiv:2605.11465v2`), lines 327–486
  (`\label{good rational}`, pigeonhole lemma).
-/

public section

namespace Papers.arxiv_2605_11465

open scoped Polynomial

section GoodRationalDefinitions

variable {K : Type*} [Field K] [DecidableEq K]

/-- A rational function `h : RatFunc K` is `(r, l)`-good for a family
`A : Fin l → Finset (Option K)` of `l ≥ 1` pairwise disjoint `(r + 1)`-element subsets of
`ℙ¹(K) ≃ Option K` if `ratDeg h = r + 1` and `ratEval h` is constant on each block `A i`. -/
def IsGoodRationalFor (h : RatFunc K) (r l : ℕ) (A : Fin l → Finset (Option K)) : Prop :=
  ratDeg h = r + 1 ∧ 0 < l ∧ (∀ i, (A i).card = r + 1) ∧
    Pairwise (fun i j ↦ Disjoint (A i) (A j)) ∧
    (∀ i, ∃ t : Option K, ∀ x ∈ A i, ratEval h x = t)

lemma isGoodRationalFor_def (h : RatFunc K) (r l : ℕ) (A : Fin l → Finset (Option K)) :
    IsGoodRationalFor h r l A ↔
      ratDeg h = r + 1 ∧ 0 < l ∧ (∀ i, (A i).card = r + 1) ∧
        Pairwise (fun i j ↦ Disjoint (A i) (A j)) ∧
        (∀ i, ∃ t : Option K, ∀ x ∈ A i, ratEval h x = t) := by rfl

/-- A rational function `h : RatFunc K` is `(r, l)`-good if there exists a family `A` of `l`
pairwise disjoint `(r + 1)`-element subsets of `Option K` witnessing `IsGoodRationalFor h r l A`. -/
def IsGoodRational (h : RatFunc K) (r l : ℕ) : Prop :=
  ∃ A : Fin l → Finset (Option K), IsGoodRationalFor h r l A

lemma isGoodRational_def (h : RatFunc K) (r l : ℕ) :
    IsGoodRational h r l ↔ ∃ A : Fin l → Finset (Option K), IsGoodRationalFor h r l A := by rfl

/-- A rational function `h : RatFunc K` is good if there exists `b : Option K` whose fiber under
`ratEval h` has cardinality equal to `ratDeg h`. -/
def IsGood (h : RatFunc K) : Prop :=
  ∃ b : Option K, (ratFiber h b).ncard = ratDeg h

lemma isGood_def (h : RatFunc K) :
    IsGood h ↔ ∃ b : Option K, (ratFiber h b).ncard = ratDeg h := by rfl

lemma isGood_iff_tSplitOne_nonempty (h : RatFunc K) :
    IsGood h ↔ (tSplitOne h).Nonempty :=
  ⟨fun ⟨b, hb⟩ ↦ ⟨b, mem_tSplitOne_iff.mpr hb⟩, fun ⟨b, hb⟩ ↦ ⟨b, mem_tSplitOne_iff.mp hb⟩⟩

lemma IsGoodRationalFor.ratDeg_eq {h : RatFunc K} {r l : ℕ} {A : Fin l → Finset (Option K)}
    (hgood : IsGoodRationalFor h r l A) : ratDeg h = r + 1 :=
  (isGoodRationalFor_def h r l A).mp hgood |>.1

lemma IsGoodRationalFor.l_pos {h : RatFunc K} {r l : ℕ} {A : Fin l → Finset (Option K)}
    (hgood : IsGoodRationalFor h r l A) : 0 < l :=
  (isGoodRationalFor_def h r l A).mp hgood |>.2.1

lemma IsGoodRationalFor.card_eq {h : RatFunc K} {r l : ℕ} {A : Fin l → Finset (Option K)}
    (hgood : IsGoodRationalFor h r l A) (i : Fin l) : (A i).card = r + 1 :=
  ((isGoodRationalFor_def h r l A).mp hgood).2.2.1 i

lemma IsGoodRationalFor.pairwise_disjoint {h : RatFunc K} {r l : ℕ}
    {A : Fin l → Finset (Option K)} (hgood : IsGoodRationalFor h r l A) :
    Pairwise (fun i j ↦ Disjoint (A i) (A j)) :=
  ((isGoodRationalFor_def h r l A).mp hgood).2.2.2.1

lemma IsGoodRationalFor.exists_const {h : RatFunc K} {r l : ℕ} {A : Fin l → Finset (Option K)}
    (hgood : IsGoodRationalFor h r l A) (i : Fin l) :
    ∃ t : Option K, ∀ x ∈ A i, ratEval h x = t :=
  ((isGoodRationalFor_def h r l A).mp hgood).2.2.2.2 i

lemma IsGoodRationalFor.ne_C {h : RatFunc K} {r l : ℕ} {A : Fin l → Finset (Option K)}
    (hgood : IsGoodRationalFor h r l A) : ¬ ∃ c : K, h = RatFunc.C c := by
  rw [← ratDeg_pos_iff_ne_C, hgood.ratDeg_eq]
  omega

lemma IsGoodRationalFor.ne_zero {h : RatFunc K} {r l : ℕ} {A : Fin l → Finset (Option K)}
    (hgood : IsGoodRationalFor h r l A) : h ≠ 0 := by
  intro h0
  exact hgood.ne_C ⟨0, by simp [h0]⟩

lemma IsGoodRationalFor.coe_eq_ratFiber {h : RatFunc K} {r l : ℕ}
    {A : Fin l → Finset (Option K)} (hgood : IsGoodRationalFor h r l A)
    {i : Fin l} {t : Option K} (ht : ∀ x ∈ A i, ratEval h x = t) :
    (A i : Set (Option K)) = ratFiber h t := by
  have hsub : (A i : Set (Option K)) ⊆ ratFiber h t :=
    fun x hx ↦ mem_ratFiber_iff.mpr (ht x hx)
  have hle : (ratFiber h t).ncard ≤ (A i : Set (Option K)).ncard := by
    rw [Set.ncard_coe_finset, hgood.card_eq i, ← hgood.ratDeg_eq]
    exact ncard_ratFiber_le_ratDeg h hgood.ne_C t
  exact Set.eq_of_subset_of_ncard_le hsub hle (finite_ratFiber h hgood.ne_C t)

lemma IsGoodRationalFor.eq_ratFiberFin [Fintype K] {h : RatFunc K} {r l : ℕ}
    {A : Fin l → Finset (Option K)} (hgood : IsGoodRationalFor h r l A)
    {i : Fin l} {t : Option K} (ht : ∀ x ∈ A i, ratEval h x = t) :
    A i = ratFiberFin h t :=
  Finset.coe_injective (by rw [coe_ratFiberFin, hgood.coe_eq_ratFiber ht])

lemma IsGoodRationalFor.mem_tSplitOne {h : RatFunc K} {r l : ℕ}
    {A : Fin l → Finset (Option K)} (hgood : IsGoodRationalFor h r l A)
    {i : Fin l} {t : Option K} (ht : ∀ x ∈ A i, ratEval h x = t) :
    t ∈ tSplitOne h := by
  rw [mem_tSplitOne_iff, ← hgood.coe_eq_ratFiber ht, Set.ncard_coe_finset,
    hgood.card_eq i, hgood.ratDeg_eq]

lemma IsGoodRationalFor.isGood {h : RatFunc K} {r l : ℕ}
    {A : Fin l → Finset (Option K)} (hgood : IsGoodRationalFor h r l A) : IsGood h := by
  obtain ⟨t, ht⟩ := hgood.exists_const ⟨0, hgood.l_pos⟩
  exact (isGood_iff_tSplitOne_nonempty h).mpr ⟨t, hgood.mem_tSplitOne ht⟩

/-- Each recovery block `A i` coincides with `ratFiber h (t i)`, so the block values
`t : Fin l → Option K` are pairwise distinct. -/
theorem isGoodRationalFor_values_injective {h : RatFunc K} {r l : ℕ}
    {A : Fin l → Finset (Option K)} (hgood : IsGoodRationalFor h r l A)
    {t : Fin l → Option K} (ht : ∀ i, ∀ x ∈ A i, ratEval h x = t i) :
    Function.Injective t := by
  intro i j hij
  by_contra hne
  have hdisj := hgood.pairwise_disjoint hne
  have hfib : (A i : Set (Option K)) = (A j : Set (Option K)) := by
    rw [hgood.coe_eq_ratFiber (ht i), hij, ← hgood.coe_eq_ratFiber (ht j)]
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [hgood.card_eq i]; omega)
  have hxj : x ∈ A j := by
    have hx' : x ∈ (A i : Set (Option K)) := Finset.mem_coe.mpr hx
    rw [hfib] at hx'
    exact Finset.mem_coe.mp hx'
  exact Finset.disjoint_left.mp hdisj hx hxj

/-- Over a finite field `K`, a rational function `h` is `(r, l)`-good if and only if
`ratDeg h = r + 1`, `0 < l`, and `l ≤ (tSplitOne h).ncard`. -/
theorem isGoodRational_iff_le_ncard_tSplitOne [Finite K] (h : RatFunc K) (r l : ℕ) :
    IsGoodRational h r l ↔ ratDeg h = r + 1 ∧ 0 < l ∧ l ≤ (tSplitOne h).ncard := by
  have : Fintype K := Fintype.ofFinite K
  constructor
  · rintro ⟨A, hgood⟩
    refine ⟨hgood.ratDeg_eq, hgood.l_pos, ?_⟩
    classical
    let t : Fin l → Option K := fun i ↦ Classical.choose (hgood.exists_const i)
    have ht : ∀ i, ∀ x ∈ A i, ratEval h x = t i :=
      fun i ↦ Classical.choose_spec (hgood.exists_const i)
    have hinj := isGoodRationalFor_values_injective hgood ht
    let f : Fin l → tSplitOneFin h := fun i ↦
      ⟨t i, by rw [← Finset.mem_coe, coe_tSplitOneFin]; exact hgood.mem_tSplitOne (ht i)⟩
    have hf_inj : Function.Injective f := fun i j hij ↦ hinj (congrArg Subtype.val hij)
    simpa [ncard_tSplitOne_eq_card_tSplitOneFin] using Fintype.card_le_of_injective f hf_inj
  · rintro ⟨hdeg, hl, hle⟩
    rw [ncard_tSplitOne_eq_card_tSplitOneFin] at hle
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hle
    let e := S.equivFinOfCardEq hScard
    let t : Fin l → Option K := fun i ↦ (e.symm i).1
    have ht_inj : Function.Injective t := Subtype.coe_injective.comp e.symm.injective
    have ht_mem : ∀ i : Fin l, t i ∈ tSplitOne h := fun i ↦ by
      rw [← coe_tSplitOneFin, Finset.mem_coe]
      exact hSsub (e.symm i).2
    refine ⟨fun i ↦ ratFiberFin h (t i), hdeg, hl, ?_, ?_, ?_⟩
    · intro i
      rw [← ncard_ratFiber_eq_card_ratFiberFin, (mem_tSplitOne_iff).mp (ht_mem i), hdeg]
    · intro i j hij
      rw [Finset.disjoint_left]
      intro x hxi hxj
      rw [← Finset.mem_coe, coe_ratFiberFin, mem_ratFiber_iff] at hxi hxj
      exact hij (ht_inj (hxi.symm.trans hxj))
    · intro i
      refine ⟨t i, fun x hx ↦ ?_⟩
      rwa [← Finset.mem_coe, coe_ratFiberFin, mem_ratFiber_iff] at hx

end GoodRationalDefinitions

section PigeonholeAndInversion

variable {K : Type*} [Field K] [DecidableEq K]

lemma isGoodRationalFor_inv_values {h : RatFunc K} (hh : h ≠ 0) {S : Finset (Option K)}
    {t : Option K} (ht : ∀ x ∈ S, ratEval h x = t) :
    ∀ x ∈ S, ratEval h⁻¹ x = optionInv t := fun x hx ↦ by
  rw [ratEval_inv hh x, ht x hx]

/-- Inversion preserves `(r, l)`-goodness with the same recovery block family `A` and
inverted block values `optionInv ∘ t`. -/
theorem isGoodRationalFor_inv_iff (h : RatFunc K) (r l : ℕ) (A : Fin l → Finset (Option K)) :
    IsGoodRationalFor h⁻¹ r l A ↔ IsGoodRationalFor h r l A := by
  constructor <;> intro hgood
  · have hhinv : h⁻¹ ≠ 0 := hgood.ne_zero
    have hh : h ≠ 0 := fun h0 ↦ hhinv (by simp [h0])
    refine ⟨?_, hgood.l_pos, hgood.card_eq, hgood.pairwise_disjoint, fun i ↦ ?_⟩
    · rw [← ratDeg_inv hh, hgood.ratDeg_eq]
    · obtain ⟨t, ht⟩ := hgood.exists_const i
      refine ⟨optionInv t, fun x hx ↦ ?_⟩
      simpa [inv_inv] using isGoodRationalFor_inv_values hhinv ht x hx
  · have hh : h ≠ 0 := hgood.ne_zero
    refine ⟨?_, hgood.l_pos, hgood.card_eq, hgood.pairwise_disjoint, fun i ↦ ?_⟩
    · rw [ratDeg_inv hh, hgood.ratDeg_eq]
    · obtain ⟨t, ht⟩ := hgood.exists_const i
      exact ⟨optionInv t, isGoodRationalFor_inv_values hh ht⟩

theorem isGoodRational_inv_iff (h : RatFunc K) (r l : ℕ) :
    IsGoodRational h⁻¹ r l ↔ IsGoodRational h r l := by
  simp only [isGoodRational_def, isGoodRationalFor_inv_iff]

private lemma ratFiber_inv_eq (h : RatFunc K) (hh : h ≠ 0) (b : Option K) :
    ratFiber h⁻¹ b = ratFiber h (optionInv b) := by
  ext a
  simp only [mem_ratFiber_iff, ratEval_inv hh a]
  exact ⟨fun ha ↦ by rw [← optionInv_involutive (ratEval h a), ha],
    fun ha ↦ by rw [ha, optionInv_involutive]⟩

/-- Inversion preserves the property of being a good rational function. -/
theorem isGood_inv_iff (h : RatFunc K) :
    IsGood h⁻¹ ↔ IsGood h := by
  by_cases hh : h = 0
  · subst hh; simp [IsGood]
  · simp only [isGood_def, ratDeg_inv hh]
    exact ⟨fun ⟨b, hb⟩ ↦ ⟨optionInv b, by rwa [← ratFiber_inv_eq h hh b]⟩,
      fun ⟨b, hb⟩ ↦ ⟨optionInv b, by rwa [ratFiber_inv_eq h hh (optionInv b),
        optionInv_involutive b]⟩⟩

/-- **Pigeonhole lemma (`maina.tex:377`)**: if `h` is good over a finite field `K` and
`2 ≤ ratDeg h`, then there exists `b : K` omitted from either `ratEval h` or `ratEval h⁻¹`. -/
theorem exists_not_mem_range_ratEval_or_inv [Finite K] {h : RatFunc K}
    (hgood : IsGood h) (hdeg : 2 ≤ ratDeg h) :
    ∃ b : K, (∀ a : Option K, ratEval h a ≠ some b) ∨
      (∀ a : Option K, ratEval h⁻¹ a ≠ some b) := by
  have : Fintype K := Fintype.ofFinite K
  have hh : h ≠ 0 := fun h0 ↦ by
    have : ratDeg h = 0 := ratDeg_eq_zero_iff.mpr ⟨0, by simp [h0]⟩
    omega
  obtain ⟨p₀, hp₀⟩ := hgood
  have hcard : 1 < (ratFiberFin h p₀).card := by
    rw [← ncard_ratFiber_eq_card_ratFiberFin, hp₀]
    omega
  obtain ⟨a₁, ha₁, a₂, ha₂, hne⟩ := Finset.one_lt_card.mp hcard
  rw [← Finset.mem_coe, coe_ratFiberFin, mem_ratFiber_iff] at ha₁ ha₂
  have hnot_inj : ¬ Function.Injective (ratEval h) := fun hinj ↦ hne (hinj (ha₁.trans ha₂.symm))
  have hnot_surj : ¬ Function.Surjective (ratEval h) := by
    rwa [← Finite.injective_iff_surjective]
  rw [Function.Surjective] at hnot_surj
  push Not at hnot_surj
  obtain ⟨u, hu⟩ := hnot_surj
  cases u with
  | some b => exact ⟨b, Or.inl hu⟩
  | none =>
      refine ⟨0, Or.inr fun a ha ↦ ?_⟩
      rw [ratEval_inv hh a] at ha
      cases hval : ratEval h a with
      | none => exact absurd hval (hu a)
      | some c =>
          rw [hval] at ha
          by_cases hc : c = 0
          · subst hc; simp at ha
          · rw [optionInv_some_ne_zero hc, Option.some.injEq] at ha
            exact inv_ne_zero hc ha

/-- Sharpness check for `exists_not_mem_range_ratEval_or_inv`: `RatFunc.X` is good of degree `1`,
yet both `ratEval X` and `ratEval X⁻¹` hit every point of `Option K`. -/
theorem ratDeg_X_eq_one_and_surjective_eval :
    ratDeg (RatFunc.X : RatFunc K) = 1 ∧ IsGood (RatFunc.X : RatFunc K) ∧
      Function.Surjective (ratEval (RatFunc.X : RatFunc K)) ∧
      Function.Surjective (ratEval (RatFunc.X : RatFunc K)⁻¹) := by
  have hdeg : ratDeg (RatFunc.X : RatFunc K) = 1 := by
    rw [ratDeg_def, RatFunc.num_X, RatFunc.denom_X]; simp
  have hgood : IsGood (RatFunc.X : RatFunc K) := by
    refine ⟨none, ?_⟩
    have hfib : ratFiber (RatFunc.X : RatFunc K) none = {none} := by
      ext a; simp [mem_ratFiber_iff]
    rw [hfib, Set.ncard_singleton, hdeg]
  exact ⟨hdeg, hgood, fun b ↦ ⟨b, ratEval_X b⟩, fun b ↦ ⟨optionInv b, by
    rw [ratEval_inv RatFunc.X_ne_zero, ratEval_X, optionInv_involutive]⟩⟩

end PigeonholeAndInversion

section EvalIndex

/-- Coordinate index type `A = ⋃ i : Fin l, A i` in `Option K ≃ ℙ¹(K)`. -/
abbrev evalIndex {K : Type*} {l : ℕ} (A : Fin l → Finset (Option K)) : Type _ :=
  {u : Option K // ∃ i : Fin l, u ∈ A i}

lemma evalIndex_def {K : Type*} {l : ℕ} (A : Fin l → Finset (Option K)) :
    evalIndex A = {u : Option K // ∃ i : Fin l, u ∈ A i} := by rfl

lemma card_evalIndex {K : Type*} [Fintype K] [DecidableEq K] {r l : ℕ}
    {A : Fin l → Finset (Option K)}
    (hcard : ∀ i, (A i).card = r + 1)
    (hdisj : Pairwise (fun i j ↦ Disjoint (A i) (A j))) :
    Fintype.card (evalIndex A) = (r + 1) * l := by
  let U : Finset (Option K) := Finset.univ.biUnion A
  have heq : evalIndex A ≃ {u : Option K // u ∈ U} :=
    Equiv.subtypeEquivRight (by simp [U])
  rw [Fintype.card_congr heq, Fintype.card_coe,
    Finset.card_biUnion (fun i _ j _ hij ↦ hdisj hij)]
  simp [hcard, mul_comm]

end EvalIndex

section MainConstruction

variable {K : Type*} [Field K]

/-- The shifted denominator polynomial `f - C b * g` associated with `h = f / g` and `b : K`. -/
noncomputable def denomB (h : RatFunc K) (b : K) : K[X] :=
  h.num - Polynomial.C b * h.denom

lemma denomB_def (h : RatFunc K) (b : K) :
    denomB h b = h.num - Polynomial.C b * h.denom := by rfl

/-- The cleared numerator polynomial
`Q(X) = ∑ i j, a (i, j) * g(X)^j * denomB(X)^(t - 1 - j) * X^i` associated with a message
`a : Fin r × Fin t → K` (`maina.tex:447-468`). -/
noncomputable def clearedPoly (h : RatFunc K) (r t : ℕ) (b : K)
    (a : Fin r × Fin t → K) : K[X] :=
  ∑ i : Fin r, ∑ j : Fin t,
    Polynomial.C (a (i, j)) * h.denom ^ (j : ℕ) *
      (denomB h b) ^ (t - 1 - (j : ℕ)) * Polynomial.X ^ (i : ℕ)

lemma clearedPoly_def (h : RatFunc K) (r t : ℕ) (b : K) (a : Fin r × Fin t → K) :
    clearedPoly h r t b a =
      ∑ i : Fin r, ∑ j : Fin t,
        Polynomial.C (a (i, j)) * h.denom ^ (j : ℕ) *
          (denomB h b) ^ (t - 1 - (j : ℕ)) * Polynomial.X ^ (i : ℕ) := by rfl

section ConstructionAPI

variable [DecidableEq K]

lemma natDegree_denomB {h : RatFunc K} {r : ℕ} {b : K}
    (hdeg : ratDeg h = r + 1) (hbnone : ratEval h none ≠ some b) :
    (denomB h b).natDegree = r + 1 := by
  rw [denomB_def]
  rw [ratDeg_def] at hdeg
  rcases lt_trichotomy h.num.natDegree h.denom.natDegree with hlt | heq | hgt
  · have hden_deg : h.denom.natDegree = r + 1 := by omega
    have hev_none : ratEval h none = some 0 := by
      rw [ratEval_none]
      simp [hlt.le, hlt]
    have hb0 : b ≠ 0 := fun h0 ↦ hbnone (h0 ▸ hev_none)
    have hCmul : (Polynomial.C b * h.denom).natDegree = r + 1 := by
      rw [Polynomial.natDegree_C_mul hb0, hden_deg]
    rw [Polynomial.natDegree_sub_eq_right_of_natDegree_lt
      ((hlt.trans_eq hden_deg).trans_eq hCmul.symm), hCmul]
  · have hnum_deg : h.num.natDegree = r + 1 := by omega
    have hden_deg : h.denom.natDegree = r + 1 := by omega
    have hev_none : ratEval h none = some (h.num.leadingCoeff / h.denom.leadingCoeff) := by
      rw [ratEval_none]
      simp [heq]
    have hdiv_ne : h.num.leadingCoeff / h.denom.leadingCoeff ≠ b :=
      fun hd ↦ hbnone (hev_none.trans (congrArg some hd))
    have hlc_den : h.denom.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr h.denom_ne_zero
    have hcoeff_ne : (h.num - Polynomial.C b * h.denom).coeff (r + 1) ≠ 0 := by
      rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, ← hnum_deg, Polynomial.coeff_natDegree,
        hnum_deg, ← hden_deg, Polynomial.coeff_natDegree]
      exact fun h0 ↦ hdiv_ne ((div_eq_iff hlc_den).mpr (sub_eq_zero.mp h0))
    have hle_deg : (h.num - Polynomial.C b * h.denom).natDegree ≤ r + 1 :=
      (Polynomial.natDegree_sub_le _ _).trans
        (max_le hnum_deg.le ((Polynomial.natDegree_C_mul_le b h.denom).trans hden_deg.le))
    exact le_antisymm hle_deg (Polynomial.le_natDegree_of_ne_zero hcoeff_ne)
  · have hnum_deg : h.num.natDegree = r + 1 := by omega
    have hCmul_lt : (Polynomial.C b * h.denom).natDegree < h.num.natDegree :=
      (Polynomial.natDegree_C_mul_le b h.denom).trans_lt hgt
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hCmul_lt, hnum_deg]

lemma denomB_ne_zero {h : RatFunc K} {r : ℕ} {b : K}
    (hdeg : ratDeg h = r + 1) (hbnone : ratEval h none ≠ some b) :
    denomB h b ≠ 0 :=
  Polynomial.ne_zero_of_natDegree_gt (n := 0) (by rw [natDegree_denomB hdeg hbnone]; omega)

lemma eval_denomB_ne_zero {h : RatFunc K} {b : K}
    (hb : ∀ a : Option K, ratEval h a ≠ some b) (x : K) :
    (denomB h b).eval x ≠ 0 := by
  rw [denomB_def, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
  by_cases hgx : h.denom.eval x = 0
  · obtain ⟨u, v, huv⟩ := RatFunc.isCoprime_num_denom h
    have huvx := congrArg (Polynomial.eval x) huv
    simp only [Polynomial.eval_add, Polynomial.eval_mul, hgx, mul_zero, add_zero,
      Polynomial.eval_one] at huvx
    simpa [hgx] using right_ne_zero_of_mul (huvx.symm ▸ one_ne_zero)
  · have hbx := hb (some x)
    rw [ratEval_some] at hbx
    simp only [hgx, ↓reduceIte] at hbx
    exact fun h0 ↦ hbx (congrArg some ((div_eq_iff hgx).mpr (sub_eq_zero.mp h0)))

/-- The constant value `t_m ∈ Option K` taken by `h` on the `m`-th recovery block `A m`. -/
noncomputable def blockVal (h : RatFunc K) {r l : ℕ} {A : Fin l → Finset (Option K)}
    (hgood : IsGoodRationalFor h r l A) (m : Fin l) : Option K :=
  Classical.choose (hgood.exists_const m)

lemma blockVal_def (h : RatFunc K) {r l : ℕ} {A : Fin l → Finset (Option K)}
    (hgood : IsGoodRationalFor h r l A) (m : Fin l) :
    blockVal h hgood m = Classical.choose (hgood.exists_const m) := by rfl

lemma ratEval_eq_blockVal {h : RatFunc K} {r l : ℕ} {A : Fin l → Finset (Option K)}
    (hgood : IsGoodRationalFor h r l A) {m : Fin l} {u : Option K} (hu : u ∈ A m) :
    ratEval h u = blockVal h hgood m :=
  Classical.choose_spec (hgood.exists_const m) u hu

lemma blockVal_injective {h : RatFunc K} {r l : ℕ} {A : Fin l → Finset (Option K)}
    (hgood : IsGoodRationalFor h r l A) :
    Function.Injective (blockVal h hgood) :=
  isGoodRationalFor_values_injective hgood fun _ _ hx ↦ ratEval_eq_blockVal hgood hx

lemma blockVal_ne_some {h : RatFunc K} {r l : ℕ} {A : Fin l → Finset (Option K)}
    (hgood : IsGoodRationalFor h r l A) {b : K}
    (hb : ∀ a : Option K, ratEval h a ≠ some b) (m : Fin l) :
    blockVal h hgood m ≠ some b := by
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (by rw [hgood.card_eq m]; omega)
  rw [← ratEval_eq_blockVal hgood hu]
  exact hb u

/-- The block ratio `d_m = (t_m - b)⁻¹` (`0` when `t_m = none`) on block `A m`. -/
noncomputable def blockParam (h : RatFunc K) {r l : ℕ} {A : Fin l → Finset (Option K)}
    (hgood : IsGoodRationalFor h r l A) (b : K) (m : Fin l) : K :=
  match blockVal h hgood m with
  | none => 0
  | some y => (y - b)⁻¹

lemma blockParam_def (h : RatFunc K) {r l : ℕ} {A : Fin l → Finset (Option K)}
    (hgood : IsGoodRationalFor h r l A) (b : K) (m : Fin l) :
    blockParam h hgood b m =
      match blockVal h hgood m with
      | none => 0
      | some y => (y - b)⁻¹ := by rfl

lemma blockParam_eq_zero_of_none {h : RatFunc K} {r l : ℕ} {A : Fin l → Finset (Option K)}
    (hgood : IsGoodRationalFor h r l A) {b : K} {m : Fin l}
    (hm : blockVal h hgood m = none) : blockParam h hgood b m = 0 := by
  rw [blockParam_def, hm]

lemma blockParam_eq_inv_of_some {h : RatFunc K} {r l : ℕ} {A : Fin l → Finset (Option K)}
    (hgood : IsGoodRationalFor h r l A) {b y : K} {m : Fin l}
    (hm : blockVal h hgood m = some y) : blockParam h hgood b m = (y - b)⁻¹ := by
  rw [blockParam_def, hm]

lemma blockParam_injective {h : RatFunc K} {r l : ℕ} {A : Fin l → Finset (Option K)}
    (hgood : IsGoodRationalFor h r l A) {b : K}
    (hb : ∀ a : Option K, ratEval h a ≠ some b) :
    Function.Injective (blockParam h hgood b) := by
  intro m₁ m₂ hm
  apply blockVal_injective hgood
  have h1 := blockVal_ne_some hgood hb m₁
  have h2 := blockVal_ne_some hgood hb m₂
  cases hv₁ : blockVal h hgood m₁ <;> cases hv₂ : blockVal h hgood m₂
  · rfl
  · rename_i y₂
    rw [blockParam_eq_zero_of_none hgood hv₁, blockParam_eq_inv_of_some hgood hv₂] at hm
    exact absurd hm.symm (inv_ne_zero (sub_ne_zero.mpr (by simpa [hv₂] using h2)))
  · rename_i y₁
    rw [blockParam_eq_inv_of_some hgood hv₁, blockParam_eq_zero_of_none hgood hv₂] at hm
    exact absurd hm (inv_ne_zero (sub_ne_zero.mpr (by simpa [hv₁] using h1)))
  · rename_i y₁ y₂
    rw [blockParam_eq_inv_of_some hgood hv₁, blockParam_eq_inv_of_some hgood hv₂] at hm
    rw [sub_left_inj.mp (inv_injective hm)]

lemma eval_denom_div_denomB_eq_blockParam {h : RatFunc K} {r l : ℕ}
    {A : Fin l → Finset (Option K)} (hgood : IsGoodRationalFor h r l A) {b : K}
    (hb : ∀ a : Option K, ratEval h a ≠ some b) {m : Fin l} {x : K} (hx : some x ∈ A m) :
    h.denom.eval x / (denomB h b).eval x = blockParam h hgood b m := by
  have hev : ratEval h (some x) = blockVal h hgood m := ratEval_eq_blockVal hgood hx
  rw [ratEval_some] at hev
  by_cases hgx : h.denom.eval x = 0
  · simp only [hgx, ↓reduceIte] at hev
    rw [hgx, zero_div, blockParam_eq_zero_of_none hgood hev.symm]
  · simp only [hgx, ↓reduceIte] at hev
    rw [blockParam_eq_inv_of_some hgood hev.symm, denomB_def, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_C]
    have hdb : h.num.eval x / h.denom.eval x - b ≠ 0 := by
      have hb' := hb (some x)
      rw [ratEval_some] at hb'
      simp only [hgx, ↓reduceIte] at hb'
      exact sub_ne_zero.mpr (by simpa using hb')
    have hden_sub : h.num.eval x - b * h.denom.eval x =
        (h.num.eval x / h.denom.eval x - b) * h.denom.eval x := by field_simp [hgx]
    rw [hden_sub]
    field_simp [hgx, hdb]

lemma coeff_denom_eq_blockParam_mul_coeff_denomB {h : RatFunc K} {r l : ℕ}
    {A : Fin l → Finset (Option K)} (hgood : IsGoodRationalFor h r l A) {b : K}
    (hbnone : ratEval h none ≠ some b) {e : Fin l} (he : none ∈ A e) :
    h.denom.coeff (r + 1) = blockParam h hgood b e * (denomB h b).coeff (r + 1) := by
  have hdeg := hgood.ratDeg_eq
  rw [ratDeg_def] at hdeg
  have hval : ratEval h none = blockVal h hgood e := ratEval_eq_blockVal hgood he
  rcases lt_trichotomy h.num.natDegree h.denom.natDegree with hlt | heq | hgt
  · have hden_deg : h.denom.natDegree = r + 1 := by omega
    have hev_none : ratEval h none = some 0 := by rw [ratEval_none]; simp [hlt.le, hlt]
    have hb0 : b ≠ 0 := fun h0 ↦ hbnone (h0 ▸ hev_none)
    rw [blockParam_eq_inv_of_some hgood (hval.symm.trans hev_none), denomB_def,
      Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_eq_zero_of_natDegree_lt (hlt.trans_eq hden_deg), zero_sub, zero_sub]
    field_simp [hb0]
  · have hnum_deg : h.num.natDegree = r + 1 := by omega
    have hden_deg : h.denom.natDegree = r + 1 := by omega
    have hev_none : ratEval h none = some (h.num.leadingCoeff / h.denom.leadingCoeff) := by
      rw [ratEval_none]; simp [heq]
    have hdiv_ne : h.num.leadingCoeff / h.denom.leadingCoeff - b ≠ 0 :=
      fun h0 ↦ hbnone (hev_none.trans (congrArg some (sub_eq_zero.mp h0)))
    have hlc_den : h.denom.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr h.denom_ne_zero
    have hdiv_eq : h.num.leadingCoeff / h.denom.leadingCoeff - b =
        (h.num.leadingCoeff - b * h.denom.leadingCoeff) / h.denom.leadingCoeff := by
      field_simp [hlc_den]
    have hsub_ne : h.num.leadingCoeff - b * h.denom.leadingCoeff ≠ 0 := fun h0 ↦
      hdiv_ne (by rw [hdiv_eq, h0, zero_div])
    have hsub_ne' : h.num.leadingCoeff - h.denom.leadingCoeff * b ≠ 0 := by
      rwa [mul_comm h.denom.leadingCoeff b]
    rw [blockParam_eq_inv_of_some hgood (hval.symm.trans hev_none), denomB_def,
      Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      show h.num.coeff (r + 1) = h.num.leadingCoeff by rw [← hnum_deg]; rfl,
      show h.denom.coeff (r + 1) = h.denom.leadingCoeff by rw [← hden_deg]; rfl,
      hdiv_eq, inv_div]
    field_simp [hlc_den, hsub_ne']
  · have hnum_deg : h.num.natDegree = r + 1 := by omega
    have hev_none : ratEval h none = none := by rw [ratEval_none]; simp [hgt]
    rw [blockParam_eq_zero_of_none hgood (hval.symm.trans hev_none), zero_mul,
      Polynomial.coeff_eq_zero_of_natDegree_lt (hgt.trans_eq hnum_deg)]

/-- The `K`-linear encoding map `(Fin r × Fin t → K) →ₗ[K] (evalIndex A → K)` of the good
rational LRC construction (`\ref{main construction}`). -/
noncomputable def goodRationalEncode (h : RatFunc K) {r l : ℕ} (hr : 1 ≤ r) (t : ℕ)
    {A : Fin l → Finset (Option K)} (hgood : IsGoodRationalFor h r l A) (b : K) :
    (Fin r × Fin t → K) →ₗ[K] (evalIndex A → K) where
  toFun a u :=
    match hu : u.1 with
    | some x =>
        ∑ i : Fin r, ∑ j : Fin t,
          a (i, j) * (h.denom.eval x / (denomB h b).eval x) ^ (j : ℕ) * x ^ (i : ℕ)
    | none =>
        let e : Fin l := Classical.choose (hu ▸ u.2)
        ∑ j : Fin t,
          a (⟨r - 1, Nat.sub_lt hr zero_lt_one⟩, j) * blockParam h hgood b e ^ (j : ℕ)
  map_add' a₁ a₂ := by
    ext ⟨u1, hu⟩
    cases u1 with
    | some x =>
        dsimp only [Pi.add_apply]
        simp only [add_mul, Finset.sum_add_distrib]
    | none =>
        dsimp only [Pi.add_apply]
        simp only [add_mul, Finset.sum_add_distrib]
  map_smul' c a := by
    ext ⟨u1, hu⟩
    cases u1 with
    | some x =>
        dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
    | none =>
        dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring

lemma goodRationalEncode_def (h : RatFunc K) {r l : ℕ} (hr : 1 ≤ r) (t : ℕ)
    {A : Fin l → Finset (Option K)} (hgood : IsGoodRationalFor h r l A) (b : K) :
    ⇑(goodRationalEncode h hr t hgood b) =
      fun a u ↦
        match hu : u.1 with
        | some x =>
            ∑ i : Fin r, ∑ j : Fin t,
              a (i, j) * (h.denom.eval x / (denomB h b).eval x) ^ (j : ℕ) * x ^ (i : ℕ)
        | none =>
            let e : Fin l := Classical.choose (hu ▸ u.2)
            ∑ j : Fin t,
              a (⟨r - 1, Nat.sub_lt hr zero_lt_one⟩, j) * blockParam h hgood b e ^ (j : ℕ) := by
  rfl

@[simp]
lemma goodRationalEncode_apply_some (h : RatFunc K) {r l : ℕ} (hr : 1 ≤ r) (t : ℕ)
    {A : Fin l → Finset (Option K)} (hgood : IsGoodRationalFor h r l A) (b : K)
    (a : Fin r × Fin t → K) (x : K) (hx : ∃ i : Fin l, some x ∈ A i) :
    goodRationalEncode h hr t hgood b a ⟨some x, hx⟩ =
      ∑ i : Fin r, ∑ j : Fin t,
        a (i, j) * (h.denom.eval x / (denomB h b).eval x) ^ (j : ℕ) * x ^ (i : ℕ) := by rfl

lemma goodRationalEncode_apply_none {h : RatFunc K} {r l : ℕ} (hr : 1 ≤ r) (t : ℕ)
    {A : Fin l → Finset (Option K)} (hgood : IsGoodRationalFor h r l A) (b : K)
    (a : Fin r × Fin t → K) {e : Fin l} (he : none ∈ A e) {u : evalIndex A} (hu : u.1 = none) :
    goodRationalEncode h hr t hgood b a u =
      ∑ j : Fin t,
        a (⟨r - 1, Nat.sub_lt hr zero_lt_one⟩, j) * blockParam h hgood b e ^ (j : ℕ) := by
  cases u with
  | mk v hv =>
    dsimp only at hu
    subst hu
    change (let e' : Fin l := Classical.choose hv;
      ∑ j : Fin t,
        a (⟨r - 1, Nat.sub_lt hr zero_lt_one⟩, j) * blockParam h hgood b e' ^ (j : ℕ)) = _
    set e' := Classical.choose hv
    have he_eq : e' = e := by
      by_contra hne
      exact Finset.disjoint_left.mp (hgood.pairwise_disjoint hne) (Classical.choose_spec hv) he
    rw [he_eq]

lemma goodRationalEncode_apply_of_mem_some {h : RatFunc K} {r l : ℕ} (hr : 1 ≤ r) (t : ℕ)
    {A : Fin l → Finset (Option K)} (hgood : IsGoodRationalFor h r l A) {b : K}
    (hb : ∀ a : Option K, ratEval h a ≠ some b) (a : Fin r × Fin t → K)
    {m : Fin l} {x : K} (hx : some x ∈ A m) (hx' : ∃ i : Fin l, some x ∈ A i) :
    goodRationalEncode h hr t hgood b a ⟨some x, hx'⟩ =
      ∑ i : Fin r, ∑ j : Fin t,
        a (i, j) * blockParam h hgood b m ^ (j : ℕ) * x ^ (i : ℕ) := by
  rw [goodRationalEncode_apply_some, eval_denom_div_denomB_eq_blockParam hgood hb hx]

/-- The linear locally recoverable code constructed from an `(r, l)`-good rational function `h`
and shifted denominator `h.num - b * h.denom` (`\ref{main construction}`). -/
noncomputable def goodRationalCode (h : RatFunc K) {r l : ℕ} (hr : 1 ≤ r) (t : ℕ)
    {A : Fin l → Finset (Option K)} (hgood : IsGoodRationalFor h r l A) (b : K) :
    TauCeti.LinearCode K (evalIndex A) :=
  LinearMap.range (goodRationalEncode h hr t hgood b)

lemma goodRationalCode_def (h : RatFunc K) {r l : ℕ} (hr : 1 ≤ r) (t : ℕ)
    {A : Fin l → Finset (Option K)} (hgood : IsGoodRationalFor h r l A) (b : K) :
    goodRationalCode h hr t hgood b =
      LinearMap.range (goodRationalEncode h hr t hgood b) := by rfl

@[simp]
lemma mem_goodRationalCode_iff {h : RatFunc K} {r l : ℕ} (hr : 1 ≤ r) (t : ℕ)
    {A : Fin l → Finset (Option K)} (hgood : IsGoodRationalFor h r l A) (b : K)
    {w : evalIndex A → K} :
    w ∈ goodRationalCode h hr t hgood b ↔
      ∃ a : Fin r × Fin t → K, goodRationalEncode h hr t hgood b a = w := by
  rw [goodRationalCode_def, LinearMap.mem_range]

/-- Explicit Case (i) formula (`maina.tex:401-405`): when `none ∉ A m` for all `m`, every
coordinate of `evalIndex A` is finite `some x` and codewords are evaluations `h_a(x)`. -/
theorem mem_goodRationalCode_case_one_iff {h : RatFunc K} {r l : ℕ} (hr : 1 ≤ r) (t : ℕ)
    {A : Fin l → Finset (Option K)} (hgood : IsGoodRationalFor h r l A) (b : K)
    (hno : ∀ m : Fin l, none ∉ A m) {w : evalIndex A → K} :
    w ∈ goodRationalCode h hr t hgood b ↔
      ∃ a : Fin r × Fin t → K, ∀ x : K, ∀ hx : ∃ i : Fin l, some x ∈ A i,
        w ⟨some x, hx⟩ = ∑ i : Fin r, ∑ j : Fin t,
          a (i, j) * (h.denom.eval x / (denomB h b).eval x) ^ (j : ℕ) * x ^ (i : ℕ) := by
  rw [mem_goodRationalCode_iff]
  refine exists_congr fun a ↦ ⟨fun ha x hx ↦ ha ▸ goodRationalEncode_apply_some .., fun ha ↦ ?_⟩
  ext ⟨u, hu⟩
  cases u with
  | none => obtain ⟨m, hm⟩ := hu; exact absurd hm (hno m)
  | some x => rw [goodRationalEncode_apply_some, ha x hu]

/-- Explicit Case (ii) formula (`maina.tex:407-418`): when `none ∈ A e`, codewords evaluate `h_a(x)`
on finite points `some x ∈ A` and equal `c_∞ = ∑ j, a (⟨r - 1, _⟩, j) * d_e ^ j` at `none`. -/
theorem mem_goodRationalCode_case_two_iff {h : RatFunc K} {r l : ℕ} (hr : 1 ≤ r) (t : ℕ)
    {A : Fin l → Finset (Option K)} (hgood : IsGoodRationalFor h r l A) (b : K)
    {e : Fin l} (he : none ∈ A e) {w : evalIndex A → K} :
    w ∈ goodRationalCode h hr t hgood b ↔
      ∃ a : Fin r × Fin t → K,
        (∀ x : K, ∀ hx : ∃ i : Fin l, some x ∈ A i,
          w ⟨some x, hx⟩ = ∑ i : Fin r, ∑ j : Fin t,
            a (i, j) * (h.denom.eval x / (denomB h b).eval x) ^ (j : ℕ) * x ^ (i : ℕ)) ∧
        w ⟨none, ⟨e, he⟩⟩ = ∑ j : Fin t,
          a (⟨r - 1, Nat.sub_lt hr zero_lt_one⟩, j) * blockParam h hgood b e ^ (j : ℕ) := by
  rw [mem_goodRationalCode_iff]
  refine exists_congr fun a ↦ ⟨fun ha ↦ ⟨fun x hx ↦ ha ▸ goodRationalEncode_apply_some ..,
    ha ▸ goodRationalEncode_apply_none hr t hgood b a he rfl⟩, fun ⟨hfin, hinf⟩ ↦ ?_⟩
  ext ⟨u, hu⟩
  cases u with
  | some x => rw [goodRationalEncode_apply_some, hfin x hu]
  | none => rw [goodRationalEncode_apply_none hr t hgood b a he rfl, hinf]

end ConstructionAPI

section MainTheorems

private lemma eq_zero_of_degree_lt_of_eval_finset_eq_zero {p : K[X]} {S : Finset K}
    (hdeg : p.degree < (S.card : WithBot ℕ)) (heval : ∀ x ∈ S, p.eval x = 0) : p = 0 := by
  classical
  by_contra hp0
  have hsub : S ⊆ p.roots.toFinset := fun x hx ↦
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp0).mpr (heval x hx))
  have hle : S.card ≤ p.natDegree :=
    (Finset.card_le_card hsub).trans
      ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' p))
  have hdeg_le : (S.card : WithBot ℕ) ≤ p.degree := by
    rw [Polynomial.degree_eq_natDegree hp0]
    exact Nat.cast_le.mpr hle
  exact not_lt.mpr hdeg_le hdeg

private noncomputable def blockPoly {r : ℕ} (c : Fin r → K) : K[X] :=
  ∑ i : Fin r, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)

private lemma degree_blockPoly_lt {r : ℕ} (c : Fin r → K) :
    (blockPoly c).degree < (r : WithBot ℕ) := by
  refine (Polynomial.degree_sum_le Finset.univ _).trans_lt
    ((Finset.sup_lt_iff (WithBot.bot_lt_coe r)).mpr fun i _ ↦ ?_)
  exact (Polynomial.degree_C_mul_X_pow_le (i : ℕ) (c i)).trans_lt (WithBot.coe_lt_coe.mpr i.2)

private lemma coeff_blockPoly {r : ℕ} (c : Fin r → K) (i : Fin r) :
    (blockPoly c).coeff (i : ℕ) = c i := by
  classical
  rw [blockPoly, Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hij
    have hne : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h.symm)
    simp [hne]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma eval_blockPoly {r : ℕ} (c : Fin r → K) (x : K) :
    (blockPoly c).eval x = ∑ i : Fin r, c i * x ^ (i : ℕ) := by
  simp [blockPoly, Polynomial.eval_finsetSum]

private lemma degree_lt_sub_one_of_coeff_eq_zero {p : K[X]} {r : ℕ} (hr : 1 ≤ r)
    (hdeg : p.degree < (r : WithBot ℕ)) (hcoeff : p.coeff (r - 1) = 0) :
    p.degree < ((r - 1 : ℕ) : WithBot ℕ) := by
  by_cases hp0 : p = 0
  · subst hp0; simp
  · have hnat : p.natDegree < r := (Polynomial.natDegree_lt_iff_degree_lt hp0).mpr hdeg
    have hne : p.natDegree ≠ r - 1 := fun heq ↦ by
      rw [← heq] at hcoeff
      exact Polynomial.leadingCoeff_ne_zero.mpr hp0 hcoeff
    rw [Polynomial.degree_eq_natDegree hp0]
    exact Nat.cast_lt.mpr (by omega)

private noncomputable def finBlockSet {l : ℕ} (A : Fin l → Finset (Option K)) (m : Fin l) :
    Finset K :=
  (A m).preimage some (fun _ _ _ _ h ↦ Option.some.inj h)

omit [Field K] in
private lemma mem_finBlockSet_iff {l : ℕ} {A : Fin l → Finset (Option K)} {m : Fin l} {x : K} :
    x ∈ finBlockSet A m ↔ some x ∈ A m := Finset.mem_preimage

private lemma card_finBlockSet {r l : ℕ} {A : Fin l → Finset (Option K)}
    (hcard : ∀ i, (A i).card = r + 1) (m : Fin l) :
    (none ∉ A m → (finBlockSet A m).card = r + 1) ∧
      (none ∈ A m → (finBlockSet A m).card = r) := by
  classical
  have himg : (finBlockSet A m).image some = (A m).erase none := by
    ext u
    cases u with
    | none => simp
    | some x => simp [mem_finBlockSet_iff]
  have hceq : (finBlockSet A m).card = ((A m).erase none).card := by
    rw [← himg, Finset.card_image_of_injective _ (Option.some_injective K)]
  rw [hceq]
  exact ⟨fun h ↦ by rw [Finset.erase_eq_of_notMem h, hcard m],
    fun h ↦ by rw [Finset.card_erase_of_mem h, hcard m]; omega⟩

/-- **Theorem `\ref{main construction}` (injectivity, `maina.tex:430-445`)**:
for `1 ≤ r` and `t ≤ l`, `goodRationalEncode` is injective. -/
theorem injective_goodRationalEncode [DecidableEq K] {h : RatFunc K} {r l : ℕ} (hr : 1 ≤ r)
    {t : ℕ} (htl : t ≤ l) {A : Fin l → Finset (Option K)} (hgood : IsGoodRationalFor h r l A)
    {b : K} (hb : ∀ a : Option K, ratEval h a ≠ some b) :
    Function.Injective (goodRationalEncode h hr t hgood b) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  have hblock : ∀ m : Fin l, ∀ i : Fin r,
      ∑ j : Fin t, a (i, j) * blockParam h hgood b m ^ (j : ℕ) = 0 := by
    intro m
    let c : Fin r → K := fun i ↦ ∑ j : Fin t, a (i, j) * blockParam h hgood b m ^ (j : ℕ)
    let P : K[X] := blockPoly c
    have hPeval : ∀ x ∈ finBlockSet A m, P.eval x = 0 := by
      intro x hx
      rw [mem_finBlockSet_iff] at hx
      have ha0 := congrFun ha ⟨some x, m, hx⟩
      rw [goodRationalEncode_apply_of_mem_some hr t hgood hb a hx ⟨m, hx⟩] at ha0
      simpa [P, eval_blockPoly, c, Finset.sum_mul] using ha0
    have hP0 : P = 0 := by
      by_cases hnone : none ∈ A m
      · have hc_top : P.coeff (r - 1) = 0 := by
          change (blockPoly c).coeff (⟨r - 1, Nat.sub_lt hr zero_lt_one⟩ : Fin r) = 0
          rw [coeff_blockPoly]
          have ha0 := congrFun ha ⟨none, m, hnone⟩
          rwa [goodRationalEncode_apply_none hr t hgood b a hnone rfl] at ha0
        have hcard := (card_finBlockSet hgood.card_eq m).2 hnone
        exact eq_zero_of_degree_lt_of_eval_finset_eq_zero
          ((degree_lt_sub_one_of_coeff_eq_zero hr (degree_blockPoly_lt c) hc_top).trans
            (Nat.cast_lt.mpr (by omega))) hPeval
      · have hcard := (card_finBlockSet hgood.card_eq m).1 hnone
        exact eq_zero_of_degree_lt_of_eval_finset_eq_zero
          ((degree_blockPoly_lt c).trans (Nat.cast_lt.mpr (by omega))) hPeval
    intro i
    simpa [P, coeff_blockPoly] using congrArg (fun p : K[X] ↦ p.coeff (i : ℕ)) hP0
  ext ⟨i, j⟩
  have hd'_inj : Function.Injective (fun m : Fin t ↦ blockParam h hgood b (Fin.castLE htl m)) :=
    (blockParam_injective hgood hb).comp (Fin.castLE_injective htl)
  exact congrFun (Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero hd'_inj
    fun m ↦ hblock (Fin.castLE htl m) i) j

/-- **Theorem `\ref{main construction}` (dimension, `maina.tex:445`)**:
`Module.finrank K (goodRationalCode h hr t hgood b) = r * t`. -/
theorem finrank_goodRationalCode [DecidableEq K] {h : RatFunc K} {r l : ℕ} (hr : 1 ≤ r)
    {t : ℕ} (htl : t ≤ l) {A : Fin l → Finset (Option K)} (hgood : IsGoodRationalFor h r l A)
    {b : K} (hb : ∀ a : Option K, ratEval h a ≠ some b) :
    Module.finrank K (goodRationalCode h hr t hgood b) = r * t := by
  rw [goodRationalCode_def,
    LinearMap.finrank_range_of_inj (injective_goodRationalEncode hr htl hgood hb),
    Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

lemma goodRationalCode_ne_bot [DecidableEq K] {h : RatFunc K} {r l : ℕ} (hr : 1 ≤ r) {t : ℕ}
    (ht1 : 1 ≤ t) (htl : t ≤ l) {A : Fin l → Finset (Option K)}
    (hgood : IsGoodRationalFor h r l A) {b : K} (hb : ∀ a : Option K, ratEval h a ≠ some b) :
    goodRationalCode h hr t hgood b ≠ ⊥ := by
  intro hbot
  have hdim := finrank_goodRationalCode hr htl hgood hb
  rw [hbot, finrank_bot] at hdim
  have hpos : 0 < r * t := Nat.mul_pos hr ht1
  omega

private lemma natDegree_clearedTerm_le [DecidableEq K] {h : RatFunc K} {r t : ℕ} {b : K}
    (hdeg : ratDeg h = r + 1) (hbnone : ratEval h none ≠ some b)
    (a : Fin r × Fin t → K) (i : Fin r) (j : Fin t) :
    (Polynomial.C (a (i, j)) * h.denom ^ (j : ℕ) *
      (denomB h b) ^ (t - 1 - (j : ℕ)) * Polynomial.X ^ (i : ℕ)).natDegree ≤
      (t - 1) * (r + 1) + (i : ℕ) := by
  have hden_le : h.denom.natDegree ≤ r + 1 := by
    rw [ratDeg_def] at hdeg
    exact (le_max_right _ _).trans_eq hdeg
  have hdb_eq : (denomB h b).natDegree = r + 1 := natDegree_denomB hdeg hbnone
  have hmul : (j : ℕ) * (r + 1) + (t - 1 - (j : ℕ)) * (r + 1) = (t - 1) * (r + 1) := by
    rw [← add_mul, Nat.add_sub_cancel' (Nat.le_sub_one_of_lt j.2)]
  calc
    _ ≤ (Polynomial.C (a (i, j)) * h.denom ^ (j : ℕ) *
          (denomB h b) ^ (t - 1 - (j : ℕ))).natDegree +
          (Polynomial.X ^ (i : ℕ) : K[X]).natDegree := Polynomial.natDegree_mul_le
    _ ≤ ((Polynomial.C (a (i, j)) * h.denom ^ (j : ℕ)).natDegree +
          ((denomB h b) ^ (t - 1 - (j : ℕ))).natDegree) + (i : ℕ) :=
          Nat.add_le_add Polynomial.natDegree_mul_le (Polynomial.natDegree_X_pow_le _)
    _ ≤ (((Polynomial.C (a (i, j))).natDegree + (h.denom ^ (j : ℕ)).natDegree) +
          (t - 1 - (j : ℕ)) * (r + 1)) + (i : ℕ) :=
          Nat.add_le_add_right (Nat.add_le_add Polynomial.natDegree_mul_le
            (Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _ hdb_eq.le))) _
    _ ≤ (0 + (j : ℕ) * (r + 1) + (t - 1 - (j : ℕ)) * (r + 1)) + (i : ℕ) := by
          rw [Polynomial.natDegree_C]
          exact Nat.add_le_add_right (Nat.add_le_add_right
            (Nat.add_le_add_left (Polynomial.natDegree_pow_le.trans
              (Nat.mul_le_mul_left _ hden_le)) 0) _) _
    _ = (t - 1) * (r + 1) + (i : ℕ) := by omega

lemma natDegree_clearedPoly_le [DecidableEq K] {h : RatFunc K} {r t : ℕ} (hr : 1 ≤ r) (ht1 : 1 ≤ t)
    {b : K} (hdeg : ratDeg h = r + 1) (hbnone : ratEval h none ≠ some b)
    (a : Fin r × Fin t → K) :
    (clearedPoly h r t b a).natDegree ≤ (r + 1) * t - 2 := by
  have hsum_eq : (t - 1) * (r + 1) + (r - 1) = (r + 1) * t - 2 := by
    zify [hr, ht1, show 2 ≤ (r + 1) * t by nlinarith]; ring
  rw [← hsum_eq, clearedPoly_def]
  refine (Polynomial.natDegree_sum_le Finset.univ _).trans
    ((Finset.fold_max_le _).mpr ⟨Nat.zero_le _, fun i _ ↦ ?_⟩)
  refine (Polynomial.natDegree_sum_le Finset.univ _).trans
    ((Finset.fold_max_le _).mpr ⟨Nat.zero_le _, fun j _ ↦ ?_⟩)
  exact (natDegree_clearedTerm_le hdeg hbnone a i j).trans
    (Nat.add_le_add_left (Nat.le_sub_one_of_lt i.2) _)

lemma eval_clearedPoly_eq [DecidableEq K] {h : RatFunc K} {r l : ℕ} (hr : 1 ≤ r) {t : ℕ}
    {A : Fin l → Finset (Option K)} (hgood : IsGoodRationalFor h r l A) {b : K}
    (hb : ∀ a : Option K, ratEval h a ≠ some b) (a : Fin r × Fin t → K)
    {x : K} (hx : ∃ i : Fin l, some x ∈ A i) :
    (clearedPoly h r t b a).eval x =
      (denomB h b).eval x ^ (t - 1) * goodRationalEncode h hr t hgood b a ⟨some x, hx⟩ := by
  rw [clearedPoly_def, goodRationalEncode_apply_some]
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hdb : (denomB h b).eval x ≠ 0 := eval_denomB_ne_zero hb x
  have hpow : (denomB h b).eval x ^ (t - 1) / (denomB h b).eval x ^ (j : ℕ) =
      (denomB h b).eval x ^ (t - 1 - (j : ℕ)) := by
    rw [div_eq_iff (pow_ne_zero _ hdb), ← pow_add, Nat.sub_add_cancel (Nat.le_sub_one_of_lt j.2)]
  rw [← hpow, div_pow]
  field_simp [hdb]

private lemma coeff_mul_add_of_natDegree_le {p q : K[X]} {m n : ℕ}
    (hp : p.natDegree ≤ m) (hq : q.natDegree ≤ n) :
    (p * q).coeff (m + n) = p.coeff m * q.coeff n := by
  rw [Polynomial.coeff_mul, Finset.sum_eq_single (m, n)]
  · intro ⟨u, v⟩ huv hne
    rw [Finset.mem_antidiagonal] at huv
    by_cases hu : m < u
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hp.trans_lt hu), zero_mul]
    · have hum : u ≠ m := fun h ↦ hne (Prod.ext h (by omega))
      have hv : n < v := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hq.trans_lt hv), mul_zero]
  · intro hmem
    exact absurd (Finset.mem_antidiagonal.mpr rfl : (m, n) ∈ Finset.antidiagonal (m + n)) hmem

private lemma coeff_pow_mul_of_natDegree_le {p : K[X]} {d : ℕ} (hp : p.natDegree ≤ d) :
    ∀ k : ℕ, (p ^ k).coeff (k * d) = (p.coeff d) ^ k
  | 0 => by simp
  | k + 1 => by
      rw [pow_succ, pow_succ, Nat.succ_mul, coeff_mul_add_of_natDegree_le
        (Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left k hp)) hp,
        coeff_pow_mul_of_natDegree_le hp k]

lemma coeff_clearedPoly_top [DecidableEq K] {h : RatFunc K} {r l : ℕ} (hr : 1 ≤ r) {t : ℕ}
    (ht1 : 1 ≤ t) {A : Fin l → Finset (Option K)} (hgood : IsGoodRationalFor h r l A) {b : K}
    (hbnone : ratEval h none ≠ some b) (a : Fin r × Fin t → K)
    {e : Fin l} (he : none ∈ A e) {u : evalIndex A} (hu : u.1 = none) :
    (clearedPoly h r t b a).coeff ((r + 1) * t - 2) =
      ((denomB h b).coeff (r + 1)) ^ (t - 1) * goodRationalEncode h hr t hgood b a u := by
  have hsum_eq : (t - 1) * (r + 1) + (r - 1) = (r + 1) * t - 2 := by
    zify [hr, ht1, show 2 ≤ (r + 1) * t by nlinarith]; ring
  rw [goodRationalEncode_apply_none hr t hgood b a he hu, ← hsum_eq, clearedPoly_def,
    Polynomial.finsetSum_coeff]
  let i₀ : Fin r := ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩
  rw [Finset.sum_eq_single i₀]
  · rw [Polynomial.finsetSum_coeff, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show (i₀ : ℕ) = r - 1 from rfl, Polynomial.coeff_mul_X_pow, mul_assoc,
      Polynomial.coeff_C_mul]
    have hden_le : h.denom.natDegree ≤ r + 1 := by
      have hdeg := hgood.ratDeg_eq; rw [ratDeg_def] at hdeg
      exact (le_max_right _ _).trans_eq hdeg
    have hdb_le : (denomB h b).natDegree ≤ r + 1 := (natDegree_denomB hgood.ratDeg_eq hbnone).le
    have hj_le : (j : ℕ) ≤ t - 1 := Nat.le_sub_one_of_lt j.2
    have hmul_eq : (j : ℕ) * (r + 1) + (t - 1 - (j : ℕ)) * (r + 1) = (t - 1) * (r + 1) := by
      rw [← add_mul, Nat.add_sub_cancel' hj_le]
    rw [← hmul_eq, coeff_mul_add_of_natDegree_le
        (Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _ hden_le))
        (Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _ hdb_le)),
      coeff_pow_mul_of_natDegree_le hden_le, coeff_pow_mul_of_natDegree_le hdb_le,
      coeff_denom_eq_blockParam_mul_coeff_denomB hgood hbnone he, mul_pow]
    have hpow_eq : ((denomB h b).coeff (r + 1)) ^ (j : ℕ) *
        ((denomB h b).coeff (r + 1)) ^ (t - 1 - (j : ℕ)) =
        ((denomB h b).coeff (r + 1)) ^ (t - 1) := by
      rw [← pow_add, Nat.add_sub_cancel' hj_le]
    calc
      a (i₀, j) * (blockParam h hgood b e ^ (j : ℕ) *
          ((denomB h b).coeff (r + 1)) ^ (j : ℕ) *
          ((denomB h b).coeff (r + 1)) ^ (t - 1 - (j : ℕ)))
          = a (i₀, j) * (blockParam h hgood b e ^ (j : ℕ) *
              ((denomB h b).coeff (r + 1)) ^ (t - 1)) := by rw [← hpow_eq]; ring
      _ = ((denomB h b).coeff (r + 1)) ^ (t - 1) *
            (a (i₀, j) * blockParam h hgood b e ^ (j : ℕ)) := by ring
  · intro i _ hi
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun j _ ↦ Polynomial.coeff_eq_zero_of_natDegree_lt ?_
    have hi_lt : (i : ℕ) < r - 1 := by
      have hne : (i : ℕ) ≠ r - 1 := fun h ↦ hi (Fin.ext h)
      omega
    exact (natDegree_clearedTerm_le hgood.ratDeg_eq hbnone a i j).trans_lt
      (Nat.add_lt_add_left hi_lt _)
  · intro hi₀; exact absurd (Finset.mem_univ i₀) hi₀

/-- **Theorem `\ref{main construction}` (minimum distance lower bound, `maina.tex:447-468`)**:
`(r + 1) * l - (r * t + t) + 2 ≤ d(C)`. -/
theorem hammingMinDist_goodRationalCode_ge [Fintype K] [DecidableEq K] {h : RatFunc K} {r l : ℕ}
    (hr : 1 ≤ r) {t : ℕ} (ht1 : 1 ≤ t) (htl : t ≤ l)
    {A : Fin l → Finset (Option K)} (hgood : IsGoodRationalFor h r l A) {b : K}
    (hb : ∀ a : Option K, ratEval h a ≠ some b) :
    (r + 1) * l - (r * t + t) + 2 ≤
      (goodRationalCode h hr t hgood b : Set (evalIndex A → K)).hammingMinDist := by
  have hne := goodRationalCode_ne_bot hr ht1 htl hgood hb
  have hne_add : (goodRationalCode h hr t hgood b).toAddSubgroup ≠ ⊥ :=
    fun hbot ↦ hne (Submodule.toAddSubgroup_injective hbot)
  change (r + 1) * l - (r * t + t) + 2 ≤
    ((goodRationalCode h hr t hgood b).toAddSubgroup : Set (evalIndex A → K)).hammingMinDist
  rw [Set.le_hammingMinDist_iff_hammingNorm hne_add]
  intro w hw hw0
  rw [Submodule.mem_toAddSubgroup, mem_goodRationalCode_iff] at hw
  obtain ⟨a, rfl⟩ := hw
  set Q := clearedPoly h r t b a
  let Z : Finset (evalIndex A) :=
    Finset.univ.filter fun u ↦ goodRationalEncode h hr t hgood b a u = 0
  let Zfin : Finset (evalIndex A) := Z.filter fun u ↦ u.1.isSome
  have hQ_ne : Q ≠ 0 := by
    intro hQ0
    apply hw0
    ext ⟨u, hu⟩
    cases u with
    | some x =>
        have hev := eval_clearedPoly_eq hr hgood hb a hu
        change Q.eval x = _ at hev
        rw [hQ0, Polynomial.eval_zero] at hev
        exact (mul_eq_zero.mp hev.symm).resolve_left
          (pow_ne_zero _ (eval_denomB_ne_zero hb x))
    | none =>
        obtain ⟨e, he⟩ := hu
        have hcoeff := coeff_clearedPoly_top hr ht1 hgood (hb none) a he
          (u := ⟨none, e, he⟩) rfl
        change Q.coeff _ = _ at hcoeff
        rw [hQ0, Polynomial.coeff_zero] at hcoeff
        have hlc_pow : ((denomB h b).coeff (r + 1)) ^ (t - 1) ≠ 0 := by
          apply pow_ne_zero
          rw [← natDegree_denomB hgood.ratDeg_eq (hb none)]
          exact Polynomial.leadingCoeff_ne_zero.mpr (denomB_ne_zero hgood.ratDeg_eq (hb none))
        exact (mul_eq_zero.mp hcoeff.symm).resolve_left hlc_pow
  let toK : evalIndex A → K := fun u ↦ u.1.getD 0
  have hZfin_inj : Set.InjOn toK (Zfin : Set (evalIndex A)) := by
    intro u₁ hu₁ u₂ hu₂ hEq
    simp only [Finset.mem_coe, Zfin, Finset.mem_filter] at hu₁ hu₂
    cases hv₁ : u₁.1 with
    | none => simp [hv₁] at hu₁
    | some x₁ =>
      cases hv₂ : u₂.1 with
      | none => simp [hv₂] at hu₂
      | some x₂ =>
          exact Subtype.ext (hv₁.trans (congrArg some (by simpa [toK, hv₁, hv₂] using hEq) |>.trans
            hv₂.symm))
  have hZfin_sub : Zfin.image toK ⊆ Q.roots.toFinset := by
    intro x hx
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    simp only [Zfin, Z, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    cases hv : u.1 with
    | none => simp [hv] at hu
    | some x₀ =>
        have hmem : ∃ i : Fin l, some x₀ ∈ A i := hv ▸ u.2
        have hzero : goodRationalEncode h hr t hgood b a ⟨some x₀, hmem⟩ = 0 :=
          (Subtype.ext hv : u = ⟨some x₀, hmem⟩) ▸ hu.1
        have hev := eval_clearedPoly_eq hr hgood hb a hmem
        rw [hzero, mul_zero] at hev
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ_ne, Polynomial.IsRoot.def]
        simpa [toK, hv] using hev
  have hZfin_le : Zfin.card ≤ Q.natDegree := calc
    Zfin.card = (Zfin.image toK).card := (Finset.card_image_of_injOn hZfin_inj).symm
    _ ≤ Q.roots.toFinset.card := Finset.card_le_card hZfin_sub
    _ ≤ Multiset.card Q.roots := Multiset.toFinset_card_le _
    _ ≤ Q.natDegree := Polynomial.card_roots' Q
  have hQdeg_le := natDegree_clearedPoly_le hr ht1 hgood.ratDeg_eq (hb none) a
  have hZ_le : Z.card ≤ (r + 1) * t - 2 := by
    by_cases hnoneZ : ∃ u ∈ Z, u.1 = none
    · obtain ⟨u, huZ, hu_none⟩ := hnoneZ
      obtain ⟨e, he⟩ := (hu_none ▸ u.2 : ∃ i : Fin l, none ∈ A i)
      have hcoeff_top : Q.coeff ((r + 1) * t - 2) = 0 := by
        rw [coeff_clearedPoly_top hr ht1 hgood (hb none) a he hu_none,
          (by simpa [Z] using huZ : goodRationalEncode h hr t hgood b a u = 0), mul_zero]
      have hN_pos : 1 ≤ (r + 1) * t - 2 := by
        by_contra! h0
        have hN0 : (r + 1) * t - 2 = 0 := by omega
        have hQ0' : Q.natDegree = 0 := Nat.eq_zero_of_le_zero (hQdeg_le.trans_eq hN0)
        rw [hN0, ← hQ0'] at hcoeff_top
        exact Polynomial.leadingCoeff_ne_zero.mpr hQ_ne hcoeff_top
      have hQdeg_lt : Q.natDegree < (r + 1) * t - 2 := by
        refine lt_of_le_of_ne hQdeg_le fun heq ↦ ?_
        rw [← heq] at hcoeff_top
        exact Polynomial.leadingCoeff_ne_zero.mpr hQ_ne hcoeff_top
      have hZ_sub : Z ⊆ insert u Zfin := by
        intro v hv
        cases hv1 : v.1 with
        | some x => exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hv, by simp [hv1]⟩)
        | none => exact Finset.mem_insert.mpr (Or.inl (Subtype.ext (hv1.trans hu_none.symm)))
      have hcard_ins := (Finset.card_le_card hZ_sub).trans (Finset.card_insert_le u Zfin)
      omega
    · have hZ_eq : Z = Zfin := Finset.Subset.antisymm (fun v hv ↦ Finset.mem_filter.mpr ⟨hv, by
        cases hv1 : v.1 with
        | none => exact absurd ⟨v, hv, hv1⟩ hnoneZ
        | some _ => simp⟩) (Finset.filter_subset _ Z)
      exact hZ_eq ▸ hZfin_le.trans hQdeg_le
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (evalIndex A)))
    (fun u ↦ goodRationalEncode h hr t hgood b a u = 0)
  rw [Finset.card_univ, card_evalIndex hgood.card_eq hgood.pairwise_disjoint] at hpart
  have hwt : hammingNorm (goodRationalEncode h hr t hgood b a) =
      (Finset.univ.filter fun u ↦ ¬ goodRationalEncode h hr t hgood b a u = 0).card := rfl
  change Z.card + hammingNorm (goodRationalEncode h hr t hgood b a) = (r + 1) * l at hpart
  have hbound : (r + 1) * t ≤ (r + 1) * l := Nat.mul_le_mul_left (r + 1) htl
  have h2 : 2 ≤ (r + 1) * t := by nlinarith
  have hrt : r * t + t = (r + 1) * t := by ring
  omega

/-- **Theorem `\ref{main construction}` (locality, `maina.tex:470-480`)**:
`goodRationalCode h hr t hgood b` has locality `r`. -/
theorem hasLocality_goodRationalCode [DecidableEq K] {h : RatFunc K} {r l : ℕ} (hr : 1 ≤ r)
    (t : ℕ) {A : Fin l → Finset (Option K)} (hgood : IsGoodRationalFor h r l A) {b : K}
    (hb : ∀ a : Option K, ratEval h a ≠ some b) :
    TauCeti.HasLocality (goodRationalCode h hr t hgood b : Set (evalIndex A → K)) r := by
  classical
  rw [TauCeti.LinearCode.hasLocality_iff_forall_eq_zero]
  intro u
  obtain ⟨m, hm⟩ := u.2
  let Bm : Finset (evalIndex A) := (A m).attach.map
    ⟨fun x : { y : Option K // y ∈ A m } ↦ (⟨x.1, m, x.2⟩ : evalIndex A),
      fun _ _ hx ↦ Subtype.ext (congrArg (fun z : evalIndex A ↦ z.1) hx)⟩
  have huBm : u ∈ Bm := Finset.mem_map.mpr ⟨⟨u.1, hm⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩
  let I : Finset (evalIndex A) := Bm.erase u
  refine ⟨I, Finset.notMem_erase u Bm, ?_, fun w hw hI ↦ ?_⟩
  · rw [Finset.card_erase_of_mem huBm, Finset.card_map, Finset.card_attach, hgood.card_eq m]
    omega
  · rw [mem_goodRationalCode_iff] at hw
    obtain ⟨a, rfl⟩ := hw
    let c : Fin r → K := fun i ↦ ∑ j : Fin t, a (i, j) * blockParam h hgood b m ^ (j : ℕ)
    let P : K[X] := blockPoly c
    have hw_some : ∀ {x : K} (hx : some x ∈ A m) (hx' : ∃ i, some x ∈ A i),
        goodRationalEncode h hr t hgood b a ⟨some x, hx'⟩ = P.eval x := by
      intro x hx hx'
      rw [goodRationalEncode_apply_of_mem_some hr t hgood hb a hx hx', eval_blockPoly]
      simp [c, Finset.sum_mul]
    by_cases hnone : none ∈ A m
    · by_cases hu_none : u.1 = none
      · have hS_card := (card_finBlockSet hgood.card_eq m).2 hnone
        have hP0 : P = 0 := eq_zero_of_degree_lt_of_eval_finset_eq_zero
          ((degree_blockPoly_lt c).trans_eq (congrArg Nat.cast hS_card.symm)) fun x hx ↦ by
            rw [mem_finBlockSet_iff] at hx
            have hvBm : (⟨some x, m, hx⟩ : evalIndex A) ∈ Bm :=
              Finset.mem_map.mpr ⟨⟨some x, hx⟩, Finset.mem_attach _ _, rfl⟩
            have hv_ne : (⟨some x, m, hx⟩ : evalIndex A) ≠ u := fun heq ↦ by
              have h0 : (some x : Option K) = none :=
                (congrArg (fun z : evalIndex A ↦ z.1) heq).trans hu_none
              cases h0
            rw [← hw_some hx ⟨m, hx⟩]
            exact hI _ (Finset.mem_erase.mpr ⟨hv_ne, hvBm⟩)
        rw [goodRationalEncode_apply_none hr t hgood b a hnone hu_none]
        change c ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩ = 0
        rw [← coeff_blockPoly c ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩]
        change P.coeff (r - 1) = 0
        rw [hP0, Polynomial.coeff_zero]
      · obtain ⟨x₀, hx₀⟩ := Option.ne_none_iff_exists'.mp hu_none
        let S : Finset K := (finBlockSet A m).erase x₀
        have hS_card : S.card = r - 1 := by
          rw [Finset.card_erase_of_mem (mem_finBlockSet_iff.mpr (hx₀ ▸ hm)),
            (card_finBlockSet hgood.card_eq m).2 hnone]
        have hc_top : P.coeff (r - 1) = 0 := by
          dsimp only [P]
          rw [coeff_blockPoly c ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩]
          dsimp only [c]
          have hu_inf_I : (⟨none, m, hnone⟩ : evalIndex A) ∈ I :=
            Finset.mem_erase.mpr ⟨fun heq ↦ (by
              have h0 : (none : Option K) = some x₀ :=
                (congrArg (fun z : evalIndex A ↦ z.1) heq).trans hx₀
              cases h0), Finset.mem_map.mpr ⟨⟨none, hnone⟩, Finset.mem_attach _ _, rfl⟩⟩
          have hz := hI ⟨none, m, hnone⟩ hu_inf_I
          rwa [goodRationalEncode_apply_none hr t hgood b a hnone rfl] at hz
        have hP0 : P = 0 := eq_zero_of_degree_lt_of_eval_finset_eq_zero
          (hS_card ▸ degree_lt_sub_one_of_coeff_eq_zero hr (degree_blockPoly_lt c) hc_top)
          fun x hx ↦ by
            obtain ⟨hx_ne, hx_blk⟩ := Finset.mem_erase.mp hx
            rw [mem_finBlockSet_iff] at hx_blk
            have hvBm : (⟨some x, m, hx_blk⟩ : evalIndex A) ∈ Bm :=
              Finset.mem_map.mpr ⟨⟨some x, hx_blk⟩, Finset.mem_attach _ _, rfl⟩
            have hv_ne : (⟨some x, m, hx_blk⟩ : evalIndex A) ≠ u := fun heq ↦
              hx_ne (Option.some.inj ((congrArg Subtype.val heq).trans hx₀))
            rw [← hw_some hx_blk ⟨m, hx_blk⟩]
            exact hI _ (Finset.mem_erase.mpr ⟨hv_ne, hvBm⟩)
        rw [show u = ⟨some x₀, m, hx₀ ▸ hm⟩ from Subtype.ext hx₀,
          hw_some (hx₀ ▸ hm) ⟨m, hx₀ ▸ hm⟩, hP0, Polynomial.eval_zero]
    · obtain ⟨x₀, hx₀⟩ := Option.ne_none_iff_exists'.mp fun h ↦ hnone (h ▸ hm)
      let S : Finset K := (finBlockSet A m).erase x₀
      have hS_card : S.card = r := by
        rw [Finset.card_erase_of_mem (mem_finBlockSet_iff.mpr (hx₀ ▸ hm)),
          (card_finBlockSet hgood.card_eq m).1 hnone]
        omega
      have hP0 : P = 0 := eq_zero_of_degree_lt_of_eval_finset_eq_zero
        ((degree_blockPoly_lt c).trans_eq (congrArg Nat.cast hS_card.symm)) fun x hx ↦ by
          obtain ⟨hx_ne, hx_blk⟩ := Finset.mem_erase.mp hx
          rw [mem_finBlockSet_iff] at hx_blk
          have hvBm : (⟨some x, m, hx_blk⟩ : evalIndex A) ∈ Bm :=
            Finset.mem_map.mpr ⟨⟨some x, hx_blk⟩, Finset.mem_attach _ _, rfl⟩
          have hv_ne : (⟨some x, m, hx_blk⟩ : evalIndex A) ≠ u := fun heq ↦
            hx_ne (Option.some.inj ((congrArg Subtype.val heq).trans hx₀))
          rw [← hw_some hx_blk ⟨m, hx_blk⟩]
          exact hI _ (Finset.mem_erase.mpr ⟨hv_ne, hvBm⟩)
      rw [show u = ⟨some x₀, m, hx₀ ▸ hm⟩ from Subtype.ext hx₀,
        hw_some (hx₀ ▸ hm) ⟨m, hx₀ ▸ hm⟩, hP0, Polynomial.eval_zero]

private lemma ceil_mul_div_self {r t : ℕ} (hr : 1 ≤ r) :
    ⌈((r * t : ℕ) : ℚ) / (r : ℚ)⌉₊ = t := by
  rw [Nat.cast_mul, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (by omega)), Nat.ceil_natCast]

/-- **Theorem `\ref{main construction}` (exact minimum distance, `maina.tex:466-468`)**:
`(goodRationalCode h hr t hgood b : Set (evalIndex A → K)).hammingMinDist =
  (r + 1) * l - r * t - t + 2`. -/
theorem hammingMinDist_goodRationalCode [Fintype K] [DecidableEq K] {h : RatFunc K} {r l : ℕ}
    (hr : 1 ≤ r) {t : ℕ} (ht1 : 1 ≤ t) (htl : t ≤ l)
    {A : Fin l → Finset (Option K)} (hgood : IsGoodRationalFor h r l A) {b : K}
    (hb : ∀ a : Option K, ratEval h a ≠ some b) :
    (goodRationalCode h hr t hgood b : Set (evalIndex A → K)).hammingMinDist =
      (r + 1) * l - r * t - t + 2 := by
  have hub := TauCeti.hammingMinDist_le_singletonLRCBound
    (goodRationalCode_ne_bot hr ht1 htl hgood hb) hr (hasLocality_goodRationalCode hr t hgood hb)
  have hlb := hammingMinDist_goodRationalCode_ge hr ht1 htl hgood hb
  rw [finrank_goodRationalCode hr htl hgood hb,
    card_evalIndex hgood.card_eq hgood.pairwise_disjoint, ceil_mul_div_self hr] at hub
  have hle : r * t + t ≤ (r + 1) * l := by
    rw [show r * t + t = (r + 1) * t by ring]
    exact Nat.mul_le_mul_left (r + 1) htl
  omega

/-- **Theorem `\ref{main construction}` (Singleton-type optimality, `maina.tex:421-422, 480-485`)**:
`goodRationalCode h hr t hgood b` is an optimal `(n, k, r)`-LRC with `n = (r + 1) * l` and
`k = r * t`. -/
theorem isOptimalLRC_goodRationalCode [Fintype K] [DecidableEq K] {h : RatFunc K} {r l : ℕ}
    (hr : 1 ≤ r) {t : ℕ} (ht1 : 1 ≤ t) (htl : t ≤ l)
    {A : Fin l → Finset (Option K)} (hgood : IsGoodRationalFor h r l A) {b : K}
    (hb : ∀ a : Option K, ratEval h a ≠ some b) :
    TauCeti.IsOptimalLRC (goodRationalCode h hr t hgood b) r := by
  refine ⟨goodRationalCode_ne_bot hr ht1 htl hgood hb, hr,
    hasLocality_goodRationalCode hr t hgood hb, ?_⟩
  rw [finrank_goodRationalCode hr htl hgood hb,
    hammingMinDist_goodRationalCode hr ht1 htl hgood hb,
    card_evalIndex hgood.card_eq hgood.pairwise_disjoint, ceil_mul_div_self hr]
  have hle : r * t + t ≤ (r + 1) * l := by
    rw [show r * t + t = (r + 1) * t by ring]
    exact Nat.mul_le_mul_left (r + 1) htl
  omega

end MainTheorems

end MainConstruction

section Witnesses

local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- Concrete Case (i) (`none ∉ A`) witness over `ZMod 5`: `1 / (X^2 + 3)` yields a `[4, 2, 2]_5`
optimal LRC with locality `1`. -/
theorem witness_case_one_zmod_five :
    ∃ (h : RatFunc (ZMod 5)) (A : Fin 2 → Finset (Option (ZMod 5)))
      (hgood : IsGoodRationalFor h 1 2 A) (b : ZMod 5),
      (∀ m : Fin 2, none ∉ A m) ∧
      Fintype.card (evalIndex A) = 4 ∧
      Module.finrank (ZMod 5) (goodRationalCode h (by omega : 1 ≤ 1) 2 hgood b) = 2 ∧
      (goodRationalCode h (by omega : 1 ≤ 1) 2 hgood b :
        Set (evalIndex A → ZMod 5)).hammingMinDist = 2 ∧
      TauCeti.IsOptimalLRC (goodRationalCode h (by omega : 1 ≤ 1) 2 hgood b) 1 := by
  let g : (ZMod 5)[X] := Polynomial.X ^ 2 + 3
  let h : RatFunc (ZMod 5) := 1 / algebraMap (ZMod 5)[X] (RatFunc (ZMod 5)) g
  let A : Fin 2 → Finset (Option (ZMod 5)) :=
    fun i ↦ if i = 0 then {some 1, some 4} else {some 2, some 3}
  have hcop : IsCoprime (1 : (ZMod 5)[X]) g := isCoprime_one_left
  have hg : g ≠ 0 := fun h0 ↦ by
    have hev := congrArg (Polynomial.eval 0) h0
    simp only [g, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_ofNat, Polynomial.eval_zero, zero_pow (by decide : 2 ≠ 0), zero_add] at hev
    exact absurd hev (by decide)
  have hnum : (1 : RatFunc (ZMod 5)) = algebraMap (ZMod 5)[X] (RatFunc (ZMod 5)) 1 := by simp
  have hdg : g.natDegree = 2 := by
    rw [show g = Polynomial.X ^ 2 + Polynomial.C 3 from rfl, Polynomial.natDegree_X_pow_add_C]
  have hdeg : ratDeg h = 1 + 1 := by
    rw [show h = algebraMap (ZMod 5)[X] (RatFunc (ZMod 5)) 1 /
      algebraMap (ZMod 5)[X] (RatFunc (ZMod 5)) g from by simp [h],
      ratDeg_eq_max_natDegree_of_isCoprime hcop hg, hdg, Polynomial.natDegree_one]
    decide
  have hg_eval (x : ZMod 5) : g.eval x = x ^ 2 + 3 := by simp [g]
  have hgood : IsGoodRationalFor h 1 2 A := by
    refine ⟨hdeg, by omega, fun i ↦ by fin_cases i <;> decide, fun i j hij ↦ by
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · decide
      · decide
      · exact absurd rfl hij, fun i ↦ ?_⟩
    have hev (x : ZMod 5) : ratEval h (some x) =
        if x ^ 2 + 3 = 0 then none else some (1 / (x ^ 2 + 3)) := by
      rw [show h = algebraMap (ZMod 5)[X] (RatFunc (ZMod 5)) 1 /
        algebraMap (ZMod 5)[X] (RatFunc (ZMod 5)) g from by simp [h],
        ratEval_of_div_some hcop hg x, hg_eval, Polynomial.eval_one]
    fin_cases i
    · refine ⟨some 4, fun u hu ↦ ?_⟩
      change u ∈ ({some 1, some 4} : Finset (Option (ZMod 5))) at hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · rw [hev]; split_ifs with h0
        · exact absurd h0 (by decide)
        · rw [Option.some.injEq, div_eq_iff h0]; decide
      · rw [hev]; split_ifs with h0
        · exact absurd h0 (by decide)
        · rw [Option.some.injEq, div_eq_iff h0]; decide
    · refine ⟨some 3, fun u hu ↦ ?_⟩
      change u ∈ ({some 2, some 3} : Finset (Option (ZMod 5))) at hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · rw [hev]; split_ifs with h0
        · exact absurd h0 (by decide)
        · rw [Option.some.injEq, div_eq_iff h0]; decide
      · rw [hev]; split_ifs with h0
        · exact absurd h0 (by decide)
        · rw [Option.some.injEq, div_eq_iff h0]; decide
  have hb : ∀ a : Option (ZMod 5), ratEval h a ≠ some (1 : ZMod 5) := fun a ↦ by
    cases a with
    | none =>
        rw [show h = algebraMap (ZMod 5)[X] (RatFunc (ZMod 5)) 1 /
          algebraMap (ZMod 5)[X] (RatFunc (ZMod 5)) g from by simp [h],
          ratEval_of_div_none hcop hg, hdg]
        simp
    | some x =>
        rw [show h = algebraMap (ZMod 5)[X] (RatFunc (ZMod 5)) 1 /
          algebraMap (ZMod 5)[X] (RatFunc (ZMod 5)) g from by simp [h],
          ratEval_of_div_some hcop hg x, hg_eval, Polynomial.eval_one]
        fin_cases x <;>
          (split_ifs with h0
           · simp
           · rw [ne_eq, Option.some.injEq, div_eq_iff h0, one_mul]; decide)
  exact ⟨h, A, hgood, 1, fun m ↦ by fin_cases m <;> decide,
    card_evalIndex hgood.card_eq hgood.pairwise_disjoint,
    finrank_goodRationalCode (by omega) (by omega) hgood hb,
    hammingMinDist_goodRationalCode (by omega) (by omega) (by omega) hgood hb,
    isOptimalLRC_goodRationalCode (by omega) (by omega) (by omega) hgood hb⟩

/-- Concrete Case (ii) (`none ∈ A 0`) witness over `ZMod 5`: `(X^3 - 3X + 1)/(X(X - 1))`
yields a full projective-line length `[6, 2, 5]_5` optimal LRC with locality `2`. -/
theorem witness_case_two_zmod_five :
    ∃ (h : RatFunc (ZMod 5)) (A : Fin 2 → Finset (Option (ZMod 5)))
      (hgood : IsGoodRationalFor h 2 2 A) (b : ZMod 5),
      none ∈ A 0 ∧
      Fintype.card (evalIndex A) = 6 ∧
      Module.finrank (ZMod 5) (goodRationalCode h (by omega : 1 ≤ 2) 1 hgood b) = 2 ∧
      (goodRationalCode h (by omega : 1 ≤ 2) 1 hgood b :
        Set (evalIndex A → ZMod 5)).hammingMinDist = 5 ∧
      TauCeti.IsOptimalLRC (goodRationalCode h (by omega : 1 ≤ 2) 1 hgood b) 2 := by
  let f : (ZMod 5)[X] := Polynomial.X ^ 3 - 3 * Polynomial.X + 1
  let g : (ZMod 5)[X] := Polynomial.X * (Polynomial.X - 1)
  let h : RatFunc (ZMod 5) :=
    algebraMap (ZMod 5)[X] (RatFunc (ZMod 5)) f / algebraMap (ZMod 5)[X] (RatFunc (ZMod 5)) g
  let A : Fin 2 → Finset (Option (ZMod 5)) :=
    fun i ↦ if i = 0 then {none, some 0, some 1} else {some 2, some 3, some 4}
  have hcop : IsCoprime f g := by
    refine ⟨1 - 2 * Polynomial.X, -(Polynomial.X * (3 * Polynomial.X + 4)), ?_⟩
    have h5 : (5 : (ZMod 5)[X]) = 0 := by
      rw [← map_ofNat Polynomial.C 5, show (5 : ZMod 5) = 0 by decide, map_zero]
    dsimp only [f, g]
    linear_combination (-Polynomial.X ^ 4 + 2 * Polynomial.X ^ 2 - Polynomial.X) * h5
  have hg : g ≠ 0 := fun h0 ↦ by
    have hev := congrArg (Polynomial.eval 2) h0
    simp only [g, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_sub,
      Polynomial.eval_one, Polynomial.eval_zero] at hev
    exact absurd hev (by decide)
  have hdf : f.natDegree = 3 := by
    have hlt : (-3 * Polynomial.X + 1 : (ZMod 5)[X]).natDegree <
        (Polynomial.X ^ 3 : (ZMod 5)[X]).natDegree := by
      have h3X : (-3 * Polynomial.X : (ZMod 5)[X]) = Polynomial.C (-3) * Polynomial.X := by
        rw [map_neg, map_ofNat]
      have h1 : (-3 * Polynomial.X + 1 : (ZMod 5)[X]).natDegree ≤ 1 := by
        rw [h3X]
        exact (Polynomial.natDegree_add_le _ _).trans (max_le
          ((Polynomial.natDegree_C_mul_le (-3 : ZMod 5) _).trans
            (by rw [Polynomial.natDegree_X]))
          (by rw [Polynomial.natDegree_one]; omega))
      rw [Polynomial.natDegree_X_pow]; omega
    rw [show f = Polynomial.X ^ 3 + (-3 * Polynomial.X + 1) from by dsimp only [f]; ring,
      Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
  have hdg : g.natDegree = 2 := by
    rw [show g = Polynomial.X * (Polynomial.X - Polynomial.C 1) from by simp [g],
      Polynomial.natDegree_mul Polynomial.X_ne_zero (Polynomial.X_sub_C_ne_zero 1),
      Polynomial.natDegree_X, Polynomial.natDegree_X_sub_C]
  have hf_eval (x : ZMod 5) : f.eval x = x ^ 3 - 3 * x + 1 := by simp [f]
  have hg_eval (x : ZMod 5) : g.eval x = x * (x - 1) := by simp [g]
  have hgood : IsGoodRationalFor h 2 2 A := by
    refine ⟨by rw [ratDeg_eq_max_natDegree_of_isCoprime hcop hg, hdf, hdg]; decide, by omega,
      fun i ↦ by fin_cases i <;> decide, fun i j hij ↦ by
        fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · decide
        · decide
        · exact absurd rfl hij, fun i ↦ ?_⟩
    have hev_some (x : ZMod 5) : ratEval h (some x) =
        if x * (x - 1) = 0 then none else some ((x ^ 3 - 3 * x + 1) / (x * (x - 1))) := by
      rw [ratEval_of_div_some hcop hg x, hf_eval, hg_eval]
    have hev_none : ratEval h none = none := by
      rw [ratEval_of_div_none hcop hg, hdf, hdg]; simp
    fin_cases i
    · refine ⟨none, fun u hu ↦ ?_⟩
      change u ∈ ({none, some 0, some 1} : Finset (Option (ZMod 5))) at hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · exact hev_none
      · rw [hev_some]; simp
      · rw [hev_some]; simp
    · refine ⟨some 4, fun u hu ↦ ?_⟩
      change u ∈ ({some 2, some 3, some 4} : Finset (Option (ZMod 5))) at hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · rw [hev_some]; split_ifs with h0
        · exact absurd h0 (by decide)
        · rw [Option.some.injEq, div_eq_iff h0]; decide
      · rw [hev_some]; split_ifs with h0
        · exact absurd h0 (by decide)
        · rw [Option.some.injEq, div_eq_iff h0]; decide
      · rw [hev_some]; split_ifs with h0
        · exact absurd h0 (by decide)
        · rw [Option.some.injEq, div_eq_iff h0]; decide
  have hb : ∀ a : Option (ZMod 5), ratEval h a ≠ some (0 : ZMod 5) := fun a ↦ by
    cases a with
    | none => rw [ratEval_of_div_none hcop hg, hdf, hdg]; simp
    | some x =>
        rw [ratEval_of_div_some hcop hg x, hf_eval, hg_eval]
        fin_cases x <;>
          (split_ifs with h0
           · simp
           · rw [ne_eq, Option.some.injEq, div_eq_iff h0, zero_mul]; decide)
  exact ⟨h, A, hgood, 0, by decide,
    card_evalIndex hgood.card_eq hgood.pairwise_disjoint,
    finrank_goodRationalCode (by omega) (by omega) hgood hb,
    hammingMinDist_goodRationalCode (by omega) (by omega) (by omega) hgood hb,
    isOptimalLRC_goodRationalCode (by omega) (by omega) (by omega) hgood hb⟩

end Witnesses

end Papers.arxiv_2605_11465
