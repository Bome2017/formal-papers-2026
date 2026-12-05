module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simone Costa, "An Improved Upper Bound for
   Recovering Pairs", arXiv:2610.03851, https://arxiv.org/abs/2610.03851. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.BinaryMarkov
public import PaperLib.InformationTheory.Entropy.Polymatroid
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Positivity

/-!
# Random-Subset Coordinates, Ordered Chain Rules, and Total Correlation

This module develops random-subset coordinate indicators, descending weight permutations,
complement-splitting measurable equivalences, ordered coordinate conditional entropies, and total
correlation identities on top of the canonical base-2 entropy carriers in
`PaperLib.InformationTheory.Entropy.BinaryMarkov` (`InformationTheory.binEntropyTwo`,
`InformationTheory.shannonEntropyRVTwo`, `InformationTheory.condEntropyRVTwo`,
`InformationTheory.mutualInfoRVTwo`), `PaperLib.InformationTheory.Entropy.Polymatroid`, and
`Mathlib.Analysis.SpecialFunctions.Log.Base` (`Real.logb 2`) for Simone Costa's upper bound on
recovering pairs (`arXiv:2610.03851`).

## Main declarations

* `Papers.arxiv_2610_03851.eq_add_posPart_sub_posPart`,
  `Papers.arxiv_2610_03851.posPart_sub_max_eq`: threshold decompositions for Mathlib's
  positive-part function `⁺`.
* `Papers.arxiv_2610_03851.setCoord`, `Papers.arxiv_2610_03851.setRestrict`,
  `Papers.arxiv_2610_03851.exists_equiv_fin_antitone`,
  `Papers.arxiv_2610_03851.splitComplMeasurableEquiv`: random-subset coordinate indicators,
  descending weight permutations, and complement-splitting measurable equivalences.
* `Papers.arxiv_2610_03851.setEnt`, `Papers.arxiv_2610_03851.coordCondEnt`,
  `Papers.arxiv_2610_03851.totalCorr`, `Papers.arxiv_2610_03851.totalCorr_univ_eq_split`:
  indicator-vector subset entropies, ordered coordinate conditional entropies, and total
  correlation.

## Source correspondence

In `recovering_pairs_arxiv_v23.tex`:
* Section 2 (, `\eqref{eq:chain-two}`–`\eqref{eq:TC-split}`):
  `setCoord`, `setRestrict`, `exists_equiv_fin_antitone`, `splitComplMeasurableEquiv`, `setEnt`,
  `coordCondEnt`, `sum_coordCondEnt_eq_setEnt_univ`, `sum_coordCondEnt_le_setEnt`,
  `setEnt_filter_gt_eq_sum_coordCondEnt`, `totalCorr`, `totalCorr_univ_eq_split`.
  Base-2 binary, Shannon, conditional entropy, mutual information, and tangent majorant bounds
  reuse `Real.logb 2` and `InformationTheory.{binEntropyTwo, shannonEntropyRVTwo,
  condEntropyRVTwo, mutualInfoRVTwo}` directly.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory Set

namespace Papers.arxiv_2610_03851

/-! ### 1. Positive-Part Threshold Identities -/

section ScalarHelpers

/-- Decomposition `a = lam + (a - lam)⁺ - (lam - a)⁺` around any threshold `lam`. -/
theorem eq_add_posPart_sub_posPart (a lam : ℝ) :
    a = lam + (a - lam)⁺ - (lam - a)⁺ := by
  rcases le_total lam a with h | h
  · rw [posPart_eq_self.mpr (sub_nonneg.mpr h), posPart_eq_zero.mpr (sub_nonpos.mpr h)]; ring
  · rw [posPart_eq_zero.mpr (sub_nonpos.mpr h), posPart_eq_self.mpr (sub_nonneg.mpr h)]; ring

/-- When `lam ≤ tau`, `(tau - max lam x)⁺ = (tau - x)⁺ - (lam - x)⁺`. -/
theorem posPart_sub_max_eq {lam tau x : ℝ} (h : lam ≤ tau) :
    (tau - max lam x)⁺ = (tau - x)⁺ - (lam - x)⁺ := by
  rcases le_total lam x with hlx | hxl
  · rw [max_eq_right hlx, posPart_eq_zero.mpr (sub_nonpos.mpr hlx), sub_zero]
  · rw [max_eq_left hxl, posPart_eq_self.mpr (sub_nonneg.mpr h),
      posPart_eq_self.mpr (sub_nonneg.mpr (hxl.trans h)),
      posPart_eq_self.mpr (sub_nonneg.mpr hxl)]
    ring

end ScalarHelpers

/-! ### 2. Random Subsets, Indicator Projections, and Total Correlation -/

section SubsetCoords

variable {Ω α : Type*}

/-- Coordinate indicator `X_i = 1_{i ∈ X}` of a random subset `X : Ω → Finset α`. -/
def setCoord [DecidableEq α] (X : Ω → Finset α) (i : α) (ω : Ω) : Bool :=
  decide (i ∈ X ω)

/-- Definitional unfolding of `setCoord`. -/
theorem setCoord_def [DecidableEq α] (X : Ω → Finset α) (i : α) (ω : Ω) :
    setCoord X i ω = decide (i ∈ X ω) := by rfl

/-- Coordinate evaluation `setCoord X i ω = true ↔ i ∈ X ω`. -/
@[simp, grind =] theorem setCoord_eq_true_iff [DecidableEq α] (X : Ω → Finset α) (i : α)
    (ω : Ω) : setCoord X i ω = true ↔ i ∈ X ω := by
  rw [setCoord_def, decide_eq_true_iff]

/-- Coordinate evaluation `setCoord X i ω = false ↔ i ∉ X ω`. -/
@[simp, grind =] theorem setCoord_eq_false_iff [DecidableEq α] (X : Ω → Finset α) (i : α)
    (ω : Ω) : setCoord X i ω = false ↔ i ∉ X ω := by
  rw [setCoord_def, decide_eq_false_iff_not]

/-- Composition of `setCoord` with a map `f : Ω' → Ω`. -/
theorem setCoord_comp [DecidableEq α] {Ω' : Type*} (X : Ω → Finset α) (i : α) (f : Ω' → Ω) :
    setCoord X i ∘ f = setCoord (X ∘ f) i := by
  ext ω; simp [setCoord_def]

/-- Restricted indicator vector `X_J : Ω → (↥J → Bool)` of `X ∩ J`. -/
def setRestrict [DecidableEq α] (J : Finset α) (X : Ω → Finset α) (ω : Ω) : ↥J → Bool :=
  fun i ↦ decide (i.1 ∈ X ω)

/-- Definitional unfolding of `setRestrict`. -/
theorem setRestrict_def [DecidableEq α] (J : Finset α) (X : Ω → Finset α) (ω : Ω) :
    setRestrict J X ω = fun i : ↥J ↦ decide (i.1 ∈ X ω) := by rfl

/-- Pointwise evaluation of `setRestrict`. -/
@[simp, grind =] theorem setRestrict_apply [DecidableEq α] (J : Finset α) (X : Ω → Finset α)
    (ω : Ω) (i : ↥J) : setRestrict J X ω i = setCoord X i.1 ω := by rfl

/-- Composition of `setRestrict` with a map `f : Ω' → Ω`. -/
theorem setRestrict_comp [DecidableEq α] (J : Finset α) {Ω' : Type*} (X : Ω → Finset α)
    (f : Ω' → Ω) : setRestrict J X ∘ f = setRestrict J (X ∘ f) := by
  ext ω i; simp [setRestrict_apply, setCoord_def]

/-- Two subsets `A, B` have equal indicator vectors on `J` iff `A ∩ J = B ∩ J`. -/
theorem setRestrict_eq_iff_inter_eq [DecidableEq α] {J : Finset α} {X Y : Ω → Finset α} {ω : Ω} :
    setRestrict J X ω = setRestrict J Y ω ↔ X ω ∩ J = Y ω ∩ J := by
  simp only [funext_iff, setRestrict_apply, setCoord_def, decide_eq_decide, Subtype.forall,
    Finset.ext_iff, Finset.mem_inter]
  exact ⟨fun h a ↦ ⟨fun ⟨ha, haJ⟩ ↦ ⟨(h a haJ).mp ha, haJ⟩,
    fun ⟨ha, haJ⟩ ↦ ⟨(h a haJ).mpr ha, haJ⟩⟩,
    fun h a haJ ↦ ⟨fun ha ↦ ((h a).mp ⟨ha, haJ⟩).1, fun ha ↦ ((h a).mpr ⟨ha, haJ⟩).1⟩⟩

/-- Every real weight vector `t : α → ℝ` on a finite type `α` admits an ordering
`π : Fin (Fintype.card α) ≃ α` along which `t ∘ π` is decreasing (`Antitone`). -/
theorem exists_equiv_fin_antitone [Fintype α] (t : α → ℝ) :
    ∃ π : Fin (Fintype.card α) ≃ α, Antitone (t ∘ π) := by
  let e₀ : Fin (Fintype.card α) ≃ α := (Fintype.equivFin α).symm
  let w : Fin (Fintype.card α) → ℝ := t ∘ e₀
  let σ : Equiv.Perm (Fin (Fintype.card α)) := _root_.Tuple.sortDesc w
  exact ⟨σ.trans e₀, _root_.Tuple.antitone_sortDesc w⟩

/-- Measurable equivalence splitting an indicator vector on `Finset.univ` into `(X_J, X_{Jᶜ})`. -/
def splitComplMeasurableEquiv [Fintype α] [DecidableEq α] (J : Finset α) :
    (↥(Finset.univ : Finset α) → Bool) ≃ᵐ (↥J → Bool) × (↥Jᶜ → Bool) where
  toEquiv :=
    { toFun := fun f ↦ (fun i ↦ f ⟨i.1, Finset.mem_univ _⟩,
        fun i ↦ f ⟨i.1, Finset.mem_univ _⟩)
      invFun := fun fg i ↦ if h : i.1 ∈ J then fg.1 ⟨i.1, h⟩
        else fg.2 ⟨i.1, Finset.mem_compl.mpr h⟩
      left_inv := fun f ↦ by ext ⟨i, _⟩; by_cases h : i ∈ J <;> simp [h]
      right_inv := fun ⟨f, g⟩ ↦ by
        ext1
        · ext ⟨i, hi⟩; simp [hi]
        · ext ⟨i, hi⟩; simp [Finset.mem_compl.mp hi] }
  measurable_toFun := Measurable.of_discrete
  measurable_invFun := Measurable.of_discrete

end SubsetCoords

section SubsetEntropyAndTotalCorr

variable {Ω α : Type*} [MeasurableSpace Ω]

/-- Almost-everywhere measurability of `setRestrict J X` from coordinatewise measurability. -/
theorem aemeasurable_setRestrict [DecidableEq α] {J : Finset α} {X : Ω → Finset α} {P : Measure Ω}
    (hX : ∀ i, AEMeasurable (setCoord X i) P) : AEMeasurable (setRestrict J X) P :=
  AEMeasurable.of_eval fun i : ↥J ↦ by simpa only [setRestrict_apply] using hX i.1

/-- Measurability of `setRestrict J X` from coordinatewise measurability. -/
theorem measurable_setRestrict [DecidableEq α] {J : Finset α} {X : Ω → Finset α}
    (hX : ∀ i, Measurable (setCoord X i)) : Measurable (setRestrict J X) :=
  measurable_pi_iff.mpr fun i : ↥J ↦ by simpa only [setRestrict_apply] using hX i.1

/-- Base-2 joint entropy `H_2(X_J)` of the indicator vector of `X ∩ J`. -/
def setEnt [DecidableEq α] (X : Ω → Finset α) (P : Measure Ω) (J : Finset α) : ℝ :=
  subsetEntropyRVReal (setCoord X) P J / Real.log 2

/-- Definitional unfolding of `setEnt`. -/
theorem setEnt_def [DecidableEq α] (X : Ω → Finset α) (P : Measure Ω) (J : Finset α) :
    setEnt X P J = subsetEntropyRVReal (setCoord X) P J / Real.log 2 := by rfl

/-- Identification `setEnt X P J = shannonEntropyRVTwo (setRestrict J X) P` with indicator-vector
entropy. -/
theorem setEnt_eq_shannonEntropyRVTwo_setRestrict [DecidableEq α] (X : Ω → Finset α)
    (P : Measure Ω) (J : Finset α) :
    setEnt X P J = shannonEntropyRVTwo (setRestrict J X) P := by
  rw [setEnt_def, subsetEntropyRVReal_eq_shannonEntropyRVReal, shannonEntropyRVTwo_def]; rfl

/-- Subset entropy on `Finset.univ` equals `shannonEntropyRVTwo (fun ω i ↦ setCoord X i ω) P`. -/
theorem setEnt_univ_eq_shannonEntropyRVTwo_setCoord [Fintype α] [DecidableEq α] {X : Ω → Finset α}
    {P : Measure Ω} (hX : ∀ i, AEMeasurable (setCoord X i) P) :
    setEnt X P Finset.univ = shannonEntropyRVTwo (fun ω i ↦ setCoord X i ω) P := by
  rw [setEnt_def, subsetEntropyRVReal_univ hX, shannonEntropyRVTwo_def]

/-- `setEnt X P ∅ = 0` on any probability space. -/
@[simp, grind =] theorem setEnt_empty [DecidableEq α] (X : Ω → Finset α) (P : Measure Ω)
    [IsProbabilityMeasure P] : setEnt X P ∅ = 0 := by
  rw [setEnt_def, subsetEntropyRVReal_empty, zero_div]

/-- Singleton subset entropy `H_2(X_{i}) = binEntropyTwo (P(i ∈ X))`. -/
theorem setEnt_singleton [DecidableEq α] {X : Ω → Finset α} {P : Measure Ω}
    [IsProbabilityMeasure P] {i : α} (hi : AEMeasurable (setCoord X i) P) :
    setEnt X P {i} = binEntropyTwo (P.real {ω | i ∈ X ω}) := by
  let e : (↥({i} : Finset α) → Bool) ≃ᵐ Bool :=
    ⟨⟨fun f ↦ f ⟨i, Finset.mem_singleton_self i⟩,
      fun b _ ↦ b,
      fun f ↦ by
        ext ⟨j, hj⟩
        have hji : j = i := Finset.mem_singleton.mp hj
        subst hji
        rfl,
      fun _ ↦ rfl⟩,
      Measurable.of_discrete, Measurable.of_discrete⟩
  have hcomp : e ∘ setRestrict {i} X = setCoord X i := by
    ext ω; exact setRestrict_apply {i} X ω ⟨i, Finset.mem_singleton_self i⟩
  have hmr : AEMeasurable (setRestrict {i} X) P :=
    AEMeasurable.of_eval fun ⟨j, hj⟩ ↦ by
      have hji : j = i := Finset.mem_singleton.mp hj
      subst hji
      simpa only [setRestrict_apply] using hi
  rw [setEnt_eq_shannonEntropyRVTwo_setRestrict, ← shannonEntropyRVTwo_comp_equiv e hmr, hcomp,
    shannonEntropyRVTwo_bool_eq_binEntropyTwo hi]
  simp only [setCoord_eq_true_iff]

/-- `setEnt X P` is a polymatroid rank function on `Finset α`. -/
theorem isPolymatroidRank_setEnt [DecidableEq α] {X : Ω → Finset α} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : ∀ i, AEMeasurable (setCoord X i) P) :
    IsPolymatroidRank (setEnt X P) := by
  have heq : setEnt X P = fun J ↦ (Real.log 2)⁻¹ * subsetEntropyRVReal (setCoord X) P J := by
    ext J; rw [setEnt_def, div_eq_inv_mul]
  rw [heq]
  exact (isPolymatroidRank_subsetEntropyRVReal hX).const_mul
    (inv_nonneg.mpr (Real.log_pos one_lt_two).le)

/-- Nonnegativity `0 ≤ setEnt X P J`. -/
theorem setEnt_nonneg [DecidableEq α] {X : Ω → Finset α} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : ∀ i, AEMeasurable (setCoord X i) P) (J : Finset α) :
    0 ≤ setEnt X P J :=
  (isPolymatroidRank_setEnt hX).nonneg J

/-- Monotonicity `J₁ ⊆ J₂ → setEnt X P J₁ ≤ setEnt X P J₂`. -/
theorem setEnt_mono [DecidableEq α] {X : Ω → Finset α} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : ∀ i, AEMeasurable (setCoord X i) P) {J₁ J₂ : Finset α}
    (hJ : J₁ ⊆ J₂) : setEnt X P J₁ ≤ setEnt X P J₂ :=
  (isPolymatroidRank_setEnt hX).mono hJ

/-- Submodularity `setEnt X P (J₁ ∪ J₂) + setEnt X P (J₁ ∩ J₂) ≤ setEnt X P J₁ + setEnt X P J₂`. -/
theorem setEnt_submodular [DecidableEq α] {X : Ω → Finset α} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : ∀ i, AEMeasurable (setCoord X i) P) (J₁ J₂ : Finset α) :
    setEnt X P (J₁ ∪ J₂) + setEnt X P (J₁ ∩ J₂) ≤ setEnt X P J₁ + setEnt X P J₂ :=
  (isPolymatroidRank_setEnt hX).submodular J₁ J₂

/-- Coordinate subadditivity `H_2(X_J) ≤ ∑ i ∈ J, binEntropyTwo (P(i ∈ X))`. -/
theorem setEnt_le_sum_singleton [DecidableEq α] {X : Ω → Finset α} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : ∀ i, AEMeasurable (setCoord X i) P) (J : Finset α) :
    setEnt X P J ≤ ∑ i ∈ J, binEntropyTwo (P.real {ω | i ∈ X ω}) := by
  have hf := isPolymatroidRank_setEnt hX
  induction J using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    have hstep := hf.insert_sub_le_insert_sub (Finset.empty_subset S) i
    rw [show (insert i ∅ : Finset α) = {i} from rfl, setEnt_empty, sub_zero,
      setEnt_singleton (hX i)] at hstep
    rw [Finset.sum_insert hi]
    linarith

/-- Ordered coordinate conditional entropy `c_i^X = H_2(X_i | X_{π(0)}, ..., X_{π(k-1)})` where
`π(k) = i`. -/
def coordCondEnt [DecidableEq α] {n : ℕ} (π : Fin n ≃ α) (X : Ω → Finset α) (P : Measure Ω)
    (i : α) : ℝ :=
  setEnt X P ((Finset.univ.filter (· ≤ π.symm i)).map π.toEmbedding) -
    setEnt X P ((Finset.univ.filter (· < π.symm i)).map π.toEmbedding)

/-- Definitional unfolding of `coordCondEnt`. -/
theorem coordCondEnt_def [DecidableEq α] {n : ℕ} (π : Fin n ≃ α) (X : Ω → Finset α)
    (P : Measure Ω) (i : α) :
    coordCondEnt π X P i =
      setEnt X P ((Finset.univ.filter (· ≤ π.symm i)).map π.toEmbedding) -
        setEnt X P ((Finset.univ.filter (· < π.symm i)).map π.toEmbedding) := by rfl

private lemma map_filter_le_eq_insert [DecidableEq α] {n : ℕ} (π : Fin n ≃ α) (r : Fin n) :
    (Finset.univ.filter (· ≤ r)).map π.toEmbedding =
      insert (π r) ((Finset.univ.filter (· < r)).map π.toEmbedding) := by
  ext a
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_toEmbedding,
    Finset.mem_insert, le_iff_eq_or_lt]
  exact ⟨fun ⟨k, hk, hka⟩ ↦ hk.elim (fun hkr ↦ Or.inl (hka ▸ hkr ▸ rfl))
      (fun hkr ↦ Or.inr ⟨k, hkr, hka⟩),
    fun h ↦ h.elim (fun ha ↦ ⟨r, Or.inl rfl, ha.symm⟩)
      (fun ⟨k, hkr, hka⟩ ↦ ⟨k, Or.inr hkr, hka⟩)⟩

/-- Identification of `coordCondEnt π X P i` with the base-2 conditional entropy
`H_2(X_i | (X_{π(j)})_{j < π⁻¹(i)})`. -/
theorem coordCondEnt_eq_condEntropyRVTwo [DecidableEq α] {n : ℕ} (π : Fin n ≃ α)
    {X : Ω → Finset α} {P : Measure Ω} [IsFiniteMeasure P]
    (hX : ∀ a, AEMeasurable (setCoord X a) P) (i : α) :
    coordCondEnt π X P i =
      condEntropyRVTwo (setCoord X i)
        (fun ω (j : {k : Fin n // k < π.symm i}) ↦ setCoord X (π j.1) ω) P := by
  set r := π.symm i
  let Pset : Finset α := (Finset.univ.filter (· ≤ r)).map π.toEmbedding
  let Qset : Finset α := (Finset.univ.filter (· < r)).map π.toEmbedding
  let V : Ω → ({k : Fin n // k < r} → Bool) := fun ω j ↦ setCoord X (π j.1) ω
  have hV : AEMeasurable V P := AEMeasurable.of_eval fun j ↦ hX (π j.1)
  let eQ : (↥Qset → Bool) ≃ᵐ ({k : Fin n // k < r} → Bool) :=
    ⟨⟨fun f j ↦ f ⟨π j.1, Finset.mem_map.mpr ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        j.2⟩, rfl⟩⟩,
      fun g a ↦ g ⟨π.symm a.1, by
        obtain ⟨k, hk, hka⟩ := Finset.mem_map.mp a.2
        have hlt := (Finset.mem_filter.mp hk).2
        simp only [Equiv.coe_toEmbedding] at hka
        rwa [← hka, π.symm_apply_apply]⟩,
      fun f ↦ by ext ⟨a, ha⟩; simp,
      fun g ↦ by ext ⟨j, hj⟩; simp⟩,
      Measurable.of_discrete, Measurable.of_discrete⟩
  let eP : (↥Pset → Bool) ≃ᵐ Bool × ({k : Fin n // k < r} → Bool) :=
    ⟨⟨fun f ↦ (f ⟨i, Finset.mem_map.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩,
        π.apply_symm_apply i⟩⟩,
        fun j ↦ f ⟨π j.1, Finset.mem_map.mpr ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          j.2.le⟩, rfl⟩⟩),
      fun bg a ↦ if h : π.symm a.1 = r then bg.1 else bg.2 ⟨π.symm a.1, by
        obtain ⟨k, hk, hka⟩ := Finset.mem_map.mp a.2
        simp only [Equiv.coe_toEmbedding] at hka
        have hle : π.symm a.1 ≤ r := by
          rw [← hka, π.symm_apply_apply]; exact (Finset.mem_filter.mp hk).2
        exact lt_of_le_of_ne hle h⟩,
      fun f ↦ by
        ext ⟨a, ha⟩
        by_cases h : π.symm a = r
        · have ha_eq : a = i := by rw [← π.apply_symm_apply a, h, π.apply_symm_apply]
          subst ha_eq; simp [r]
        · simp [h],
      fun ⟨b, g⟩ ↦ by
        ext1
        · simp [r]
        · ext ⟨j, hj⟩; simp [hj.ne]⟩,
      Measurable.of_discrete, Measurable.of_discrete⟩
  have heQ_comp : eQ ∘ setRestrict Qset X = V := by
    ext ω j; simp [eQ, setRestrict_apply, V]
  have heP_comp : eP ∘ setRestrict Pset X = fun ω ↦ (setCoord X i ω, V ω) := by
    ext ω
    · simp [eP, setRestrict_apply]
    · simp [eP, setRestrict_apply, V]
  have hQ_eq : setEnt X P Qset = shannonEntropyRVTwo V P := by
    rw [setEnt_eq_shannonEntropyRVTwo_setRestrict,
      ← shannonEntropyRVTwo_comp_equiv eQ (aemeasurable_setRestrict hX), heQ_comp]
  have hP_eq : setEnt X P Pset = shannonEntropyRVTwo (fun ω ↦ (setCoord X i ω, V ω)) P := by
    rw [setEnt_eq_shannonEntropyRVTwo_setRestrict,
      ← shannonEntropyRVTwo_comp_equiv eP (aemeasurable_setRestrict hX), heP_comp]
  rw [coordCondEnt_def, hP_eq, hQ_eq, shannonEntropyRVTwo_prod_eq_right (hX i) hV]
  ring

/-- Chain-rule sum `∑ i, c_i^X = H_2(X)` over all coordinates. -/
theorem sum_coordCondEnt_eq_setEnt_univ [Fintype α] [DecidableEq α] {n : ℕ} (π : Fin n ≃ α)
    {X : Ω → Finset α} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ i, AEMeasurable (setCoord X i) P) :
    ∑ i : α, coordCondEnt π X P i = setEnt X P Finset.univ := by
  have hf := isPolymatroidRank_setEnt hX
  rw [← π.sum_comp (coordCondEnt π X P)]
  have hterm : ∀ r : Fin n, coordCondEnt π X P (π r) =
      setEnt X P ((Finset.univ.filter (· ≤ r)).image π) -
        setEnt X P ((Finset.univ.filter (· < r)).image π) := fun r ↦ by
    simp only [coordCondEnt_def, π.symm_apply_apply, Finset.map_eq_image, Equiv.coe_toEmbedding]
  simp_rw [hterm]
  rw [← hf.eq_sum_fin_insert_sub π]
  congr 1
  ext a
  simp

/-- Nonnegativity `0 ≤ c_i^X` of ordered coordinate conditional entropy. -/
theorem coordCondEnt_nonneg [DecidableEq α] {n : ℕ} (π : Fin n ≃ α) {X : Ω → Finset α}
    {P : Measure Ω} [IsProbabilityMeasure P] (hX : ∀ a, AEMeasurable (setCoord X a) P) (i : α) :
    0 ≤ coordCondEnt π X P i := by
  rw [coordCondEnt_def, map_filter_le_eq_insert, π.apply_symm_apply]
  exact sub_nonneg.mpr (setEnt_mono hX (Finset.subset_insert _ _))

/-- Marginal upper bound `c_i^X ≤ binEntropyTwo (P(i ∈ X))`. -/
theorem coordCondEnt_le_binEntropyTwo [DecidableEq α] {n : ℕ} (π : Fin n ≃ α) {X : Ω → Finset α}
    {P : Measure Ω} [IsProbabilityMeasure P] (hX : ∀ a, AEMeasurable (setCoord X a) P) (i : α) :
    coordCondEnt π X P i ≤ binEntropyTwo (P.real {ω | i ∈ X ω}) := by
  have hf := isPolymatroidRank_setEnt hX
  rw [coordCondEnt_def, map_filter_le_eq_insert, π.apply_symm_apply]
  have hle := hf.insert_sub_le_insert_sub
    (Finset.empty_subset ((Finset.univ.filter (· < π.symm i)).map π.toEmbedding)) i
  rwa [show (insert i ∅ : Finset α) = {i} from rfl, setEnt_empty, sub_zero,
    setEnt_singleton (hX i)] at hle

private lemma isPolymatroidRank_inter_setEnt [DecidableEq α] {X : Ω → Finset α} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : ∀ a, AEMeasurable (setCoord X a) P) (S : Finset α) :
    IsPolymatroidRank (fun A : Finset α ↦ setEnt X P (S ∩ A)) := by
  have hf := isPolymatroidRank_setEnt hX
  refine ⟨by simp [hf.map_empty], fun A B hAB ↦ hf.mono (Finset.inter_subset_inter_left hAB),
    fun A B ↦ ?_⟩
  dsimp only
  rw [Finset.inter_union_distrib_left,
    show S ∩ (A ∩ B) = (S ∩ A) ∩ (S ∩ B) by ext x; simp; tauto]
  exact hf.submodular (S ∩ A) (S ∩ B)

private lemma sum_subset_eq_sum_fin [DecidableEq α] {n : ℕ} (π : Fin n ≃ α)
    (S : Finset α) (g : α → ℝ) :
    ∑ i ∈ S, g i = ∑ r : Fin n, if π r ∈ S then g (π r) else 0 := by
  let _ : Fintype α := Fintype.ofEquiv (Fin n) π
  have hS : S = Finset.univ.filter (· ∈ S) := by ext a; simp
  conv_lhs => rw [hS]
  rw [Finset.sum_filter, ← π.sum_comp (fun a ↦ if a ∈ S then g a else 0)]

/-- Projection-chain lower bound `∑ i ∈ S, c_i^X ≤ H_2(X_S)` for every `S ⊆ [n]`. -/
theorem sum_coordCondEnt_le_setEnt [DecidableEq α] {n : ℕ} (π : Fin n ≃ α)
    {X : Ω → Finset α} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ a, AEMeasurable (setCoord X a) P) (S : Finset α) :
    ∑ i ∈ S, coordCondEnt π X P i ≤ setEnt X P S := by
  let _ : Fintype α := Fintype.ofEquiv (Fin n) π
  have hf := isPolymatroidRank_setEnt hX
  have hfS := isPolymatroidRank_inter_setEnt hX S
  have htele := hfS.eq_sum_fin_insert_sub π
  have huniv : Finset.univ.image (π : Fin n → α) = Finset.univ := by ext a; simp
  rw [huniv, Finset.inter_univ] at htele
  rw [htele, sum_subset_eq_sum_fin π S]
  refine Finset.sum_le_sum fun r _ ↦ ?_
  let Qr : Finset α := (Finset.univ.filter (· < r)).map π.toEmbedding
  have hPr : (Finset.univ.filter (· ≤ r)).image (π : Fin n → α) = insert (π r) Qr := by
    simpa [Qr, Finset.map_eq_image] using map_filter_le_eq_insert π r
  have hQr : (Finset.univ.filter (· < r)).image (π : Fin n → α) = Qr := by
    simp [Qr, Finset.map_eq_image]
  rw [hPr, hQr]
  by_cases hmem : π r ∈ S
  · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hmem), coordCondEnt_def, π.symm_apply_apply,
      map_filter_le_eq_insert, Finset.inter_insert_of_mem hmem]
    exact hf.insert_sub_le_insert_sub Finset.inter_subset_right (π r)
  · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hmem h), Finset.inter_insert_of_notMem hmem,
      sub_self]

/-- Initial-segment equality in the projection-chain rule: if `S` is downward-closed along `π`,
then `H_2(X_S) = ∑ i ∈ S, c_i^X`. -/
theorem setEnt_eq_sum_coordCondEnt_of_downwardClosed [DecidableEq α] {n : ℕ}
    (π : Fin n ≃ α) {X : Ω → Finset α} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ a, AEMeasurable (setCoord X a) P) {S : Finset α}
    (hS : ∀ ⦃k m : Fin n⦄, k ≤ m → π m ∈ S → π k ∈ S) :
    setEnt X P S = ∑ i ∈ S, coordCondEnt π X P i := by
  let _ : Fintype α := Fintype.ofEquiv (Fin n) π
  have hfS := isPolymatroidRank_inter_setEnt hX S
  have htele := hfS.eq_sum_fin_insert_sub π
  have huniv : Finset.univ.image (π : Fin n → α) = Finset.univ := by ext a; simp
  rw [huniv, Finset.inter_univ] at htele
  rw [htele, sum_subset_eq_sum_fin π S]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  let Qr : Finset α := (Finset.univ.filter (· < r)).map π.toEmbedding
  have hPr : (Finset.univ.filter (· ≤ r)).image (π : Fin n → α) = insert (π r) Qr := by
    simpa [Qr, Finset.map_eq_image] using map_filter_le_eq_insert π r
  have hQr : (Finset.univ.filter (· < r)).image (π : Fin n → α) = Qr := by
    simp [Qr, Finset.map_eq_image]
  rw [hPr, hQr]
  by_cases hmem : π r ∈ S
  · have hQsub : Qr ⊆ S := by
      intro a ha
      obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp ha
      exact hS (Finset.mem_filter.mp hk).2.le hmem
    rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hmem), coordCondEnt_def, π.symm_apply_apply,
      map_filter_le_eq_insert, Finset.inter_insert_of_mem hmem, Finset.inter_eq_right.mpr hQsub]
  · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hmem h), Finset.inter_insert_of_notMem hmem,
      sub_self]

/-- Superlevel-set specialization of initial-segment equality: if `t ∘ π` is antitone, then every
threshold set `J_u = {i | u < t i}` satisfies `H_2(X_{J_u}) = ∑ i ∈ J_u, c_i^X`. -/
theorem setEnt_filter_gt_eq_sum_coordCondEnt [Fintype α] [DecidableEq α] {n : ℕ} (π : Fin n ≃ α)
    {X : Ω → Finset α} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ a, AEMeasurable (setCoord X a) P) {t : α → ℝ} (ht : Antitone (t ∘ π)) (u : ℝ) :
    setEnt X P (Finset.univ.filter fun i ↦ u < t i) =
      ∑ i ∈ Finset.univ.filter (fun i ↦ u < t i), coordCondEnt π X P i :=
  setEnt_eq_sum_coordCondEnt_of_downwardClosed π hX fun _ _ hkm hm ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hm).2.trans_le (ht hkm)⟩

/-- Joint entropy of `(X_J, X_{Jᶜ})` equals `H_2(X)`. -/
theorem shannonEntropyRVTwo_prod_setRestrict_compl [Fintype α] [DecidableEq α]
    {X : Ω → Finset α} {P : Measure Ω} (hX : ∀ i, AEMeasurable (setCoord X i) P)
    (J : Finset α) :
    shannonEntropyRVTwo (fun ω ↦ (setRestrict J X ω, setRestrict Jᶜ X ω)) P =
      setEnt X P Finset.univ := by
  have hcomp : splitComplMeasurableEquiv J ∘ setRestrict Finset.univ X =
      fun ω ↦ (setRestrict J X ω, setRestrict Jᶜ X ω) := by
    ext ω i <;> simp [splitComplMeasurableEquiv, setRestrict_apply]
  rw [setEnt_eq_shannonEntropyRVTwo_setRestrict,
    ← shannonEntropyRVTwo_comp_equiv (splitComplMeasurableEquiv J) (aemeasurable_setRestrict hX),
    hcomp]

/-- Total correlation `TC(X_J) = ∑ i ∈ J, binEntropyTwo (P(i ∈ X)) - H_2(X_J)` of a random subset
`X` on `J`. -/
def totalCorr [DecidableEq α] (X : Ω → Finset α) (P : Measure Ω) (J : Finset α) : ℝ :=
  (∑ i ∈ J, binEntropyTwo (P.real {ω | i ∈ X ω})) - setEnt X P J

/-- Definitional unfolding of `totalCorr`. -/
theorem totalCorr_def [DecidableEq α] (X : Ω → Finset α) (P : Measure Ω) (J : Finset α) :
    totalCorr X P J = (∑ i ∈ J, binEntropyTwo (P.real {ω | i ∈ X ω})) - setEnt X P J := by rfl

/-- `TC(X_∅) = 0`. -/
@[simp, grind =] theorem totalCorr_empty [DecidableEq α] (X : Ω → Finset α) (P : Measure Ω)
    [IsProbabilityMeasure P] : totalCorr X P ∅ = 0 := by simp [totalCorr_def]

/-- Nonnegativity `0 ≤ TC(X_J)` by entropy subadditivity. -/
theorem totalCorr_nonneg [DecidableEq α] {X : Ω → Finset α} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : ∀ i, AEMeasurable (setCoord X i) P) (J : Finset α) :
    0 ≤ totalCorr X P J :=
  sub_nonneg.mpr (setEnt_le_sum_singleton hX J)

/-- Exact total-correlation split `TC(X) = TC(X_J) + TC(X_{Jᶜ}) + I_2(X_J; X_{Jᶜ})`. -/
theorem totalCorr_univ_eq_split [Fintype α] [DecidableEq α] {X : Ω → Finset α} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : ∀ i, AEMeasurable (setCoord X i) P) (J : Finset α) :
    totalCorr X P Finset.univ =
      totalCorr X P J + totalCorr X P Jᶜ +
        mutualInfoRVTwo (setRestrict J X) (setRestrict Jᶜ X) P := by
  have hsum := (Finset.sum_add_sum_compl J (fun i ↦ binEntropyTwo (P.real {ω | i ∈ X ω}))).symm
  rw [totalCorr_def, totalCorr_def, totalCorr_def,
    mutualInfoRVTwo_eq_add_sub_joint (aemeasurable_setRestrict hX) (aemeasurable_setRestrict hX),
    ← setEnt_eq_shannonEntropyRVTwo_setRestrict, ← setEnt_eq_shannonEntropyRVTwo_setRestrict,
    shannonEntropyRVTwo_prod_setRestrict_compl hX J, hsum]
  ring

/-- Monotonicity `TC(X_J) ≤ TC(X)` of total correlation with respect to the full ground set. -/
theorem totalCorr_le_totalCorr_univ [Fintype α] [DecidableEq α] {X : Ω → Finset α}
    {P : Measure Ω} [IsProbabilityMeasure P] (hX : ∀ i, AEMeasurable (setCoord X i) P)
    (J : Finset α) : totalCorr X P J ≤ totalCorr X P Finset.univ := by
  rw [totalCorr_univ_eq_split hX J]
  linarith [totalCorr_nonneg hX Jᶜ,
    mutualInfoRVTwo_nonneg (setRestrict J X) (setRestrict Jᶜ X) P]

end SubsetEntropyAndTotalCorr

end Papers.arxiv_2610_03851

end
