module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eren Ercan, "Ptolemaic negative type and
   the values q(6) and q(7)", arXiv:2608.20606, https://arxiv.org/abs/2608.20606. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_20606.TwoAnchor
public import Papers.arxiv_2608_20606.CoefficientTransport
public import PaperLib.Combinatorics.MatroidHodge.TriangularThreshold

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Six-Point Ptolemaic Negative Type and `q(7) = 1`

This module formalizes Section 9 (`thm:P6`, `cor:q7`) of Eren Ercan, "Ptolemaic negative type and
the values q(6) and q(7)" (`arXiv:2608.20606`), under standard Lean axioms.

Every finite Ptolemaic metric space on at most six points has `1`-negative type (`P(6) ≥ 1`):
sign patterns with `a ≤ 1` positive entries follow from the one-anchor inequality at `q = 1`,
sign patterns with `a = 2` and `b ≤ 4` negative entries follow from the two-anchor inequality at
`q = 1` since `κ_1 = 1 / 3 = 1 / (4 - 1)`, and the balanced `3 + 3` sign pattern reduces via
coefficient transport and metric inversion (`balanced_reduction_card`) to `2 + 4`. Sharpness is
witnessed by the complete split metric `Metric.CompleteSplit 3 3` with weights `1 / 3` on the
three-vertex clique and `-1 / 3` on the three-vertex independent set, yielding `P(6) = 1` and
`q(7) = 1`.

## Main declarations
- `sixPoint_one_pos_hasSignPatternNegType`, `sixPoint_two_pos_hasSignPatternNegType`,
  `sixPoint_two_four_hasCardSignPatternNegType`, `sixPoint_three_three_hasCardSignPatternNegType`,
  `sixPoint_hasCardSignPatternNegType`: sign-pattern negative-type bounds at `q = 1` for
  `a + b ≤ 6`.
- `sixPoint_hasNegType`, `sixPoint_negTypeFormSelf_nonpos`, `sixPoint_hasNegType_of_le_one`:
  every Ptolemaic metric space on at most `6` points has `q`-negative type for `0 < q ≤ 1`
  (`thm:P6`).
- `sixPoint_completeSplit_weights_pos_card`, `sixPoint_completeSplit_weights_neg_card`,
  `sixPoint_completeSplit_weights_eq`, `sixPoint_completeSplit_weights_ineq_iff`,
  `sixPoint_completeSplit_weights_nonpos_iff`, `sixPoint_completeSplit_sharp_pos`,
  `sixPoint_completeSplit_sharp_eq`, `sixPoint_completeSplit_sharp`: sharpness of `q = 1` on
  `Metric.CompleteSplit 3 3` (`thm:P6`).
- `sixPoint_mem_ptolemaicNegTypeExpSet_iff`, `universalPtolemaicNegTypeExp_six`: `P(6) = 1`
  (`thm:P6`).
- `unifTwoThreshold_seven`, `bhklUniformThresholdConjecture_at_seven`: `q(7) = 1` (`cor:q7`) and
  verification of the BHKL uniform rank-`2` threshold conjecture at `n = 7`.

## Source correspondence
- `sixPoint_hasCardSignPatternNegType`, `sixPoint_hasNegType`, `sixPoint_completeSplit_sharp`,
  `universalPtolemaicNegTypeExp_six`: `thm:P6`.
- `unifTwoThreshold_seven`: `cor:q7`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2608_20606

/-! ### Private helpers -/

private lemma one_le_log2_three : (1 : ℝ) ≤ Real.logb 2 3 := by
  rw [← Real.logb_self_eq_one one_lt_two]
  exact (Real.logb_le_logb one_lt_two zero_lt_two (by norm_num)).mpr (by norm_num)

private lemma posCount_add_negCount_le_card {X : Type*} [Fintype X] (c : X → ℝ) :
    posCount c + negCount c ≤ Fintype.card X := by
  classical
  let P : Finset X := Finset.univ.filter fun x ↦ 0 < c x
  let N : Finset X := Finset.univ.filter fun x ↦ c x < 0
  have hdisj : Disjoint P N := by
    rw [Finset.disjoint_left]
    intro x hxP hxN
    have h1 : 0 < c x := (Finset.mem_filter.mp hxP).2
    have h2 : c x < 0 := (Finset.mem_filter.mp hxN).2
    linarith
  rw [posCount_def, negCount_def, ← Finset.card_union_of_disjoint hdisj]
  exact Finset.card_le_univ (P ∪ N)

/-! ### Sign-pattern bounds at exponent one (`thm:P6`) -/

/-- At `q = 1`, every `1 + r` sign pattern satisfies the negative-type inequality in all finite
Ptolemaic metric spaces via `oneAnchor_ineq`. -/
theorem sixPoint_one_pos_hasSignPatternNegType (r : ℕ) :
    HasSignPatternNegType (fun X _ _ ↦ Metric.IsPtolemaic X) 1 1 r := by
  classical
  rw [hasSignPatternNegType_def]
  intro X _ _ _ c hc ha hb
  rw [Metric.negTypeFormSelf_eq_negTypeForm]
  have hr2 : 2 ≤ max r 2 := le_max_right r 2
  have hcond : hq 1 ≤ 2 / ((↑(max r 2) : ℝ) - 1) := by
    rw [hq_one]
    have hden : (0 : ℝ) < (↑(max r 2) : ℝ) - 1 := by
      have : (2 : ℝ) ≤ ↑(max r 2) := by exact_mod_cast hr2
      linarith
    exact div_nonneg zero_le_two hden.le
  exact oneAnchor_ineq le_rfl (by norm_num) hr2 hcond id hc
    (by simpa only [posCount_def] using ha)
    (by simpa only [negCount_def] using hb.le.trans (le_max_left r 2))

/-- At `q = 1`, every `2 + r` sign pattern with `r ≤ 4` satisfies the negative-type inequality in
all finite Ptolemaic metric spaces via `twoAnchor_hasSignPatternNegType_of_le` using
`κ_1 = 1 / 3 = 1 / (4 - 1)`. -/
theorem sixPoint_two_pos_hasSignPatternNegType {r : ℕ} (hr : r ≤ 4) :
    HasSignPatternNegType (fun X _ _ ↦ Metric.IsPtolemaic X) 1 2 r := by
  have hcond : kappaQ 1 ≤ 1 / ((4 : ℝ) - 1) := by rw [kappaQ_one]; norm_num
  exact twoAnchor_hasSignPatternNegType_of_le le_rfl one_le_log2_three hr (by omega) hcond

/-- Fixed-cardinality `2 + 4` sign-pattern negative type at `q = 1` for Ptolemaic metric
spaces. -/
theorem sixPoint_two_four_hasCardSignPatternNegType (m : ℕ) :
    HasCardSignPatternNegType (fun X _ _ ↦ Metric.IsPtolemaic X) m 1 2 4 := by
  have hcond : kappaQ 1 ≤ 1 / ((4 : ℝ) - 1) := by rw [kappaQ_one]; norm_num
  exact twoAnchor_hasCardSignPatternNegType m le_rfl one_le_log2_three (by omega) hcond

/-- Fixed-cardinality balanced `3 + 3` sign-pattern negative type at `q = 1` for Ptolemaic
metric spaces, reduced to `2 + 4` by `balanced_reduction_card` (`thm:P6`). -/
theorem sixPoint_three_three_hasCardSignPatternNegType (m : ℕ) :
    HasCardSignPatternNegType (fun X _ _ ↦ Metric.IsPtolemaic X) m 1 3 3 :=
  balanced_reduction_card isInversionClosed_isPtolemaic zero_lt_one (k := 3)
    (sixPoint_two_four_hasCardSignPatternNegType m)

/-- Every sign pattern `a + b` with `a + b ≤ 6` satisfies the `1`-negative-type inequality on
all `m`-point Ptolemaic metric spaces (`thm:P6`). -/
theorem sixPoint_hasCardSignPatternNegType (m : ℕ) {a b : ℕ} (hab : a + b ≤ 6) :
    HasCardSignPatternNegType (fun X _ _ ↦ Metric.IsPtolemaic X) m 1 a b := by
  have hle : ∀ {a' b' : ℕ}, a' + b' ≤ 6 → a' ≤ b' →
      HasCardSignPatternNegType (fun X _ _ ↦ Metric.IsPtolemaic X) m 1 a' b' := by
    intro a' b' hab' hord
    have ha' : a' = 0 ∨ a' = 1 ∨ a' = 2 ∨ a' = 3 := by omega
    rcases ha' with rfl | rfl | rfl | rfl
    · exact hasCardSignPatternNegType_zero_left _ m 1 b'
    · exact (hasSignPatternNegType_iff_forall_card _ 1 1 b').mp
        (sixPoint_one_pos_hasSignPatternNegType b') m
    · exact (hasSignPatternNegType_iff_forall_card _ 1 2 b').mp
        (sixPoint_two_pos_hasSignPatternNegType (by omega : b' ≤ 4)) m
    · have hb' : b' = 3 := by omega
      subst hb'
      exact sixPoint_three_three_hasCardSignPatternNegType m
  rcases le_or_gt a b with hord | hgt
  · exact hle hab hord
  · exact (hasCardSignPatternNegType_symm _ m 1 a b).mpr (hle (by omega) hgt.le)

/-! ### The six-point negative-type theorem (`thm:P6`) -/

/-- Every finite Ptolemaic metric space on at most `6` points has `1`-negative type (`thm:P6`). -/
theorem sixPoint_hasNegType {X : Type*} [Fintype X] [MetricSpace X] [Metric.IsPtolemaic X]
    (hcard : Fintype.card X ≤ 6) : Metric.HasNegType X 1 := by
  let m : ℕ := Fintype.card X
  let e : X ≃ Fin m := Fintype.equivFin X
  let inst : MetricSpace (Fin m) := MetricSpace.induced e.symm e.symm.injective inferInstance
  let eIso : X ≃ᵢ Fin m :=
    { toEquiv := e
      isometry_toFun := fun x y ↦ by
        simp only [edist_dist]
        congr 1
        change @dist (Fin m) inst.toDist (e x) (e y) = dist x y
        change dist (e.symm (e x)) (e.symm (e y)) = dist x y
        simp }
  have hptol : @Metric.IsPtolemaic (Fin m) inst.toPseudoMetricSpace :=
    @Metric.IsPtolemaic.of_isometryEquiv X (Fin m) inferInstance inst.toPseudoMetricSpace eIso
      inferInstance
  have hneg : @Metric.HasNegType (Fin m) inst.toPseudoMetricSpace 1 := by
    rw [@Metric.hasNegType_iff_forall_fintype (Fin m) inst.toPseudoMetricSpace _ 1]
    intro c hc
    have hsum : posCount c + negCount c ≤ 6 :=
      (posCount_add_negCount_le_card c).trans (by simpa only [Fintype.card_fin] using hcard)
    have hpat := sixPoint_hasCardSignPatternNegType m hsum
    rw [hasCardSignPatternNegType_def] at hpat
    exact @hpat (Fin m) inferInstance inst (Fintype.card_fin m) hptol c hc rfl rfl
  exact @Metric.HasNegType.of_isometryEquiv (Fin m) X inst.toPseudoMetricSpace inferInstance
    eIso.symm 1 hneg

/-- Every zero-sum weight vector on a Ptolemaic metric space with at most `6` points has
nonpositive `1`-negative-type form (`thm:P6`). -/
theorem sixPoint_negTypeFormSelf_nonpos {X : Type*} [Fintype X] [MetricSpace X]
    [Metric.IsPtolemaic X] (hcard : Fintype.card X ≤ 6) {c : X → ℝ} (hc : ∑ x, c x = 0) :
    Metric.negTypeFormSelf X 1 c ≤ 0 :=
  (Metric.hasNegType_iff_forall_fintype.mp (sixPoint_hasNegType hcard)) c hc

/-- Every finite Ptolemaic metric space on at most `6` points has `q`-negative type for every
exponent `0 < q ≤ 1`. -/
theorem sixPoint_hasNegType_of_le_one {X : Type*} [Fintype X] [MetricSpace X]
    [Metric.IsPtolemaic X] (hcard : Fintype.card X ≤ 6) {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    Metric.HasNegType X q :=
  (sixPoint_hasNegType hcard).mono hq0 hq1

/-! ### Complete-split sharpness on `CS(3, 3)` (`thm:P6`) -/

/-- `Metric.completeSplitWeights 3 3` has `3` positive weights. -/
theorem sixPoint_completeSplit_weights_pos_card :
    posCount (Metric.completeSplitWeights 3 3) = 3 := by
  classical
  let S : Finset (Metric.CompleteSplit 3 3) :=
    Finset.univ.image (fun i : Fin 3 ↦ Metric.CompleteSplit.mk (Sum.inl i))
  have heq : (Finset.univ.filter fun u : Metric.CompleteSplit 3 3 ↦
      0 < Metric.completeSplitWeights 3 3 u) = S := by
    ext ⟨s | t⟩ <;> simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Metric.CompleteSplit.mk.injEq]
    · simp only [Metric.completeSplitWeights_inl, Nat.cast_ofNat, Sum.inl.injEq]
      exact ⟨fun _ ↦ ⟨s, rfl⟩, fun _ ↦ by norm_num⟩
    · simp only [Metric.completeSplitWeights_inr, Nat.cast_ofNat, reduceCtorEq, exists_false,
        iff_false, not_lt]
      norm_num
  rw [posCount_def, heq, Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl),
    Finset.card_univ, Fintype.card_fin]

/-- `Metric.completeSplitWeights 3 3` has `3` negative weights. -/
theorem sixPoint_completeSplit_weights_neg_card :
    negCount (Metric.completeSplitWeights 3 3) = 3 := by
  classical
  let S : Finset (Metric.CompleteSplit 3 3) :=
    Finset.univ.image (fun j : Fin 3 ↦ Metric.CompleteSplit.mk (Sum.inr j))
  have heq : (Finset.univ.filter fun u : Metric.CompleteSplit 3 3 ↦
      Metric.completeSplitWeights 3 3 u < 0) = S := by
    ext ⟨s | t⟩ <;> simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Metric.CompleteSplit.mk.injEq]
    · simp only [Metric.completeSplitWeights_inl, Nat.cast_ofNat, reduceCtorEq, exists_false,
        iff_false, not_lt]
      norm_num
    · simp only [Metric.completeSplitWeights_inr, Nat.cast_ofNat, Sum.inr.injEq]
      exact ⟨fun _ ↦ ⟨t, rfl⟩, fun _ ↦ by norm_num⟩
  rw [negCount_def, heq, Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl),
    Finset.card_univ, Fintype.card_fin]

/-- Exact quadratic-form formula on `Metric.CompleteSplit 3 3` with weights `1 / 3` on the
clique and `-1 / 3` on the independent set for `q ≠ 0`. -/
theorem sixPoint_completeSplit_weights_eq {q : ℝ} (hq0 : q ≠ 0) :
    Metric.negTypeFormSelf (Metric.CompleteSplit 3 3) q (Metric.completeSplitWeights 3 3) =
      (2 / 3 : ℝ) * (2 : ℝ) ^ q - 4 / 3 := by
  rw [Metric.completeSplit_negTypeForm_weights (by omega) (by omega) hq0]
  norm_num

/-- Equivalence `1 / 3 + (1 / 3) * 2^q ≤ 1 ↔ q ≤ 1` from the sharpness calculation in
`thm:P6`. -/
theorem sixPoint_completeSplit_weights_ineq_iff (q : ℝ) :
    (1 / 3 : ℝ) + (1 / 3 : ℝ) * (2 : ℝ) ^ q ≤ 1 ↔ q ≤ 1 := by
  constructor
  · intro h
    have hpow : (2 : ℝ) ^ q ≤ (2 : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]; linarith
    exact (Real.rpow_le_rpow_left_iff one_lt_two).mp hpow
  · intro h
    have hpow : (2 : ℝ) ^ q ≤ 2 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) h).trans_eq (Real.rpow_one 2)
    linarith

/-- Nonpositivity of `Metric.negTypeFormSelf (CompleteSplit 3 3) q (completeSplitWeights 3 3)`
holds if and only if `q ≤ 1`. -/
theorem sixPoint_completeSplit_weights_nonpos_iff (q : ℝ) :
    Metric.negTypeFormSelf (Metric.CompleteSplit 3 3) q (Metric.completeSplitWeights 3 3) ≤ 0 ↔
      q ≤ 1 := by
  by_cases hq0 : q = 0
  · subst hq0
    have hsum : Metric.negTypeFormSelf (Metric.CompleteSplit 3 3) 0
        (Metric.completeSplitWeights 3 3) = 0 := by
      simp only [Metric.negTypeFormSelf_def, Real.rpow_zero, mul_one]
      have h0 := Metric.sum_completeSplitWeights (p := 3) (r := 3) (by omega) (by omega)
      simp_rw [← Finset.mul_sum, h0, mul_zero, Finset.sum_const_zero]
    rw [hsum]
    constructor <;> intro _ <;> norm_num
  · rw [sixPoint_completeSplit_weights_eq hq0]
    have heqv : (2 / 3 : ℝ) * (2 : ℝ) ^ q - 4 / 3 ≤ 0 ↔
        (1 / 3 : ℝ) + (1 / 3 : ℝ) * (2 : ℝ) ^ q ≤ 1 := by
      constructor <;> intro h <;> linarith
    exact heqv.trans (sixPoint_completeSplit_weights_ineq_iff q)

/-- For `q > 1`, `Metric.completeSplitWeights 3 3` gives a strictly positive quadratic form on
`Metric.CompleteSplit 3 3`. -/
theorem sixPoint_completeSplit_sharp_pos {q : ℝ} (hq : 1 < q) :
    0 < Metric.negTypeFormSelf (Metric.CompleteSplit 3 3) q
      (Metric.completeSplitWeights 3 3) := by
  by_contra hle
  push Not at hle
  linarith [(sixPoint_completeSplit_weights_nonpos_iff q).mp hle]

/-- At `q = 1`, `Metric.completeSplitWeights 3 3` attains exact equality `0` on
`Metric.CompleteSplit 3 3`. -/
theorem sixPoint_completeSplit_sharp_eq :
    Metric.negTypeFormSelf (Metric.CompleteSplit 3 3) 1
      (Metric.completeSplitWeights 3 3) = 0 := by
  rw [sixPoint_completeSplit_weights_eq one_ne_zero]
  norm_num

/-- Sharpness summary on `Metric.CompleteSplit 3 3` (`thm:P6`): cardinality `6`, Ptolemaic
property, explicit quadratic-form formula for `q ≠ 0`, threshold equivalence
`1 / 3 + 1 / 3 * 2^q ≤ 1 ↔ q ≤ 1`, and failure of `q`-negative type for all `q > 1`. -/
theorem sixPoint_completeSplit_sharp :
    Fintype.card (Metric.CompleteSplit 3 3) = 6 ∧
      Metric.IsPtolemaic (Metric.CompleteSplit 3 3) ∧
      (∀ q : ℝ, q ≠ 0 →
        Metric.negTypeFormSelf (Metric.CompleteSplit 3 3) q
          (Metric.completeSplitWeights 3 3) = (2 / 3 : ℝ) * (2 : ℝ) ^ q - 4 / 3) ∧
      (∀ q : ℝ, (1 / 3 : ℝ) + (1 / 3 : ℝ) * (2 : ℝ) ^ q ≤ 1 ↔ q ≤ 1) ∧
      (∀ q : ℝ, 1 < q → ¬ Metric.HasNegType (Metric.CompleteSplit 3 3) q) := by
  refine ⟨by simp, inferInstance, fun q hq0 ↦ sixPoint_completeSplit_weights_eq hq0,
    sixPoint_completeSplit_weights_ineq_iff, fun q hq hneg ↦ ?_⟩
  have hpos := sixPoint_completeSplit_sharp_pos hq
  have hle := (Metric.hasNegType_iff_forall_fintype.mp hneg) (Metric.completeSplitWeights 3 3)
    (Metric.sum_completeSplitWeights (by omega) (by omega))
  linarith

/-! ### Exact values `P(6) = 1` (`thm:P6`) and `q(7) = 1` (`cor:q7`) -/

/-- For `q > 0`, `q` is a universal six-point Ptolemaic negative-type exponent iff `q ≤ 1`. -/
theorem sixPoint_mem_ptolemaicNegTypeExpSet_iff {q : ℝ} (hq : 0 < q) :
    q ∈ Metric.ptolemaicNegTypeExpSet 6 ↔ q ≤ 1 := by
  rw [Metric.mem_ptolemaicNegTypeExpSet_iff]
  constructor
  · rintro ⟨_, h6⟩
    by_contra hlt
    push Not at hlt
    exact sixPoint_completeSplit_sharp.2.2.2.2 q hlt
      (h6 (Metric.CompleteSplit 3 3) sixPoint_completeSplit_sharp.1)
  · intro hq1
    exact ⟨hq, fun _ _ _ _ hcard ↦ sixPoint_hasNegType_of_le_one hcard.le hq hq1⟩

/-- The universal six-point Ptolemaic negative-type exponent equals `1`: `P(6) = 1` (`thm:P6`). -/
theorem universalPtolemaicNegTypeExp_six : Metric.universalPtolemaicNegTypeExp 6 = 1 := by
  have h1 : (1 : ℝ) ∈ Metric.ptolemaicNegTypeExpSet 6 :=
    (sixPoint_mem_ptolemaicNegTypeExpSet_iff zero_lt_one).mpr le_rfl
  have hle : 1 ≤ Metric.universalPtolemaicNegTypeExp 6 := by
    rw [Metric.universalPtolemaicNegTypeExp_def]
    exact le_csSup (Metric.ptolemaicNegTypeExpSet_bddAbove (by omega)) h1
  exact le_antisymm Metric.universalPtolemaicNegTypeExp_six_le_one hle

/-- The triangular Lorentzian threshold of `U_{2,7}` equals `1`: `q(7) = 1` (`cor:q7`). -/
theorem unifTwoThreshold_seven : Matroid.unifTwoThreshold 7 = 1 := by
  rw [Matroid.unifTwoThreshold_eq_universalPtolemaicNegTypeExp (by omega)]
  exact universalPtolemaicNegTypeExp_six

/-- Verification of `Matroid.BHKLUniformThresholdConjecture` at `n = 7`. -/
theorem bhklUniformThresholdConjecture_at_seven :
    Matroid.unifTwoThreshold 7 =
      if Even 7 then 2 * Real.logb 2 ((7 : ℝ) / ((7 : ℝ) - 2))
      else Real.logb 2 (((7 : ℝ) + 1) / ((7 : ℝ) - 3)) := by
  have hodd : ¬ Even 7 := by decide
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hodd), unifTwoThreshold_seven]
  norm_num [Real.logb_self_eq_one one_lt_two]

end Papers.arxiv_2608_20606
