module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksa Milojevic, Benny Sudakov, "On the
   Probability a Weighted Bernoulli Sum Exceeds Its Mean", arXiv:2606.30287,
   https://arxiv.org/abs/2606.30287. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_30287.WeightedBernoulli

/-!
# Counterexamples on `(1/3, 1)` and Symmetry at `p = 1/2`

This module formalizes the failure of the weighted Bernoulli mean bound on
`(1/3, 1/2) ∪ (1/2, 1)` together with its unconditional validity at the exceptional point
`p = 1/2` in Aleksa Milojević and Benny Sudakov,
*On the Probability a Weighted Bernoulli Sum Exceeds Its Mean* (`arXiv:2606.30287v1`),
proved under standard Lean axioms.

## Main declarations

All declarations live in `namespace ProbabilityTheory`:

* **Three-weight uniform counterexample on `(1/3, 1/2)`**:
  - `uniformThreeWeights`, `uniformThreeWeights_def`, `uniformThreeWeights_apply`,
    `uniformThreeWeights_pos`, `sum_uniformThreeWeights`: the uniform weight vector
    `(1/3, 1/3, 1/3)` in dimension `3`.
  - `measureReal_uniformThreeWeights_ge_eq`,
    `measureReal_hasLaw_uniformThreeWeights_ge_eq`, `sub_uniformThreeWeights_prob_eq`,
    `measureReal_uniformThreeWeights_ge_lt`,
    `measureReal_hasLaw_uniformThreeWeights_ge_lt`,
    `not_weightedBernoulliMeanBoundAt_of_mem_Ioo_third_half`: exact exceedance probability
    `p(3p - 2p^2)`, algebraic gap factorization `p(1 - 2p)(1 - p)`, and strict failure of the
    mean bound for `1/3 < p < 1/2`.
  - `measureReal_uniformThreeWeights_ge_third`: boundary evaluation `19/27` at `p = 1/3`.
* **Two-weight uniform counterexample on `(1/2, 1)`**:
  - `uniformTwoWeights`, `uniformTwoWeights_def`, `uniformTwoWeights_apply`,
    `uniformTwoWeights_pos`, `sum_uniformTwoWeights`: the uniform weight vector `(1/2, 1/2)` in
    dimension `2`.
  - `measureReal_uniformTwoWeights_ge_eq`,
    `measureReal_hasLaw_uniformTwoWeights_ge_eq`, `measureReal_uniformTwoWeights_ge_lt`,
    `measureReal_hasLaw_uniformTwoWeights_ge_lt`,
    `not_weightedBernoulliMeanBoundAt_of_mem_Ioo_half_one`: exact exceedance probability `p^2`
    for `1/2 < p` and strict failure of the mean bound for `1/2 < p < 1`.
  - `measureReal_uniformTwoWeights_ge_half`: boundary evaluation `3/4` at `p = 1/2`.
* **Unconditional validity at `p = 1/2`**:
  - `half_le_measureReal_bernoulliVecMeasure_half`, `weightedBernoulliMeanBoundAt_half`,
    `weightedBernoulliMeanBoundAt_of_eq_half`, `half_le_measureReal_weightedSum_half`:
    complement-flip `v ↦ 1 - v` proof that `ℙ[∑ i, w i * v i ≥ 1/2] ≥ 1/2` for all weights
    summing to `1`.
* **Complete classification on `(1/3, 1)`**:
  - `not_weightedBernoulliMeanBoundAt_of_mem_Ioo_ne_half`,
    `exists_weights_measureReal_lt_of_mem_Ioo_ne_half`,
    `weightedBernoulliMeanBoundAt_iff_eq_half_of_mem_Ioo`: on `(1/3, 1)`,
    `WeightedBernoulliMeanBoundAt p` holds if and only if `p = 1/2`.

## Source correspondence

* `main.tex`:
  - Proposition  (Section 2, lines 209–219):
    `uniformThreeWeights`, `measureReal_uniformThreeWeights_ge_eq`,
    `sub_uniformThreeWeights_prob_eq`, `measureReal_uniformThreeWeights_ge_lt`,
    `uniformTwoWeights`, `measureReal_uniformTwoWeights_ge_eq`,
    `measureReal_uniformTwoWeights_ge_lt`, `weightedBernoulliMeanBoundAt_half`,
    `not_weightedBernoulliMeanBoundAt_of_mem_Ioo_ne_half`,
    `exists_weights_measureReal_lt_of_mem_Ioo_ne_half`,
    `weightedBernoulliMeanBoundAt_iff_eq_half_of_mem_Ioo`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped unitInterval

namespace ProbabilityTheory

/-! ### Three-weight uniform counterexample on `(1/3, 1/2)` -/

/-- The uniform weight vector `(1/3, 1/3, 1/3)` in dimension `3`. -/
def uniformThreeWeights : Fin 3 → ℝ := fun _ ↦ 1 / 3

/-- Definitional unfolding of `uniformThreeWeights`. -/
theorem uniformThreeWeights_def : uniformThreeWeights = fun _ : Fin 3 ↦ (1 / 3 : ℝ) := by
  rfl

@[simp, grind =]
theorem uniformThreeWeights_apply (i : Fin 3) : uniformThreeWeights i = 1 / 3 := by
  rfl

/-- Every entry of `uniformThreeWeights` is strictly positive. -/
theorem uniformThreeWeights_pos (i : Fin 3) : 0 < uniformThreeWeights i := by
  simp only [uniformThreeWeights_apply]
  norm_num

/-- The entries of `uniformThreeWeights` sum to `1`. -/
theorem sum_uniformThreeWeights : ∑ i, uniformThreeWeights i = 1 := by
  simp only [uniformThreeWeights_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  norm_num

private def boolTripleEquivFin3 : (Bool × Bool × Bool) ≃ (Fin 3 → Bool) where
  toFun x i := match i with
    | 0 => x.1
    | 1 => x.2.1
    | 2 => x.2.2
  invFun b := (b 0, b 1, b 2)
  left_inv x := by
    rcases x with ⟨b0, b1, b2⟩
    rfl
  right_inv b := by
    ext i
    fin_cases i <;> rfl

private lemma measurableSet_uniformThreeWeights_ge (t : ℝ) :
    MeasurableSet {v : Fin 3 → ℝ | t ≤ ∑ i, uniformThreeWeights i * v i} :=
  measurableSet_le measurable_const
    (Finset.measurable_sum _ fun i _ ↦ measurable_const.mul (measurable_pi_apply i))

/-- For `p ∈ (1/3, 1/2)`, the uniform three-weight Bernoulli sum exceeds `p` with probability
`p(3p - 2p^2)`. -/
theorem measureReal_uniformThreeWeights_ge_eq {p : unitInterval}
    (hp_gt : 1 / 3 < (p : ℝ)) (hp_lt : (p : ℝ) < 1 / 2) :
    (bernoulliVecMeasure 3 p).real {v : Fin 3 → ℝ | (p : ℝ) ≤ ∑ i, uniformThreeWeights i * v i} =
      (p : ℝ) * (3 * (p : ℝ) - 2 * (p : ℝ) ^ 2) := by
  let s : Set (Fin 3 → ℝ) := {v | (p : ℝ) ≤ ∑ i, uniformThreeWeights i * v i}
  rw [bernoulliVecMeasure_real_eq_sum_bool 3 p (measurableSet_uniformThreeWeights_ge (p : ℝ)),
    ← Equiv.sum_comp boolTripleEquivFin3]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  have eval_mem : ∀ b0 b1 b2 : Bool,
      ((fun i : Fin 3 ↦ if boolTripleEquivFin3 (b0, b1, b2) i then (1 : ℝ) else 0) ∈ s) ↔
        (p : ℝ) ≤ (1 / 3 : ℝ) * (if b0 then 1 else 0) +
          (1 / 3 : ℝ) * (if b1 then 1 else 0) + (1 / 3 : ℝ) * (if b2 then 1 else 0) := by
    intro b0 b1 b2
    simp only [s, Set.mem_ofPred_eq, Fin.sum_univ_three, uniformThreeWeights_apply,
      boolTripleEquivFin3, Equiv.coe_fn_mk]
    rfl
  have eval_prod : ∀ b0 b1 b2 : Bool,
      (∏ i : Fin 3,
        if boolTripleEquivFin3 (b0, b1, b2) i then (p : ℝ) else 1 - (p : ℝ)) =
        (if b0 then (p : ℝ) else 1 - (p : ℝ)) *
          (if b1 then (p : ℝ) else 1 - (p : ℝ)) *
          (if b2 then (p : ℝ) else 1 - (p : ℝ)) := by
    intro b0 b1 b2
    simp only [Fin.prod_univ_three, boolTripleEquivFin3, Equiv.coe_fn_mk]
    rfl
  have httt : (fun i ↦ if boolTripleEquivFin3 (true, true, true) i then (1 : ℝ) else 0) ∈ s := by
    rw [eval_mem]; simp only [↓reduceIte]; linarith [hp_lt]
  have httf : (fun i ↦ if boolTripleEquivFin3 (true, true, false) i then (1 : ℝ) else 0) ∈ s := by
    rw [eval_mem]; simp only [↓reduceIte, Bool.false_eq_true]; linarith [hp_lt]
  have htft : (fun i ↦ if boolTripleEquivFin3 (true, false, true) i then (1 : ℝ) else 0) ∈ s := by
    rw [eval_mem]; simp only [↓reduceIte, Bool.false_eq_true]; linarith [hp_lt]
  have htff : (fun i ↦ if boolTripleEquivFin3 (true, false, false) i then (1 : ℝ) else 0) ∉ s := by
    rw [eval_mem]; simp only [↓reduceIte, Bool.false_eq_true]; linarith [hp_gt]
  have hftt : (fun i ↦ if boolTripleEquivFin3 (false, true, true) i then (1 : ℝ) else 0) ∈ s := by
    rw [eval_mem]; simp only [↓reduceIte, Bool.false_eq_true]; linarith [hp_lt]
  have hftf : (fun i ↦ if boolTripleEquivFin3 (false, true, false) i then (1 : ℝ) else 0) ∉ s := by
    rw [eval_mem]; simp only [↓reduceIte, Bool.false_eq_true]; linarith [hp_gt]
  have hfft : (fun i ↦ if boolTripleEquivFin3 (false, false, true) i then (1 : ℝ) else 0) ∉ s := by
    rw [eval_mem]; simp only [↓reduceIte, Bool.false_eq_true]; linarith [hp_gt]
  have hfff : (fun i ↦ if boolTripleEquivFin3 (false, false, false) i then (1 : ℝ) else 0) ∉ s := by
    rw [eval_mem]; simp only [Bool.false_eq_true, ↓reduceIte]; linarith [hp_gt]
  rw [Set.indicator_of_mem httt, Set.indicator_of_mem httf, Set.indicator_of_mem htft,
    Set.indicator_of_notMem htff, Set.indicator_of_mem hftt, Set.indicator_of_notMem hftf,
    Set.indicator_of_notMem hfft, Set.indicator_of_notMem hfff]
  simp only [eval_prod, ↓reduceIte, Bool.false_eq_true]
  ring

/-- General probability-space form of `measureReal_uniformThreeWeights_ge_eq`: for three i.i.d.
`Ber((1 : ℝ), 0, p)` variables with `p ∈ (1/3, 1/2)`,
`ℙ[∑ i, (1/3) * v i ≥ p] = p(3p - 2p^2)`. -/
theorem measureReal_hasLaw_uniformThreeWeights_ge_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {p : unitInterval} (hp_gt : 1 / 3 < (p : ℝ)) (hp_lt : (p : ℝ) < 1 / 2)
    {v : Fin 3 → Ω → ℝ} (hv_indep : iIndepFun v P)
    (hv_law : ∀ i, HasLaw (v i) Ber((1 : ℝ), 0, p) P) :
    P.real {ω | (p : ℝ) ≤ ∑ i, uniformThreeWeights i * v i ω} =
      (p : ℝ) * (3 * (p : ℝ) - 2 * (p : ℝ) ^ 2) := by
  rw [measureReal_weightedSum_ge_eq hv_indep hv_law,
    measureReal_uniformThreeWeights_ge_eq hp_gt hp_lt]

/-- Exact polynomial factorization `x - x(3x - 2x^2) = x(1 - 2x)(1 - x)` underlying the strict
deficiency of the three-weight uniform example on `(1/3, 1/2)`. -/
theorem sub_uniformThreeWeights_prob_eq (x : ℝ) :
    x - x * (3 * x - 2 * x ^ 2) = x * (1 - 2 * x) * (1 - x) := by
  ring

/-- For `p ∈ (1/3, 1/2)`, the uniform three-weight Bernoulli sum satisfies
`ℙ[∑ i, (1/3) * v i ≥ p] < p`. -/
theorem measureReal_uniformThreeWeights_ge_lt {p : unitInterval}
    (hp_gt : 1 / 3 < (p : ℝ)) (hp_lt : (p : ℝ) < 1 / 2) :
    (bernoulliVecMeasure 3 p).real {v : Fin 3 → ℝ | (p : ℝ) ≤ ∑ i, uniformThreeWeights i * v i} <
      (p : ℝ) := by
  rw [measureReal_uniformThreeWeights_ge_eq hp_gt hp_lt]
  have hgap : 0 < (p : ℝ) - (p : ℝ) * (3 * (p : ℝ) - 2 * (p : ℝ) ^ 2) := by
    rw [sub_uniformThreeWeights_prob_eq]
    refine mul_pos (mul_pos ?_ ?_) ?_ <;> linarith
  linarith

/-- General probability-space form of `measureReal_uniformThreeWeights_ge_lt`: for three i.i.d.
`Ber((1 : ℝ), 0, p)` variables with `p ∈ (1/3, 1/2)`, `ℙ[∑ i, (1/3) * v i ≥ p] < p`. -/
theorem measureReal_hasLaw_uniformThreeWeights_ge_lt {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {p : unitInterval} (hp_gt : 1 / 3 < (p : ℝ)) (hp_lt : (p : ℝ) < 1 / 2)
    {v : Fin 3 → Ω → ℝ} (hv_indep : iIndepFun v P)
    (hv_law : ∀ i, HasLaw (v i) Ber((1 : ℝ), 0, p) P) :
    P.real {ω | (p : ℝ) ≤ ∑ i, uniformThreeWeights i * v i ω} < (p : ℝ) := by
  rw [measureReal_weightedSum_ge_eq hv_indep hv_law]
  exact measureReal_uniformThreeWeights_ge_lt hp_gt hp_lt

/-- `WeightedBernoulliMeanBoundAt p` fails for every `p ∈ (1/3, 1/2)`. -/
theorem not_weightedBernoulliMeanBoundAt_of_mem_Ioo_third_half {p : unitInterval}
    (hp_gt : 1 / 3 < (p : ℝ)) (hp_lt : (p : ℝ) < 1 / 2) :
    ¬ WeightedBernoulliMeanBoundAt p := by
  intro hp
  have hle :=
    weightedBernoulliMeanBoundAt_iff.mp hp uniformThreeWeights uniformThreeWeights_pos
      sum_uniformThreeWeights
  exact (not_lt_of_ge hle) (measureReal_uniformThreeWeights_ge_lt hp_gt hp_lt)

/-- Boundary contrast at `p = 1/3`: the uniform three-weight Bernoulli sum exceeds `1/3` whenever
at least one coordinate equals `1`, giving probability `1 - (2/3)^3 = 19/27 ≥ 1/3`. -/
theorem measureReal_uniformThreeWeights_ge_third :
    (bernoulliVecMeasure 3 ⟨1 / 3, by norm_num⟩).real
        {v : Fin 3 → ℝ | (1 / 3 : ℝ) ≤ ∑ i, uniformThreeWeights i * v i} =
      19 / 27 := by
  let p3 : unitInterval := ⟨1 / 3, by norm_num⟩
  let s : Set (Fin 3 → ℝ) := {v | (1 / 3 : ℝ) ≤ ∑ i, uniformThreeWeights i * v i}
  rw [bernoulliVecMeasure_real_eq_sum_bool 3 p3 (measurableSet_uniformThreeWeights_ge (1 / 3)),
    ← Equiv.sum_comp boolTripleEquivFin3]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  have eval_mem : ∀ b0 b1 b2 : Bool,
      ((fun i : Fin 3 ↦ if boolTripleEquivFin3 (b0, b1, b2) i then (1 : ℝ) else 0) ∈ s) ↔
        (1 / 3 : ℝ) ≤ (1 / 3 : ℝ) * (if b0 then 1 else 0) +
          (1 / 3 : ℝ) * (if b1 then 1 else 0) + (1 / 3 : ℝ) * (if b2 then 1 else 0) := by
    intro b0 b1 b2
    simp only [s, Set.mem_ofPred_eq, Fin.sum_univ_three, uniformThreeWeights_apply,
      boolTripleEquivFin3, Equiv.coe_fn_mk]
    rfl
  have eval_prod : ∀ b0 b1 b2 : Bool,
      (∏ i : Fin 3,
        if boolTripleEquivFin3 (b0, b1, b2) i then (p3 : ℝ) else 1 - (p3 : ℝ)) =
        (if b0 then (1 / 3 : ℝ) else 1 - (1 / 3 : ℝ)) *
          (if b1 then (1 / 3 : ℝ) else 1 - (1 / 3 : ℝ)) *
          (if b2 then (1 / 3 : ℝ) else 1 - (1 / 3 : ℝ)) := by
    intro b0 b1 b2
    simp only [p3, Fin.prod_univ_three, boolTripleEquivFin3, Equiv.coe_fn_mk]
    rfl
  have httt : (fun i ↦ if boolTripleEquivFin3 (true, true, true) i then (1 : ℝ) else 0) ∈ s := by
    rw [eval_mem]; norm_num
  have httf : (fun i ↦ if boolTripleEquivFin3 (true, true, false) i then (1 : ℝ) else 0) ∈ s := by
    rw [eval_mem]; norm_num
  have htft : (fun i ↦ if boolTripleEquivFin3 (true, false, true) i then (1 : ℝ) else 0) ∈ s := by
    rw [eval_mem]; norm_num
  have htff : (fun i ↦ if boolTripleEquivFin3 (true, false, false) i then (1 : ℝ) else 0) ∈ s := by
    rw [eval_mem]; norm_num
  have hftt : (fun i ↦ if boolTripleEquivFin3 (false, true, true) i then (1 : ℝ) else 0) ∈ s := by
    rw [eval_mem]; norm_num
  have hftf : (fun i ↦ if boolTripleEquivFin3 (false, true, false) i then (1 : ℝ) else 0) ∈ s := by
    rw [eval_mem]; norm_num
  have hfft : (fun i ↦ if boolTripleEquivFin3 (false, false, true) i then (1 : ℝ) else 0) ∈ s := by
    rw [eval_mem]; norm_num
  have hfff : (fun i ↦ if boolTripleEquivFin3 (false, false, false) i then (1 : ℝ) else 0) ∉ s := by
    rw [eval_mem]; norm_num
  rw [Set.indicator_of_mem httt, Set.indicator_of_mem httf, Set.indicator_of_mem htft,
    Set.indicator_of_mem htff, Set.indicator_of_mem hftt, Set.indicator_of_mem hftf,
    Set.indicator_of_mem hfft, Set.indicator_of_notMem hfff]
  simp only [eval_prod, ↓reduceIte, Bool.false_eq_true]
  norm_num

/-! ### Two-weight uniform counterexample on `(1/2, 1)` -/

/-- The uniform weight vector `(1/2, 1/2)` in dimension `2`. -/
def uniformTwoWeights : Fin 2 → ℝ := fun _ ↦ 1 / 2

/-- Definitional unfolding of `uniformTwoWeights`. -/
theorem uniformTwoWeights_def : uniformTwoWeights = fun _ : Fin 2 ↦ (1 / 2 : ℝ) := by
  rfl

@[simp, grind =]
theorem uniformTwoWeights_apply (i : Fin 2) : uniformTwoWeights i = 1 / 2 := by
  rfl

/-- Every entry of `uniformTwoWeights` is strictly positive. -/
theorem uniformTwoWeights_pos (i : Fin 2) : 0 < uniformTwoWeights i := by
  simp only [uniformTwoWeights_apply]
  norm_num

/-- The entries of `uniformTwoWeights` sum to `1`. -/
theorem sum_uniformTwoWeights : ∑ i, uniformTwoWeights i = 1 := by
  simp only [uniformTwoWeights_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  norm_num

private def boolPairEquivFin2 : (Bool × Bool) ≃ (Fin 2 → Bool) where
  toFun x i := match i with
    | 0 => x.1
    | 1 => x.2
  invFun b := (b 0, b 1)
  left_inv x := by
    rcases x with ⟨b0, b1⟩
    rfl
  right_inv b := by
    ext i
    fin_cases i <;> rfl

private lemma measurableSet_uniformTwoWeights_ge (t : ℝ) :
    MeasurableSet {v : Fin 2 → ℝ | t ≤ ∑ i, uniformTwoWeights i * v i} :=
  measurableSet_le measurable_const
    (Finset.measurable_sum _ fun i _ ↦ measurable_const.mul (measurable_pi_apply i))

/-- For `p ∈ (1/2, 1]`, the uniform two-weight Bernoulli sum exceeds `p` if and only if both
coordinates equal `1`, giving probability `p^2`. -/
theorem measureReal_uniformTwoWeights_ge_eq {p : unitInterval} (hp_gt : 1 / 2 < (p : ℝ)) :
    (bernoulliVecMeasure 2 p).real {v : Fin 2 → ℝ | (p : ℝ) ≤ ∑ i, uniformTwoWeights i * v i} =
      (p : ℝ) ^ 2 := by
  let s : Set (Fin 2 → ℝ) := {v | (p : ℝ) ≤ ∑ i, uniformTwoWeights i * v i}
  rw [bernoulliVecMeasure_real_eq_sum_bool 2 p (measurableSet_uniformTwoWeights_ge (p : ℝ)),
    ← Equiv.sum_comp boolPairEquivFin2]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  have eval_mem : ∀ b0 b1 : Bool,
      ((fun i : Fin 2 ↦ if boolPairEquivFin2 (b0, b1) i then (1 : ℝ) else 0) ∈ s) ↔
        (p : ℝ) ≤ (1 / 2 : ℝ) * (if b0 then 1 else 0) + (1 / 2 : ℝ) * (if b1 then 1 else 0) := by
    intro b0 b1
    simp only [s, Set.mem_ofPred_eq, Fin.sum_univ_two, uniformTwoWeights_apply,
      boolPairEquivFin2, Equiv.coe_fn_mk]
    rfl
  have eval_prod : ∀ b0 b1 : Bool,
      (∏ i : Fin 2, if boolPairEquivFin2 (b0, b1) i then (p : ℝ) else 1 - (p : ℝ)) =
        (if b0 then (p : ℝ) else 1 - (p : ℝ)) * (if b1 then (p : ℝ) else 1 - (p : ℝ)) := by
    intro b0 b1
    simp only [Fin.prod_univ_two, boolPairEquivFin2, Equiv.coe_fn_mk]
    rfl
  have htt : (fun i ↦ if boolPairEquivFin2 (true, true) i then (1 : ℝ) else 0) ∈ s := by
    rw [eval_mem]; simp only [↓reduceIte]; linarith [p.2.2]
  have htf : (fun i ↦ if boolPairEquivFin2 (true, false) i then (1 : ℝ) else 0) ∉ s := by
    rw [eval_mem]; simp only [↓reduceIte, Bool.false_eq_true]; linarith [hp_gt]
  have hft : (fun i ↦ if boolPairEquivFin2 (false, true) i then (1 : ℝ) else 0) ∉ s := by
    rw [eval_mem]; simp only [↓reduceIte, Bool.false_eq_true]; linarith [hp_gt]
  have hff : (fun i ↦ if boolPairEquivFin2 (false, false) i then (1 : ℝ) else 0) ∉ s := by
    rw [eval_mem]; simp only [Bool.false_eq_true, ↓reduceIte]; linarith [hp_gt]
  rw [Set.indicator_of_mem htt, Set.indicator_of_notMem htf, Set.indicator_of_notMem hft,
    Set.indicator_of_notMem hff]
  simp only [eval_prod, ↓reduceIte]
  ring

/-- General probability-space form of `measureReal_uniformTwoWeights_ge_eq`: for two i.i.d.
`Ber((1 : ℝ), 0, p)` variables with `1/2 < p`, `ℙ[∑ i, (1/2) * v i ≥ p] = p^2`. -/
theorem measureReal_hasLaw_uniformTwoWeights_ge_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {p : unitInterval} (hp_gt : 1 / 2 < (p : ℝ))
    {v : Fin 2 → Ω → ℝ} (hv_indep : iIndepFun v P)
    (hv_law : ∀ i, HasLaw (v i) Ber((1 : ℝ), 0, p) P) :
    P.real {ω | (p : ℝ) ≤ ∑ i, uniformTwoWeights i * v i ω} = (p : ℝ) ^ 2 := by
  rw [measureReal_weightedSum_ge_eq hv_indep hv_law, measureReal_uniformTwoWeights_ge_eq hp_gt]

/-- For `p ∈ (1/2, 1)`, the uniform two-weight Bernoulli sum satisfies
`ℙ[∑ i, (1/2) * v i ≥ p] < p`. -/
theorem measureReal_uniformTwoWeights_ge_lt {p : unitInterval}
    (hp_gt : 1 / 2 < (p : ℝ)) (hp_lt : (p : ℝ) < 1) :
    (bernoulliVecMeasure 2 p).real {v : Fin 2 → ℝ | (p : ℝ) ≤ ∑ i, uniformTwoWeights i * v i} <
      (p : ℝ) := by
  rw [measureReal_uniformTwoWeights_ge_eq hp_gt]
  have hgap : 0 < (p : ℝ) * (1 - (p : ℝ)) := mul_pos (by linarith) (by linarith)
  nlinarith

/-- General probability-space form of `measureReal_uniformTwoWeights_ge_lt`: for two i.i.d.
`Ber((1 : ℝ), 0, p)` variables with `p ∈ (1/2, 1)`, `ℙ[∑ i, (1/2) * v i ≥ p] < p`. -/
theorem measureReal_hasLaw_uniformTwoWeights_ge_lt {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {p : unitInterval} (hp_gt : 1 / 2 < (p : ℝ)) (hp_lt : (p : ℝ) < 1)
    {v : Fin 2 → Ω → ℝ} (hv_indep : iIndepFun v P)
    (hv_law : ∀ i, HasLaw (v i) Ber((1 : ℝ), 0, p) P) :
    P.real {ω | (p : ℝ) ≤ ∑ i, uniformTwoWeights i * v i ω} < (p : ℝ) := by
  rw [measureReal_weightedSum_ge_eq hv_indep hv_law]
  exact measureReal_uniformTwoWeights_ge_lt hp_gt hp_lt

/-- `WeightedBernoulliMeanBoundAt p` fails for every `p ∈ (1/2, 1)`. -/
theorem not_weightedBernoulliMeanBoundAt_of_mem_Ioo_half_one {p : unitInterval}
    (hp_gt : 1 / 2 < (p : ℝ)) (hp_lt : (p : ℝ) < 1) :
    ¬ WeightedBernoulliMeanBoundAt p := by
  intro hp
  have hle :=
    weightedBernoulliMeanBoundAt_iff.mp hp uniformTwoWeights uniformTwoWeights_pos
      sum_uniformTwoWeights
  exact (not_lt_of_ge hle) (measureReal_uniformTwoWeights_ge_lt hp_gt hp_lt)

/-- Boundary contrast at `p = 1/2`: the uniform two-weight Bernoulli sum exceeds `1/2` whenever at
least one coordinate equals `1`, giving probability `3/4 ≥ 1/2`. -/
theorem measureReal_uniformTwoWeights_ge_half :
    (bernoulliVecMeasure 2 ⟨1 / 2, by norm_num⟩).real
        {v : Fin 2 → ℝ | (1 / 2 : ℝ) ≤ ∑ i, uniformTwoWeights i * v i} =
      3 / 4 := by
  let p2 : unitInterval := ⟨1 / 2, by norm_num⟩
  let s : Set (Fin 2 → ℝ) := {v | (1 / 2 : ℝ) ≤ ∑ i, uniformTwoWeights i * v i}
  rw [bernoulliVecMeasure_real_eq_sum_bool 2 p2 (measurableSet_uniformTwoWeights_ge (1 / 2)),
    ← Equiv.sum_comp boolPairEquivFin2]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  have eval_mem : ∀ b0 b1 : Bool,
      ((fun i : Fin 2 ↦ if boolPairEquivFin2 (b0, b1) i then (1 : ℝ) else 0) ∈ s) ↔
        (1 / 2 : ℝ) ≤
          (1 / 2 : ℝ) * (if b0 then 1 else 0) + (1 / 2 : ℝ) * (if b1 then 1 else 0) := by
    intro b0 b1
    simp only [s, Set.mem_ofPred_eq, Fin.sum_univ_two, uniformTwoWeights_apply,
      boolPairEquivFin2, Equiv.coe_fn_mk]
    rfl
  have eval_prod : ∀ b0 b1 : Bool,
      (∏ i : Fin 2, if boolPairEquivFin2 (b0, b1) i then (p2 : ℝ) else 1 - (p2 : ℝ)) =
        (if b0 then (1 / 2 : ℝ) else 1 - (1 / 2 : ℝ)) *
          (if b1 then (1 / 2 : ℝ) else 1 - (1 / 2 : ℝ)) := by
    intro b0 b1
    simp only [p2, Fin.prod_univ_two, boolPairEquivFin2, Equiv.coe_fn_mk]
    rfl
  have htt : (fun i ↦ if boolPairEquivFin2 (true, true) i then (1 : ℝ) else 0) ∈ s := by
    rw [eval_mem]; norm_num
  have htf : (fun i ↦ if boolPairEquivFin2 (true, false) i then (1 : ℝ) else 0) ∈ s := by
    rw [eval_mem]; norm_num
  have hft : (fun i ↦ if boolPairEquivFin2 (false, true) i then (1 : ℝ) else 0) ∈ s := by
    rw [eval_mem]; norm_num
  have hff : (fun i ↦ if boolPairEquivFin2 (false, false) i then (1 : ℝ) else 0) ∉ s := by
    rw [eval_mem]; norm_num
  rw [Set.indicator_of_mem htt, Set.indicator_of_mem htf, Set.indicator_of_mem hft,
    Set.indicator_of_notMem hff]
  simp only [eval_prod, ↓reduceIte, Bool.false_eq_true]
  norm_num

/-! ### Unconditional validity at the symmetric point `p = 1/2` -/

private lemma map_one_sub_bernoulliMeasure_half :
    (Ber((1 : ℝ), 0, ⟨1 / 2, by norm_num⟩)).map (fun x : ℝ ↦ 1 - x) =
      Ber((1 : ℝ), 0, ⟨1 / 2, by norm_num⟩) := by
  let p2 : unitInterval := ⟨1 / 2, by norm_num⟩
  have hsymm : unitInterval.symm p2 = p2 := by
    ext
    simp only [p2, unitInterval.coe_symm_eq]
    norm_num
  rw [map_bernoulliMeasure (1 : ℝ) 0 (fun x : ℝ ↦ 1 - x) p2]
  simp only [sub_self, sub_zero]
  rw [bernoulliMeasure_def, bernoulliMeasure_def, add_comm]
  change unitInterval.toNNReal (unitInterval.symm p2) • Measure.dirac 1 +
      unitInterval.toNNReal p2 • Measure.dirac 0 =
    unitInterval.toNNReal p2 • Measure.dirac 1 +
      unitInterval.toNNReal (unitInterval.symm p2) • Measure.dirac 0
  rw [hsymm]

private lemma map_one_sub_bernoulliVecMeasure_half (m : ℕ) :
    (bernoulliVecMeasure m ⟨1 / 2, by norm_num⟩).map (fun v (i : Fin m) ↦ 1 - v i) =
      bernoulliVecMeasure m ⟨1 / 2, by norm_num⟩ := by
  let p2 : unitInterval := ⟨1 / 2, by norm_num⟩
  rw [bernoulliVecMeasure_def]
  have hsigma : ∀ _ : Fin m, SigmaFinite ((Ber((1 : ℝ), 0, p2)).map (fun x : ℝ ↦ 1 - x)) :=
    fun _ ↦ by
      rw [map_one_sub_bernoulliMeasure_half]
      infer_instance
  rw [Measure.pi_map_pi (f := fun _ x ↦ 1 - x)
    (fun _ ↦ (measurable_id.const_sub (1 : ℝ)).aemeasurable)]
  simp_rw [map_one_sub_bernoulliMeasure_half]

/-- For `p = 1/2` and any weight vector `w : Fin m → ℝ` summing to `1`, the canonical product law
satisfies `ℙ[∑ i, w i * v i ≥ 1/2] ≥ 1/2`. -/
theorem half_le_measureReal_bernoulliVecMeasure_half {m : ℕ} {w : Fin m → ℝ}
    (hw_sum : ∑ i, w i = 1) :
    (1 / 2 : ℝ) ≤
      (bernoulliVecMeasure m ⟨1 / 2, by norm_num⟩).real
        {v : Fin m → ℝ | (1 / 2 : ℝ) ≤ ∑ i, w i * v i} := by
  let p2 : unitInterval := ⟨1 / 2, by norm_num⟩
  let S : Set (Fin m → ℝ) := {v | (1 / 2 : ℝ) ≤ ∑ i, w i * v i}
  let flip : (Fin m → ℝ) → (Fin m → ℝ) := fun v i ↦ 1 - v i
  have hS_meas : MeasurableSet S :=
    measurableSet_le measurable_const
      (Finset.measurable_sum _ fun i _ ↦ measurable_const.mul (measurable_pi_apply i))
  have hflip_meas : Measurable flip :=
    Measurable.of_eval fun i ↦ measurable_const.sub (measurable_pi_apply i)
  have hpre :
      (bernoulliVecMeasure m p2).real (flip ⁻¹' S) = (bernoulliVecMeasure m p2).real S := by
    rw [← map_measureReal_apply hflip_meas hS_meas, map_one_sub_bernoulliVecMeasure_half]
  have hcov : (Set.univ : Set (Fin m → ℝ)) ⊆ S ∪ flip ⁻¹' S := by
    intro v _
    have hadd : (∑ i, w i * v i) + (∑ i, w i * (1 - v i)) = 1 := by
      rw [← Finset.sum_add_distrib]
      have hterm : ∀ i : Fin m, w i * v i + w i * (1 - v i) = w i := fun i ↦ by ring
      simp_rw [hterm, hw_sum]
    by_cases hv : (1 / 2 : ℝ) ≤ ∑ i, w i * v i
    · exact Or.inl hv
    · refine Or.inr ?_
      change (1 / 2 : ℝ) ≤ ∑ i, w i * (1 - v i)
      linarith
  have h1 :
      (1 : ℝ) ≤ (bernoulliVecMeasure m p2).real S + (bernoulliVecMeasure m p2).real S := by
    calc
      (1 : ℝ) = (bernoulliVecMeasure m p2).real Set.univ := probReal_univ.symm
      _ ≤ (bernoulliVecMeasure m p2).real (S ∪ flip ⁻¹' S) := measureReal_mono hcov
      _ ≤ (bernoulliVecMeasure m p2).real S + (bernoulliVecMeasure m p2).real (flip ⁻¹' S) :=
        measureReal_union_le S (flip ⁻¹' S)
      _ = (bernoulliVecMeasure m p2).real S + (bernoulliVecMeasure m p2).real S := by rw [hpre]
  linarith

/-- Unconditional validity of `WeightedBernoulliMeanBoundAt` at the exceptional parameter
`p = 1/2`. -/
theorem weightedBernoulliMeanBoundAt_half :
    WeightedBernoulliMeanBoundAt ⟨1 / 2, by norm_num⟩ := by
  rw [weightedBernoulliMeanBoundAt_iff]
  intro m w _ hw_sum
  exact half_le_measureReal_bernoulliVecMeasure_half hw_sum

/-- If `(p : ℝ) = 1 / 2`, then `WeightedBernoulliMeanBoundAt p` holds unconditionally. -/
theorem weightedBernoulliMeanBoundAt_of_eq_half {p : unitInterval} (hp : (p : ℝ) = 1 / 2) :
    WeightedBernoulliMeanBoundAt p := by
  have hp_eq : p = ⟨1 / 2, by norm_num⟩ := Subtype.ext hp
  rw [hp_eq]
  exact weightedBernoulliMeanBoundAt_half

/-- General probability-space form at `p = 1/2`: for any weights `w : Fin m → ℝ` summing to `1`
and mutually independent `Ber((1 : ℝ), 0, 1/2)` variables `v i`,
`ℙ[∑ i, w i * v i ≥ 1/2] ≥ 1/2`. -/
theorem half_le_measureReal_weightedSum_half {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} {w : Fin m → ℝ} (hw_sum : ∑ i, w i = 1) {v : Fin m → Ω → ℝ}
    (hv_indep : iIndepFun v P)
    (hv_law : ∀ i, HasLaw (v i) Ber((1 : ℝ), 0, ⟨1 / 2, by norm_num⟩) P) :
    (1 / 2 : ℝ) ≤ P.real {ω | (1 / 2 : ℝ) ≤ ∑ i, w i * v i ω} := by
  rw [measureReal_weightedSum_ge_eq hv_indep hv_law w (1 / 2)]
  exact half_le_measureReal_bernoulliVecMeasure_half hw_sum

/-! ### Complete classification of `WeightedBernoulliMeanBoundAt` on `(1/3, 1)` -/

/-- `WeightedBernoulliMeanBoundAt p` fails for every `p ∈ (1/3, 1)` with `p ≠ 1/2`. -/
theorem not_weightedBernoulliMeanBoundAt_of_mem_Ioo_ne_half {p : unitInterval}
    (hp_gt : 1 / 3 < (p : ℝ)) (hp_lt : (p : ℝ) < 1) (hp_ne : (p : ℝ) ≠ 1 / 2) :
    ¬ WeightedBernoulliMeanBoundAt p := by
  rcases lt_or_gt_of_ne hp_ne with hlt | hgt
  · exact not_weightedBernoulliMeanBoundAt_of_mem_Ioo_third_half hp_gt hlt
  · exact not_weightedBernoulliMeanBoundAt_of_mem_Ioo_half_one hgt hp_lt

/-- Explicit counterexample witness on `(1/3, 1) \ {1/2}`: there exist `m` and positive weights
`w : Fin m → ℝ` summing to `1` such that on every probability space `(Ω, P)`, every i.i.d.
`Ber((1 : ℝ), 0, p)` family `v` satisfies `ℙ[∑ i, w i * v i ≥ p] < p`. -/
theorem exists_weights_measureReal_lt_of_mem_Ioo_ne_half {p : unitInterval}
    (hp_gt : 1 / 3 < (p : ℝ)) (hp_lt : (p : ℝ) < 1) (hp_ne : (p : ℝ) ≠ 1 / 2) :
    ∃ (m : ℕ) (w : Fin m → ℝ), (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧
      ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (v : Fin m → Ω → ℝ), iIndepFun v P →
          (∀ i, HasLaw (v i) Ber((1 : ℝ), 0, p) P) →
          P.real {ω | (p : ℝ) ≤ ∑ i, w i * v i ω} < (p : ℝ) := by
  rcases lt_or_gt_of_ne hp_ne with hlt | hgt
  · refine ⟨3, uniformThreeWeights, uniformThreeWeights_pos, sum_uniformThreeWeights,
      fun Ω _ P _ v hv_indep hv_law ↦
        measureReal_hasLaw_uniformThreeWeights_ge_lt hp_gt hlt hv_indep hv_law⟩
  · refine ⟨2, uniformTwoWeights, uniformTwoWeights_pos, sum_uniformTwoWeights,
      fun Ω _ P _ v hv_indep hv_law ↦
        measureReal_hasLaw_uniformTwoWeights_ge_lt hgt hp_lt hv_indep hv_law⟩

/-- Sharp classification on `(1/3, 1)`: `WeightedBernoulliMeanBoundAt p` holds if and only if
`(p : ℝ) = 1 / 2`. -/
theorem weightedBernoulliMeanBoundAt_iff_eq_half_of_mem_Ioo {p : unitInterval}
    (hp_gt : 1 / 3 < (p : ℝ)) (hp_lt : (p : ℝ) < 1) :
    WeightedBernoulliMeanBoundAt p ↔ (p : ℝ) = 1 / 2 :=
  ⟨fun hp ↦ by_contra fun hne ↦
    not_weightedBernoulliMeanBoundAt_of_mem_Ioo_ne_half hp_gt hp_lt hne hp,
    weightedBernoulliMeanBoundAt_of_eq_half⟩

end ProbabilityTheory

end
