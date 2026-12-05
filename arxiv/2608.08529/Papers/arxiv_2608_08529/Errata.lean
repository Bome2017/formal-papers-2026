module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan, "Maximum Spanning
   Trees of Random Geometric Graphs With Independent Edge Weights", arXiv:2608.08529 (v1),
   https://arxiv.org/abs/2608.08529v1. Original paper copyright (c) 2026 Ghurumuruhan Ganesan,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv_2608_08529/README.md.
-/

public import Papers.arxiv_2608_08529.Quantile
public import Papers.arxiv_2608_08529.ChernoffAndConnectivity
public import Papers.arxiv_2608_08529.Examples
public import Papers.arxiv_2608_08529.UpperDeviation

import Mathlib.MeasureTheory.Measure.Sum

/-!
# Formalization Notes Counterexamples for Weighted BRGGs

This module establishes five formal counterexamples under standard Lean axioms documenting the
five source discrepancies in Ghurumuruhan Ganesan, *Maximum Spanning Trees of Random Geometric
Graphs With Independent Edge Weights* (`arXiv:2608.08529v1`,
`max_wt_mst15.tex`):

1. **Non-existence of `max` in `\eqref{h_def}` (`erratum_h_def_not_isGreatest`)**: the
   two-point atomic law `(1 / 2) • δ₁ + (1 / 2) • δ₂` is tail-regular (`C = 1, x₀ = 2, s = 4`),
   yet `{x | 0 < x ∧ (4 / 3)⁻¹ ≤ ccdf μW x} = (0, 1)` has no greatest element.
2. **Lower summation index `l = 3` in `\eqref{gilma}`/`\eqref{gilpa}`
   (`erratum_gilma_sum_from_three_false`)**: for `n = 2` (`V = Fin 2`) and `0 < p < 1`, the
   disconnection probability is `1 - p > 0`, whereas both sums over `Finset.Icc 3 (2 / 2)` vanish.
3. **Closed-ray bound `\eqref{betty_gilpin}` at atoms (`erratum_betty_gilpin_false`)**: for
   `μW = (2 / 3) • δ₁ + (1 / 3) • δ₁₀` (`IsTailRegular μW 1 100 3`), at `z = 2` and `j = 2`,
   `weightQuantile μW 2 = 1` and `μW.real (Set.Ici (2 * 2 * weightQuantile μW 2)) = 1 / 3`,
   exceeding `1 / (2 ^ 3 * 2) = 1 / 16`.
4. **Constant `C = 1` in the exponential `\eqref{dilpax}` example
   (`erratum_exponential_dilpax_const_one_false`)**: when `0 < A₂ < A₁` and
   `1 < a < (A₁ / A₂) ^ (1 / α)`, the claimed pointwise inequality
   `exp (-A₂ * (a * x) ^ α) ≤ a ^ (-s) * exp (-A₁ * x ^ α)` fails for every `s > 0` and `x > 0`;
   moreover, the dyadic staircase probability measure `μW = ∑' k, p_k • δ_{2 ^ k}` satisfies
   `IsExponentialTail μW 2 1 1 1` yet fails `IsTailRegular μW 1 x₀' s` for all `x₀' > 0` and
   `s > 0`.
5. **Quantifier order over weight laws in Theorem 1(b)
   (`erratum_thm_mst_max_upper_uniform_over_laws_false`)**: without either fixing `μW` before
   `γ₂` (`thm_mst_max_upper`) or imposing `Z₀(μW) ≤ n * r² * p` (`thm_mst_max_upper_uniform`),
   for every `γ₂ > 0` and `M > γ₂` there exist `n ≥ 2`, `r ∈ (0, 1)`, `p ∈ (0, 1]` with
   `M * log n ≤ n * r² * p`, `HasBoundedSquareDensity μX 1 1`, and a `(1, 1, 4)`-tail-regular
   positive law `μW` such that `γ₂ * n * weightQuantile μW (n * r² * p) < 𝔼[τ_n]`.

## Main declarations

* `Papers.arxiv_2608_08529.erratum_h_def_not_isGreatest`
* `Papers.arxiv_2608_08529.erratum_gilma_sum_from_three_false`
* `Papers.arxiv_2608_08529.erratum_betty_gilpin_false`
* `Papers.arxiv_2608_08529.erratum_exponential_dilpax_const_one_false`
* `Papers.arxiv_2608_08529.erratum_thm_mst_max_upper_uniform_over_laws_false`

## Source correspondence

* `\eqref{h_def}` (`max_wt_mst15.tex:204`): `erratum_h_def_not_isGreatest`.
* `\eqref{gilma}` and `\eqref{gilpa}` (`max_wt_mst15.tex:337-342`):
  `erratum_gilma_sum_from_three_false`.
* `\eqref{betty_gilpin}` (`max_wt_mst15.tex:539-542`): `erratum_betty_gilpin_false`.
* Exponential example following Theorem 1 (`max_wt_mst15.tex:242`):
  `erratum_exponential_dilpax_const_one_false`.
* Theorem 1(b) (`\label{thm_mst_max}`, `max_wt_mst15.tex:213-222`):
  `erratum_thm_mst_max_upper_uniform_over_laws_false`.

## Formalization Notes

All five items above record formalized counterexamples to the un-repaired source formulations in
`max_wt_mst15.tex`; repaired statements appear in
`Quantile.lean`, `ChernoffAndConnectivity.lean`, `Examples.lean`, and `UpperDeviation.lean`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set SimpleGraph
open scoped ENNReal Function Topology

namespace Papers.arxiv_2608_08529

/-! ### 1. Non-Existence of Maximum in `\eqref{h_def}` -/

section QuantileMaxErratum

/-- Counterexample to `\eqref{h_def}` (`max_wt_mst15.tex:204`): for the two-point atomic
distribution `μW = (1 / 2) • δ₁ + (1 / 2) • δ₂`, which satisfies `IsProbabilityMeasure μW`,
`∀ᵐ w ∂μW, 0 < w`, and `IsTailRegular μW 1 2 4`, the set `{x | 0 < x ∧ (4 / 3)⁻¹ ≤ ccdf μW x}`
has no greatest element. -/
theorem erratum_h_def_not_isGreatest :
    let μW : Measure ℝ := (1 / 2 : ℝ≥0∞) • Measure.dirac 1 + (1 / 2 : ℝ≥0∞) • Measure.dirac 2
    IsProbabilityMeasure μW ∧
      (∀ᵐ w ∂μW, 0 < w) ∧
      IsTailRegular μW 1 2 4 ∧
      ¬ ∃ m : ℝ, IsGreatest {x : ℝ | 0 < x ∧ (4 / 3 : ℝ)⁻¹ ≤ ccdf μW x} m := by
  intro μW
  have hprob : IsProbabilityMeasure μW := by
    refine ⟨?_⟩
    dsimp [μW]
    rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_of_mem (Set.mem_univ _), Set.indicator_of_mem (Set.mem_univ _),
      Pi.one_apply, Pi.one_apply, mul_one, one_div, ENNReal.inv_two_add_inv_two]
  have hae : ∀ᵐ w ∂μW, 0 < w := by
    rw [ae_iff]
    dsimp [μW]
    have hm : MeasurableSet {w : ℝ | ¬ 0 < w} :=
      (measurableSet_lt measurable_const measurable_id).compl
    rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.dirac_apply' _ hm, Measure.dirac_apply' _ hm,
      Set.indicator_of_notMem (by simp), Set.indicator_of_notMem (by simp),
      mul_zero, add_zero]
  have hccdf_gt2 : ∀ x ≥ (2 : ℝ), ccdf μW x = 0 := by
    intro x hx
    rw [ccdf_def, measureReal_def]
    dsimp [μW]
    rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.dirac_apply' _ measurableSet_Ioi, Measure.dirac_apply' _ measurableSet_Ioi,
      Set.indicator_of_notMem (by simp; linarith),
      Set.indicator_of_notMem (by simp; linarith),
      mul_zero, add_zero, ENNReal.toReal_zero]
  have hreg : IsTailRegular μW 1 2 4 := by
    refine ⟨zero_lt_one, zero_lt_two, by norm_num, fun a ha x hx ↦ ?_⟩
    have hax : 2 ≤ a * x := by nlinarith
    rw [hccdf_gt2 (a * x) hax]
    exact mul_nonneg (by positivity) (ccdf_nonneg _ _)
  refine ⟨hprob, hae, hreg, ?_⟩
  rintro ⟨m, hm_mem, hm_max⟩
  have hm0 : 0 < m := hm_mem.1
  have hm_ge : (4 / 3 : ℝ)⁻¹ ≤ ccdf μW m := hm_mem.2
  have hm_lt1 : m < 1 := by
    by_contra hm1
    push Not at hm1
    have hccdf_le : ccdf μW m ≤ 1 / 2 := by
      rw [ccdf_def, measureReal_def]
      dsimp [μW]
      have h1_not : (1 : ℝ) ∉ Set.Ioi m := by simp; linarith
      rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
        Measure.dirac_apply' _ measurableSet_Ioi, Measure.dirac_apply' _ measurableSet_Ioi,
        Set.indicator_of_notMem h1_not, mul_zero, zero_add]
      calc
        ((1 / 2 : ℝ≥0∞) * (Set.Ioi m).indicator 1 2).toReal
          ≤ ((1 / 2 : ℝ≥0∞) * 1).toReal := by
              refine ENNReal.toReal_mono (by norm_num) ?_
              exact mul_le_mul_right (Set.indicator_le_self _ _ _ |>.trans (by simp)) _
        _ = 1 / 2 := by norm_num
    linarith
  let x : ℝ := (m + 1) / 2
  have hx0 : 0 < x := by dsimp [x]; linarith
  have hx1 : x < 1 := by dsimp [x]; linarith
  have hx2 : x < 2 := by linarith
  have hccdf_x : ccdf μW x = 1 := by
    rw [ccdf_def, measureReal_def]
    dsimp [μW]
    rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.dirac_apply' _ measurableSet_Ioi, Measure.dirac_apply' _ measurableSet_Ioi,
      Set.indicator_of_mem hx1, Set.indicator_of_mem hx2, Pi.one_apply, Pi.one_apply,
      mul_one, one_div, ENNReal.inv_two_add_inv_two, ENNReal.toReal_one]
  have hx_mem : x ∈ {y : ℝ | 0 < y ∧ (4 / 3 : ℝ)⁻¹ ≤ ccdf μW y} :=
    ⟨hx0, by rw [hccdf_x]; norm_num⟩
  have hxm : x ≤ m := hm_max hx_mem
  dsimp [x] at hxm
  linarith

end QuantileMaxErratum

/-! ### 2. Missing `l = 1, 2` Terms in `\eqref{gilma}` and `\eqref{gilpa}` -/

section GilmaLowerLimitErratum

/-- Counterexample to starting the component-size sum at `l = 3` in `\eqref{gilma}` and
`\eqref{gilpa}` (`max_wt_mst15.tex:337-342`): for `n = 2` (`V = Fin 2`) and `0 < p < 1`, the
Erdős–Rényi disconnection probability is `1 - p > 0`, whereas both sums over
`Finset.Icc 3 (2 / 2)` vanish. -/
theorem erratum_gilma_sum_from_three_false {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    let P : Measure (EdgeIdx 2 → Bool) := Measure.pi fun _ ↦ bernoulliBoolMeasure p
    P.real {ω | ¬ (edgeGraph (fun e ↦ ω e)).Connected} = 1 - p ∧
      0 < P.real {ω | ¬ (edgeGraph (fun e ↦ ω e)).Connected} ∧
      (∑ l ∈ Finset.Icc 3 (Fintype.card (Fin 2) / 2),
        ((Fintype.card (Fin 2)).choose l : ℝ) * (l : ℝ) ^ ((l : ℤ) - 2) *
          p ^ (l - 1) * (1 - p) ^ (l * (Fintype.card (Fin 2) - l)) = 0) ∧
      ((1 / p) * ∑ l ∈ Finset.Icc 3 (Fintype.card (Fin 2) / 2),
        (Real.exp 1 * (Fintype.card (Fin 2) : ℝ) * p *
          Real.exp (-((Fintype.card (Fin 2) : ℝ) * p) / 2)) ^ l = 0) := by
  intro P
  let e₀ : EdgeIdx 2 := ⟨s(0, 1), by decide⟩
  have hdisc_eq :
      {ω : EdgeIdx 2 → Bool | ¬ (edgeGraph (fun e ↦ ω e)).Connected} =
        Function.eval e₀ ⁻¹' ({false} : Set Bool) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    change ¬ (edgeGraph (fun e ↦ ω e)).Connected ↔ ω e₀ = false
    constructor
    · intro hdisc
      by_contra hnt
      have htrue : ω e₀ = true := Bool.eq_true_of_not_eq_false hnt
      apply hdisc
      refine SimpleGraph.Connected.mk fun u v ↦ ?_
      fin_cases u <;> fin_cases v
      · exact SimpleGraph.Reachable.refl 0
      · exact ((edgeGraph_adj_of_ne (fun e ↦ ω e)
          (by decide : (0 : Fin 2) ≠ 1)).mpr htrue).reachable
      · exact ((edgeGraph_adj_of_ne (fun e ↦ ω e) (by decide : (1 : Fin 2) ≠ 0)).mpr
          (by simpa [e₀, Sym2.eq_swap] using htrue)).reachable
      · exact SimpleGraph.Reachable.refl 1
    · intro hfalse hconn
      have hreach : (edgeGraph (fun e ↦ ω e)).Reachable 0 1 := hconn 0 1
      obtain ⟨w⟩ := hreach
      cases w with
      | @cons _ b _ hadj _ =>
        rw [edgeGraph_adj] at hadj
        obtain ⟨huv, hZ⟩ := hadj
        fin_cases b
        · exact huv rfl
        · have hZ' : ω e₀ = true := by simpa [e₀] using hZ
          rw [hfalse] at hZ'
          exact Bool.false_ne_true hZ'
  have hmp := MeasureTheory.measurePreserving_eval (fun _ : EdgeIdx 2 ↦ bernoulliBoolMeasure p) e₀
  have hprob_val : P.real {ω | ¬ (edgeGraph (fun e ↦ ω e)).Connected} = 1 - p := by
    rw [hdisc_eq, measureReal_def,
      hmp.measure_preimage (measurableSet_singleton false).nullMeasurableSet,
      ← measureReal_def, bernoulliBoolMeasure_real_false hp0.le hp1.le]
  have hIcc_empty : Finset.Icc 3 (Fintype.card (Fin 2) / 2) = ∅ := by
    rw [Fintype.card_fin]
    decide
  refine ⟨hprob_val, ?_, ?_, ?_⟩
  · linarith
  · rw [hIcc_empty, Finset.sum_empty]
  · rw [hIcc_empty, Finset.sum_empty, mul_zero]

end GilmaLowerLimitErratum

/-! ### 3. Closed-Ray Bound `\eqref{betty_gilpin}` at Atoms -/

section BettyGilpinErratum

/-- Counterexample to `\eqref{betty_gilpin}` (`max_wt_mst15.tex:539-542`): for
`μW = (2 / 3) • δ₁ + (1 / 3) • δ₁₀`, which satisfies `IsProbabilityMeasure μW`,
`∀ᵐ w ∂μW, 0 < w`, and `IsTailRegular μW 1 100 3`, at `z = 2` and `j = 2` one has
`weightQuantile μW 2 = 1` and `μW.real (Set.Ici (2 * 2 * weightQuantile μW 2)) = 1 / 3`,
strictly exceeding `(1 / 2 ^ 3) * (1 / 2) = 1 / 16`. -/
theorem erratum_betty_gilpin_false :
    let μW : Measure ℝ := (2 / 3 : ℝ≥0∞) • Measure.dirac 1 + (1 / 3 : ℝ≥0∞) • Measure.dirac 10
    IsProbabilityMeasure μW ∧
      (∀ᵐ w ∂μW, 0 < w) ∧
      IsTailRegular μW 1 100 3 ∧
      weightQuantile μW 2 = 1 ∧
      μW.real (Set.Ici (2 * (2 : ℝ) * weightQuantile μW 2)) = 1 / 3 ∧
      1 / ((2 : ℝ) ^ (3 : ℝ) * 2) < μW.real (Set.Ici (2 * (2 : ℝ) * weightQuantile μW 2)) := by
  intro μW
  have hmass : (2 / 3 : ℝ≥0∞) + (1 / 3 : ℝ≥0∞) = 1 := by
    rw [← ENNReal.add_div]
    norm_num
    exact ENNReal.div_self (by norm_num) (by norm_num)
  have hprob : IsProbabilityMeasure μW := by
    refine ⟨?_⟩
    dsimp [μW]
    rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_of_mem (Set.mem_univ _), Set.indicator_of_mem (Set.mem_univ _),
      Pi.one_apply, Pi.one_apply, mul_one, mul_one, hmass]
  have hae : ∀ᵐ w ∂μW, 0 < w := by
    rw [ae_iff]
    dsimp [μW]
    have hm : MeasurableSet {w : ℝ | ¬ 0 < w} :=
      (measurableSet_lt measurable_const measurable_id).compl
    rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.dirac_apply' _ hm, Measure.dirac_apply' _ hm,
      Set.indicator_of_notMem (by simp), Set.indicator_of_notMem (by simp),
      mul_zero, mul_zero, add_zero]
  have hccdf_gt10 : ∀ x ≥ (10 : ℝ), ccdf μW x = 0 := by
    intro x hx
    rw [ccdf_def, measureReal_def]
    dsimp [μW]
    rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.dirac_apply' _ measurableSet_Ioi, Measure.dirac_apply' _ measurableSet_Ioi,
      Set.indicator_of_notMem (by simp; linarith),
      Set.indicator_of_notMem (by simp; linarith),
      mul_zero, mul_zero, add_zero, ENNReal.toReal_zero]
  have hreg : IsTailRegular μW 1 100 3 := by
    refine ⟨zero_lt_one, by norm_num, by norm_num, fun a ha x hx ↦ ?_⟩
    have hax : 10 ≤ a * x := by nlinarith
    rw [hccdf_gt10 (a * x) hax]
    exact mul_nonneg (by positivity) (ccdf_nonneg _ _)
  have hccdf_lt1 : ∀ x < (1 : ℝ), ccdf μW x = 1 := by
    intro x hx
    rw [ccdf_def, measureReal_def]
    dsimp [μW]
    rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.dirac_apply' _ measurableSet_Ioi, Measure.dirac_apply' _ measurableSet_Ioi,
      Set.indicator_of_mem hx, Set.indicator_of_mem (show (10 : ℝ) ∈ Set.Ioi x by simp; linarith),
      Pi.one_apply, Pi.one_apply, mul_one, mul_one, hmass, ENNReal.toReal_one]
  have hccdf_ge1 : ∀ x ≥ (1 : ℝ), ccdf μW x ≤ 1 / 3 := by
    intro x hx
    rw [ccdf_def, measureReal_def]
    dsimp [μW]
    have h1_not : (1 : ℝ) ∉ Set.Ioi x := by simp; linarith
    rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.dirac_apply' _ measurableSet_Ioi, Measure.dirac_apply' _ measurableSet_Ioi,
      Set.indicator_of_notMem h1_not, mul_zero, zero_add]
    calc
      ((1 / 3 : ℝ≥0∞) * (Set.Ioi x).indicator 1 10).toReal
        ≤ ((1 / 3 : ℝ≥0∞) * 1).toReal := by
            refine ENNReal.toReal_mono (by norm_num) ?_
            exact mul_le_mul_right (Set.indicator_le_self _ _ _ |>.trans (by simp)) _
      _ = 1 / 3 := by norm_num
  have hwq : weightQuantile μW 2 = 1 := by
    refine le_antisymm ?_ ?_
    · rw [weightQuantile_def]
      refine Real.sSup_le (fun x hx ↦ ?_) zero_le_one
      by_contra hlt
      push Not at hlt
      have h13 := hccdf_ge1 x hlt.le
      have h2 := hx.2
      norm_num at h2
      linarith
    · by_contra hlt
      push Not at hlt
      let x : ℝ := max (1 / 2) ((weightQuantile μW 2 + 1) / 2)
      have hx0 : 0 < x := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
      have hx1 : x < 1 := by dsimp [x]; exact max_lt (by norm_num) (by linarith)
      have hx_mem : x ∈ {y : ℝ | 0 < y ∧ (2 : ℝ)⁻¹ ≤ ccdf μW y} :=
        ⟨hx0, by rw [hccdf_lt1 x hx1]; norm_num⟩
      have hbdd : BddAbove {y : ℝ | 0 < y ∧ (2 : ℝ)⁻¹ ≤ ccdf μW y} :=
        ⟨1, fun y hy ↦ by
          by_contra h1
          push Not at h1
          have h13 := hccdf_ge1 y h1.le
          have hy2 := hy.2
          norm_num at hy2
          linarith⟩
      have hle := le_csSup hbdd hx_mem
      rw [← weightQuantile_def] at hle
      have hlt_x : weightQuantile μW 2 < x :=
        lt_of_lt_of_le (by linarith) (le_max_right _ _)
      linarith
  have hIci : μW.real (Set.Ici (2 * (2 : ℝ) * weightQuantile μW 2)) = 1 / 3 := by
    rw [hwq]
    norm_num
    rw [measureReal_def]
    dsimp [μW]
    rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.dirac_apply' _ measurableSet_Ici, Measure.dirac_apply' _ measurableSet_Ici,
      Set.indicator_of_notMem (by norm_num), Set.indicator_of_mem (by norm_num),
      Pi.one_apply, mul_zero, zero_add, mul_one, ENNReal.toReal_div,
      ENNReal.toReal_one, ENNReal.toReal_ofNat]
  refine ⟨hprob, hae, hreg, hwq, hIci, ?_⟩
  rw [hIci]
  norm_num

end BettyGilpinErratum

/-! ### 4. Constant `C = 1` Failure in the Exponential `\eqref{dilpax}` Example -/

section ExponentialDilpaxErratum

private noncomputable def dyadicMass (k : ℕ) : ℝ :=
  if k = 0 then 1 - Real.exp (-2)
  else Real.exp (-(2 : ℝ) ^ k) - Real.exp (-(2 : ℝ) ^ (k + 1))

private lemma dyadicMass_nonneg (k : ℕ) : 0 ≤ dyadicMass k := by
  cases k with
  | zero =>
    dsimp [dyadicMass]
    have hle : Real.exp (-2 : ℝ) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    linarith
  | succ k =>
    dsimp [dyadicMass]
    simp only [sub_nonneg, Real.exp_le_exp, neg_le_neg_iff]
    exact pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)

private lemma dyadicMass_tail_hasSum (m : ℕ) :
    HasSum (fun i : ℕ ↦ dyadicMass (m + 1 + i)) (Real.exp (-(2 : ℝ) ^ (m + 1))) := by
  let g : ℕ → ℝ := fun i ↦ -Real.exp (-(2 : ℝ) ^ (m + 1 + i))
  have hpart : ∀ N : ℕ,
      ∑ i ∈ Finset.range N, dyadicMass (m + 1 + i) =
        Real.exp (-(2 : ℝ) ^ (m + 1)) - Real.exp (-(2 : ℝ) ^ (m + 1 + N)) := by
    intro N
    have hdiff : ∀ i : ℕ, dyadicMass (m + 1 + i) = g (i + 1) - g i := by
      intro i
      dsimp [dyadicMass, g]
      have hne : m + 1 + i ≠ 0 := by omega
      rw [ite_eq_right hne]
      have hpow : m + 1 + (i + 1) = m + 1 + i + 1 := by omega
      rw [hpow]
      ring
    simp_rw [hdiff]
    rw [Finset.sum_range_sub (fun i ↦ g i) N]
    dsimp [g]
    ring
  have htend_pow : Tendsto (fun N : ℕ ↦ (2 : ℝ) ^ (m + 1 + N)) atTop atTop := by
    have hcomp := (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1 : ℝ) < 2)).comp
      (tendsto_add_atTop_nat (m + 1))
    refine hcomp.congr fun N ↦ ?_
    simp [add_comm]
  have htend_exp : Tendsto (fun N : ℕ ↦ Real.exp (-(2 : ℝ) ^ (m + 1 + N))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp htend_pow)
  have htend_sum :
      Tendsto (fun N : ℕ ↦ ∑ i ∈ Finset.range N, dyadicMass (m + 1 + i)) atTop
        (𝓝 (Real.exp (-(2 : ℝ) ^ (m + 1)))) := by
    have hsub :
        Tendsto (fun N : ℕ ↦ Real.exp (-(2 : ℝ) ^ (m + 1)) - Real.exp (-(2 : ℝ) ^ (m + 1 + N)))
          atTop (𝓝 (Real.exp (-(2 : ℝ) ^ (m + 1)) - 0)) :=
      tendsto_const_nhds.sub htend_exp
    rw [sub_zero] at hsub
    exact hsub.congr fun N ↦ (hpart N).symm
  exact (hasSum_iff_tendsto_nat_of_nonneg (fun i ↦ dyadicMass_nonneg (m + 1 + i)) _).mpr htend_sum

private lemma dyadicMass_total_sum :
    ∑' k : ℕ, ENNReal.ofReal (dyadicMass k) = 1 := by
  have hshift : HasSum (fun i : ℕ ↦ dyadicMass (i + 1)) (Real.exp (-2)) := by
    have h := dyadicMass_tail_hasSum 0
    have heq : (fun i : ℕ ↦ dyadicMass (0 + 1 + i)) = fun i : ℕ ↦ dyadicMass (i + 1) := by
      ext i
      simp [add_comm]
    rw [heq] at h
    simpa using h
  have hhas_all : HasSum dyadicMass 1 := by
    refine (hasSum_nat_add_iff' 1).mp ?_
    rw [Finset.sum_range_one]
    dsimp [dyadicMass]
    have hsub : 1 - (1 - Real.exp (-2)) = Real.exp (-2) := by ring
    rw [hsub]
    exact hshift
  rw [← ENNReal.ofReal_tsum_of_nonneg dyadicMass_nonneg hhas_all.summable, hhas_all.tsum_eq,
    ENNReal.ofReal_one]

/-- Counterexample to the constant-`1` exponential tail-regularity claim (`\eqref{dilpax}`
applied to the exponential example in `max_wt_mst15.tex:242`):
1. For any `0 < A₂ < A₁`, `α > 0`, `1 < a < (A₁ / A₂) ^ (1 / α)`, `s > 0`, and `x > 0`, the
   pointwise inequality `exp (-A₂ * (a * x) ^ α) ≤ a ^ (-s) * exp (-A₁ * x ^ α)` fails.
2. The dyadic staircase probability measure `μW = ∑' k, p_k • δ_{2 ^ k}` is a.e. positive and
   satisfies `IsExponentialTail μW 2 1 1 1`, yet fails `IsTailRegular μW 1 x₀' s` for every
   `x₀' > 0` and every `s > 0`. -/
theorem erratum_exponential_dilpax_const_one_false :
    (∀ {A₁ A₂ α a s x : ℝ}, 0 < A₂ → A₂ < A₁ → 0 < α →
      1 < a → a < (A₁ / A₂) ^ (1 / α) → 0 < s → 0 < x →
      (1 / a ^ s) * Real.exp (-A₁ * x ^ α) < Real.exp (-A₂ * (a * x) ^ α)) ∧
    (let p : ℕ → ℝ := fun k ↦
      if k = 0 then 1 - Real.exp (-2)
      else Real.exp (-(2 : ℝ) ^ k) - Real.exp (-(2 : ℝ) ^ (k + 1))
     let μW : Measure ℝ :=
      Measure.sum fun k : ℕ ↦ ENNReal.ofReal (p k) • Measure.dirac ((2 : ℝ) ^ k)
     IsProbabilityMeasure μW ∧
       (∀ᵐ w ∂μW, 0 < w) ∧
       IsExponentialTail μW 2 1 1 1 ∧
       ∀ x₀' > 0, ∀ s > 0, ¬ IsTailRegular μW 1 x₀' s) := by
  refine ⟨?_, ?_⟩
  · intro A₁ A₂ α a s x hA₂ hA₂₁ hα ha1 ha_lt hs hx
    have ha_pos : 0 < a := zero_lt_one.trans ha1
    have ha_pow : a ^ α < A₁ / A₂ := by
      have h1 := Real.rpow_lt_rpow ha_pos.le ha_lt hα
      rwa [← Real.rpow_mul (div_pos (hA₂.trans hA₂₁) hA₂).le, one_div_mul_cancel hα.ne',
        Real.rpow_one] at h1
    have hA_mul : A₂ * a ^ α < A₁ := (lt_div_iff₀' hA₂).mp ha_pow
    have hx_pow_pos : 0 < x ^ α := Real.rpow_pos_of_pos hx α
    have hexp_lt : Real.exp (-A₁ * x ^ α) < Real.exp (-A₂ * (a * x) ^ α) := by
      rw [Real.exp_lt_exp, Real.mul_rpow ha_pos.le hx.le]
      nlinarith [show A₂ * (a ^ α * x ^ α) = (A₂ * a ^ α) * x ^ α by ring]
    have has_gt1 : 1 < a ^ s := Real.one_lt_rpow ha1 hs
    have hinv_lt1 : 1 / a ^ s < 1 := (div_lt_one (Real.rpow_pos_of_pos ha_pos s)).mpr has_gt1
    have hmul_lt : (1 / a ^ s) * Real.exp (-A₁ * x ^ α) < 1 * Real.exp (-A₁ * x ^ α) :=
      mul_lt_mul_of_pos_right hinv_lt1 (Real.exp_pos _)
    linarith
  · intro p μW
    have hp_eq : p = dyadicMass := rfl
    rw [show μW = Measure.sum fun k : ℕ ↦
        ENNReal.ofReal (dyadicMass k) • Measure.dirac ((2 : ℝ) ^ k) from by rw [← hp_eq]]
    set μD : Measure ℝ :=
      Measure.sum fun k : ℕ ↦ ENNReal.ofReal (dyadicMass k) • Measure.dirac ((2 : ℝ) ^ k)
    have hprob : IsProbabilityMeasure μD := by
      refine ⟨?_⟩
      dsimp [μD]
      rw [Measure.sum_apply _ MeasurableSet.univ]
      simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
        Set.indicator_of_mem (Set.mem_univ _), Pi.one_apply, mul_one]
      exact dyadicMass_total_sum
    have hae : ∀ᵐ w ∂μD, 0 < w := by
      rw [ae_iff]
      dsimp [μD]
      have hm : MeasurableSet {w : ℝ | ¬ 0 < w} :=
        (measurableSet_lt measurable_const measurable_id).compl
      rw [Measure.sum_apply _ hm]
      refine tsum_eq_zero_iff.mpr fun k ↦ ?_
      rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hm,
        Set.indicator_of_notMem (show (2 : ℝ) ^ k ∉ {w : ℝ | ¬ 0 < w} by simp)]
      simp
    have hccdf_interval : ∀ k : ℕ, ∀ x : ℝ, (2 : ℝ) ^ k ≤ x → x < (2 : ℝ) ^ (k + 1) →
        ccdf μD x = Real.exp (-(2 : ℝ) ^ (k + 1)) := by
      intro k x hx_lo hx_hi
      rw [ccdf_def, measureReal_def]
      dsimp [μD]
      rw [Measure.sum_apply _ measurableSet_Ioi]
      let f : ℕ → ℝ := fun j ↦ if k + 1 ≤ j then dyadicMass j else 0
      have hf_nn : ∀ j : ℕ, 0 ≤ f j := fun j ↦ by
        dsimp [f]
        split_ifs
        · exact dyadicMass_nonneg j
        · exact le_rfl
      have hsum_eq :
          (∑' j : ℕ,
            (ENNReal.ofReal (dyadicMass j) • Measure.dirac ((2 : ℝ) ^ j)) (Set.Ioi x)) =
          ∑' j : ℕ, ENNReal.ofReal (f j) := by
        refine tsum_congr fun j ↦ ?_
        rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ measurableSet_Ioi]
        by_cases hj : k + 1 ≤ j
        · have hx_lt : x < (2 : ℝ) ^ j :=
            hx_hi.trans_le (pow_le_pow_right₀ (by norm_num) hj)
          rw [Set.indicator_of_mem hx_lt, Pi.one_apply, mul_one]
          dsimp [f]
          rw [ite_eq_left hj]
        · have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hj)
          have hj_le_x : (2 : ℝ) ^ j ≤ x :=
            (pow_le_pow_right₀ (by norm_num) hj_le).trans hx_lo
          rw [Set.indicator_of_notMem (by simp [hj_le_x]), mul_zero]
          dsimp [f]
          rw [ite_eq_right hj, ENNReal.ofReal_zero]
      have htail : HasSum (fun i : ℕ ↦ f (i + (k + 1))) (Real.exp (-(2 : ℝ) ^ (k + 1))) := by
        have h := dyadicMass_tail_hasSum k
        have heq : (fun i : ℕ ↦ dyadicMass (k + 1 + i)) = fun i : ℕ ↦ f (i + (k + 1)) := by
          ext i
          dsimp [f]
          rw [ite_eq_left (by omega), add_comm (k + 1) i]
        rwa [heq] at h
      have hhead : ∑ j ∈ Finset.range (k + 1), f j = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hj_lt : j < k + 1 := Finset.mem_range.mp hj
        dsimp [f]
        exact ite_eq_right (by omega)
      have hhas_f : HasSum f (Real.exp (-(2 : ℝ) ^ (k + 1))) := by
        refine (hasSum_nat_add_iff' (k + 1)).mp ?_
        rw [hhead, sub_zero]
        exact htail
      rw [hsum_eq, ← ENNReal.ofReal_tsum_of_nonneg hf_nn hhas_f.summable, hhas_f.tsum_eq,
        ENNReal.toReal_ofReal (Real.exp_nonneg _)]
    have hexp_tail : IsExponentialTail μD 2 1 1 1 := by
      rw [isExponentialTail_iff]
      refine ⟨zero_lt_one, one_le_two, zero_lt_one, zero_lt_one, fun x hx1 ↦ ?_⟩
      have hex : ∃ n : ℕ, x < (2 : ℝ) ^ n :=
        ((tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1 : ℝ) < 2)).eventually
          (eventually_gt_atTop x)).exists
      let n : ℕ := Nat.find hex
      have hn_gt : x < (2 : ℝ) ^ n := Nat.find_spec hex
      have hn_ne : n ≠ 0 := by
        intro h0
        rw [h0, pow_zero] at hn_gt
        linarith
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn_ne
      rw [hk, Nat.succ_eq_add_one] at hn_gt
      have hk_le : (2 : ℝ) ^ k ≤ x :=
        not_lt.mp (Nat.find_min hex (show k < n by rw [hk]; exact Nat.lt_succ_self k))
      have hccdf_eq := hccdf_interval k x hk_le hn_gt
      rw [Real.rpow_one, hccdf_eq]
      refine ⟨?_, ?_⟩
      · rw [Real.exp_le_exp]
        have hpow : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by rw [pow_succ']
        linarith
      · rw [Real.exp_le_exp]
        linarith
    refine ⟨hprob, hae, hexp_tail, fun x₀' hx₀' s hs hreg ↦ ?_⟩
    obtain ⟨k, hk_gt⟩ :=
      ((tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1 : ℝ) < 2)).eventually
        (eventually_gt_atTop x₀')).exists
    let x : ℝ := (2 : ℝ) ^ k
    have hax_lo : (2 : ℝ) ^ k ≤ (3 / 2 : ℝ) * x := by
      dsimp [x]
      nlinarith [pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) k]
    have hax_hi : (3 / 2 : ℝ) * x < (2 : ℝ) ^ (k + 1) := by
      dsimp [x]
      have hpow : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by rw [pow_succ']
      have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      linarith
    have hx_hi : x < (2 : ℝ) ^ (k + 1) := by
      dsimp [x]
      exact pow_lt_pow_right₀ one_lt_two (Nat.lt_succ_self k)
    have hccdf_x : ccdf μD x = Real.exp (-(2 : ℝ) ^ (k + 1)) :=
      hccdf_interval k x le_rfl hx_hi
    have hccdf_ax : ccdf μD ((3 / 2 : ℝ) * x) = Real.exp (-(2 : ℝ) ^ (k + 1)) :=
      hccdf_interval k ((3 / 2 : ℝ) * x) hax_lo hax_hi
    have hbound := hreg.ccdf_mul_le (by norm_num : (1 : ℝ) < 3 / 2) hk_gt
    rw [hccdf_ax, hccdf_x] at hbound
    have hpow_gt1 : (1 : ℝ) < (3 / 2 : ℝ) ^ s :=
      Real.one_lt_rpow (by norm_num) hs
    have hinv_lt1 : 1 / (3 / 2 : ℝ) ^ s < 1 :=
      (div_lt_one (Real.rpow_pos_of_pos (by norm_num) s)).mpr hpow_gt1
    have hmul_lt :
        (1 / (3 / 2 : ℝ) ^ s) * Real.exp (-(2 : ℝ) ^ (k + 1)) <
          1 * Real.exp (-(2 : ℝ) ^ (k + 1)) :=
      mul_lt_mul_of_pos_right hinv_lt1 (Real.exp_pos _)
    linarith

end ExponentialDilpaxErratum

/-! ### 5. Quantifier Order in Theorem 1(b) Over Tail-Regular Weight Laws -/

section UniformOverLawsErratum

private lemma paretoFour_ae_pos : ∀ᵐ w ∂(paretoMeasure 1 4), 0 < w := by
  have hs : MeasurableSet {w : ℝ | ¬ 0 < w} :=
    (measurableSet_lt measurable_const measurable_id).compl
  rw [ae_iff, paretoMeasure, withDensity_apply' _]
  change (∫⁻ w in {w : ℝ | ¬ 0 < w}, ENNReal.ofReal (paretoPDFReal 1 4 w) ∂volume) = 0
  rw [setLIntegral_eq_zero_iff hs (measurable_paretoPDFReal 1 4).ennreal_ofReal]
  exact ae_of_all _ fun w hw ↦ paretoPDF_of_lt ((not_lt.mp hw).trans_lt one_pos)

private lemma paretoFour_Ici_one : (paretoMeasure 1 4) (Set.Ici 1) = 1 := by
  have _ : IsProbabilityMeasure (paretoMeasure 1 4) :=
    isProbabilityMeasure_paretoMeasure one_pos (by norm_num : (0 : ℝ) < 4)
  have hccdf1 : ccdf (paretoMeasure 1 4) 1 = 1 := by
    have h1 := (paretoFour_isPowerLawTail.ccdf_bounds (x := 1) le_rfl).1
    have h2 : ccdf (paretoMeasure 1 4) 1 ≤ 1 := ccdf_le_one _ _
    norm_num at h1
    linarith
  have hreal1 : (paretoMeasure 1 4).real (Set.Ici 1) = 1 := by
    refine le_antisymm measureReal_le_one ?_
    calc
      (1 : ℝ) = ccdf (paretoMeasure 1 4) 1 := hccdf1.symm
      _ = (paretoMeasure 1 4).real (Set.Ioi 1) := ccdf_def _ _
      _ ≤ (paretoMeasure 1 4).real (Set.Ici 1) :=
          measureReal_mono Set.Ioi_subset_Ici_self (measure_ne_top _ _)
  rw [← ofReal_measureReal (measure_ne_top _ _), hreal1, ENNReal.ofReal_one]

private lemma volume_smallBox :
    volume {x : Point2 | ∀ i : Fin 2, x.ofLp i ∈ Set.Icc (0 : ℝ) (1 / 4)} =
      ENNReal.ofReal (1 / 16) := by
  let e := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm
  have mp : MeasurePreserving e volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)
  have hpre : e ⁻¹' (Set.Icc (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ 1 / 4)) =
      {x : Point2 | ∀ i : Fin 2, x.ofLp i ∈ Set.Icc (0 : ℝ) (1 / 4)} := by
    ext x
    simp only [e, Set.mem_preimage, MeasurableEquiv.toLp_symm_apply, Set.mem_Icc, Pi.le_def,
      Fin.forall_fin_two, Set.mem_ofPred_eq]
    tauto
  rw [← hpre, mp.measure_preimage measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi,
    Fin.prod_univ_two]
  norm_num
  rw [← ENNReal.ofReal_mul (by norm_num)]
  norm_num

private lemma dist_lt_half_of_mem_smallBox {x y : Point2}
    (hx : ∀ i : Fin 2, x.ofLp i ∈ Set.Icc (0 : ℝ) (1 / 4))
    (hy : ∀ i : Fin 2, y.ofLp i ∈ Set.Icc (0 : ℝ) (1 / 4)) :
    dist x y < 1 / 2 := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq]
  have hcoord : ∀ i : Fin 2, |x.ofLp i - y.ofLp i| ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := fun i ↦ by
    have hxi := hx i
    have hyi := hy i
    have habs : |x.ofLp i - y.ofLp i| ≤ 1 / 4 := by
      rw [abs_le]
      constructor <;> linarith [hxi.1, hxi.2, hyi.1, hyi.2]
    nlinarith [abs_nonneg (x.ofLp i - y.ofLp i)]
  have hsum : |x.ofLp 0 - y.ofLp 0| ^ 2 + |x.ofLp 1 - y.ofLp 1| ^ 2 < (1 / 2 : ℝ) ^ 2 := by
    have h0 := hcoord 0
    have h1 := hcoord 1
    linarith
  calc
    Real.sqrt (|x.ofLp 0 - y.ofLp 0| ^ 2 + |x.ofLp 1 - y.ofLp 1| ^ 2) <
        Real.sqrt ((1 / 2 : ℝ) ^ 2) := Real.sqrt_lt_sqrt (by positivity) hsum
    _ = 1 / 2 := Real.sqrt_sq (by norm_num)

/-- Counterexample showing that Theorem 1(b) (`\label{thm_mst_max}`, `\eqref{up_dev}`) cannot
hold with constants `γ₂, M` independent of `μW` without the additional threshold `Z₀(μW) ≤ n r² p`
(as in `thm_mst_max_upper_uniform`): for every `γ₂ > 0` and `M > γ₂`, there exist `n ≥ 2`,
`r ∈ (0, 1)`, `p ∈ (0, 1]` with `M * log n ≤ n * r² * p`, a bounded-density vertex law `μX`
(`HasBoundedSquareDensity μX 1 1`), and a `(1, 1, 4)`-tail-regular positive weight law `μW`
violating `𝔼[τ_n] ≤ γ₂ * n * weightQuantile μW (n * r² * p)`. -/
theorem erratum_thm_mst_max_upper_uniform_over_laws_false {γ₂ M : ℝ} (hγ₂ : 0 < γ₂)
    (hM : γ₂ < M) :
    ∃ (n : ℕ) (r p : ℝ) (μX : Measure Point2) (μW : Measure ℝ),
      2 ≤ n ∧ 0 < r ∧ r < 1 ∧ 0 < p ∧ p ≤ 1 ∧
      M * Real.log (n : ℝ) ≤ (n : ℝ) * r ^ 2 * p ∧
      HasBoundedSquareDensity μX 1 1 ∧
      IsProbabilityMeasure μW ∧ (∀ᵐ w ∂μW, 0 < w) ∧ IsTailRegular μW 1 1 4 ∧
      γ₂ * (n : ℝ) * weightQuantile μW ((n : ℝ) * r ^ 2 * p) <
        ∫ ω, maxTreeWeight r ω ∂(brggMeasure n p μX μW) := by
  have hM_pos : 0 < M := hγ₂.trans hM
  have htend_log : Tendsto (fun n : ℕ ↦ M * (Real.log (n : ℝ) / (n : ℝ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
      simpa only [pow_one, one_mul, add_zero] using
        Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have h2 : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      h1.comp tendsto_natCast_atTop_atTop
    simpa only [mul_zero] using h2.const_mul M
  obtain ⟨n, hn16, hn_log⟩ :=
    ((eventually_ge_atTop 16).and (htend_log.eventually (eventually_le_nhds (by norm_num :
      (0 : ℝ) < 1 / 8)))).exists
  have hn2 : 2 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let r : ℝ := 1 / 2
  let p : ℝ := 1 / 2
  have hnrp_eq : (n : ℝ) * r ^ 2 * p = (n : ℝ) / 8 := by dsimp [r, p]; ring
  have hM_nrp : M * Real.log (n : ℝ) ≤ (n : ℝ) * r ^ 2 * p := by
    have h1 : M * (Real.log (n : ℝ) / (n : ℝ)) ≤ 1 / 8 := hn_log
    have h2 := mul_le_mul_of_nonneg_right h1 hn_pos.le
    rw [mul_div_assoc', div_mul_cancel₀ _ hn_pos.ne'] at h2
    rw [hnrp_eq]
    linarith
  let u : ℝ := (n : ℝ) * r ^ 2 * p
  have hu2 : 2 ≤ u := by
    rw [show u = (n : ℝ) / 8 from hnrp_eq]
    have hn16_r : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
    linarith
  have hu_pos : 0 < u := by linarith
  let q : ℝ := 1 / (2 * u)
  have hq_pos : 0 < q := by dsimp [q]; positivity
  have hq_lt1 : q < 1 := by
    dsimp [q]
    rw [div_lt_one (by linarith)]
    linarith
  have h1mq_pos : 0 < 1 - q := sub_pos.mpr hq_lt1
  let μX : Measure Point2 := volume.restrict unitSquare
  have hprobX : IsProbabilityMeasure μX := ⟨by
    dsimp [μX]
    rw [Measure.restrict_apply_univ, volume_unitSquare]⟩
  have hdens : HasBoundedSquareDensity μX 1 1 :=
    { ε₁_pos := zero_lt_one
      ε₁_le_ε₂ := le_rfl
      isProb := hprobX
      exists_density := ⟨fun _ ↦ 1, measurable_const, fun _ _ ↦ ⟨le_rfl, le_rfl⟩, by simp [μX]⟩ }
  let c_E : ℝ :=
    (1 / 16 : ℝ) ^ n * ((1 / 2 : ℝ) ^ Fintype.card (EdgeIdx n) * q ^ Fintype.card (EdgeIdx n))
  have hcE_pos : 0 < c_E := by dsimp [c_E]; positivity
  let δ : ℝ := min (1 / 2) (c_E / (2 * γ₂ * (n : ℝ)))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_lt1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hδ_le_cE : δ ≤ c_E / (2 * γ₂ * (n : ℝ)) := min_le_right _ _
  let μW : Measure ℝ :=
    ENNReal.ofReal (1 - q) • Measure.dirac δ + ENNReal.ofReal q • paretoMeasure 1 4
  have hprobP4 : IsProbabilityMeasure (paretoMeasure 1 4) :=
    isProbabilityMeasure_paretoMeasure one_pos (by norm_num)
  have hprobW : IsProbabilityMeasure μW := by
    refine ⟨?_⟩
    dsimp [μW]
    rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_of_mem (Set.mem_univ _),
      Pi.one_apply, mul_one, measure_univ, mul_one,
      ← ENNReal.ofReal_add h1mq_pos.le hq_pos.le, sub_add_cancel, ENNReal.ofReal_one]
  have haeW : ∀ᵐ w ∂μW, 0 < w := by
    rw [ae_iff]
    dsimp [μW]
    have hm : MeasurableSet {w : ℝ | ¬ 0 < w} :=
      (measurableSet_lt measurable_const measurable_id).compl
    have hp4_0 : (paretoMeasure 1 4) {w : ℝ | ¬ 0 < w} = 0 := ae_iff.mp paretoFour_ae_pos
    rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.dirac_apply' _ hm, Set.indicator_of_notMem (by simp [hδ_pos]), mul_zero,
      hp4_0, mul_zero, add_zero]
  have hccdf_tail : ∀ x ≥ δ, ccdf μW x = q * ccdf (paretoMeasure 1 4) x := by
    intro x hx
    rw [ccdf_def, ccdf_def, measureReal_def, measureReal_def]
    dsimp [μW]
    rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.dirac_apply' _ measurableSet_Ioi,
      Set.indicator_of_notMem (by simp; linarith), mul_zero, zero_add,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hq_pos.le]
  have hregW : IsTailRegular μW 1 1 4 := by
    have hregP4 : IsTailRegular (paretoMeasure 1 4) 1 1 4 := by
      simpa only [div_one] using paretoFour_isPowerLawTail.isTailRegular
    refine ⟨zero_lt_one, zero_lt_one, by norm_num, fun a ha x hx ↦ ?_⟩
    have hxδ : δ ≤ x := hδ_lt1.le.trans hx.le
    have haxδ : δ ≤ a * x := hδ_lt1.le.trans (by nlinarith)
    rw [hccdf_tail (a * x) haxδ, hccdf_tail x hxδ]
    have hsub := hregP4.ccdf_mul_le ha hx
    calc
      q * ccdf (paretoMeasure 1 4) (a * x)
        ≤ q * ((1 / a ^ (4 : ℝ)) * ccdf (paretoMeasure 1 4) x) :=
            mul_le_mul_of_nonneg_left hsub hq_pos.le
      _ = (1 / a ^ (4 : ℝ)) * (q * ccdf (paretoMeasure 1 4) x) := by ring
  have hwq_le : weightQuantile μW u ≤ δ := by
    rw [weightQuantile_def]
    refine Real.sSup_le (fun x hx ↦ le_of_not_gt fun hgt ↦ ?_) hδ_pos.le
    have hccdf_x : ccdf μW x = q * ccdf (paretoMeasure 1 4) x := hccdf_tail x hgt.le
    have hle_q : ccdf μW x ≤ q := by
      rw [hccdf_x]
      exact mul_le_of_le_one_right hq_pos.le (ccdf_le_one _ _)
    have hlt_inv : q < u⁻¹ := by
      dsimp [q]
      rw [one_div]
      exact inv_strictAnti₀ hu_pos (by linarith)
    linarith [hx.2]
  let B_box : Set Point2 := {x : Point2 | ∀ i : Fin 2, x.ofLp i ∈ Set.Icc (0 : ℝ) (1 / 4)}
  have hB_sub : B_box ⊆ unitSquare := by
    intro x hx
    exact ⟨⟨(hx 0).1, (hx 0).2.trans (by norm_num)⟩,
      ⟨(hx 1).1, (hx 1).2.trans (by norm_num)⟩⟩
  have hB_meas : MeasurableSet B_box := by
    have heq : B_box = ⋂ i : Fin 2,
        (fun x : Point2 ↦ x.ofLp i) ⁻¹' Set.Icc (0 : ℝ) (1 / 4) := by
      ext x
      simp [B_box]
    rw [heq]
    exact MeasurableSet.iInter fun i ↦
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i).measurable measurableSet_Icc
  have hμX_B : μX B_box = ENNReal.ofReal (1 / 16) := by
    dsimp [μX]
    rw [Measure.restrict_apply hB_meas, Set.inter_eq_left.mpr hB_sub]
    exact volume_smallBox
  have hμW_Ici1 : μW (Set.Ici 1) = ENNReal.ofReal q := by
    dsimp [μW]
    rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.dirac_apply' _ measurableSet_Ici,
      Set.indicator_of_notMem (by simp [hδ_lt1]), mul_zero, zero_add,
      paretoFour_Ici_one, mul_one]
  let E_X : Set (Fin n → Point2) := Set.univ.pi fun _ ↦ B_box
  let E_Z : Set (EdgeIdx n → Bool) := Set.univ.pi fun _ ↦ ({true} : Set Bool)
  let E_W : Set (EdgeIdx n → ℝ) := Set.univ.pi fun _ ↦ Set.Ici (1 : ℝ)
  let E : Set (BRGGSample n) := E_X ×ˢ (E_Z ×ˢ E_W)
  have hEm_X : MeasurableSet E_X := MeasurableSet.univ_pi fun _ ↦ hB_meas
  have hEm_Z : MeasurableSet E_Z := MeasurableSet.univ_pi fun _ ↦ measurableSet_singleton true
  have hEm_W : MeasurableSet E_W := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ici
  have hEm : MeasurableSet E := hEm_X.prod (hEm_Z.prod hEm_W)
  let P := brggMeasure n p μX μW
  have hP_prob : IsProbabilityMeasure P := by dsimp [P]; infer_instance
  have hP_E : P.real E = c_E := by
    rw [measureReal_def]
    dsimp [P, E]
    rw [brggMeasure_def, Measure.prod_prod, Measure.prod_prod]
    dsimp [E_X, E_Z, E_W]
    rw [Measure.pi_pi, Measure.pi_pi, Measure.pi_pi,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.prod_const, Finset.card_univ,
      Finset.prod_const, Finset.card_univ,
      hμX_B, hμW_Ici1]
    have hbern : bernoulliBoolMeasure p {true} = ENNReal.ofReal (1 / 2) := by
      rw [← ofReal_measureReal (measure_ne_top _ _),
        bernoulliBoolMeasure_real_true (by norm_num) (by norm_num)]
    rw [hbern, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_pow,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal (by norm_num),
      ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal hq_pos.le]
  have hmax_ge_one : ∀ ω ∈ E, 1 ≤ maxTreeWeight r ω := by
    intro ω hω
    rcases hω with ⟨hωX, hωZ, hωW⟩
    have hG_top : brggGraph r ω.1 ω.2.1 = ⊤ := by
      ext a b
      simp only [brggGraph_adj, top_adj, ne_eq]
      constructor
      · rintro ⟨hab, -⟩; exact hab
      · intro hab
        refine ⟨hab, ?_, ?_⟩
        · exact dist_lt_half_of_mem_smallBox (hωX a (Set.mem_univ _)) (hωX b (Set.mem_univ _))
        · have hz := hωZ ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr hab⟩ (Set.mem_univ _)
          simpa using hz
    have _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    have hG_conn : (brggGraph r ω.1 ω.2.1).Connected := by
      rw [hG_top]
      exact SimpleGraph.connected_top
    let v : Fin 2 → Fin n := ![⟨0, by omega⟩, ⟨1, by omega⟩]
    have hv : Function.Injective v := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [v, Fin.ext_iff]
    let A : SimpleGraph (Fin n) := fromEdgeSet {e : Sym2 (Fin n) |
      ∃ j : Fin (2 - 1), e = s(v ⟨j.1, by omega⟩, v ⟨j.1 + 1, by omega⟩)}
    have hA_acyc : A.IsAcyclic := fromEdgeSet_path_isAcyclic hv
    have hA_le : A ≤ brggGraph r ω.1 ω.2.1 := by rw [hG_top]; exact le_top
    have hw_nn : ∀ e ∈ (brggGraph r ω.1 ω.2.1).edgeSet, 0 ≤ edgeWeight ω.2.2 e := by
      intro e _
      exact edgeWeight_nonneg (fun e' ↦ le_trans zero_le_one (hωW e' (Set.mem_univ _))) e
    have hA_wt : graphWeight A (edgeWeight ω.2.2) =
        edgeWeight ω.2.2 s(v ⟨0, by omega⟩, v ⟨1, by omega⟩) := by
      rw [graphWeight_fromEdgeSet_path hv]
      simp
    have he_ge1 : 1 ≤ edgeWeight ω.2.2 s(v ⟨0, by omega⟩, v ⟨1, by omega⟩) := by
      have hne : v ⟨0, by omega⟩ ≠ v ⟨1, by omega⟩ := hv.ne (by simp)
      rw [edgeWeight_mk ω.2.2 hne]
      exact hωW _ (Set.mem_univ _)
    have hle := graphWeight_le_maxSpanningTreeWeight_of_isAcyclic hG_conn hA_le hA_acyc hw_nn
    rw [maxTreeWeight_def]
    linarith
  have hae_nonneg : ∀ᵐ ω ∂P, 0 ≤ maxTreeWeight r ω := by
    have hae_edge : ∀ᵐ ω ∂P, ∀ e : EdgeIdx n, 0 ≤ ω.2.2 e := by
      rw [ae_all_iff]
      intro e
      have hpos_e : ∀ᵐ ω ∂P, 0 < ω.2.2 e := by
        rw [ae_iff]
        change P {ω : BRGGSample n | ω.2.2 e ∈ (Set.Ioi (0 : ℝ))ᶜ} = 0
        have mp := measurePreserving_prodAssoc_brggMeasure n p μX μW
        have hpre2 : (MeasurableEquiv.prodAssoc.symm :
            BRGGSample n ≃ᵐ ((Fin n → Point2) × (EdgeIdx n → Bool)) × (EdgeIdx n → ℝ)) ⁻¹'
            (Set.univ ×ˢ (Function.eval e ⁻¹' (Set.Ioi (0 : ℝ))ᶜ)) =
            {ω : BRGGSample n | ω.2.2 e ∈ (Set.Ioi (0 : ℝ))ᶜ} := by
          ext ω
          change ((ω.1, ω.2.1), ω.2.2) ∈ Set.univ ×ˢ (Function.eval e ⁻¹' (Set.Ioi (0 : ℝ))ᶜ) ↔
            ω.2.2 e ∈ (Set.Ioi (0 : ℝ))ᶜ
          simp only [Set.mem_prod, Set.mem_univ, true_and, Set.mem_preimage]
        have h0 : μW (Set.Ioi (0 : ℝ))ᶜ = 0 := ae_iff.mp haeW
        rw [← hpre2,
          mp.measure_preimage
            (MeasurableSet.univ.prod
              ((measurable_pi_apply e) measurableSet_Ioi.compl)).nullMeasurableSet,
          Measure.prod_prod, measure_univ, one_mul, brggWMeasure_def,
          (MeasureTheory.measurePreserving_eval (fun _ : EdgeIdx n ↦ μW) e).measure_preimage
            measurableSet_Ioi.compl.nullMeasurableSet, h0]
      exact hpos_e.mono fun _ h ↦ h.le
    exact hae_edge.mono fun ω hW ↦ maxTreeWeight_nonneg hW
  have hint_P : Integrable (maxTreeWeight r) P :=
    integrable_maxTreeWeight haeW (hregW.integrable_id haeW (by norm_num : (2 : ℝ) < 4))
  have hcE_le_int : c_E ≤ ∫ ω, maxTreeWeight r ω ∂P := by
    have hset_one : c_E = ∫ _ω in E, (1 : ℝ) ∂P := by
      rw [setIntegral_const, smul_eq_mul, mul_one, hP_E]
    have hmono : ∫ _ω in E, (1 : ℝ) ∂P ≤ ∫ ω in E, maxTreeWeight r ω ∂P :=
      setIntegral_mono_on (integrable_const (1 : ℝ)).integrableOn hint_P.integrableOn
        hEm hmax_ge_one
    have hle_univ : ∫ ω in E, maxTreeWeight r ω ∂P ≤ ∫ ω, maxTreeWeight r ω ∂P :=
      setIntegral_le_integral hint_P hae_nonneg
    linarith
  refine ⟨n, r, p, μX, μW, hn2, by norm_num, by norm_num, by norm_num, by norm_num,
    hM_nrp, hdens, hprobW, haeW, hregW, ?_⟩
  have hleft : γ₂ * (n : ℝ) * weightQuantile μW u ≤ c_E / 2 := by
    calc
      γ₂ * (n : ℝ) * weightQuantile μW u
        ≤ γ₂ * (n : ℝ) * δ := mul_le_mul_of_nonneg_left hwq_le (by positivity)
      _ ≤ γ₂ * (n : ℝ) * (c_E / (2 * γ₂ * (n : ℝ))) :=
          mul_le_mul_of_nonneg_left hδ_le_cE (by positivity)
      _ = c_E / 2 := by field_simp [hγ₂.ne', hn_pos.ne']
  linarith

end UniformOverLawsErratum

end Papers.arxiv_2608_08529

end
