module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: Roy
Cerqueti, Marco Ventura, "Manipulation testing based on Benford's Law for discrete scores",
arXiv:2607.13564 (v1), https://arxiv.org/abs/2607.13564. Original paper copyright (c) 2026
Roy Cerqueti, Marco Ventura, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical definitions,
theorems, and counterexamples formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2607_13564.AsymmetryTests
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Empirical Applications and Concrete 18-Point Instantiations

Formalization of Section 6 (`sec:applications`) of Cerqueti and Ventura, *"Manipulation testing
based on Benford's Law for discrete scores"* (`arXiv:2607.13564v1`), together with concrete
non-degenerate $18$-point symmetric and manipulated discrete score distributions instantiating
the full bandwidth-selection and asymmetry-testing framework:

- **Section 6.1 (`sec:case1`, Table 3) — Meyersson (2014) municipal elections**:
  `Papers.arxiv_2607_13564.meyerssonMadPlus`, `Papers.arxiv_2607_13564.meyerssonMadMinus`,
  `Papers.arxiv_2607_13564.meyersson_optimal_bandwidth_eq_four` ($n_\alpha^\star = 4$ at
  $\alpha = 0.006$), and `Papers.arxiv_2607_13564.meyersson_method2_asymmetric`
  ($\mathrm{MAD}^{(+)} = 0.0502 > \mathrm{MAD}^{(-)} = 0.0254 \ge 0.015$).
- **Section 6.2 (`sec:case2`, Table 4) — Londoño Vélez et al. (2020) SISBEN**:
  `Papers.arxiv_2607_13564.londonoMadPlus`, `Papers.arxiv_2607_13564.londonoMadMinus`,
  `Papers.arxiv_2607_13564.londono_optimal_bandwidth_eq_six` ($n_\alpha^\star = 6$ at
  $\alpha = 0.006$), and `Papers.arxiv_2607_13564.londono_method2_asymmetric`
  ($\mathrm{MAD}^{(-)} = 0.0257 > \mathrm{MAD}^{(+)} = 0.0154 \ge 0.015$).
- **Concrete $18$-point discrete models**:
  `Papers.arxiv_2607_13564.weightedPointDist`,
  `Papers.arxiv_2607_13564.symmetricBenfordEighteenDist` (symmetric around $C = 0$, $D = 0$,
  $\mathrm{MAD}^{(-)} = \mathrm{MAD}^{(+)} = 0$, `IsMethod2Symmetric` for all $\lambda > 0$),
  and `Papers.arxiv_2607_13564.manipulatedBenfordEighteenDist` (upper-tail manipulation yielding
  $\mathrm{MAD}^{(-)} = \frac{2 B_9}{9} < 0.012$, $\mathrm{MAD}^{(+)} = \frac{2(B_8 + B_9)}{9}
  \ge 0.015$, `IsLeftOnlySymmetric`, and `IsMethod2Asymmetric`).
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace Papers.arxiv_2607_13564

/-! ### Empirical Benchmark Tables (Section 6) -/

section EmpiricalTables

/-- Table `\ref{tab:BW1}` (Meyersson 2014): 10-iterate $\mathrm{MAD}^{(+)}$ sequence. -/
noncomputable def meyerssonMadPlus : ℕ → ℝ
  | 1 => 28 / 10000
  | 2 => 31 / 10000
  | 3 => 38 / 10000
  | 4 => 59 / 10000
  | 5 => 114 / 10000
  | 6 => 200 / 10000
  | 7 => 616 / 10000
  | 8 => 913 / 10000
  | 9 => 1338 / 10000
  | 10 => 1553 / 10000
  | _ => 1

/-- Table `\ref{tab:BW1}` (Meyersson 2014): 10-iterate $\mathrm{MAD}^{(-)}$ sequence. -/
noncomputable def meyerssonMadMinus : ℕ → ℝ
  | 1 => 2 / 10000
  | 2 => 4 / 10000
  | 3 => 12 / 10000
  | 4 => 23 / 10000
  | 5 => 31 / 10000
  | 6 => 41 / 10000
  | 7 => 125 / 10000
  | 8 => 220 / 10000
  | 9 => 330 / 10000
  | 10 => 643 / 10000
  | _ => 1

/-- Verification of Section 6.1 (Table `\ref{tab:BW1}`): under Nigrini's close-conformity
threshold $\alpha = 0.006$, the optimal bandwidth iteration is $n_\alpha^\star = 4$
($\mathrm{MAD}_4^{(+)} = 0.0059$, $\mathrm{MAD}_4^{(-)} = 0.0023$). -/
theorem meyersson_optimal_bandwidth_eq_four :
    optimalBandwidthIndex 10 meyerssonMadMinus meyerssonMadPlus (6 / 1000) = some 4 := by
  rw [optimalBandwidthIndex_eq_some_iff]
  refine ⟨by norm_num, by norm_num, by norm_num [meyerssonMadMinus],
    by norm_num [meyerssonMadPlus], fun m hm hm10 ↦ ?_⟩
  interval_cases m <;> norm_num [meyerssonMadMinus, meyerssonMadPlus]

/-- Verification of Section 6.1 Method 2 asymmetry ($\mathrm{MAD}^{(+)} = 0.0502 >
\mathrm{MAD}^{(-)} = 0.0254 \ge 0.015$), placing Meyersson (2014) in the two-sided
nonconformity regime of `method2_classification_cases`. -/
theorem meyersson_method2_asymmetric :
    IsMethod2Asymmetric (254 / 10000) (502 / 10000) (15 / 1000) ∧
      ¬ IsLeftOnlySymmetric (254 / 10000) (502 / 10000) (15 / 1000) ∧
      ¬ IsRightOnlySymmetric (254 / 10000) (502 / 10000) (15 / 1000) ∧
      ((15 : ℝ) / 1000 ≤ 254 / 10000 ∧ (15 : ℝ) / 1000 ≤ 502 / 10000) ∧
      (254 : ℝ) / 10000 < 502 / 10000 := by
  have hasym : IsMethod2Asymmetric (254 / 10000) (502 / 10000) (15 / 1000) := by
    rw [isMethod2Asymmetric_iff]
    norm_num
  have hnotL : ¬ IsLeftOnlySymmetric (254 / 10000) (502 / 10000) (15 / 1000) := by
    rw [isLeftOnlySymmetric_iff]
    norm_num
  have hnotR : ¬ IsRightOnlySymmetric (254 / 10000) (502 / 10000) (15 / 1000) := by
    rw [isRightOnlySymmetric_iff]
    norm_num
  have htwo : (15 : ℝ) / 1000 ≤ 254 / 10000 ∧ (15 : ℝ) / 1000 ≤ 502 / 10000 := by
    rcases method2_classification_cases hasym with hL | hR | htwo
    · exact absurd hL hnotL
    · exact absurd hR hnotR
    · exact htwo
  exact ⟨hasym, hnotL, hnotR, htwo, by norm_num⟩

/-- Table `\ref{tab:BW3}` (Londoño Vélez et al. 2020): 10-iterate $\mathrm{MAD}^{(+)}$ sequence. -/
noncomputable def londonoMadPlus : ℕ → ℝ
  | 1 => 1 / 10000
  | 2 => 2 / 10000
  | 3 => 4 / 10000
  | 4 => 9 / 10000
  | 5 => 5 / 10000
  | 6 => 16 / 10000
  | 7 => 68 / 10000
  | 8 => 67 / 10000
  | 9 => 92 / 10000
  | 10 => 325 / 10000
  | _ => 1

/-- Table `\ref{tab:BW3}` (Londoño Vélez et al. 2020): 10-iterate $\mathrm{MAD}^{(-)}$ sequence. -/
noncomputable def londonoMadMinus : ℕ → ℝ
  | 1 => 3 / 10000
  | 2 => 11 / 10000
  | 3 => 37 / 10000
  | 4 => 14 / 10000
  | 5 => 58 / 10000
  | 6 => 34 / 10000
  | 7 => 53 / 10000
  | 8 => 145 / 10000
  | 9 => 456 / 10000
  | 10 => 731 / 10000
  | _ => 1

/-- Verification of Section 6.2 (Table `\ref{tab:BW3}`): under Nigrini's close-conformity
threshold $\alpha = 0.006$, the optimal bandwidth iteration is $n_\alpha^\star = 6$
($\mathrm{MAD}_6^{(+)} = 0.0016$, $\mathrm{MAD}_6^{(-)} = 0.0034$). -/
theorem londono_optimal_bandwidth_eq_six :
    optimalBandwidthIndex 10 londonoMadMinus londonoMadPlus (6 / 1000) = some 6 := by
  rw [optimalBandwidthIndex_eq_some_iff]
  refine ⟨by norm_num, by norm_num, by norm_num [londonoMadMinus],
    by norm_num [londonoMadPlus], fun m hm hm10 ↦ ?_⟩
  interval_cases m <;> norm_num [londonoMadMinus, londonoMadPlus]

/-- Verification of Section 6.2 Method 2 asymmetry ($\mathrm{MAD}^{(-)} = 0.0257 >
\mathrm{MAD}^{(+)} = 0.0154 \ge 0.015$), placing Londoño Vélez et al. (2020) in the two-sided
nonconformity regime of `method2_classification_cases`. -/
theorem londono_method2_asymmetric :
    IsMethod2Asymmetric (257 / 10000) (154 / 10000) (15 / 1000) ∧
      ¬ IsLeftOnlySymmetric (257 / 10000) (154 / 10000) (15 / 1000) ∧
      ¬ IsRightOnlySymmetric (257 / 10000) (154 / 10000) (15 / 1000) ∧
      ((15 : ℝ) / 1000 ≤ 257 / 10000 ∧ (15 : ℝ) / 1000 ≤ 154 / 10000) ∧
      (154 : ℝ) / 10000 < 257 / 10000 := by
  have hasym : IsMethod2Asymmetric (257 / 10000) (154 / 10000) (15 / 1000) := by
    rw [isMethod2Asymmetric_iff]
    norm_num
  have hnotL : ¬ IsLeftOnlySymmetric (257 / 10000) (154 / 10000) (15 / 1000) := by
    rw [isLeftOnlySymmetric_iff]
    norm_num
  have hnotR : ¬ IsRightOnlySymmetric (257 / 10000) (154 / 10000) (15 / 1000) := by
    rw [isRightOnlySymmetric_iff]
    norm_num
  have htwo : (15 : ℝ) / 1000 ≤ 257 / 10000 ∧ (15 : ℝ) / 1000 ≤ 154 / 10000 := by
    rcases method2_classification_cases hasym with hL | hR | htwo
    · exact absurd hL hnotL
    · exact absurd hR hnotR
    · exact htwo
  exact ⟨hasym, hnotL, hnotR, htwo, by norm_num⟩

theorem meyerssonMadMinus_4 : meyerssonMadMinus 4 = 23 / 10000 := rfl

theorem meyerssonMadPlus_4 : meyerssonMadPlus 4 = 59 / 10000 := rfl

theorem meyerssonMadPlus_5 : meyerssonMadPlus 5 = 114 / 10000 := rfl

theorem meyerssonMadPlus_6 : meyerssonMadPlus 6 = 200 / 10000 := rfl

theorem meyerssonMadPlus_7 : meyerssonMadPlus 7 = 616 / 10000 := rfl

theorem meyerssonMadPlus_8 : meyerssonMadPlus 8 = 913 / 10000 := rfl

theorem meyerssonMadPlus_9 : meyerssonMadPlus 9 = 1338 / 10000 := rfl

theorem londonoMadMinus_6 : londonoMadMinus 6 = 34 / 10000 := rfl

theorem londonoMadPlus_6 : londonoMadPlus 6 = 16 / 10000 := rfl

theorem londonoMadPlus_7 : londonoMadPlus 7 = 68 / 10000 := rfl

theorem londonoMadPlus_8 : londonoMadPlus 8 = 67 / 10000 := rfl

theorem londonoMadPlus_9 : londonoMadPlus 9 = 92 / 10000 := rfl

end EmpiricalTables

/-! ### Finite-Support Point-Mass Builder and Concrete 18-Point Instantiations -/

section ConcreteModels

/-- Finite image support of a point family `pts : ι → ℝ`. -/
noncomputable def pointSupport {ι : Type*} [Fintype ι] (pts : ι → ℝ) : Finset ℝ := by
  classical
  exact Finset.univ.image pts

/-- Total point mass assigned to `x : ℝ` by weights `w` along `pts`. -/
noncomputable def pointMass {ι : Type*} [Fintype ι] (pts : ι → ℝ) (w : ι → ℝ)
    (x : ℝ) : ℝ :=
  ∑ i : ι, @ite ℝ (pts i = x) (Classical.propDecidable _) (w i) 0

/-- Summation over `pointSupport pts` reduces to summation over `ι` when `pts` is injective. -/
theorem sum_pointSupport {ι : Type*} [Fintype ι] (pts : ι → ℝ)
    (hinj : Function.Injective pts) (f : ℝ → ℝ) :
    ∑ x ∈ pointSupport pts, f x = ∑ i : ι, f (pts i) := by
  classical
  change ∑ x ∈ Finset.univ.image pts, f x = ∑ i : ι, f (pts i)
  exact Finset.sum_image fun i _ j _ hij ↦ hinj hij

/-- Every value `pts i` lies in `pointSupport pts`. -/
theorem mem_pointSupport_of_mem {ι : Type*} [Fintype ι] (pts : ι → ℝ) (i : ι) :
    pts i ∈ pointSupport pts := by
  classical
  change pts i ∈ Finset.univ.image pts
  exact Finset.mem_image_of_mem pts (Finset.mem_univ i)

/-- Membership characterization for `pointSupport`. -/
@[simp, grind =]
theorem mem_pointSupport_iff {ι : Type*} [Fintype ι] (pts : ι → ℝ) (x : ℝ) :
    x ∈ pointSupport pts ↔ ∃ i : ι, pts i = x := by
  classical
  change x ∈ Finset.univ.image pts ↔ _
  simp

/-- Pointwise evaluation of `pointMass` at `pts i` under injectivity. -/
theorem pointMass_apply {ι : Type*} [Fintype ι] (pts : ι → ℝ)
    (hinj : Function.Injective pts) (w : ι → ℝ) (i : ι) :
    pointMass pts w (pts i) = w i := by
  rw [pointMass, Finset.sum_eq_single i]
  · split_ifs with h
    · rfl
    · exact absurd rfl h
  · intro j _ hij
    split_ifs with h
    · exact absurd (hinj h) hij
    · rfl
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Vanishing of `pointMass` outside the range of `pts`. -/
theorem pointMass_of_not_mem {ι : Type*} [Fintype ι] (pts : ι → ℝ) (w : ι → ℝ)
    {x : ℝ} (hx : ∀ i : ι, pts i ≠ x) :
    pointMass pts w x = 0 := by
  rw [pointMass]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  split_ifs with h
  · exact absurd h (hx i)
  · rfl

/-- Nonnegativity of `pointMass` for nonnegative weights. -/
theorem pointMass_nonneg {ι : Type*} [Fintype ι] (pts : ι → ℝ) (w : ι → ℝ)
    (hw_nn : ∀ i, 0 ≤ w i) (x : ℝ) :
    0 ≤ pointMass pts w x := by
  rw [pointMass]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  split_ifs
  · exact hw_nn i
  · exact le_rfl

/-- General finite point-mass distribution builder on an injective finite family `pts : ι → ℝ`
with nonnegative weights summing to $1$. -/
noncomputable def weightedPointDist {ι : Type*} [Fintype ι] (pts : ι → ℝ)
    (hinj : Function.Injective pts) (w : ι → ℝ) (hw_nn : ∀ i, 0 ≤ w i)
    (hw_sum : ∑ i, w i = 1) : DiscreteScoreDist where
  support := pointSupport pts
  pmf := pointMass pts w
  nonneg := pointMass_nonneg pts w hw_nn
  sum_eq_one := by
    rw [sum_pointSupport pts hinj, ← hw_sum]
    refine Finset.sum_congr rfl fun i _ ↦ pointMass_apply pts hinj w i
  eq_zero_of_notMem x hx :=
    pointMass_of_not_mem pts w fun i hix ↦ hx (hix ▸ mem_pointSupport_of_mem pts i)

/-- Pointwise mass formula for `weightedPointDist`. -/
theorem weightedPointDist_pmf_apply {ι : Type*} [Fintype ι] (pts : ι → ℝ)
    (hinj : Function.Injective pts) (w : ι → ℝ) (hw_nn : ∀ i, 0 ≤ w i)
    (hw_sum : ∑ i, w i = 1) (i : ι) :
    (weightedPointDist pts hinj w hw_nn hw_sum).pmf (pts i) = w i :=
  pointMass_apply pts hinj w i

/-- Vanishing of `weightedPointDist` outside the range of `pts`. -/
theorem weightedPointDist_pmf_of_not_mem_range {ι : Type*} [Fintype ι] (pts : ι → ℝ)
    (hinj : Function.Injective pts) (w : ι → ℝ) (hw_nn : ∀ i, 0 ≤ w i)
    (hw_sum : ∑ i, w i = 1) {x : ℝ} (hx : ∀ i, pts i ≠ x) :
    (weightedPointDist pts hinj w hw_nn hw_sum).pmf x = 0 :=
  pointMass_of_not_mem pts w hx

/-- Half-open interval probability formula for `weightedPointDist`. -/
theorem weightedPointDist_intervalProb {ι : Type*} [Fintype ι] (pts : ι → ℝ)
    (hinj : Function.Injective pts) (w : ι → ℝ) (hw_nn : ∀ i, 0 ≤ w i)
    (hw_sum : ∑ i, w i = 1) (a b : ℝ) :
    (weightedPointDist pts hinj w hw_nn hw_sum).intervalProb a b =
      ∑ i : ι, if a ≤ pts i ∧ pts i < b then w i else 0 := by
  rw [DiscreteScoreDist.intervalProb_apply]
  change ∑ x ∈ pointSupport pts, (if a ≤ x ∧ x < b then pointMass pts w x else 0) = _
  rw [sum_pointSupport pts hinj]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [pointMass_apply pts hinj w i]

private lemma rightGridPoint_val_eq (C : ℝ) (x : Fin 8 → ℝ) (U : ℝ) (k : Fin 10) :
    rightGridPoint C x U k =
      if h0 : k.1 = 0 then C
      else if h9 : k.1 = 9 then U
      else x ⟨k.1 - 1, by omega⟩ := by
  rcases k with ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k, hk⟩
  · simp
  · simpa using rightGridPoint_mid C x U 0
  · simpa using rightGridPoint_mid C x U 1
  · simpa using rightGridPoint_mid C x U 2
  · simpa using rightGridPoint_mid C x U 3
  · simpa using rightGridPoint_mid C x U 4
  · simpa using rightGridPoint_mid C x U 5
  · simpa using rightGridPoint_mid C x U 6
  · simpa using rightGridPoint_mid C x U 7
  · simp
  · omega

private lemma leftGridPoint_val_eq (L : ℝ) (x : Fin 8 → ℝ) (C : ℝ) (k : Fin 10) :
    leftGridPoint L x C k =
      if h0 : k.1 = 0 then C
      else if h9 : k.1 = 9 then L
      else x ⟨k.1 - 1, by omega⟩ := by
  rcases k with ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k, hk⟩
  · simp
  · simpa using leftGridPoint_mid L x C 0
  · simpa using leftGridPoint_mid L x C 1
  · simpa using leftGridPoint_mid L x C 2
  · simpa using leftGridPoint_mid L x C 3
  · simpa using leftGridPoint_mid L x C 4
  · simpa using leftGridPoint_mid L x C 5
  · simpa using leftGridPoint_mid L x C 6
  · simpa using leftGridPoint_mid L x C 7
  · simp
  · omega

private lemma sum_fin9_ite_eq_singleton (w : Fin 9 → ℝ) (P : Fin 9 → Prop)
    [DecidablePred P] (j : Fin 9) (hP : ∀ i : Fin 9, P i ↔ i = j) :
    (∑ i : Fin 9, if P i then w i else 0) = w j := by
  have hterm : ∀ i : Fin 9, (if P i then w i else 0) = if i = j then w j else 0 :=
    fun i ↦ by
      by_cases hij : i = j
      · subst hij
        simp [(hP i).mpr rfl]
      · have hn : ¬ P i := fun h ↦ hij ((hP i).mp h)
        simp [hij, hn]
  simp [hterm]

/-- Support points $\{\pm 1, \dots, \pm 9\}$ for the concrete $18$-point symmetric distribution. -/
noncomputable def symmEighteenPts : Fin 9 ⊕ Fin 9 → ℝ
  | Sum.inl j => -((j.1 : ℝ) + 1)
  | Sum.inr j => (j.1 : ℝ) + 1

/-- Injectivity of `symmEighteenPts`. -/
theorem symmEighteenPts_injective : Function.Injective symmEighteenPts := by
  intro a b hab
  rcases a with a | a <;> rcases b with b | b <;> simp only [symmEighteenPts] at hab
  · have h1 : (a.1 : ℝ) = (b.1 : ℝ) := by linarith
    exact congrArg Sum.inl (Fin.ext (Nat.cast_injective h1))
  · have hpos1 : (0 : ℝ) < (a.1 : ℝ) + 1 := by positivity
    have hpos2 : (0 : ℝ) < (b.1 : ℝ) + 1 := by positivity
    linarith
  · have hpos1 : (0 : ℝ) < (a.1 : ℝ) + 1 := by positivity
    have hpos2 : (0 : ℝ) < (b.1 : ℝ) + 1 := by positivity
    linarith
  · have h1 : (a.1 : ℝ) = (b.1 : ℝ) := by linarith
    exact congrArg Sum.inr (Fin.ext (Nat.cast_injective h1))

/-- Symmetric half-Benford probability weights $B_{j+1} / 2$ on `Fin 9 ⊕ Fin 9`. -/
noncomputable def halfBenfordEighteenWeights : Fin 9 ⊕ Fin 9 → ℝ
  | Sum.inl j => benfordFirstDigit j / 2
  | Sum.inr j => benfordFirstDigit j / 2

/-- Nonnegativity of `halfBenfordEighteenWeights`. -/
theorem halfBenfordEighteenWeights_nonneg (i : Fin 9 ⊕ Fin 9) :
    0 ≤ halfBenfordEighteenWeights i := by
  rcases i with j | j <;> exact div_nonneg (benfordFirstDigit_pos j).le (by norm_num)

/-- Unit sum of `halfBenfordEighteenWeights`. -/
theorem sum_halfBenfordEighteenWeights : ∑ i, halfBenfordEighteenWeights i = 1 := by
  rw [Fintype.sum_sum_type]
  simp_rw [halfBenfordEighteenWeights, ← Finset.sum_div, sum_benfordFirstDigit]
  norm_num

/-- Concrete non-degenerate $18$-point symmetric discrete score distribution supported on
$\{\pm 1, \dots, \pm 9\}$ around cutoff $C = 0$, with half-Benford masses $B_j / 2$. -/
noncomputable def symmetricBenfordEighteenDist : DiscreteScoreDist :=
  weightedPointDist symmEighteenPts symmEighteenPts_injective halfBenfordEighteenWeights
    halfBenfordEighteenWeights_nonneg sum_halfBenfordEighteenWeights

/-- Proof that `symmetricBenfordEighteenDist` is symmetric around $C = 0$. -/
theorem isSymmetricAt_zero_symmetricBenfordEighteenDist :
    symmetricBenfordEighteenDist.IsSymmetricAt 0 := by
  rw [DiscreteScoreDist.isSymmetricAt_iff]
  intro x
  rw [two_mul, add_zero, zero_sub]
  by_cases hx : ∃ i, symmEighteenPts i = x
  · obtain ⟨i, rfl⟩ := hx
    rcases i with j | j
    · have hneg : -symmEighteenPts (Sum.inl j) = symmEighteenPts (Sum.inr j) := by
        simp [symmEighteenPts]
      rw [hneg, symmetricBenfordEighteenDist, weightedPointDist_pmf_apply,
        weightedPointDist_pmf_apply]
      rfl
    · have hneg : -symmEighteenPts (Sum.inr j) = symmEighteenPts (Sum.inl j) := by
        simp [symmEighteenPts]
      rw [hneg, symmetricBenfordEighteenDist, weightedPointDist_pmf_apply,
        weightedPointDist_pmf_apply]
      rfl
  · have hnx : ∀ i, symmEighteenPts i ≠ x := fun i hi ↦ hx ⟨i, hi⟩
    have hnneg : ∀ i, symmEighteenPts i ≠ -x := fun i hi ↦ by
      rcases i with j | j
      · exact hx ⟨Sum.inr j, by simp [symmEighteenPts] at hi ⊢; linarith⟩
      · exact hx ⟨Sum.inl j, by simp [symmEighteenPts] at hi ⊢; linarith⟩
    rw [symmetricBenfordEighteenDist,
      weightedPointDist_pmf_of_not_mem_range _ _ _ _ _ hnneg,
      weightedPointDist_pmf_of_not_mem_range _ _ _ _ _ hnx]

/-- Right-side thresholds $3/2, 5/2, \dots, 19/2$ separating $\{\pm 1, \dots, \pm 9\}$ at
$C = 0$. -/
noncomputable def symmRightThresholds (k : Fin 9) : ℝ :=
  (k.1 : ℝ) + 3 / 2

theorem symmEighteenPts_inl (j : Fin 9) :
    symmEighteenPts (Sum.inl j) = -((j.1 : ℝ) + 1) := rfl

theorem symmEighteenPts_inr (j : Fin 9) :
    symmEighteenPts (Sum.inr j) = (j.1 : ℝ) + 1 := rfl

theorem halfBenfordEighteenWeights_inl (j : Fin 9) :
    halfBenfordEighteenWeights (Sum.inl j) = benfordFirstDigit j / 2 := rfl

theorem halfBenfordEighteenWeights_inr (j : Fin 9) :
    halfBenfordEighteenWeights (Sum.inr j) = benfordFirstDigit j / 2 := rfl

theorem symmetricBenfordEighteenDist_intervalProb (a b : ℝ) :
    symmetricBenfordEighteenDist.intervalProb a b =
      ∑ i : Fin 9 ⊕ Fin 9,
        if a ≤ symmEighteenPts i ∧ symmEighteenPts i < b then
          halfBenfordEighteenWeights i else 0 :=
  weightedPointDist_intervalProb _ _ _ _ _ a b

theorem symmRightThresholds_apply (k : Fin 9) :
    symmRightThresholds k = (k.1 : ℝ) + 3 / 2 := rfl

private lemma symm_rightGridPoint_eq (k : Fin 10) :
    rightGridPoint 0 (Fin.init symmRightThresholds) (symmRightThresholds 8) k =
      if k.1 = 0 then 0 else (k.1 : ℝ) + 1 / 2 := by
  fin_cases k <;>
    simp only [rightGridPoint_val_eq, Fin.init_def, symmRightThresholds, Fin.val_castSucc,
      Nat.reduceAdd, Nat.reduceSub, ↓reduceDIte, Nat.one_ne_zero, Nat.reduceEqDiff,
      ↓reduceIte] <;>
    norm_num

private lemma symmRightThresholds_rightBenford :
    IsRightBenfordThresholds symmetricBenfordEighteenDist 0 (symmRightThresholds 8)
      (Fin.init symmRightThresholds) := by
  rw [isRightBenfordThresholds_iff]
  refine ⟨strictMono_rightGridPoint_iff.mpr ⟨?_, ?_, ?_⟩, fun j ↦ ?_⟩
  · simp only [Fin.init_def, symmRightThresholds]
    norm_num
  · intro a b hab
    simp only [Fin.init_def, Fin.val_castSucc, symmRightThresholds]
    exact add_lt_add_left (Nat.cast_lt.mpr hab) (3 / 2)
  · simp only [Fin.init_def, symmRightThresholds]
    norm_num
  · rw [symmetricBenfordEighteenDist, weightedPointDist_intervalProb,
      weightedPointDist_intervalProb]
    have hwin :
        (∑ i : Fin 9 ⊕ Fin 9,
          if (0 : ℝ) ≤ symmEighteenPts i ∧ symmEighteenPts i < symmRightThresholds 8 then
            halfBenfordEighteenWeights i else 0) = 1 / 2 := by
      rw [Fintype.sum_sum_type]
      have hL :
          (∑ i : Fin 9,
            if (0 : ℝ) ≤ symmEighteenPts (Sum.inl i) ∧
                symmEighteenPts (Sum.inl i) < symmRightThresholds 8 then
              halfBenfordEighteenWeights (Sum.inl i) else 0) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hlt : symmEighteenPts (Sum.inl i) < 0 := by
          simp [symmEighteenPts]
          linarith
        simp [not_le.mpr hlt]
      have hR :
          (∑ i : Fin 9,
            if (0 : ℝ) ≤ symmEighteenPts (Sum.inr i) ∧
                symmEighteenPts (Sum.inr i) < symmRightThresholds 8 then
              halfBenfordEighteenWeights (Sum.inr i) else 0) = 1 / 2 := by
        have hterm : ∀ i : Fin 9,
            (if (0 : ℝ) ≤ symmEighteenPts (Sum.inr i) ∧
                symmEighteenPts (Sum.inr i) < symmRightThresholds 8 then
              halfBenfordEighteenWeights (Sum.inr i) else 0) =
              benfordFirstDigit i / 2 := fun i ↦ by
          have hi1 : (0 : ℝ) ≤ symmEighteenPts (Sum.inr i) := by
            simp [symmEighteenPts]
            linarith
          have hi2 : symmEighteenPts (Sum.inr i) < symmRightThresholds 8 := by
            have hi_le : (i.1 : ℝ) ≤ 8 := Nat.cast_le.mpr (Fin.is_le i)
            have hval : symmRightThresholds 8 = 19 / 2 := by
              simp [symmRightThresholds]
              norm_num
            rw [hval]
            simp only [symmEighteenPts]
            linarith
          simp [hi1, hi2, halfBenfordEighteenWeights]
        simp_rw [hterm, ← Finset.sum_div, sum_benfordFirstDigit]
      rw [hL, hR, zero_add]
    have hbin :
        (∑ i : Fin 9 ⊕ Fin 9,
          if rightGridPoint 0 (Fin.init symmRightThresholds) (symmRightThresholds 8) j.castSucc ≤
              symmEighteenPts i ∧
            symmEighteenPts i <
              rightGridPoint 0 (Fin.init symmRightThresholds) (symmRightThresholds 8) j.succ then
            halfBenfordEighteenWeights i else 0) = benfordFirstDigit j / 2 := by
      simp_rw [symm_rightGridPoint_eq, Fintype.sum_sum_type]
      have hL :
          (∑ i : Fin 9,
            if (if (j.castSucc : Fin 10).1 = 0 then (0 : ℝ)
                  else ((j.castSucc : Fin 10).1 : ℝ) + 1 / 2) ≤
                symmEighteenPts (Sum.inl i) ∧
              symmEighteenPts (Sum.inl i) <
                (if (j.succ : Fin 10).1 = 0 then (0 : ℝ)
                  else ((j.succ : Fin 10).1 : ℝ) + 1 / 2) then
              halfBenfordEighteenWeights (Sum.inl i) else 0) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hneg : symmEighteenPts (Sum.inl i) < 0 := by
          simp [symmEighteenPts]
          linarith
        have hlo : (0 : ℝ) ≤
            if (j.castSucc : Fin 10).1 = 0 then 0 else ((j.castSucc : Fin 10).1 : ℝ) + 1 / 2 := by
          split_ifs <;> positivity
        have hnot : ¬ (if (j.castSucc : Fin 10).1 = 0 then (0 : ℝ)
            else ((j.castSucc : Fin 10).1 : ℝ) + 1 / 2) ≤ symmEighteenPts (Sum.inl i) :=
          not_le.mpr (hneg.trans_le hlo)
        exact ite_eq_right_iff.mpr fun h ↦ absurd h.1 hnot
      have hR :
          (∑ i : Fin 9,
            if (if (j.castSucc : Fin 10).1 = 0 then (0 : ℝ)
                  else ((j.castSucc : Fin 10).1 : ℝ) + 1 / 2) ≤
                symmEighteenPts (Sum.inr i) ∧
              symmEighteenPts (Sum.inr i) <
                (if (j.succ : Fin 10).1 = 0 then (0 : ℝ)
                  else ((j.succ : Fin 10).1 : ℝ) + 1 / 2) then
              halfBenfordEighteenWeights (Sum.inr i) else 0) = benfordFirstDigit j / 2 := by
        have hP : ∀ i : Fin 9,
            ((if (j.castSucc : Fin 10).1 = 0 then (0 : ℝ)
                else ((j.castSucc : Fin 10).1 : ℝ) + 1 / 2) ≤
              symmEighteenPts (Sum.inr i) ∧
              symmEighteenPts (Sum.inr i) <
                (if (j.succ : Fin 10).1 = 0 then (0 : ℝ)
                  else ((j.succ : Fin 10).1 : ℝ) + 1 / 2)) ↔ i = j := fun i ↦ by
          have hcast_eq :
              (if (j.castSucc : Fin 10).1 = 0 then (0 : ℝ)
                else ((j.castSucc : Fin 10).1 : ℝ) + 1 / 2) =
                if j.1 = 0 then 0 else (j.1 : ℝ) + 1 / 2 := rfl
          have hsucc_pos : (j.succ : Fin 10).1 ≠ 0 := by simp
          have hsucc_eq :
              (if (j.succ : Fin 10).1 = 0 then (0 : ℝ)
                else ((j.succ : Fin 10).1 : ℝ) + 1 / 2) = (j.1 : ℝ) + 3 / 2 := by
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hsucc_pos)]
            simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]
            ring
          rw [hcast_eq, hsucc_eq]
          simp only [symmEighteenPts]
          by_cases hj0 : j.1 = 0
          · simp only [hj0, ↓reduceIte]
            constructor
            · rintro ⟨_, hi2⟩
              have hi_lt : (i.1 : ℝ) < 1 / 2 := by linarith
              have hi_nat : i.1 = 0 := by
                by_contra hne
                have h1 : (1 : ℝ) ≤ (i.1 : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hne)
                linarith
              exact Fin.ext (hi_nat.trans hj0.symm)
            · rintro rfl
              simp only [hj0, CharP.cast_eq_zero]
              norm_num
          · simp only [hj0, ↓reduceIte]
            constructor
            · rintro ⟨hi1, hi2⟩
              have hle1 : j.1 ≤ i.1 := by
                by_contra hlt
                have h1 : (i.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by
                  exact_mod_cast (by omega : i.1 + 1 ≤ j.1)
                linarith
              have hle2 : i.1 ≤ j.1 := by
                by_contra hlt
                have h1 : (j.1 : ℝ) + 1 ≤ (i.1 : ℝ) := by
                  exact_mod_cast (by omega : j.1 + 1 ≤ i.1)
                linarith
              exact Fin.ext (le_antisymm hle2 hle1)
            · rintro rfl
              constructor <;> linarith
        simpa [halfBenfordEighteenWeights] using
          sum_fin9_ite_eq_singleton (fun i ↦ halfBenfordEighteenWeights (Sum.inr i)) _ j hP
      rw [hL, hR, zero_add]
    rw [hwin, hbin]
    ring

private lemma symmRightThresholds_intervalProb_pos :
    0 < symmetricBenfordEighteenDist.intervalProb 0 (symmRightThresholds 8) := by
  rw [symmetricBenfordEighteenDist, weightedPointDist_intervalProb]
  have hterm0 :
      (if (0 : ℝ) ≤ symmEighteenPts (Sum.inr 0) ∧
          symmEighteenPts (Sum.inr 0) < symmRightThresholds 8 then
        halfBenfordEighteenWeights (Sum.inr 0) else 0) ≤
        ∑ i : Fin 9 ⊕ Fin 9,
          if (0 : ℝ) ≤ symmEighteenPts i ∧ symmEighteenPts i < symmRightThresholds 8 then
            halfBenfordEighteenWeights i else 0 := by
    refine Finset.single_le_sum
      (f := fun i : Fin 9 ⊕ Fin 9 ↦
        if (0 : ℝ) ≤ symmEighteenPts i ∧ symmEighteenPts i < symmRightThresholds 8 then
          halfBenfordEighteenWeights i else 0)
      (fun i _ ↦ ?_) (Finset.mem_univ (Sum.inr (0 : Fin 9)))
    split_ifs
    · exact halfBenfordEighteenWeights_nonneg i
    · exact le_rfl
  have hi1 : (0 : ℝ) ≤ symmEighteenPts (Sum.inr 0) := by
    simp [symmEighteenPts]
  have hi2 : symmEighteenPts (Sum.inr 0) < symmRightThresholds 8 := by
    have hval : symmRightThresholds 8 = 19 / 2 := by
      simp [symmRightThresholds]
      norm_num
    rw [hval]
    simp only [symmEighteenPts]
    norm_num
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hi1, hi2⟩ h)] at hterm0
  have hbp : (0 : ℝ) < halfBenfordEighteenWeights (Sum.inr 0) :=
    div_pos (benfordFirstDigit_pos 0) (by norm_num)
  exact hbp.trans_le hterm0

private lemma symmRightThresholds_noatom (k : Fin 10) :
    symmetricBenfordEighteenDist.pmf
      (rightGridPoint 0 (Fin.init symmRightThresholds) (symmRightThresholds 8) k) = 0 := by
  rw [symmetricBenfordEighteenDist]
  refine weightedPointDist_pmf_of_not_mem_range _ _ _ _ _ fun i hi ↦ ?_
  rw [symm_rightGridPoint_eq] at hi
  split_ifs at hi with hk0
  · rcases i with j | j <;> simp only [symmEighteenPts] at hi
    · have hj : (0 : ℝ) ≤ (j.1 : ℝ) := Nat.cast_nonneg _
      linarith
    · have hj : (0 : ℝ) ≤ (j.1 : ℝ) := Nat.cast_nonneg _
      linarith
  · rcases i with j | j <;> simp only [symmEighteenPts] at hi
    · have h0 : (0 : ℝ) ≤ (k.1 : ℝ) := Nat.cast_nonneg _
      have h1 : (0 : ℝ) ≤ (j.1 : ℝ) := Nat.cast_nonneg _
      linarith
    · have h2 : ((2 * k.1 : ℕ) : ℝ) = ((2 * j.1 + 1 : ℕ) : ℝ) := by
        push_cast
        linarith
      have hnat : 2 * k.1 = 2 * j.1 + 1 := Nat.cast_injective h2
      omega

/-- Joint non-vacuity and full diagnostic theorem on `symmetricBenfordEighteenDist` at cutoff
$C = 0$: Method 1 distance is $0$, both Method 2 reflected distributions equal
`benfordFirstDigit` with $\mathrm{MAD}^{(-)} = \mathrm{MAD}^{(+)} = 0$, and global Method 2
symmetry holds at every threshold $\lambda > 0$. -/
theorem symmetricBenfordEighteenDist_full_diagnostic :
    let xPlus : Fin 9 → ℝ := symmRightThresholds
    let xMinus : Fin 9 → ℝ := reflectLeftThresh 0 xPlus
    let Γ : ℝ := bandwidthScale 0 (xMinus 8) (xPlus 8)
    IsThresholdSymmetric 0 xMinus xPlus ∧
      thresholdDist (normLeftThresh 0 xMinus Γ) (normRightThresh 0 xPlus Γ) = 0 ∧
      method2MadPlus symmetricBenfordEighteenDist 0 xMinus = 0 ∧
      method2MadMinus symmetricBenfordEighteenDist 0 xPlus = 0 ∧
      ∀ lam : ℝ, 0 < lam →
        IsMethod2Symmetric
          (method2MadMinus symmetricBenfordEighteenDist 0 xPlus)
          (method2MadPlus symmetricBenfordEighteenDist 0 xMinus) lam := by
  obtain ⟨h1, h2, _, _, h5, h6, h7⟩ :=
    method1_and_method2_of_symmetric isSymmetricAt_zero_symmetricBenfordEighteenDist
      symmRightThresholds_rightBenford symmRightThresholds_intervalProb_pos
      symmRightThresholds_noatom
  exact ⟨h1, h2, h5, h6, h7⟩

/-- Concrete $N = 1$ `BenfordBandwidthHierarchy` witness on `symmetricBenfordEighteenDist` around
$C = 0$ with initial window $[-(19/2), 19/2)$. -/
noncomputable def symmHierarchy1 :
    BenfordBandwidthHierarchy symmetricBenfordEighteenDist 0 (-(19 / 2)) (19 / 2) 1 where
  leftThresh := fun _ ↦ Fin.init (reflectLeftThresh 0 symmRightThresholds)
  rightThresh := fun _ ↦ Fin.init symmRightThresholds
  left_zero := fun _ ↦ by
    have hrefl :
        IsLeftBenfordThresholds symmetricBenfordEighteenDist (2 * 0 - symmRightThresholds 8) 0
          (fun i ↦ 2 * 0 - Fin.init symmRightThresholds i) :=
      isLeftBenfordThresholds_reflect_of_isRight isSymmetricAt_zero_symmetricBenfordEighteenDist
        symmRightThresholds_noatom symmRightThresholds_rightBenford
    have hwin : (2 : ℝ) * 0 - symmRightThresholds 8 = -(19 / 2) := by
      rw [symmRightThresholds_apply]
      norm_num
    have hinit :
        (fun i : Fin 8 ↦ (2 : ℝ) * 0 - Fin.init symmRightThresholds i) =
          Fin.init (reflectLeftThresh 0 symmRightThresholds) := by
      ext i
      simp [Fin.init_def, reflectLeftThresh_apply]
    rw [hwin, hinit] at hrefl
    exact hrefl
  right_zero := fun _ ↦ by
    have hwin : symmRightThresholds 8 = 19 / 2 := by
      rw [symmRightThresholds_apply]
      norm_num
    simpa [hwin] using symmRightThresholds_rightBenford
  left_succ := fun _ hk ↦ by omega
  right_succ := fun _ hk ↦ by omega

/-- Optimal bandwidth index theorem instantiated on `symmHierarchy1`: for every $\alpha > 0$,
`optimalBandwidthIndex 1 symmHierarchy1.stepMadMinus symmHierarchy1.stepMadPlus α = some 1`. -/
theorem symmHierarchy1_optimal_bandwidth {α : ℝ} (hα : 0 < α) :
    optimalBandwidthIndex 1 symmHierarchy1.stepMadMinus symmHierarchy1.stepMadPlus α = some 1 := by
  have hR : 0 < symmetricBenfordEighteenDist.intervalProb 0 (19 / 2) := by
    have hwin : symmRightThresholds 8 = 19 / 2 := by
      rw [symmRightThresholds_apply]
      norm_num
    exact hwin ▸ symmRightThresholds_intervalProb_pos
  have hL : 0 < symmetricBenfordEighteenDist.intervalProb (-(19 / 2)) 0 := by
    have hno9 : symmetricBenfordEighteenDist.pmf (19 / 2) = 0 := by
      have h9 := symmRightThresholds_noatom 9
      simp only [rightGridPoint_last, symmRightThresholds_apply] at h9
      convert h9 using 2
      norm_num
    have hrefl := symmetricBenfordEighteenDist.intervalProb_reflect
      isSymmetricAt_zero_symmetricBenfordEighteenDist
      (by norm_num : (0 : ℝ) ≤ 19 / 2)
      (by simpa using symmRightThresholds_noatom 0)
      hno9
    rw [show (2 : ℝ) * 0 - 19 / 2 = -(19 / 2) by ring,
      show (2 : ℝ) * 0 - 0 = 0 by ring] at hrefl
    exact hrefl ▸ hR
  exact (optimalBandwidthIndex_eq_of_hierarchy symmHierarchy1 Nat.one_pos hL hR hα).2

/-- Concrete non-vacuity and strict dominance witness for `shifted_cutoff_left_dominance_discrete`
on `symmetricBenfordEighteenDist` at cutoff $C = 0$, shift $\beta = 3$, and $S = \{1, 2\}$. -/
theorem shifted_cutoff_left_dominance_discrete_witness :
    let S : Finset ℝ := {1, 2}
    (∀ y z : ℝ, 0 ≤ y → y ≤ z →
        0 + y ∈ symmetricBenfordEighteenDist.support →
        0 + z ∈ symmetricBenfordEighteenDist.support →
        symmetricBenfordEighteenDist.pmf (0 + z) ≤ symmetricBenfordEighteenDist.pmf (0 + y)) ∧
      (∀ t ∈ S, 0 + |(3 : ℝ) - t| ∈ symmetricBenfordEighteenDist.support) ∧
      0 < ∑ t ∈ S, symmetricBenfordEighteenDist.pmf (0 + 3 + t) ∧
      ∑ t ∈ S, symmetricBenfordEighteenDist.pmf (0 + 3 + t) <
        ∑ t ∈ S, symmetricBenfordEighteenDist.pmf (0 + 3 - t) := by
  intro S
  have hmem_inr : ∀ i : Fin 9, (i.1 : ℝ) + 1 ∈ symmetricBenfordEighteenDist.support := by
    intro i
    change symmEighteenPts (Sum.inr i) ∈ pointSupport symmEighteenPts
    exact mem_pointSupport_of_mem symmEighteenPts (Sum.inr i)
  have hpmf_inr : ∀ i : Fin 9,
      symmetricBenfordEighteenDist.pmf ((i.1 : ℝ) + 1) = benfordFirstDigit i / 2 := by
    intro i
    change (weightedPointDist symmEighteenPts symmEighteenPts_injective
      halfBenfordEighteenWeights halfBenfordEighteenWeights_nonneg
      sum_halfBenfordEighteenWeights).pmf (symmEighteenPts (Sum.inr i)) = benfordFirstDigit i / 2
    rw [weightedPointDist_pmf_apply, halfBenfordEighteenWeights_inr]
  have hanti : ∀ y z : ℝ, 0 ≤ y → y ≤ z →
      0 + y ∈ symmetricBenfordEighteenDist.support →
      0 + z ∈ symmetricBenfordEighteenDist.support →
      symmetricBenfordEighteenDist.pmf (0 + z) ≤ symmetricBenfordEighteenDist.pmf (0 + y) := by
    intro y z _ hyz hy hz
    change 0 + y ∈ pointSupport symmEighteenPts at hy
    change 0 + z ∈ pointSupport symmEighteenPts at hz
    rw [pointSupport, Finset.mem_image] at hy hz
    obtain ⟨iy, _, hiy⟩ := hy
    obtain ⟨iz, _, hiz⟩ := hz
    rcases iy with jy | jy <;> rcases iz with jz | jz <;>
      simp only [symmEighteenPts] at hiy hiz
    · have hjy : (0 : ℝ) ≤ (jy.1 : ℝ) := Nat.cast_nonneg _
      linarith
    · have hjy : (0 : ℝ) ≤ (jy.1 : ℝ) := Nat.cast_nonneg _
      linarith
    · have hjz : (0 : ℝ) ≤ (jz.1 : ℝ) := Nat.cast_nonneg _
      linarith
    · have hjle : jy ≤ jz := by
        rw [← Fin.val_fin_le]
        have hcast : (jy.1 : ℝ) ≤ (jz.1 : ℝ) := by linarith
        exact Nat.cast_le.mp hcast
      rw [show 0 + z = ((jz.1 : ℝ) + 1) by linarith,
        show 0 + y = ((jy.1 : ℝ) + 1) by linarith, hpmf_inr jz, hpmf_inr jy]
      exact div_le_div_of_nonneg_right (benfordFirstDigit_strictAnti.antitone hjle) (by norm_num)
  have hcov : ∀ t ∈ S, 0 + |(3 : ℝ) - t| ∈ symmetricBenfordEighteenDist.support := by
    intro t ht
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · have h2 : (0 : ℝ) + |(3 : ℝ) - 1| = ((1 : Fin 9).1 : ℝ) + 1 := by norm_num
      exact h2 ▸ hmem_inr 1
    · have h1 : (0 : ℝ) + |(3 : ℝ) - 2| = ((0 : Fin 9).1 : ℝ) + 1 := by norm_num
      exact h1 ▸ hmem_inr 0
  have hle := shifted_cutoff_left_dominance_discrete isSymmetricAt_zero_symmetricBenfordEighteenDist
    hanti (by norm_num : (0 : ℝ) ≤ 3) S (fun t ht ↦ by
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl <;> norm_num) hcov
  have hR_val :
      ∑ t ∈ S, symmetricBenfordEighteenDist.pmf (0 + 3 + t) =
        benfordFirstDigit 3 / 2 + benfordFirstDigit 4 / 2 := by
    rw [Finset.sum_pair (by norm_num : (1 : ℝ) ≠ 2)]
    rw [show (0 : ℝ) + 3 + 1 = ((3 : Fin 9).1 : ℝ) + 1 by norm_num,
      show (0 : ℝ) + 3 + 2 = ((4 : Fin 9).1 : ℝ) + 1 by norm_num,
      hpmf_inr 3, hpmf_inr 4]
  have hL_val :
      ∑ t ∈ S, symmetricBenfordEighteenDist.pmf (0 + 3 - t) =
        benfordFirstDigit 1 / 2 + benfordFirstDigit 0 / 2 := by
    rw [Finset.sum_pair (by norm_num : (1 : ℝ) ≠ 2)]
    rw [show (0 : ℝ) + 3 - 1 = ((1 : Fin 9).1 : ℝ) + 1 by norm_num,
      show (0 : ℝ) + 3 - 2 = ((0 : Fin 9).1 : ℝ) + 1 by norm_num,
      hpmf_inr 1, hpmf_inr 0]
  have hpos : 0 < ∑ t ∈ S, symmetricBenfordEighteenDist.pmf (0 + 3 + t) := by
    rw [hR_val]
    exact add_pos (div_pos (benfordFirstDigit_pos 3) (by norm_num))
      (div_pos (benfordFirstDigit_pos 4) (by norm_num))
  have hstrict :
      ∑ t ∈ S, symmetricBenfordEighteenDist.pmf (0 + 3 + t) <
        ∑ t ∈ S, symmetricBenfordEighteenDist.pmf (0 + 3 - t) := by
    rw [hR_val, hL_val]
    have h31 : benfordFirstDigit 3 < benfordFirstDigit 1 :=
      benfordFirstDigit_strictAnti (by decide : (1 : Fin 9) < 3)
    have h40 : benfordFirstDigit 4 < benfordFirstDigit 0 :=
      benfordFirstDigit_strictAnti (by decide : (0 : Fin 9) < 4)
    linarith [hle]
  exact ⟨hanti, hcov, hpos, hstrict⟩

/-- Concrete witness for `footnote_one_point_mass_mad` on `symmetricBenfordEighteenDist` at $C = 0$
with reflected thresholds $Y_k^{(-)} = -(k + 9)$ ($k = 1, \dots, 9$): all left-side mass lies in
$[-9, 0)$ and `benfordMAD (reflectedLeftProbs symmetricBenfordEighteenDist 0 yMinus) ∈
(0.155326, 0.155327)`. -/
theorem footnote_one_point_mass_mad_witness :
    let yMinus : Fin 9 → ℝ := fun k ↦ -((k.1 : ℝ) + 9)
    reflectedLeftProbs symmetricBenfordEighteenDist 0 yMinus = Pi.single 0 (1 : ℝ) ∧
      benfordMAD (reflectedLeftProbs symmetricBenfordEighteenDist 0 yMinus) =
        2 * (1 - benfordFirstDigit 0) / 9 ∧
      (155326 : ℝ) / 1000000 <
        benfordMAD (reflectedLeftProbs symmetricBenfordEighteenDist 0 yMinus) ∧
      benfordMAD (reflectedLeftProbs symmetricBenfordEighteenDist 0 yMinus) <
        (155327 : ℝ) / 1000000 := by
  intro yMinus
  have hanti : StrictAnti (leftGridPoint (yMinus 8) (Fin.init yMinus) 0) := by
    rw [strictAnti_leftGridPoint_iff]
    refine ⟨?_, fun a b hab ↦ ?_, ?_⟩
    · simp only [Fin.init_def, yMinus]
      norm_num
    · simp only [Fin.init_def, Fin.val_castSucc, yMinus]
      have : (a.1 : ℝ) < (b.1 : ℝ) := Nat.cast_lt.mpr hab
      linarith
    · simp only [Fin.init_def, yMinus]
      norm_num
  have hpos0 : 0 < symmetricBenfordEighteenDist.intervalProb (yMinus 0) 0 := by
    rw [symmetricBenfordEighteenDist, weightedPointDist_intervalProb]
    have hy0 : yMinus 0 = -9 := by
      simp [yMinus]
    rw [hy0]
    have hterm0 :
        (if (-9 : ℝ) ≤ symmEighteenPts (Sum.inl 0) ∧ symmEighteenPts (Sum.inl 0) < 0 then
          halfBenfordEighteenWeights (Sum.inl 0) else 0) ≤
          ∑ i : Fin 9 ⊕ Fin 9,
            if (-9 : ℝ) ≤ symmEighteenPts i ∧ symmEighteenPts i < 0 then
              halfBenfordEighteenWeights i else 0 := by
      refine Finset.single_le_sum
        (f := fun i : Fin 9 ⊕ Fin 9 ↦
          if (-9 : ℝ) ≤ symmEighteenPts i ∧ symmEighteenPts i < 0 then
            halfBenfordEighteenWeights i else 0)
        (fun i _ ↦ ?_) (Finset.mem_univ (Sum.inl (0 : Fin 9)))
      split_ifs
      · exact halfBenfordEighteenWeights_nonneg i
      · exact le_rfl
    have hmem0 : (-9 : ℝ) ≤ symmEighteenPts (Sum.inl 0) ∧
        symmEighteenPts (Sum.inl 0) < 0 := by
      simp [symmEighteenPts]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hmem0 h] at hterm0
    have hbp : (0 : ℝ) < halfBenfordEighteenWeights (Sum.inl 0) :=
      div_pos (benfordFirstDigit_pos 0) (by norm_num)
    exact hbp.trans_le hterm0
  have hzero : symmetricBenfordEighteenDist.intervalProb (yMinus 8) (yMinus 0) = 0 := by
    rw [symmetricBenfordEighteenDist, weightedPointDist_intervalProb]
    have hy0 : yMinus 0 = -9 := by simp [yMinus]
    rw [hy0]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    refine ite_eq_right_iff.mpr fun ⟨_, hi2⟩ ↦ ?_
    rcases i with j | j <;> simp only [symmEighteenPts] at hi2
    · have hj8 : (j.1 : ℝ) ≤ 8 := Nat.cast_le.mpr (Fin.is_le j)
      linarith
    · have hj0 : (0 : ℝ) ≤ (j.1 : ℝ) := Nat.cast_nonneg _
      linarith
  exact footnote_one_point_mass_mad hanti hpos0 hzero

/-- Support points for the concrete $18$-point right-manipulated distribution: $\{-1, \dots, -9\}$
on the left and $\{1, \dots, 7, 9.6, 9.8\}$ on the right. -/
noncomputable def manipEighteenPts : Fin 9 ⊕ Fin 9 → ℝ
  | Sum.inl j => -((j.1 : ℝ) + 1)
  | Sum.inr j =>
    if j.1 = 7 then 96 / 10
    else if j.1 = 8 then 98 / 10
    else (j.1 : ℝ) + 1

/-- Injectivity of `manipEighteenPts`. -/
theorem manipEighteenPts_injective : Function.Injective manipEighteenPts := by
  intro a b hab
  rcases a with a | a <;> rcases b with b | b
  · simp only [manipEighteenPts] at hab
    have h1 : (a.1 : ℝ) = (b.1 : ℝ) := by linarith
    exact congrArg Sum.inl (Fin.ext (Nat.cast_injective h1))
  · exfalso
    have ha : manipEighteenPts (Sum.inl a) < 0 := by
      simp only [manipEighteenPts]
      have : (0 : ℝ) ≤ (a.1 : ℝ) := Nat.cast_nonneg _
      linarith
    have hb : 0 < manipEighteenPts (Sum.inr b) := by
      simp only [manipEighteenPts]
      split_ifs <;> positivity
    linarith
  · exfalso
    have ha : 0 < manipEighteenPts (Sum.inr a) := by
      simp only [manipEighteenPts]
      split_ifs <;> positivity
    have hb : manipEighteenPts (Sum.inl b) < 0 := by
      simp only [manipEighteenPts]
      have : (0 : ℝ) ≤ (b.1 : ℝ) := Nat.cast_nonneg _
      linarith
    linarith
  · fin_cases a <;> fin_cases b <;>
      simp only [manipEighteenPts] at hab ⊢ <;>
      norm_num at hab

/-- Concrete non-degenerate $18$-point manipulated discrete score distribution around $C = 0$:
the left tail follows Benford weights on $\{-1, \dots, -9\}$, while upper-tail observations are
shifted to $\{9.6, 9.8\}$, triggering Method 2 asymmetry and partial left-symmetry
(`IsLeftOnlySymmetric`) under Nigrini's $0.012$ and $0.015$ thresholds. -/
noncomputable def manipulatedBenfordEighteenDist : DiscreteScoreDist :=
  weightedPointDist manipEighteenPts manipEighteenPts_injective halfBenfordEighteenWeights
    halfBenfordEighteenWeights_nonneg sum_halfBenfordEighteenWeights

/-- Left-side thresholds for `manipulatedBenfordEighteenDist`. -/
noncomputable def manipLeftThresholds (k : Fin 9) : ℝ :=
  -((k.1 : ℝ) + 3 / 2)

/-- Right-side thresholds for `manipulatedBenfordEighteenDist` separating
$\{1, \dots, 7, 9.6, 9.8\}$. -/
noncomputable def manipRightThresholds (k : Fin 9) : ℝ :=
  if k.1 = 7 then 97 / 10
  else if k.1 = 8 then 10
  else (k.1 : ℝ) + 3 / 2

private lemma manip_reflLeftGridPoint_eq (k : Fin 10) :
    leftGridPoint (reflectLeftThresh 0 manipRightThresholds 8)
        (Fin.init (reflectLeftThresh 0 manipRightThresholds)) 0 k =
      if k.1 = 0 then 0
      else if k.1 = 8 then -(97 / 10)
      else if k.1 = 9 then -10
      else -((k.1 : ℝ) + 1 / 2) := by
  fin_cases k <;>
    simp only [leftGridPoint_val_eq, Fin.init_def, reflectLeftThresh_apply,
      manipRightThresholds, Fin.val_castSucc, Nat.reduceAdd, Nat.reduceSub,
      OfNat.zero_ne_ofNat, ↓reduceDIte, Nat.one_ne_zero, Nat.reduceEqDiff, ↓reduceIte] <;>
    norm_num

private lemma manip_reflRightGridPoint_eq (k : Fin 10) :
    rightGridPoint 0 (Fin.init (reflectRightThresh 0 manipLeftThresholds))
        (reflectRightThresh 0 manipLeftThresholds 8) k =
      if k.1 = 0 then 0 else (k.1 : ℝ) + 1 / 2 := by
  fin_cases k <;>
    simp only [rightGridPoint_val_eq, Fin.init_def, reflectRightThresh_apply,
      manipLeftThresholds, Fin.val_castSucc, Nat.reduceAdd, Nat.reduceSub,
      ↓reduceDIte, Nat.one_ne_zero, Nat.reduceEqDiff, ↓reduceIte] <;>
    norm_num

private lemma sum_fin9_expand (f : Fin 9 → ℝ) :
    ∑ i : Fin 9, f i =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  have hs1 : (Fin.succ 0 : Fin 9) = 1 := rfl
  have hs2 : ((Fin.succ 0 : Fin 8).succ : Fin 9) = 2 := rfl
  have hs3 : (((Fin.succ 0 : Fin 7).succ : Fin 8).succ : Fin 9) = 3 := rfl
  have hs4 : ((((Fin.succ 0 : Fin 6).succ : Fin 7).succ : Fin 8).succ : Fin 9) = 4 := rfl
  have hs5 : (((((Fin.succ 0 : Fin 5).succ : Fin 6).succ : Fin 7).succ : Fin 8).succ : Fin 9) =
      5 := rfl
  have hs6 : ((((((Fin.succ 0 : Fin 4).succ : Fin 5).succ : Fin 6).succ : Fin 7).succ :
      Fin 8).succ : Fin 9) = 6 := rfl
  have hs7 : (((((((Fin.succ 0 : Fin 3).succ : Fin 4).succ : Fin 5).succ : Fin 6).succ :
      Fin 7).succ : Fin 8).succ : Fin 9) = 7 := rfl
  have hs8 : ((((((((Fin.succ 0 : Fin 2).succ : Fin 3).succ : Fin 4).succ : Fin 5).succ :
      Fin 6).succ : Fin 7).succ : Fin 8).succ : Fin 9) = 8 := rfl
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_one, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8]
  ring

private lemma manipEighteenPts_inr_pos (i : Fin 9) : 0 < manipEighteenPts (Sum.inr i) := by
  simp only [manipEighteenPts]
  split_ifs <;> positivity

private lemma manipEighteenPts_inl_neg (i : Fin 9) : manipEighteenPts (Sum.inl i) < 0 := by
  simp only [manipEighteenPts]
  have : (0 : ℝ) ≤ (i.1 : ℝ) := Nat.cast_nonneg _
  linarith

private lemma manipRightThresholds_eight : manipRightThresholds 8 = 10 := by
  have h8 : (8 : Fin 9).1 = 8 := rfl
  simp only [manipRightThresholds, h8]
  norm_num

private lemma manipLeftThresholds_eight : manipLeftThresholds 8 = -(19 / 2) := by
  have h8 : (8 : Fin 9).1 = 8 := rfl
  simp only [manipLeftThresholds, h8]
  norm_num

private lemma manip_reflLeft_mem_iff (j i : Fin 9) :
    (leftGridPoint (reflectLeftThresh 0 manipRightThresholds 8)
        (Fin.init (reflectLeftThresh 0 manipRightThresholds)) 0 j.succ ≤
        manipEighteenPts (Sum.inl i) ∧
      manipEighteenPts (Sum.inl i) <
        leftGridPoint (reflectLeftThresh 0 manipRightThresholds 8)
          (Fin.init (reflectLeftThresh 0 manipRightThresholds)) 0 j.castSucc) ↔
      if j.1 = 7 then (i.1 = 7 ∨ i.1 = 8)
      else if j.1 = 8 then False
      else i = j := by
  rw [manip_reflLeftGridPoint_eq, manip_reflLeftGridPoint_eq]
  simp only [manipEighteenPts]
  have hi_le : i.1 ≤ 8 := Fin.is_le i
  have hj_le : j.1 ≤ 8 := Fin.is_le j
  by_cases hj7 : j.1 = 7
  · have hsucc : (j.succ : Fin 10).1 = 8 := by simp [hj7]
    have hcast : (j.castSucc : Fin 10).1 = 7 := by simp [hj7]
    simp only [hj7, ↓reduceIte, hsucc, hcast, Nat.reduceEqDiff]
    constructor
    · rintro ⟨h1, h2⟩
      by_contra hnot
      push Not at hnot
      have hi6 : i.1 ≤ 6 := by omega
      have hi6' : (i.1 : ℝ) ≤ 6 := Nat.cast_le.mpr hi6
      linarith
    · rintro (hi | hi) <;> simp only [hi] <;> norm_num
  · by_cases hj8 : j.1 = 8
    · have hsucc : (j.succ : Fin 10).1 = 9 := by simp [hj8]
      have hcast : (j.castSucc : Fin 10).1 = 8 := by simp [hj8]
      simp only [hj8, ↓reduceIte, hsucc, hcast, Nat.reduceEqDiff]
      constructor
      · rintro ⟨h1, h2⟩
        have hi8' : (i.1 : ℝ) ≤ 8 := Nat.cast_le.mpr hi_le
        linarith
      · exact False.elim
    · have hj_lt7 : j.1 < 7 := by omega
      have hsucc0 : (j.succ : Fin 10).1 ≠ 0 := by simp
      have hsucc8 : (j.succ : Fin 10).1 ≠ 8 := by simp; omega
      have hsucc9 : (j.succ : Fin 10).1 ≠ 9 := by simp; omega
      have hcast8 : (j.castSucc : Fin 10).1 ≠ 8 := by simp; omega
      have hcast9 : (j.castSucc : Fin 10).1 ≠ 9 := by simp; omega
      simp only [hj7, ↓reduceIte, hj8, hsucc0, hsucc8, hsucc9, hcast8, hcast9]
      by_cases hj0 : j.1 = 0
      · have hcast0 : (j.castSucc : Fin 10).1 = 0 := by simp [hj0]
        simp only [hcast0, ↓reduceIte, Fin.val_succ, Nat.cast_add, Nat.cast_one]
        constructor
        · rintro ⟨h1, _⟩
          rw [hj0, CharP.cast_eq_zero] at h1
          have hi_lt : (i.1 : ℝ) < 1 := by linarith
          have hi0 : i.1 = 0 := by
            by_contra hne
            have : (1 : ℝ) ≤ (i.1 : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hne)
            linarith
          exact Fin.ext (hi0.trans hj0.symm)
        · rintro rfl
          simp only [hj0, CharP.cast_eq_zero]
          norm_num
      · simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one, hj0, ↓reduceIte]
        constructor
        · rintro ⟨h1, h2⟩
          have hle1 : i.1 ≤ j.1 := by
            by_contra hlt
            have : (j.1 : ℝ) + 1 ≤ (i.1 : ℝ) := by exact_mod_cast (by omega : j.1 + 1 ≤ i.1)
            linarith
          have hle2 : j.1 ≤ i.1 := by
            by_contra hlt
            have : (i.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast (by omega : i.1 + 1 ≤ j.1)
            linarith
          exact Fin.ext (le_antisymm hle1 hle2)
        · rintro rfl
          constructor <;> linarith

private lemma manip_reflRight_mem_iff (j i : Fin 9) :
    (rightGridPoint 0 (Fin.init (reflectRightThresh 0 manipLeftThresholds))
        (reflectRightThresh 0 manipLeftThresholds 8) j.castSucc ≤
        manipEighteenPts (Sum.inr i) ∧
      manipEighteenPts (Sum.inr i) <
        rightGridPoint 0 (Fin.init (reflectRightThresh 0 manipLeftThresholds))
          (reflectRightThresh 0 manipLeftThresholds 8) j.succ) ↔
      (j.1 < 7 ∧ i = j) := by
  rw [manip_reflRightGridPoint_eq, manip_reflRightGridPoint_eq]
  have hsucc0 : (j.succ : Fin 10).1 ≠ 0 := by simp
  have hsucc_eq :
      (if (j.succ : Fin 10).1 = 0 then (0 : ℝ)
        else ((j.succ : Fin 10).1 : ℝ) + 1 / 2) = (j.1 : ℝ) + 3 / 2 := by
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hsucc0)]
    simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]
    ring
  have hcast_eq :
      (if (j.castSucc : Fin 10).1 = 0 then (0 : ℝ)
        else ((j.castSucc : Fin 10).1 : ℝ) + 1 / 2) =
        if j.1 = 0 then 0 else (j.1 : ℝ) + 1 / 2 := rfl
  rw [hsucc_eq, hcast_eq]
  have hj_le : (j.1 : ℝ) ≤ 8 := Nat.cast_le.mpr (Fin.is_le j)
  by_cases hi7 : i.1 = 7
  · have hpts : manipEighteenPts (Sum.inr i) = 96 / 10 := by simp [manipEighteenPts, hi7]
    rw [hpts]
    constructor
    · rintro ⟨_, h2⟩
      linarith
    · rintro ⟨hj7, rfl⟩
      omega
  · by_cases hi8 : i.1 = 8
    · have hpts : manipEighteenPts (Sum.inr i) = 98 / 10 := by simp [manipEighteenPts, hi8]
      rw [hpts]
      constructor
      · rintro ⟨_, h2⟩
        linarith
      · rintro ⟨hj7, rfl⟩
        omega
    · have hi_lt7 : i.1 < 7 := by omega
      have hpts : manipEighteenPts (Sum.inr i) = (i.1 : ℝ) + 1 := by
        simp [manipEighteenPts, hi7, hi8]
      rw [hpts]
      by_cases hj0 : j.1 = 0
      · simp only [hj0, ↓reduceIte]
        constructor
        · rintro ⟨_, h2⟩
          have hi_lt : (i.1 : ℝ) < 1 / 2 := by linarith
          have hi0 : i.1 = 0 := by
            by_contra hne
            have : (1 : ℝ) ≤ (i.1 : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hne)
            linarith
          exact ⟨by omega, Fin.ext (hi0.trans hj0.symm)⟩
        · rintro ⟨_, rfl⟩
          simp only [hj0, CharP.cast_eq_zero]
          norm_num
      · simp only [hj0, ↓reduceIte]
        constructor
        · rintro ⟨h1, h2⟩
          have hle1 : j.1 ≤ i.1 := by
            by_contra hlt
            have : (i.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast (by omega : i.1 + 1 ≤ j.1)
            linarith
          have hle2 : i.1 ≤ j.1 := by
            by_contra hlt
            have : (j.1 : ℝ) + 1 ≤ (i.1 : ℝ) := by exact_mod_cast (by omega : j.1 + 1 ≤ i.1)
            linarith
          have hij : i = j := Fin.ext (le_antisymm hle2 hle1)
          exact ⟨hij ▸ hi_lt7, hij⟩
        · rintro ⟨_, rfl⟩
          constructor <;> linarith

private lemma manip_reflLeftGridPoint_castSucc_le_zero (j : Fin 9) :
    leftGridPoint (reflectLeftThresh 0 manipRightThresholds 8)
      (Fin.init (reflectLeftThresh 0 manipRightThresholds)) 0 j.castSucc ≤ 0 := by
  rw [manip_reflLeftGridPoint_eq]
  split_ifs
  · exact le_rfl
  · norm_num
  · norm_num
  · have : (0 : ℝ) ≤ ((j.castSucc : Fin 10).1 : ℝ) := Nat.cast_nonneg _
    linarith

private lemma zero_le_manip_reflRightGridPoint_castSucc (j : Fin 9) :
    0 ≤ rightGridPoint 0 (Fin.init (reflectRightThresh 0 manipLeftThresholds))
      (reflectRightThresh 0 manipLeftThresholds 8) j.castSucc := by
  rw [manip_reflRightGridPoint_eq]
  split_ifs
  · exact le_rfl
  · positivity

/-- Diagnostic theorem on `manipulatedBenfordEighteenDist`:
- `method2MadMinus = 2 * B_9 / 9 < 0.012` (left conforms at Nigrini's acceptable/marginal levels),
- `method2MadPlus = 2 * (B_8 + B_9) / 9 ≥ 0.015` (right is Nigrini nonconforming),
- `IsLeftOnlySymmetric` and `IsMethod2Asymmetric` hold for $\lambda = 0.015$. -/
theorem manipulatedBenfordEighteenDist_asymmetric_diagnostic :
    let xMinus : Fin 9 → ℝ := manipLeftThresholds
    let xPlus : Fin 9 → ℝ := manipRightThresholds
    method2MadMinus manipulatedBenfordEighteenDist 0 xPlus = 2 * benfordFirstDigit 8 / 9 ∧
      method2MadPlus manipulatedBenfordEighteenDist 0 xMinus =
        2 * (benfordFirstDigit 7 + benfordFirstDigit 8) / 9 ∧
      IsLeftOnlySymmetric
        (method2MadMinus manipulatedBenfordEighteenDist 0 xPlus)
        (method2MadPlus manipulatedBenfordEighteenDist 0 xMinus) (15 / 1000) ∧
      IsMethod2Asymmetric
        (method2MadMinus manipulatedBenfordEighteenDist 0 xPlus)
        (method2MadPlus manipulatedBenfordEighteenDist 0 xMinus) (15 / 1000) := by
  have hsumB := sum_benfordFirstDigit
  rw [sum_fin9_expand] at hsumB
  have h0 : (0 : Fin 9).1 = 0 := rfl
  have h1 : (1 : Fin 9).1 = 1 := rfl
  have h2 : (2 : Fin 9).1 = 2 := rfl
  have h3 : (3 : Fin 9).1 = 3 := rfl
  have h4 : (4 : Fin 9).1 = 4 := rfl
  have h5 : (5 : Fin 9).1 = 5 := rfl
  have h6 : (6 : Fin 9).1 = 6 := rfl
  have h7 : (7 : Fin 9).1 = 7 := rfl
  have h8 : (8 : Fin 9).1 = 8 := rfl
  have hL_win :
      manipulatedBenfordEighteenDist.intervalProb
          (reflectLeftThresh 0 manipRightThresholds 8) 0 = 1 / 2 := by
    rw [manipulatedBenfordEighteenDist, weightedPointDist_intervalProb, Fintype.sum_sum_type]
    have hL :
        (∑ i : Fin 9,
          if reflectLeftThresh 0 manipRightThresholds 8 ≤ manipEighteenPts (Sum.inl i) ∧
              manipEighteenPts (Sum.inl i) < 0 then
            halfBenfordEighteenWeights (Sum.inl i) else 0) = 1 / 2 := by
      have hterm : ∀ i : Fin 9,
          (if reflectLeftThresh 0 manipRightThresholds 8 ≤ manipEighteenPts (Sum.inl i) ∧
              manipEighteenPts (Sum.inl i) < 0 then
            halfBenfordEighteenWeights (Sum.inl i) else 0) =
            benfordFirstDigit i / 2 := fun i ↦ by
        have htrue : reflectLeftThresh 0 manipRightThresholds 8 ≤ manipEighteenPts (Sum.inl i) ∧
            manipEighteenPts (Sum.inl i) < 0 := by
          rw [reflectLeftThresh_apply, manipRightThresholds_eight]
          have hi_le : (i.1 : ℝ) ≤ 8 := Nat.cast_le.mpr (Fin.is_le i)
          have hi_ge : (0 : ℝ) ≤ (i.1 : ℝ) := Nat.cast_nonneg _
          simp only [manipEighteenPts]
          exact ⟨by linarith, by linarith⟩
        exact ite_eq_left_iff.mpr fun h ↦ absurd htrue h
      simp_rw [hterm, ← Finset.sum_div, sum_benfordFirstDigit]
    have hR :
        (∑ i : Fin 9,
          if reflectLeftThresh 0 manipRightThresholds 8 ≤ manipEighteenPts (Sum.inr i) ∧
              manipEighteenPts (Sum.inr i) < 0 then
            halfBenfordEighteenWeights (Sum.inr i) else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      exact ite_eq_right_iff.mpr fun h ↦ absurd h.2 (not_lt.mpr (manipEighteenPts_inr_pos i).le)
    rw [hL, hR, add_zero]
  have hR_win :
      manipulatedBenfordEighteenDist.intervalProb
          0 (reflectRightThresh 0 manipLeftThresholds 8) =
        (1 - benfordFirstDigit 7 - benfordFirstDigit 8) / 2 := by
    rw [manipulatedBenfordEighteenDist, weightedPointDist_intervalProb, Fintype.sum_sum_type]
    have hval : reflectRightThresh 0 manipLeftThresholds 8 = 19 / 2 := by
      rw [reflectRightThresh_apply, manipLeftThresholds_eight]
      norm_num
    rw [hval]
    have hL :
        (∑ i : Fin 9,
          if (0 : ℝ) ≤ manipEighteenPts (Sum.inl i) ∧
              manipEighteenPts (Sum.inl i) < 19 / 2 then
            halfBenfordEighteenWeights (Sum.inl i) else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      exact ite_eq_right_iff.mpr fun h ↦ absurd h.1 (not_le.mpr (manipEighteenPts_inl_neg i))
    have hR :
        (∑ i : Fin 9,
          if (0 : ℝ) ≤ manipEighteenPts (Sum.inr i) ∧
              manipEighteenPts (Sum.inr i) < 19 / 2 then
            halfBenfordEighteenWeights (Sum.inr i) else 0) =
          (1 - benfordFirstDigit 7 - benfordFirstDigit 8) / 2 := by
      have hP : ∀ i : Fin 9,
          ((0 : ℝ) ≤ manipEighteenPts (Sum.inr i) ∧ manipEighteenPts (Sum.inr i) < 19 / 2) ↔
            i.1 ≠ 7 ∧ i.1 ≠ 8 := fun i ↦ by
        simp only [manipEighteenPts]
        by_cases hi7 : i.1 = 7
        · simp only [hi7, ↓reduceIte]
          norm_num
        · by_cases hi8 : i.1 = 8
          · simp only [↓reduceIte, hi8]
            norm_num
          · simp only [hi7, ↓reduceIte, hi8]
            have hi_le_nat : i.1 ≤ 6 := by have := Fin.is_le i; omega
            have hi_le : (i.1 : ℝ) ≤ 6 := Nat.cast_le.mpr hi_le_nat
            have hi_ge : (0 : ℝ) ≤ (i.1 : ℝ) := Nat.cast_nonneg _
            exact ⟨fun _ ↦ ⟨hi7, hi8⟩, fun _ ↦ ⟨by linarith, by linarith⟩⟩
      simp_rw [hP, halfBenfordEighteenWeights, sum_fin9_expand]
      simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, ne_eq, OfNat.zero_ne_ofNat, not_false_eq_true,
        Nat.reduceEqDiff, and_self, ↓reduceIte, not_true_eq_false, false_and, and_false]
      linarith
    rw [hL, hR, zero_add]
  have hpL :
      ∀ j : Fin 9,
        reflectedLeftProbs manipulatedBenfordEighteenDist 0
            (reflectLeftThresh 0 manipRightThresholds) j =
          if j.1 = 7 then benfordFirstDigit 7 + benfordFirstDigit 8
          else if j.1 = 8 then 0
          else benfordFirstDigit j := by
    intro j
    rw [reflectedLeftProbs_apply, leftSideBinShares_apply, hL_win,
      manipulatedBenfordEighteenDist, weightedPointDist_intervalProb, Fintype.sum_sum_type]
    have hR :
        (∑ i : Fin 9,
          if leftGridPoint (reflectLeftThresh 0 manipRightThresholds 8)
              (Fin.init (reflectLeftThresh 0 manipRightThresholds)) 0 j.succ ≤
              manipEighteenPts (Sum.inr i) ∧
            manipEighteenPts (Sum.inr i) <
              leftGridPoint (reflectLeftThresh 0 manipRightThresholds 8)
                (Fin.init (reflectLeftThresh 0 manipRightThresholds)) 0 j.castSucc then
            halfBenfordEighteenWeights (Sum.inr i) else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have h1 : 0 < manipEighteenPts (Sum.inr i) := manipEighteenPts_inr_pos i
      have h2 := manip_reflLeftGridPoint_castSucc_le_zero j
      exact ite_eq_right_iff.mpr fun h ↦ absurd (h1.trans h.2) (not_lt.mpr h2)
    have hL :
        (∑ i : Fin 9,
          if leftGridPoint (reflectLeftThresh 0 manipRightThresholds 8)
              (Fin.init (reflectLeftThresh 0 manipRightThresholds)) 0 j.succ ≤
              manipEighteenPts (Sum.inl i) ∧
            manipEighteenPts (Sum.inl i) <
              leftGridPoint (reflectLeftThresh 0 manipRightThresholds 8)
                (Fin.init (reflectLeftThresh 0 manipRightThresholds)) 0 j.castSucc then
            halfBenfordEighteenWeights (Sum.inl i) else 0) =
          (if j.1 = 7 then benfordFirstDigit 7 + benfordFirstDigit 8
           else if j.1 = 8 then 0
           else benfordFirstDigit j) / 2 := by
      simp_rw [manip_reflLeft_mem_iff j]
      by_cases hj7 : j.1 = 7
      · simp only [hj7, ↓reduceIte, halfBenfordEighteenWeights, sum_fin9_expand, h0, h1, h2, h3,
          h4, h5, h6, h7, h8, OfNat.zero_ne_ofNat, Nat.reduceEqDiff, or_self, ↓reduceIte, or_true,
          true_or]
        ring
      · by_cases hj8 : j.1 = 8
        · simp only [hj8, ↓reduceIte, Nat.reduceEqDiff, Finset.sum_const_zero, zero_div]
        · simp only [hj7, ↓reduceIte, hj8]
          rw [Fintype.sum_eq_single j fun i hi ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hi]
          simp [halfBenfordEighteenWeights]
    rw [hL, hR, add_zero]
    split_ifs <;> ring
  have h178_pos : 0 < 1 - benfordFirstDigit 7 - benfordFirstDigit 8 := by
    have hb0 : 0 < benfordFirstDigit 0 := benfordFirstDigit_pos 0
    have hb1 : 0 < benfordFirstDigit 1 := benfordFirstDigit_pos 1
    have hb2 : 0 < benfordFirstDigit 2 := benfordFirstDigit_pos 2
    have hb3 : 0 < benfordFirstDigit 3 := benfordFirstDigit_pos 3
    have hb4 : 0 < benfordFirstDigit 4 := benfordFirstDigit_pos 4
    have hb5 : 0 < benfordFirstDigit 5 := benfordFirstDigit_pos 5
    have hb6 : 0 < benfordFirstDigit 6 := benfordFirstDigit_pos 6
    linarith
  have hpR :
      ∀ j : Fin 9,
        reflectedRightProbs manipulatedBenfordEighteenDist 0
            (reflectRightThresh 0 manipLeftThresholds) j =
          if j.1 < 7 then benfordFirstDigit j / (1 - benfordFirstDigit 7 - benfordFirstDigit 8)
          else 0 := by
    intro j
    rw [reflectedRightProbs_apply, rightSideBinShares_apply, hR_win,
      manipulatedBenfordEighteenDist, weightedPointDist_intervalProb, Fintype.sum_sum_type]
    have hL :
        (∑ i : Fin 9,
          if rightGridPoint 0 (Fin.init (reflectRightThresh 0 manipLeftThresholds))
              (reflectRightThresh 0 manipLeftThresholds 8) j.castSucc ≤
              manipEighteenPts (Sum.inl i) ∧
            manipEighteenPts (Sum.inl i) <
              rightGridPoint 0 (Fin.init (reflectRightThresh 0 manipLeftThresholds))
                (reflectRightThresh 0 manipLeftThresholds 8) j.succ then
            halfBenfordEighteenWeights (Sum.inl i) else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have h1 : manipEighteenPts (Sum.inl i) < 0 := manipEighteenPts_inl_neg i
      have h2 := zero_le_manip_reflRightGridPoint_castSucc j
      exact ite_eq_right_iff.mpr fun h ↦ absurd (h2.trans h.1) (not_le.mpr h1)
    have hR :
        (∑ i : Fin 9,
          if rightGridPoint 0 (Fin.init (reflectRightThresh 0 manipLeftThresholds))
              (reflectRightThresh 0 manipLeftThresholds 8) j.castSucc ≤
              manipEighteenPts (Sum.inr i) ∧
            manipEighteenPts (Sum.inr i) <
              rightGridPoint 0 (Fin.init (reflectRightThresh 0 manipLeftThresholds))
                (reflectRightThresh 0 manipLeftThresholds 8) j.succ then
            halfBenfordEighteenWeights (Sum.inr i) else 0) =
          if j.1 < 7 then benfordFirstDigit j / 2 else 0 := by
      simp_rw [manip_reflRight_mem_iff j]
      by_cases hj7 : j.1 < 7
      · simp only [hj7, true_and, ↓reduceIte]
        rw [Fintype.sum_eq_single j fun i hi ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hi]
        simp [halfBenfordEighteenWeights]
      · simp only [hj7, false_and, ↓reduceIte, Finset.sum_const_zero]
    rw [hL, hR, zero_add]
    by_cases hj7 : j.1 < 7
    · simp only [hj7, ↓reduceIte]
      field_simp
    · simp only [hj7, ↓reduceIte, zero_div]
  have hmadL :
      method2MadMinus manipulatedBenfordEighteenDist 0 manipRightThresholds =
        2 * benfordFirstDigit 8 / 9 := by
    rw [method2MadMinus_apply, benfordMAD_apply, sum_fin9_expand]
    simp_rw [hpL]
    have h9 : |(benfordFirstDigit 7 + benfordFirstDigit 8) - benfordFirstDigit 7| =
        benfordFirstDigit 8 := by
      have hsub : (benfordFirstDigit 7 + benfordFirstDigit 8) - benfordFirstDigit 7 =
          benfordFirstDigit 8 := by ring
      rw [hsub, abs_of_pos (benfordFirstDigit_pos 8)]
    have h0' : |0 - benfordFirstDigit 8| = benfordFirstDigit 8 := by
      rw [zero_sub, abs_neg, abs_of_pos (benfordFirstDigit_pos 8)]
    simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, Nat.reduceEqDiff, OfNat.zero_ne_ofNat,
      ↓reduceIte, sub_self, abs_zero, zero_add, add_zero]
    rw [h9, h0']
    ring
  have hmadR :
      method2MadPlus manipulatedBenfordEighteenDist 0 manipLeftThresholds =
        2 * (benfordFirstDigit 7 + benfordFirstDigit 8) / 9 := by
    rw [method2MadPlus_apply, benfordMAD_apply, sum_fin9_expand]
    simp_rw [hpR]
    simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, Nat.reduceLT, Nat.lt_irrefl, ↓reduceIte,
      zero_sub, abs_neg, abs_of_pos (benfordFirstDigit_pos 7),
      abs_of_pos (benfordFirstDigit_pos 8)]
    set S : ℝ := 1 - benfordFirstDigit 7 - benfordFirstDigit 8
    have hS_pos : 0 < S := h178_pos
    have hS_lt : S < 1 := by
      linarith [benfordFirstDigit_pos 7, benfordFirstDigit_pos 8]
    have habs : ∀ d : Fin 9,
        |benfordFirstDigit d / S - benfordFirstDigit d| =
          benfordFirstDigit d * ((1 - S) / S) := fun d ↦ by
      have hge : benfordFirstDigit d ≤ benfordFirstDigit d / S :=
        le_div_self (benfordFirstDigit_pos d).le hS_pos hS_lt.le
      rw [abs_of_nonneg (sub_nonneg.mpr hge)]
      field_simp [hS_pos.ne']
    rw [habs 0, habs 1, habs 2, habs 3, habs 4, habs 5, habs 6]
    have h06 :
        (benfordFirstDigit 0 + benfordFirstDigit 1 + benfordFirstDigit 2 + benfordFirstDigit 3 +
          benfordFirstDigit 4 + benfordFirstDigit 5 + benfordFirstDigit 6) * ((1 - S) / S) =
          1 - S := by
      have hsum06 :
          benfordFirstDigit 0 + benfordFirstDigit 1 + benfordFirstDigit 2 + benfordFirstDigit 3 +
            benfordFirstDigit 4 + benfordFirstDigit 5 + benfordFirstDigit 6 = S := by
        dsimp only [S]
        linarith
      rw [hsum06, mul_div_cancel₀ _ hS_pos.ne']
    have hrew :
        benfordFirstDigit 0 * ((1 - S) / S) + benfordFirstDigit 1 * ((1 - S) / S) +
          benfordFirstDigit 2 * ((1 - S) / S) + benfordFirstDigit 3 * ((1 - S) / S) +
          benfordFirstDigit 4 * ((1 - S) / S) + benfordFirstDigit 5 * ((1 - S) / S) +
          benfordFirstDigit 6 * ((1 - S) / S) =
          (benfordFirstDigit 0 + benfordFirstDigit 1 + benfordFirstDigit 2 + benfordFirstDigit 3 +
            benfordFirstDigit 4 + benfordFirstDigit 5 + benfordFirstDigit 6) * ((1 - S) / S) := by
      ring
    rw [hrew, h06]
    dsimp only [S]
    ring
  have hb8_gt := benfordFirstDigit_eight_gt
  have hb8_lt := benfordFirstDigit_eight_lt
  have hb7_gt : benfordFirstDigit 8 < benfordFirstDigit 7 :=
    benfordFirstDigit_strictAnti (by decide : (7 : Fin 9) < 8)
  have hleft_sym :
      IsLeftOnlySymmetric
        (method2MadMinus manipulatedBenfordEighteenDist 0 manipRightThresholds)
        (method2MadPlus manipulatedBenfordEighteenDist 0 manipLeftThresholds) (15 / 1000) := by
    rw [isLeftOnlySymmetric_iff, hmadL, hmadR]
    exact ⟨by linarith, by linarith⟩
  have hasym :
      IsMethod2Asymmetric
        (method2MadMinus manipulatedBenfordEighteenDist 0 manipRightThresholds)
        (method2MadPlus manipulatedBenfordEighteenDist 0 manipLeftThresholds) (15 / 1000) := by
    rw [isMethod2Asymmetric_iff]
    exact Or.inr hleft_sym.2
  exact ⟨hmadL, hmadR, hleft_sym, hasym⟩

end ConcreteModels

end Papers.arxiv_2607_13564
