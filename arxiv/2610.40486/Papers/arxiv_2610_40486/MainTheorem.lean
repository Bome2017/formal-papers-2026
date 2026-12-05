module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yijia Fang, Hao Huang, "Average pairwise
   Hamming distance of a subset in a hypercube", arXiv:2610.40486,
   https://arxiv.org/abs/2610.40486v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.CubicalComplex.Subcube.Dimension
public import PaperLib.Computability.CommunicationComplexity.BooleanFourier
public import Papers.arxiv_2610_40486.Basic

import PaperLib.Combinatorics.SimpleGraph.SubcubeIsoperimetry.BinaryCube
import PaperLib.Probability.Combinatorics.LittlewoodOfford
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Independence.Basic
import Papers.arxiv_2610_40486.RademacherSignSum
import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Level-1 Fourier Bound and Main Theorem at Density 1/8

This module completes the main proof of `arXiv:2610.40486` (Fang and Huang): every subset
$\mathcal{F} \subseteq \{0, 1\}^n$ of density $1 / 8$ satisfies the sharp level-$1$ Fourier
weight bound $W_1[1_{\mathcal{F}}] \le 3 / 64$ and the sharp average pairwise Hamming distance
lower bound $\mathbb{E}_{X, Y \sim \mathrm{Unif}(\mathcal{F})} d_H(X, Y) \ge (n - 3) / 2$,
with equality in both cases if and only if $\mathcal{F}$ is an $(n - 3)$-dimensional subcube.

## Main declarations

- `Papers.arxiv_2610_40486.levelOneFourierWeight_le_of_density_one_eighth`: sharp bound
  $W_1[1_{\mathcal{F}}] \le 3 / 64$ and subcube equality characterization for density $1 / 8$.
- `Papers.arxiv_2610_40486.levelOneFourierWeight_le_of_integral_eq_one_eighth`: expectation
  form assuming $\mathbb{E}[1_{\mathcal{F}}] = 1 / 8$.
- `Papers.arxiv_2610_40486.avgHammingDist_ge_of_density_one_eighth`: main theorem for subsets
  with $8 |\mathcal{F}| = 2^n$.
- `Papers.arxiv_2610_40486.avgHammingDist_ge_of_card_eq_two_pow_sub_three`: main theorem for
  $n \ge 3$ and $|\mathcal{F}| = 2^{n - 3}$.
- `Papers.arxiv_2610_40486.minAvgHammingDist_density_one_eighth`: exact evaluation
  $\beta(n, 2^{n - 3}) = (n - 3) / 2$ for $n \ge 3$.
- `Papers.arxiv_2610_40486.subcubeWitnessFour`,
  `Papers.arxiv_2610_40486.subcubeWitnessFour_spec`,
  `Papers.arxiv_2610_40486.nonSubcubeWitnessFour`,
  `Papers.arxiv_2610_40486.nonSubcubeWitnessFour_spec`: concrete $n = 4$ subcube equality and
  non-subcube strict-inequality witnesses.

## Source correspondence

- `main.tex` (`arXiv:2610.40486`):
  - Section 2 (`main.tex:188-214`, ):
    `levelOneFourierWeight_le_of_density_one_eighth`,
    `levelOneFourierWeight_le_of_integral_eq_one_eighth`.
  - Section 1 & Section 2 (`main.tex:83-85`, `main.tex:218-226`, ):
    `avgHammingDist_ge_of_density_one_eighth`,
    `avgHammingDist_ge_of_card_eq_two_pow_sub_three`,
    `minAvgHammingDist_density_one_eighth`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_40486

open CommunicationComplexity MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

section HypercubeRademacherBridge

private lemma hasLaw_boolSign_uniform :
    HasLaw boolSign TauCeti.Probability.rademacherMeasure
      (Measure.uniformOfFinset (Finset.univ : Finset Bool)) where
  aemeasurable := Measurable.of_discrete.aemeasurable
  map_eq := by
    classical
    refine Measure.ext fun s hs ↦ ?_
    rw [Measure.map_apply Measurable.of_discrete hs, Measure.uniformOfFinset_apply,
      TauCeti.Probability.rademacherMeasure_eq, add_apply, smul_apply, smul_apply,
      Measure.dirac_apply' _ hs, Measure.dirac_apply' _ hs]
    have hcard : (Finset.univ : Finset Bool).card = 2 := by decide
    have hbool : (Finset.univ : Finset Bool) = {false, true} := by decide
    rw [hcard, Finset.card_filter, hbool, Finset.sum_pair (by decide : false ≠ true)]
    simp only [Set.mem_preimage, boolSign_false, boolSign_true, Set.indicator_apply, Pi.one_apply,
      one_div]
    by_cases h1 : (1 : ℝ) ∈ s <;> by_cases hm1 : (-1 : ℝ) ∈ s
    · simp only [h1, ↓reduceIte, hm1, Nat.reduceAdd, Nat.cast_ofNat]
      simp only [ENNReal.smul_def, smul_eq_mul, mul_one]
      push_cast
      rw [ENNReal.div_self (by norm_num) (by norm_num), ENNReal.inv_two_add_inv_two]
    · simp [h1, hm1]
    · simp [h1, hm1]
    · simp [h1, hm1]

private lemma hasLaw_boolSign_eval_uniformBoolCubeMeasure (n : ℕ) (i : Fin n) :
    HasLaw (fun x : Hypercube n ↦ boolSign (x i)) TauCeti.Probability.rademacherMeasure
      (uniformBoolCubeMeasure (Fin n)) :=
  hasLaw_boolSign_uniform.fun_comp (measurePreserving_eval_uniformBoolCubeMeasure i).hasLaw

private lemma iIndepFun_boolSign_eval_uniformBoolCubeMeasure (n : ℕ) :
    iIndepFun (fun (i : Fin n) (x : Hypercube n) ↦ boolSign (x i))
      (uniformBoolCubeMeasure (Fin n)) := by
  have : IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset Bool)) :=
    ⟨by
      simp only [Measure.uniformOfFinset_apply, Set.mem_univ, Finset.filter_true, Finset.card_univ,
        Fintype.card_bool, Nat.cast_ofNat]
      exact ENNReal.div_self (by norm_num) (by norm_num)⟩
  rw [uniformBoolCubeMeasure_def]
  exact iIndepFun_pi fun _ ↦ Measurable.of_discrete.aemeasurable

private lemma max_sub_two_add_max_neg_sub_two (u : ℝ) :
    max (u - 2) 0 + max (-u - 2) 0 = max (|u| - 2) 0 := by
  by_cases hu : 0 ≤ u
  · have hneg : -u - 2 ≤ 0 := by linarith
    rw [abs_of_nonneg hu, max_eq_right hneg, add_zero]
  · have hle : u ≤ 0 := le_of_not_ge hu
    have hpos : u - 2 ≤ 0 := by linarith
    rw [abs_of_nonpos hle, max_eq_right hpos, zero_add]

private lemma integral_max_signSum_sub_two {n : ℕ} (a : Fin n → ℝ) :
    ∫ x, max ((∑ i, boolSign (x i) * a i) - 2) 0 ∂(uniformBoolCubeMeasure (Fin n)) =
      (1 / 2 : ℝ) *
        ∫ x, max (|∑ i, boolSign (x i) * a i| - 2) 0 ∂(uniformBoolCubeMeasure (Fin n)) := by
  let P := uniformBoolCubeMeasure (Fin n)
  let X : Hypercube n → ℝ := fun x ↦ ∑ i, boolSign (x i) * a i
  let flipAll : Hypercube n ≃ Hypercube n :=
    Equiv.piCongrRight fun _ ↦
      { toFun := Bool.not
        invFun := Bool.not
        left_inv := Bool.not_not
        right_inv := Bool.not_not }
  have hXneg : ∀ x : Hypercube n, X (flipAll x) = -X x := by
    intro x
    simp [X, flipAll, boolSign_not, neg_mul, Finset.sum_neg_distrib]
  have hflipInt : ∫ x, max (X x - 2) 0 ∂P = ∫ x, max (-X x - 2) 0 ∂P := by
    change ∫ x, max (X x - 2) 0 ∂(uniformBoolCubeMeasure (Fin n)) =
      ∫ x, max (-X x - 2) 0 ∂(uniformBoolCubeMeasure (Fin n))
    rw [integral_uniformBoolCubeMeasure, integral_uniformBoolCubeMeasure, smul_eq_mul,
      smul_eq_mul]
    congr 1
    exact Fintype.sum_equiv flipAll (fun x ↦ max (X x - 2) 0)
      (fun x ↦ max (-X x - 2) 0) fun x ↦ by rw [hXneg x, neg_neg]
  have hadd : ∫ x, max (X x - 2) 0 ∂P + ∫ x, max (-X x - 2) 0 ∂P =
      ∫ x, max (|X x| - 2) 0 ∂P := by
    rw [← integral_add (integrable_uniformBoolCubeMeasure _) (integrable_uniformBoolCubeMeasure _)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    exact max_sub_two_add_max_neg_sub_two (X x)
  linarith

private lemma integral_indicatorReal_mul_signSum {n : ℕ} (F : Finset (Hypercube n))
    (a : Fin n → ℝ) :
    ∫ x, indicatorReal F x * (∑ i, boolSign (x i) * a i) ∂(uniformBoolCubeMeasure (Fin n)) =
      ∑ i, a i * fourierCoeff (indicatorReal F) {i} := by
  rw [integral_uniformBoolCubeMeasure, Fintype.card_fin, smul_eq_mul]
  have hsum : (∑ x : Hypercube n, indicatorReal F x * ∑ i, boolSign (x i) * a i) =
      ∑ i : Fin n, a i * ∑ x : Hypercube n, indicatorReal F x * walshChar {i} x := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
    rw [walshChar_singleton]
    ring
  rw [hsum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [fourierCoeff_def, walshCoeff_def]
  ring

private lemma forall_eq_bool_of_fourierCoeff_eq_pm_eighth {n : ℕ} {F : Finset (Hypercube n)}
    (hF : 8 * F.card = 2 ^ n) {i : Fin n}
    (hi : 8 * fourierCoeff (indicatorReal F) {i} = 1 ∨
      8 * fourierCoeff (indicatorReal F) {i} = -1) :
    ∃ b : Bool, ∀ x ∈ F, x i = b := by
  have hcast : (8 : ℝ) * (F.card : ℝ) = (2 : ℝ) ^ n := by exact_mod_cast hF
  have hsum_coeff : ∑ x ∈ F, boolSign (x i) =
      (F.card : ℝ) * (8 * fourierCoeff (indicatorReal F) {i}) := by
    rw [fourierCoeff_singleton_indicatorReal]
    have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
    field_simp [h2]
    rw [← hcast]
    ring
  rcases hi with h1 | hm1
  · refine ⟨false, fun x hx ↦ ?_⟩
    rw [h1, mul_one] at hsum_coeff
    by_contra hne
    have hxtrue : x i = true := by cases hxi : x i <;> simp_all
    have hle : ∑ y ∈ F.erase x, boolSign (y i) ≤ ((F.erase x).card : ℝ) := by
      calc
        ∑ y ∈ F.erase x, boolSign (y i) ≤ ∑ _y ∈ F.erase x, (1 : ℝ) := by
          refine Finset.sum_le_sum fun y _ ↦ ?_
          cases y i <;> norm_num
        _ = ((F.erase x).card : ℝ) := by simp
    have hsplit := Finset.add_sum_erase F (fun y ↦ boolSign (y i)) hx
    have hcard : ((F.erase x).card : ℝ) + 1 = (F.card : ℝ) := by
      exact_mod_cast Finset.card_erase_add_one hx
    rw [hxtrue, boolSign_true] at hsplit
    linarith
  · refine ⟨true, fun x hx ↦ ?_⟩
    rw [hm1, mul_neg, mul_one] at hsum_coeff
    by_contra hne
    have hxfalse : x i = false := by cases hxi : x i <;> simp_all
    have hge : -((F.erase x).card : ℝ) ≤ ∑ y ∈ F.erase x, boolSign (y i) := by
      calc
        -((F.erase x).card : ℝ) = ∑ _y ∈ F.erase x, (-1 : ℝ) := by simp
        _ ≤ ∑ y ∈ F.erase x, boolSign (y i) := by
          refine Finset.sum_le_sum fun y _ ↦ ?_
          cases y i <;> norm_num
    have hsplit := Finset.add_sum_erase F (fun y ↦ boolSign (y i)) hx
    have hcard : ((F.erase x).card : ℝ) + 1 = (F.card : ℝ) := by
      exact_mod_cast Finset.card_erase_add_one hx
    rw [hxfalse, boolSign_false] at hsplit
    linarith

end HypercubeRademacherBridge

section LevelOneFourierBound

private lemma levelOneFourierWeight_eq_of_ge_density_one_eighth
    {n : ℕ} {F : Finset (Hypercube n)} (hF : 8 * F.card = 2 ^ n)
    (hM : 3 / 64 ≤ levelOneFourierWeight (indicatorReal F)) :
    levelOneFourierWeight (indicatorReal F) = 3 / 64 ∧ IsSubcubeWithDim (n - 3) F := by
  let f := indicatorReal F
  let M := levelOneFourierWeight f
  change 3 / 64 ≤ M at hM
  have hMpos : 0 < M := lt_of_lt_of_le (by norm_num) hM
  have hsqrt_ge : Real.sqrt 3 / 8 ≤ Real.sqrt M := by
    refine Real.le_sqrt_of_sq_le ?_
    calc
      (Real.sqrt 3 / 8) ^ 2 = (Real.sqrt 3) ^ 2 / 64 := by ring
      _ = 3 / 64 := by rw [Real.sq_sqrt (by norm_num)]
      _ ≤ M := hM
  have hsqrt_three_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_pos : 0 < Real.sqrt M := lt_of_lt_of_le (by positivity) hsqrt_ge
  let a : Fin n → ℝ := fun i ↦ Real.sqrt 3 * fourierCoeff f {i} / Real.sqrt M
  have hdens : (F.card : ℝ) / (2 : ℝ) ^ n = 1 / 8 :=
    (density_one_eighth_iff_nat F).mpr hF
  have ha_abs : ∀ i : Fin n, |a i| ≤ 1 := by
    intro i
    have hfc : |fourierCoeff f {i}| ≤ 1 / 8 := by
      simpa [f, hdens] using abs_fourierCoeff_singleton_indicatorReal_le F i
    rw [show a i = (Real.sqrt 3 / Real.sqrt M) * fourierCoeff f {i} by simp [a]; ring, abs_mul,
      abs_of_nonneg (by positivity)]
    calc
      (Real.sqrt 3 / Real.sqrt M) * |fourierCoeff f {i}|
          ≤ (Real.sqrt 3 / (Real.sqrt 3 / 8)) * (1 / 8) := by
            gcongr
      _ = 1 := by
            field_simp [hsqrt_three_pos.ne']
  have ha_sq : ∑ i : Fin n, (a i) ^ 2 = 3 := by
    have hsum_eq : ∑ i : Fin n, (a i) ^ 2 = (3 / M) * M := by
      simp_rw [a, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
        Real.sq_sqrt hMpos.le, ← Finset.sum_div, ← Finset.mul_sum]
      rw [← levelOneFourierWeight_def f]
      ring
    rw [hsum_eq, div_mul_cancel₀ _ hMpos.ne']
  have hsign := rademacher_sign_sum_le
    (iIndepFun_boolSign_eval_uniformBoolCubeMeasure n)
    (hasLaw_boolSign_eval_uniformBoolCubeMeasure n) ha_abs ha_sq
  let P := uniformBoolCubeMeasure (Fin n)
  let X : Hypercube n → ℝ := fun x ↦ ∑ i, boolSign (x i) * a i
  have hEX_f : ∫ x, f x * X x ∂P = Real.sqrt 3 * Real.sqrt M := by
    rw [integral_indicatorReal_mul_signSum F a]
    have hterm : ∀ i : Fin n, a i * fourierCoeff (indicatorReal F) {i} =
        (Real.sqrt 3 / Real.sqrt M) * (fourierCoeff (indicatorReal F) {i}) ^ 2 := fun i ↦ by
      simp only [a, f]
      ring
    simp_rw [hterm]
    rw [← Finset.mul_sum, ← levelOneFourierWeight_def (indicatorReal F)]
    calc
      (Real.sqrt 3 / Real.sqrt M) * M =
          (Real.sqrt 3 / Real.sqrt M) * (Real.sqrt M * Real.sqrt M) := by
        rw [Real.mul_self_sqrt hMpos.le]
      _ = Real.sqrt 3 * Real.sqrt M := by
        field_simp [hsqrt_pos.ne']
  have hpt : ∀ x : Hypercube n, f x * (X x - 2) ≤ max (X x - 2) 0 := by
    intro x
    by_cases hx : x ∈ F
    · simp only [f, indicatorReal_of_mem hx, one_mul]
      exact le_max_left _ _
    · simp only [f, indicatorReal_of_notMem hx, zero_mul]
      exact le_max_right _ _
  have hEf : ∫ x, f x ∂P = 1 / 8 := by
    simpa [f, hdens] using integral_indicatorReal_uniformBoolCubeMeasure F
  have hsplit : ∫ x, f x * X x ∂P = ∫ x, f x * (X x - 2) ∂P + 2 * ∫ x, f x ∂P := by
    have hlin : (fun x ↦ f x * X x) = (fun x ↦ f x * (X x - 2) + 2 * f x) := by
      ext x; ring
    rw [hlin, integral_add (integrable_uniformBoolCubeMeasure _)
      (integrable_uniformBoolCubeMeasure _), integral_const_mul]
  have hint_mono : ∫ x, f x * (X x - 2) ∂P ≤ ∫ x, max (X x - 2) 0 ∂P :=
    integral_mono (integrable_uniformBoolCubeMeasure _)
      (integrable_uniformBoolCubeMeasure _) hpt
  have hineq1 : Real.sqrt 3 * Real.sqrt M ≤
      (1 / 2 : ℝ) * ∫ x, max (|X x| - 2) 0 ∂P + 1 / 4 := by
    have hsym := integral_max_signSum_sub_two a
    linarith
  have hineq2 : (1 / 2 : ℝ) * ∫ x, max (|X x| - 2) 0 ∂P + 1 / 4 ≤ 3 / 8 := by
    linarith [hsign]
  have hprod_le : Real.sqrt 3 * Real.sqrt M ≤ Real.sqrt 3 * (Real.sqrt 3 / 8) := by
    have h3 : Real.sqrt 3 * (Real.sqrt 3 / 8) = 3 / 8 := by
      calc
        Real.sqrt 3 * (Real.sqrt 3 / 8) = (Real.sqrt 3 * Real.sqrt 3) / 8 := by ring
        _ = 3 / 8 := by rw [Real.mul_self_sqrt (by norm_num)]
    linarith
  have hsqrt_le : Real.sqrt M ≤ Real.sqrt 3 / 8 :=
    (mul_le_mul_iff_right₀ hsqrt_three_pos).mp hprod_le
  have hsqrt_eq : Real.sqrt M = Real.sqrt 3 / 8 := le_antisymm hsqrt_le hsqrt_ge
  have hM_eq : M = 3 / 64 := by
    rw [← Real.sq_sqrt hMpos.le, hsqrt_eq, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  refine ⟨hM_eq, ?_⟩
  have hmax_eq : ∫ x, max (|X x| - 2) 0 ∂P = 1 / 4 := by
    have hprod_eq : Real.sqrt 3 * Real.sqrt M = 3 / 8 := by
      rw [hsqrt_eq]
      calc
        Real.sqrt 3 * (Real.sqrt 3 / 8) = (Real.sqrt 3 * Real.sqrt 3) / 8 := by ring
        _ = 3 / 8 := by rw [Real.mul_self_sqrt (by norm_num)]
    linarith
  obtain ⟨S, hScard, hSpm, _⟩ := (rademacher_sign_sum_eq_iff
    (iIndepFun_boolSign_eval_uniformBoolCubeMeasure n)
    (hasLaw_boolSign_eval_uniformBoolCubeMeasure n) ha_abs ha_sq).mp hmax_eq
  have hcoeff_pm : ∀ i : S,
      8 * fourierCoeff f {i.1} = 1 ∨ 8 * fourierCoeff f {i.1} = -1 := by
    intro i
    have hai : a i.1 = 8 * fourierCoeff f {i.1} := by
      dsimp [a]
      rw [hsqrt_eq]
      field_simp [hsqrt_three_pos.ne']
    simpa [hai] using hSpm i.1 i.2
  choose b hb using fun i : S ↦ forall_eq_bool_of_fourierCoeff_eq_pm_eighth hF (hcoeff_pm i)
  let C : Finset (Hypercube n) := Finset.univ.filter (fun x ↦ ∀ i : S, x i.1 = b i)
  have hFC : F ⊆ C := fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ x, fun i ↦ hb i x hx⟩
  obtain ⟨hn3, hFcard⟩ := (density_one_eighth_iff_three_le F).mp hF
  have hCsub : IsSubcubeWithDim (n - 3) C := by
    rw [isSubcubeWithDim_iff_exists_fixed (Nat.sub_le n 3) C]
    refine ⟨S, b, by omega, ?_⟩
    ext x
    simp [C]
  have hCcard : C.card = 2 ^ (n - 3) := hCsub.card_eq
  have hFeqC : F = C := Finset.eq_of_subset_of_card_le hFC (by omega)
  rwa [hFeqC]

/-- **Level-1 Fourier Weight Bound at Density $1 / 8$**: for $\mathcal{F} \subseteq \{0, 1\}^n$
with $8 |\mathcal{F}| = 2^n$, $W_1[1_{\mathcal{F}}] \le \frac{3}{64}$, with equality if and only
if $\mathcal{F}$ is an $(n - 3)$-dimensional subcube of $\{0, 1\}^n$. -/
theorem levelOneFourierWeight_le_of_density_one_eighth {n : ℕ} {F : Finset (Hypercube n)}
    (hF : 8 * F.card = 2 ^ n) :
    levelOneFourierWeight (indicatorReal F) ≤ 3 / 64 ∧
      (levelOneFourierWeight (indicatorReal F) = 3 / 64 ↔ IsSubcubeWithDim (n - 3) F) := by
  have hconv : IsSubcubeWithDim (n - 3) F → levelOneFourierWeight (indicatorReal F) = 3 / 64 := by
    intro hsub
    obtain ⟨hn3, _⟩ := (density_one_eighth_iff_three_le F).mp hF
    have havg1 : avgHammingDist F = ((n - 3 : ℕ) : ℝ) / 2 := avgHammingDist_subcube hsub
    have havg2 : avgHammingDist F = (n : ℝ) / 2 - 32 * levelOneFourierWeight (indicatorReal F) :=
      avgHammingDist_eq_of_density_one_eighth hF
    have hcast : ((n - 3 : ℕ) : ℝ) = (n : ℝ) - 3 := by
      rw [Nat.cast_sub hn3]
      norm_num
    linarith
  by_cases hM : 3 / 64 ≤ levelOneFourierWeight (indicatorReal F)
  · obtain ⟨hMeq, hsub⟩ := levelOneFourierWeight_eq_of_ge_density_one_eighth hF hM
    exact ⟨hMeq.le, ⟨fun _ ↦ hsub, fun _ ↦ hMeq⟩⟩
  · push Not at hM
    exact ⟨hM.le, ⟨fun heq ↦ absurd heq hM.ne, fun hsub ↦ absurd (hconv hsub) hM.ne⟩⟩

/-- **Level-1 Fourier Weight Bound (Expectation Form)**: for $f = 1_{\mathcal{F}}$ with
$\mathbb{E}[f] = \frac{1}{8}$ under the uniform hypercube measure, $W_1[f] \le \frac{3}{64}$
and equality characterizes $(n - 3)$-dimensional subcubes. -/
theorem levelOneFourierWeight_le_of_integral_eq_one_eighth {n : ℕ} {F : Finset (Hypercube n)}
    (hE : ∫ x, indicatorReal F x ∂(uniformBoolCubeMeasure (Fin n)) = 1 / 8) :
    levelOneFourierWeight (indicatorReal F) ≤ 3 / 64 ∧
      (levelOneFourierWeight (indicatorReal F) = 3 / 64 ↔ IsSubcubeWithDim (n - 3) F) := by
  rw [integral_indicatorReal_uniformBoolCubeMeasure, density_one_eighth_iff_nat] at hE
  exact levelOneFourierWeight_le_of_density_one_eighth hE

end LevelOneFourierBound

section MainTheorem

/-- **Main Theorem (Density $1 / 8$ Average Hamming Distance)**: every subset
$\mathcal{F} \subseteq \{0, 1\}^n$ with density $1 / 8$ ($8 |\mathcal{F}| = 2^n$) has average
pairwise Hamming distance at least $\frac{n - 3}{2}$, with equality if and only if
$\mathcal{F}$ is an $(n - 3)$-dimensional subcube of $\{0, 1\}^n$. -/
theorem avgHammingDist_ge_of_density_one_eighth {n : ℕ} {F : Finset (Hypercube n)}
    (hF : 8 * F.card = 2 ^ n) :
    ((n : ℝ) - 3) / 2 ≤ avgHammingDist F ∧
      (avgHammingDist F = ((n : ℝ) - 3) / 2 ↔ IsSubcubeWithDim (n - 3) F) := by
  have havg := avgHammingDist_eq_of_density_one_eighth hF
  obtain ⟨hle, heq⟩ := levelOneFourierWeight_le_of_density_one_eighth hF
  refine ⟨by linarith, ?_⟩
  rw [← heq]
  constructor <;> intro h <;> linarith

/-- **Main Theorem (Explicit Size $|\mathcal{F}| = 2^{n - 3}$ for $n \ge 3$)**: every subset
$\mathcal{F} \subseteq \{0, 1\}^n$ of cardinality $2^{n - 3}$ for $n \ge 3$ has average
pairwise Hamming distance at least $\frac{n - 3}{2}$, with equality if and only if
$\mathcal{F}$ is an $(n - 3)$-dimensional subcube of $\{0, 1\}^n$. -/
theorem avgHammingDist_ge_of_card_eq_two_pow_sub_three {n : ℕ} (hn : 3 ≤ n)
    {F : Finset (Hypercube n)} (hF : F.card = 2 ^ (n - 3)) :
    ((n : ℝ) - 3) / 2 ≤ avgHammingDist F ∧
      (avgHammingDist F = ((n : ℝ) - 3) / 2 ↔ IsSubcubeWithDim (n - 3) F) :=
  avgHammingDist_ge_of_density_one_eighth ((density_one_eighth_iff_three_le F).mpr ⟨hn, hF⟩)

private lemma exists_subcube_codim_three {n : ℕ} (hn : 3 ≤ n) :
    ∃ C : Finset (Hypercube n), C.card = 2 ^ (n - 3) ∧ IsSubcubeWithDim (n - 3) C := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  let i₂ : Fin n := ⟨2, by omega⟩
  let Q : Finset (Fin n) := {i₀, i₁, i₂}
  have h01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  have h02 : i₀ ≠ i₂ := by simp [i₀, i₂, Fin.ext_iff]
  have h12 : i₁ ≠ i₂ := by simp [i₁, i₂, Fin.ext_iff]
  have hQcard : Q.card = 3 := by
    dsimp [Q]
    rw [Finset.card_insert_of_notMem (by simp [h01, h02]),
      Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]
  let C : Finset (Hypercube n) := Finset.univ.filter fun x ↦ ∀ i : Q, x i.1 = false
  have hCsub : IsSubcubeWithDim (n - 3) C := by
    rw [isSubcubeWithDim_iff_exists_fixed (Nat.sub_le n 3) C]
    refine ⟨Q, fun _ ↦ false, by omega, ?_⟩
    ext x
    simp [C]
  exact ⟨C, hCsub.card_eq, hCsub⟩

/-- **Exact Minimum Average Hamming Distance**: for all $n \ge 3$,
$\beta(n, 2^{n - 3}) = \frac{n - 3}{2}$. -/
theorem minAvgHammingDist_density_one_eighth {n : ℕ} (hn : 3 ≤ n) :
    minAvgHammingDist n (2 ^ (n - 3)) = ((n : ℝ) - 3) / 2 := by
  obtain ⟨C, hCcard, hCsub⟩ := exists_subcube_codim_three hn
  have hle : minAvgHammingDist n (2 ^ (n - 3)) ≤ ((n : ℝ) - 3) / 2 := by
    have hsub_avg : avgHammingDist C = ((n : ℝ) - 3) / 2 := by
      rw [avgHammingDist_subcube hCsub, Nat.cast_sub hn]
      norm_num
    rw [← hsub_avg]
    exact minAvgHammingDist_le hCcard
  have hge : ((n : ℝ) - 3) / 2 ≤ minAvgHammingDist n (2 ^ (n - 3)) := by
    rw [minAvgHammingDist_def]
    refine le_csInf ⟨avgHammingDist C, C, hCcard, rfl⟩ ?_
    rintro _ ⟨F, hFcard, rfl⟩
    exact (avgHammingDist_ge_of_card_eq_two_pow_sub_three hn hFcard).1
  exact le_antisymm hle hge

end MainTheorem

section ConcreteWitnesses

/-- Concrete $1$-dimensional subcube of $\{0, 1\}^4$ (fixing the first three coordinates to
`false`), having cardinality $2 = 2^{4 - 3}$ and density $1 / 8$. -/
def subcubeWitnessFour : Finset (Hypercube 4) :=
  Finset.univ.filter fun x : Hypercube 4 ↦ x 0 = false ∧ x 1 = false ∧ x 2 = false

/-- Non-vacuity witness for $n = 4$: `subcubeWitnessFour` has density $1 / 8$, is a
$1$-dimensional subcube, achieves average pairwise Hamming distance $1 / 2$, and attains level-$1$
Fourier weight $3 / 64$. -/
theorem subcubeWitnessFour_spec :
    8 * subcubeWitnessFour.card = 2 ^ 4 ∧
      IsSubcubeWithDim 1 subcubeWitnessFour ∧
      avgHammingDist subcubeWitnessFour = 1 / 2 ∧
      levelOneFourierWeight (indicatorReal subcubeWitnessFour) = 3 / 64 := by
  let Q : Finset (Fin 4) := {0, 1, 2}
  have hQcard : Q.card = 3 := by decide
  have hsub : IsSubcubeWithDim 1 subcubeWitnessFour := by
    rw [isSubcubeWithDim_iff_exists_fixed (by norm_num : 1 ≤ 4) subcubeWitnessFour]
    refine ⟨Q, fun _ ↦ false, by omega, ?_⟩
    ext x
    simp only [Finset.mem_coe, subcubeWitnessFour, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq, Subtype.forall, Q, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h0, h1, h2⟩ i hi
      rcases hi with rfl | rfl | rfl <;> assumption
    · intro h
      exact ⟨h 0 (Or.inl rfl), h 1 (Or.inr (Or.inl rfl)), h 2 (Or.inr (Or.inr rfl))⟩
  have hcard : subcubeWitnessFour.card = 2 := by simpa using hsub.card_eq
  have hdens : 8 * subcubeWitnessFour.card = 2 ^ 4 := by rw [hcard]; norm_num
  have havg : avgHammingDist subcubeWitnessFour = 1 / 2 := by
    simpa using avgHammingDist_subcube hsub
  have hw1 : levelOneFourierWeight (indicatorReal subcubeWitnessFour) = 3 / 64 := by
    have hred := avgHammingDist_eq_of_density_one_eighth hdens
    rw [havg] at hred
    linarith
  exact ⟨hdens, hsub, havg, hw1⟩

/-- Concrete non-subcube subset $\{0000, 1111\} \subseteq \{0, 1\}^4$ of density $1 / 8$. -/
def nonSubcubeWitnessFour : Finset (Hypercube 4) :=
  {fun _ ↦ false, fun _ ↦ true}

/-- Strict-inequality witness for $n = 4$: `nonSubcubeWitnessFour` has density $1 / 8$, is not a
$1$-dimensional subcube, and has average pairwise Hamming distance $2 > 1 / 2$. -/
theorem nonSubcubeWitnessFour_spec :
    8 * nonSubcubeWitnessFour.card = 2 ^ 4 ∧
      ¬ IsSubcubeWithDim 1 nonSubcubeWitnessFour ∧
      avgHammingDist nonSubcubeWitnessFour = 2 ∧
      (1 / 2 : ℝ) < avgHammingDist nonSubcubeWitnessFour := by
  let x₀ : Hypercube 4 := fun _ ↦ false
  let x₁ : Hypercube 4 := fun _ ↦ true
  have hne : x₀ ≠ x₁ := fun h ↦ Bool.false_ne_true (congrFun h 0)
  have hcard : nonSubcubeWitnessFour.card = 2 := by
    dsimp [nonSubcubeWitnessFour]
    exact Finset.card_pair hne
  have hdens : 8 * nonSubcubeWitnessFour.card = 2 ^ 4 := by rw [hcard]; norm_num
  have hham : hammingDist x₀ x₁ = 4 := by
    simp only [hammingDist, x₀, x₁, ne_eq, Bool.false_eq_true, not_false_eq_true,
      Finset.filter_true, Finset.card_univ, Fintype.card_fin]
  have havg : avgHammingDist nonSubcubeWitnessFour = 2 := by
    rw [avgHammingDist_eq_sum, hcard]
    have hsum : (∑ x ∈ nonSubcubeWitnessFour, ∑ y ∈ nonSubcubeWitnessFour,
        (hammingDist x y : ℝ)) = 8 := by
      dsimp [nonSubcubeWitnessFour]
      rw [Finset.sum_pair hne, Finset.sum_pair hne, Finset.sum_pair hne, hammingDist_self,
        hammingDist_self, hammingDist_comm x₁ x₀, hham]
      norm_num
    rw [hsum]
    norm_num
  have hnot : ¬ IsSubcubeWithDim 1 nonSubcubeWitnessFour := by
    intro hsub
    have heq : avgHammingDist nonSubcubeWitnessFour = 1 / 2 := by
      simpa using avgHammingDist_subcube hsub
    linarith
  exact ⟨hdens, hnot, havg, by linarith⟩

end ConcreteWitnesses

end Papers.arxiv_2610_40486
