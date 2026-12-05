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

public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2610_40486.Basic
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Concluding Remarks: Density-1/16 Conjecture and Weighted Hamming Sums

Formalization of Section 3 (Concluding Remarks) of Fang and Huang (`arXiv:2610.40486v1`):
the conjectured Rademacher sign-sum bound for $\sum_{i=1}^n a_i^2 = 4$, its conditional
consequence for the level-$1$ Fourier weight and average pairwise Hamming distance of subsets of
$\{0, 1\}^n$ of density $1/16$, the weighted Hamming sum $W(\mathcal{F})$, and the two open
subcube-minimization questions.

## Main declarations

- `Papers.arxiv_2610_40486.densityOneSixteenthSignSumConjecture`: conjectured sharp bound
  $\mathbb{E}[(|\sum_i \varepsilon_i a_i| - 3)_+] \le 1/8$ for independent Rademacher signs
  when $|a_i| \le 1$ and $\sum_i a_i^2 = 4$.
- `Papers.arxiv_2610_40486.levelOneFourierWeight_le_of_density_one_sixteenth`: conditional
  level-$1$ Fourier bound $W_1[1_{\mathcal{F}}] \le 1/64$ at density $1/16$ with subcube
  equality characterization.
- `Papers.arxiv_2610_40486.avgHammingDist_ge_of_density_one_sixteenth`: conditional average
  pairwise Hamming distance lower bound $(n - 4)/2$ at density $1/16$.
- `Papers.arxiv_2610_40486.weightedHammingSum`,
  `Papers.arxiv_2610_40486.weightedHammingSum_id`,
  `Papers.arxiv_2610_40486.weightedHammingSum_edgeIndicator`: weighted Hamming sum
  $W(\mathcal{F}) = \sum_{x, y \in \mathcal{F}} w(d_H(x, y))$ and its specializations to average
  Hamming distance and induced hypercube edge counts.
- `Papers.arxiv_2610_40486.concaveWeightedSubcubeMinQuestion`,
  `Papers.arxiv_2610_40486.IsAllDimWeightedSubcubeMinimizer`,
  `Papers.arxiv_2610_40486.isAllDimWeightedSubcubeMinimizer_const`: open questions on subcube
  minimization of $W(\mathcal{F})$ and constant-weight sanity theorem.

## Source correspondence

- `main.tex` (`arXiv:2610.40486v1`), Section 3 (`228-250`):
  - `main.tex:230-234`: `densityOneSixteenthSignSumConjecture`.
  - `main.tex:229, 235`: `levelOneFourierWeight_le_of_density_one_sixteenth`,
    `avgHammingDist_ge_of_density_one_sixteenth`.
  - `main.tex:237-241`: `weightedHammingSum`, `weightedHammingSum_id`,
    `weightedHammingSum_edgeIndicator`.
  - `main.tex:243-245`: `concaveWeightedSubcubeMinQuestion`.
  - `main.tex:248-250`: `IsAllDimWeightedSubcubeMinimizer`,
    `isAllDimWeightedSubcubeMinimizer_const`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_40486

open CommunicationComplexity MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

section DensityOneSixteenthConjecture

/-- Conjectured Rademacher sign-sum bound (`arXiv:2610.40486v1`, Section 3): for independent
Rademacher random variables $\varepsilon_1, \dots, \varepsilon_n$ and real coefficients $a_i$
with $|a_i| \le 1$ and $\sum_{i=1}^n a_i^2 = 4$,
$\mathbb{E}[(|\sum_i \varepsilon_i a_i| - 3)_+] \le 1/8$, with equality if and only if
exactly four $a_i$ equal $\pm 1$ and the remaining coefficients vanish. -/
def densityOneSixteenthSignSumConjecture : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (n : ℕ) (ε : Fin n → Ω → ℝ),
    iIndepFun ε P →
    (∀ i : Fin n, HasLaw (ε i) TauCeti.Probability.rademacherMeasure P) →
    ∀ (a : Fin n → ℝ), (∀ i, |a i| ≤ 1) → (∑ i, (a i) ^ 2 = 4) →
      ∫ ω, max (|∑ i, ε i ω * a i| - 3) 0 ∂P ≤ 1 / 8 ∧
        (∫ ω, max (|∑ i, ε i ω * a i| - 3) 0 ∂P = 1 / 8 ↔
          ∃ S : Finset (Fin n), S.card = 4 ∧
            (∀ i ∈ S, a i = 1 ∨ a i = -1) ∧ (∀ i ∉ S, a i = 0))

/-- Definitional unfolding of `densityOneSixteenthSignSumConjecture`. -/
lemma densityOneSixteenthSignSumConjecture_def :
    densityOneSixteenthSignSumConjecture =
      (∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (n : ℕ) (ε : Fin n → Ω → ℝ),
        iIndepFun ε P →
        (∀ i : Fin n, HasLaw (ε i) TauCeti.Probability.rademacherMeasure P) →
        ∀ (a : Fin n → ℝ), (∀ i, |a i| ≤ 1) → (∑ i, (a i) ^ 2 = 4) →
          ∫ ω, max (|∑ i, ε i ω * a i| - 3) 0 ∂P ≤ 1 / 8 ∧
            (∫ ω, max (|∑ i, ε i ω * a i| - 3) 0 ∂P = 1 / 8 ↔
              ∃ S : Finset (Fin n), S.card = 4 ∧
                (∀ i ∈ S, a i = 1 ∨ a i = -1) ∧ (∀ i ∉ S, a i = 0))) := by
  unfold densityOneSixteenthSignSumConjecture
  rfl

/-- Characterization of `densityOneSixteenthSignSumConjecture`. -/
@[simp, grind =]
lemma densityOneSixteenthSignSumConjecture_iff :
    densityOneSixteenthSignSumConjecture ↔
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (n : ℕ) (ε : Fin n → Ω → ℝ),
        iIndepFun ε P →
        (∀ i : Fin n, HasLaw (ε i) TauCeti.Probability.rademacherMeasure P) →
        ∀ (a : Fin n → ℝ), (∀ i, |a i| ≤ 1) → (∑ i, (a i) ^ 2 = 4) →
          ∫ ω, max (|∑ i, ε i ω * a i| - 3) 0 ∂P ≤ 1 / 8 ∧
            (∫ ω, max (|∑ i, ε i ω * a i| - 3) 0 ∂P = 1 / 8 ↔
              ∃ S : Finset (Fin n), S.card = 4 ∧
                (∀ i ∈ S, a i = 1 ∨ a i = -1) ∧ (∀ i ∉ S, a i = 0)) := by
  unfold densityOneSixteenthSignSumConjecture
  rfl

private lemma density_one_sixteenth_iff_four_le {n : ℕ} (F : Finset (Hypercube n)) :
    16 * F.card = 2 ^ n ↔ 4 ≤ n ∧ F.card = 2 ^ (n - 4) := by
  constructor
  · intro h
    have hn : 4 ≤ n := by
      by_contra! hlt
      interval_cases n <;> omega
    refine ⟨hn, ?_⟩
    have hpow : 2 ^ n = 16 * 2 ^ (n - 4) := by
      calc
        2 ^ n = 2 ^ (4 + (n - 4)) := by rw [Nat.add_sub_cancel' hn]
        _ = 16 * 2 ^ (n - 4) := by rw [pow_add]; norm_num
    omega
  · rintro ⟨hn, hcard⟩
    rw [hcard]
    calc
      16 * 2 ^ (n - 4) = 2 ^ 4 * 2 ^ (n - 4) := by norm_num
      _ = 2 ^ (4 + (n - 4)) := (pow_add 2 4 (n - 4)).symm
      _ = 2 ^ n := by rw [Nat.add_sub_cancel' hn]

private lemma nonempty_of_density_one_sixteenth {n : ℕ} {F : Finset (Hypercube n)}
    (hF : 16 * F.card = 2 ^ n) : F.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro h0
  rw [h0, Finset.card_empty, mul_zero] at hF
  exact absurd hF.symm (by positivity)

private lemma avgHammingDist_eq_of_density_one_sixteenth {n : ℕ} {F : Finset (Hypercube n)}
    (hF : 16 * F.card = 2 ^ n) :
    avgHammingDist F = (n : ℝ) / 2 - 128 * levelOneFourierWeight (indicatorReal F) := by
  have hne : F.Nonempty := nonempty_of_density_one_sixteenth hF
  have hratio : (2 : ℝ) ^ n / (F.card : ℝ) = 16 := by
    have hFpos : (F.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hne.card_pos.ne'
    have hcast : (16 : ℝ) * (F.card : ℝ) = (2 : ℝ) ^ n := by exact_mod_cast hF
    field_simp [hFpos]
    linarith
  rw [avgHammingDist_eq_of_nonempty hne, hratio]
  ring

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

private lemma max_sub_add_max_neg_sub (u : ℝ) :
    max (u - 3) 0 + max (-u - 3) 0 = max (|u| - 3) 0 := by
  by_cases hu : 0 ≤ u
  · have hneg : -u - 3 ≤ 0 := by linarith
    rw [abs_of_nonneg hu, max_eq_right hneg, add_zero]
  · have hle : u ≤ 0 := le_of_not_ge hu
    have hpos : u - 3 ≤ 0 := by linarith
    rw [abs_of_nonpos hle, max_eq_right hpos, zero_add]

private lemma integral_max_signSum_sub_three {n : ℕ} (a : Fin n → ℝ) :
    ∫ x, max ((∑ i, boolSign (x i) * a i) - 3) 0 ∂(uniformBoolCubeMeasure (Fin n)) =
      (1 / 2 : ℝ) *
        ∫ x, max (|∑ i, boolSign (x i) * a i| - 3) 0 ∂(uniformBoolCubeMeasure (Fin n)) := by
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
  have hflipInt : ∫ x, max (X x - 3) 0 ∂P = ∫ x, max (-X x - 3) 0 ∂P := by
    change ∫ x, max (X x - 3) 0 ∂(uniformBoolCubeMeasure (Fin n)) =
      ∫ x, max (-X x - 3) 0 ∂(uniformBoolCubeMeasure (Fin n))
    rw [integral_uniformBoolCubeMeasure, integral_uniformBoolCubeMeasure, smul_eq_mul,
      smul_eq_mul]
    congr 1
    exact Fintype.sum_equiv flipAll (fun x ↦ max (X x - 3) 0)
      (fun x ↦ max (-X x - 3) 0) fun x ↦ by rw [hXneg x, neg_neg]
  have hadd : ∫ x, max (X x - 3) 0 ∂P + ∫ x, max (-X x - 3) 0 ∂P =
      ∫ x, max (|X x| - 3) 0 ∂P := by
    rw [← integral_add (integrable_uniformBoolCubeMeasure _) (integrable_uniformBoolCubeMeasure _)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    exact max_sub_add_max_neg_sub (X x)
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

private lemma forall_eq_bool_of_fourierCoeff_eq_pm_density {n : ℕ} {F : Finset (Hypercube n)}
    (hF : 16 * F.card = 2 ^ n) {i : Fin n}
    (hi : 16 * fourierCoeff (indicatorReal F) {i} = 1 ∨
      16 * fourierCoeff (indicatorReal F) {i} = -1) :
    ∃ b : Bool, ∀ x ∈ F, x i = b := by
  have hcast : (16 : ℝ) * (F.card : ℝ) = (2 : ℝ) ^ n := by exact_mod_cast hF
  have hsum_coeff : ∑ x ∈ F, boolSign (x i) =
      (F.card : ℝ) * (16 * fourierCoeff (indicatorReal F) {i}) := by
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

private lemma levelOneFourierWeight_eq_of_ge_density_one_sixteenth
    (hConj : densityOneSixteenthSignSumConjecture) {n : ℕ} {F : Finset (Hypercube n)}
    (hF : 16 * F.card = 2 ^ n) (hM : 1 / 64 ≤ levelOneFourierWeight (indicatorReal F)) :
    levelOneFourierWeight (indicatorReal F) = 1 / 64 ∧ IsSubcubeWithDim (n - 4) F := by
  let f := indicatorReal F
  let M := levelOneFourierWeight f
  change 1 / 64 ≤ M at hM
  have hMpos : 0 < M := lt_of_lt_of_le (by norm_num) hM
  have hsqrt_ge : 1 / 8 ≤ Real.sqrt M :=
    Real.le_sqrt_of_sq_le (by linarith : (1 / 8 : ℝ) ^ 2 ≤ M)
  have hsqrt_pos : 0 < Real.sqrt M := lt_of_lt_of_le (by norm_num) hsqrt_ge
  let a : Fin n → ℝ := fun i ↦ 2 * fourierCoeff f {i} / Real.sqrt M
  have hdens : (F.card : ℝ) / (2 : ℝ) ^ n = 1 / 16 := by
    have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
    have hcast : (16 : ℝ) * (F.card : ℝ) = (2 : ℝ) ^ n := by exact_mod_cast hF
    field_simp [h2]
    linarith
  have ha_abs : ∀ i : Fin n, |a i| ≤ 1 := by
    intro i
    have hfc : |fourierCoeff f {i}| ≤ 1 / 16 := by
      simpa [f, hdens] using abs_fourierCoeff_singleton_indicatorReal_le F i
    rw [show a i = (2 / Real.sqrt M) * fourierCoeff f {i} by simp [a]; ring, abs_mul,
      abs_of_nonneg (by positivity)]
    calc
      (2 / Real.sqrt M) * |fourierCoeff f {i}| ≤ (2 / (1 / 8)) * (1 / 16) := by
        gcongr
      _ = 1 := by norm_num
  have ha_sq : ∑ i : Fin n, (a i) ^ 2 = 4 := by
    have hsum_eq : ∑ i : Fin n, (a i) ^ 2 = (4 / M) * M := by
      simp_rw [a, div_pow, mul_pow, Real.sq_sqrt hMpos.le, ← Finset.sum_div, ← Finset.mul_sum]
      rw [← levelOneFourierWeight_def f]
      ring
    rw [hsum_eq, div_mul_cancel₀ _ hMpos.ne']
  have hsign := (hConj (Hypercube n) (uniformBoolCubeMeasure (Fin n)) n
    (fun i x ↦ boolSign (x i)) (iIndepFun_boolSign_eval_uniformBoolCubeMeasure n)
    (hasLaw_boolSign_eval_uniformBoolCubeMeasure n) a ha_abs ha_sq)
  let P := uniformBoolCubeMeasure (Fin n)
  let X : Hypercube n → ℝ := fun x ↦ ∑ i, boolSign (x i) * a i
  have hEX_f : ∫ x, f x * X x ∂P = 2 * Real.sqrt M := by
    rw [integral_indicatorReal_mul_signSum F a]
    have hterm : ∀ i : Fin n, a i * fourierCoeff (indicatorReal F) {i} =
        (2 / Real.sqrt M) * (fourierCoeff (indicatorReal F) {i}) ^ 2 := fun i ↦ by
      simp only [a, f]
      ring
    simp_rw [hterm]
    rw [← Finset.mul_sum, ← levelOneFourierWeight_def (indicatorReal F)]
    calc
      (2 / Real.sqrt M) * M = (2 / Real.sqrt M) * (Real.sqrt M * Real.sqrt M) := by
        rw [Real.mul_self_sqrt hMpos.le]
      _ = 2 * Real.sqrt M := by
        field_simp [hsqrt_pos.ne']
  have hpt : ∀ x : Hypercube n, f x * (X x - 3) ≤ max (X x - 3) 0 := by
    intro x
    by_cases hx : x ∈ F
    · simp only [f, indicatorReal_of_mem hx, one_mul]
      exact le_max_left _ _
    · simp only [f, indicatorReal_of_notMem hx, zero_mul]
      exact le_max_right _ _
  have hEf : ∫ x, f x ∂P = 1 / 16 := by
    simpa [f, hdens] using integral_indicatorReal_uniformBoolCubeMeasure F
  have hsplit : ∫ x, f x * X x ∂P = ∫ x, f x * (X x - 3) ∂P + 3 * ∫ x, f x ∂P := by
    have hlin : (fun x ↦ f x * X x) = (fun x ↦ f x * (X x - 3) + 3 * f x) := by
      ext x; ring
    rw [hlin, integral_add (integrable_uniformBoolCubeMeasure _)
      (integrable_uniformBoolCubeMeasure _), integral_const_mul]
  have hint_mono : ∫ x, f x * (X x - 3) ∂P ≤ ∫ x, max (X x - 3) 0 ∂P :=
    integral_mono (integrable_uniformBoolCubeMeasure _)
      (integrable_uniformBoolCubeMeasure _) hpt
  have hineq1 : 2 * Real.sqrt M ≤
      (1 / 2 : ℝ) * ∫ x, max (|X x| - 3) 0 ∂P + 3 / 16 := by
    have hsym := integral_max_signSum_sub_three a
    linarith
  have hineq2 : (1 / 2 : ℝ) * ∫ x, max (|X x| - 3) 0 ∂P + 3 / 16 ≤ 1 / 4 := by
    linarith [hsign.1]
  have hsqrt_le : Real.sqrt M ≤ 1 / 8 := by linarith
  have hsqrt_eq : Real.sqrt M = 1 / 8 := le_antisymm hsqrt_le hsqrt_ge
  have hM_eq : M = 1 / 64 := by
    rw [← Real.sq_sqrt hMpos.le, hsqrt_eq]
    norm_num
  refine ⟨hM_eq, ?_⟩
  have hmax_eq : ∫ x, max (|X x| - 3) 0 ∂P = 1 / 8 := by linarith
  obtain ⟨S, hScard, hSpm, _⟩ := hsign.2.mp hmax_eq
  have hcoeff_pm : ∀ i : S,
      16 * fourierCoeff f {i.1} = 1 ∨ 16 * fourierCoeff f {i.1} = -1 := by
    intro i
    have hai : a i.1 = 16 * fourierCoeff f {i.1} := by
      simp only [a, hsqrt_eq]
      ring
    simpa [hai] using hSpm i.1 i.2
  choose b hb using fun i : S ↦ forall_eq_bool_of_fourierCoeff_eq_pm_density hF (hcoeff_pm i)
  let C : Finset (Hypercube n) := Finset.univ.filter (fun x ↦ ∀ i : S, x i.1 = b i)
  have hFC : F ⊆ C := fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ x, fun i ↦ hb i x hx⟩
  obtain ⟨hn4, hFcard⟩ := (density_one_sixteenth_iff_four_le F).mp hF
  have hCsub : IsSubcubeWithDim (n - 4) C := by
    rw [isSubcubeWithDim_iff_exists_fixed (Nat.sub_le n 4) C]
    refine ⟨S, b, by omega, ?_⟩
    ext x
    simp [C]
  have hCcard : C.card = 2 ^ (n - 4) := hCsub.card_eq
  have hFeqC : F = C := Finset.eq_of_subset_of_card_le hFC (by omega)
  rwa [hFeqC]

/-- **Conditional level-$1$ Fourier weight bound at density $1/16$** (`arXiv:2610.40486v1`,
Section 3): assuming `densityOneSixteenthSignSumConjecture`, every subset
$\mathcal{F} \subseteq \{0, 1\}^n$ with $|\mathcal{F}| = 2^{n-4}$ satisfies
$W_1[1_{\mathcal{F}}] \le 1/64$, with equality if and only if $\mathcal{F}$ is an
$(n - 4)$-dimensional subcube. -/
theorem levelOneFourierWeight_le_of_density_one_sixteenth
    (hConj : densityOneSixteenthSignSumConjecture) {n : ℕ} {F : Finset (Hypercube n)}
    (hF : 16 * F.card = 2 ^ n) :
    levelOneFourierWeight (indicatorReal F) ≤ 1 / 64 ∧
      (levelOneFourierWeight (indicatorReal F) = 1 / 64 ↔ IsSubcubeWithDim (n - 4) F) := by
  have hconv : IsSubcubeWithDim (n - 4) F → levelOneFourierWeight (indicatorReal F) = 1 / 64 := by
    intro hsub
    obtain ⟨hn4, _⟩ := (density_one_sixteenth_iff_four_le F).mp hF
    have havg1 : avgHammingDist F = ((n - 4 : ℕ) : ℝ) / 2 := avgHammingDist_subcube hsub
    have havg2 : avgHammingDist F = (n : ℝ) / 2 - 128 * levelOneFourierWeight (indicatorReal F) :=
      avgHammingDist_eq_of_density_one_sixteenth hF
    have hcast : ((n - 4 : ℕ) : ℝ) = (n : ℝ) - 4 := by
      rw [Nat.cast_sub hn4]
      norm_num
    linarith
  by_cases hM : 1 / 64 ≤ levelOneFourierWeight (indicatorReal F)
  · obtain ⟨hMeq, hsub⟩ := levelOneFourierWeight_eq_of_ge_density_one_sixteenth hConj hF hM
    exact ⟨hMeq.le, ⟨fun _ ↦ hsub, fun _ ↦ hMeq⟩⟩
  · push Not at hM
    exact ⟨hM.le, ⟨fun heq ↦ absurd heq hM.ne, fun hsub ↦ absurd (hconv hsub) hM.ne⟩⟩

/-- **Conditional average pairwise Hamming distance bound at density $1/16$**
(`arXiv:2610.40486v1`, Section 3): assuming `densityOneSixteenthSignSumConjecture`, every subset
$\mathcal{F} \subseteq \{0, 1\}^n$ with $|\mathcal{F}| = 2^{n-4}$ satisfies
$\mathbb{E}_{X, Y \sim \mathrm{Unif}(\mathcal{F})} d_H(X, Y) \ge (n - 4)/2$, with equality if and
only if $\mathcal{F}$ is an $(n - 4)$-dimensional subcube. -/
theorem avgHammingDist_ge_of_density_one_sixteenth
    (hConj : densityOneSixteenthSignSumConjecture) {n : ℕ} {F : Finset (Hypercube n)}
    (hF : 16 * F.card = 2 ^ n) :
    ((n : ℝ) - 4) / 2 ≤ avgHammingDist F ∧
      (avgHammingDist F = ((n : ℝ) - 4) / 2 ↔ IsSubcubeWithDim (n - 4) F) := by
  have havg := avgHammingDist_eq_of_density_one_sixteenth hF
  obtain ⟨hle, heq⟩ := levelOneFourierWeight_le_of_density_one_sixteenth hConj hF
  refine ⟨by linarith, ?_⟩
  rw [← heq]
  constructor <;> intro h <;> linarith

end DensityOneSixteenthConjecture

section WeightedHammingSum

/-- Weighted pairwise Hamming sum $W(\mathcal{F}) = \sum_{x \in \mathcal{F}}
\sum_{y \in \mathcal{F}} w(d_H(x, y))$ for a weight sequence $w : \mathbb{N} \to \mathbb{R}$
and subset $\mathcal{F} \subseteq \{0, 1\}^n$. -/
noncomputable def weightedHammingSum {n : ℕ} (w : ℕ → ℝ) (F : Finset (Fin n → Bool)) : ℝ :=
  ∑ x ∈ F, ∑ y ∈ F, w (hammingDist x y)

/-- Definitional unfolding of `weightedHammingSum`. -/
lemma weightedHammingSum_def {n : ℕ} (w : ℕ → ℝ) (F : Finset (Fin n → Bool)) :
    weightedHammingSum w F = ∑ x ∈ F, ∑ y ∈ F, w (hammingDist x y) := by
  unfold weightedHammingSum
  rfl

/-- Weighted pairwise Hamming sum of the empty subset is zero. -/
@[simp, grind =]
lemma weightedHammingSum_empty {n : ℕ} (w : ℕ → ℝ) :
    weightedHammingSum w (∅ : Finset (Fin n → Bool)) = 0 := by
  simp [weightedHammingSum_def]

/-- Weighted pairwise Hamming sum for a constant weight sequence equals $|\mathcal{F}|^2 c$. -/
lemma weightedHammingSum_const {n : ℕ} (c : ℝ) (F : Finset (Fin n → Bool)) :
    weightedHammingSum (fun _ ↦ c) F = (F.card : ℝ) ^ 2 * c := by
  rw [weightedHammingSum_def]
  simp [Finset.sum_const, nsmul_eq_mul]
  ring

/-- With linear weights $w(i) = i$, the weighted Hamming sum recovers $|\mathcal{F}|^2$ times the
average pairwise Hamming distance of $\mathcal{F}$. -/
theorem weightedHammingSum_id {n : ℕ} (F : Finset (Fin n → Bool)) :
    weightedHammingSum (fun i ↦ (i : ℝ)) F = (F.card : ℝ) ^ 2 * avgHammingDist F := by
  rw [weightedHammingSum_def, avgHammingDist_eq_sum]
  by_cases hF : F.card = 0
  · rw [Finset.card_eq_zero.mp hF]
    simp
  · have hpos : (F.card : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr hF)
    field_simp [hpos]

private lemma card_filter_adj_eq_degree_induce_hypercube {n : ℕ} (F : Finset (Fin n → Bool))
    (v : (F : Set (Fin n → Bool))) :
    (F.filter (fun y ↦ (SimpleGraph.hypercubeGraph n).Adj v.1 y)).card =
      ((SimpleGraph.hypercubeGraph n).induce (F : Set (Fin n → Bool))).degree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun y hy ↦ ⟨y, (Finset.mem_filter.mp hy).1⟩)
    (fun y hy ↦ (((SimpleGraph.hypercubeGraph n).induce (F : Set (Fin n → Bool))).mem_neighborFinset
      v _).mpr (Finset.mem_filter.mp hy).2)
    (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun w hw ↦ ⟨w.1, Finset.mem_filter.mpr
      ⟨w.2, (((SimpleGraph.hypercubeGraph n).induce (F : Set (Fin n → Bool))).mem_neighborFinset
        v w).mp hw⟩, Subtype.ext rfl⟩)

/-- With edge-indicator weights $w(1) = -1$ and $w(i) = 0$ for $i \ne 1$, the weighted Hamming sum
equals $-2$ times the number of edges in the subgraph of $Q_n$ induced by $\mathcal{F}$. -/
theorem weightedHammingSum_edgeIndicator {n : ℕ} {w : ℕ → ℝ} (hw1 : w 1 = -1)
    (hw_ne : ∀ i, i ≠ 1 → w i = 0) (F : Finset (Fin n → Bool)) :
    weightedHammingSum w F =
      -2 *
        (((SimpleGraph.hypercubeGraph n).induce (F : Set (Fin n → Bool))).edgeFinset.card : ℝ) := by
  rw [weightedHammingSum_def]
  have hterm : ∀ x y : Fin n → Bool,
      w (hammingDist x y) = if (SimpleGraph.hypercubeGraph n).Adj x y then -1 else 0 := by
    intro x y
    split_ifs with hadj
    · rw [SimpleGraph.hypercubeGraph_adj_iff_hammingDist_eq_one.mp hadj, hw1]
    · exact hw_ne _ (mt SimpleGraph.hypercubeGraph_adj_iff_hammingDist_eq_one.mpr hadj)
  have hneg_ite : ∀ x y : Fin n → Bool,
      (if (SimpleGraph.hypercubeGraph n).Adj x y then (-1 : ℝ) else 0) =
        -((if (SimpleGraph.hypercubeGraph n).Adj x y then (1 : ℕ) else 0 : ℕ) : ℝ) := by
    intro x y
    split_ifs <;> norm_num
  have hsum_nat :
      (∑ x ∈ F, ∑ y ∈ F, if (SimpleGraph.hypercubeGraph n).Adj x y then (1 : ℕ) else 0) =
        2 * ((SimpleGraph.hypercubeGraph n).induce (F : Set (Fin n → Bool))).edgeFinset.card := by
    have hfilter : ∀ x : Fin n → Bool,
        (∑ y ∈ F, if (SimpleGraph.hypercubeGraph n).Adj x y then (1 : ℕ) else 0) =
          (F.filter (fun y ↦ (SimpleGraph.hypercubeGraph n).Adj x y)).card := fun x ↦ by
      rw [Finset.card_filter]
    simp_rw [hfilter, ← Finset.sum_coe_sort F]
    trans (∑ v : (F : Set (Fin n → Bool)),
        ((SimpleGraph.hypercubeGraph n).induce (F : Set (Fin n → Bool))).degree v)
    · refine Finset.sum_congr rfl fun v _ ↦ ?_
      convert card_filter_adj_eq_degree_induce_hypercube F v
    · exact SimpleGraph.sum_degrees_eq_twice_card_edges _
  calc
    ∑ x ∈ F, ∑ y ∈ F, w (hammingDist x y)
        = ∑ x ∈ F, ∑ y ∈ F,
            -((if (SimpleGraph.hypercubeGraph n).Adj x y then (1 : ℕ) else 0 : ℕ) : ℝ) := by
          refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
          rw [hterm, hneg_ite]
    _ = -((∑ x ∈ F, ∑ y ∈ F,
          if (SimpleGraph.hypercubeGraph n).Adj x y then (1 : ℕ) else 0 : ℕ) : ℝ) := by
          simp_rw [Finset.sum_neg_distrib, Nat.cast_sum]
    _ = -2 *
        (((SimpleGraph.hypercubeGraph n).induce (F : Set (Fin n → Bool))).edgeFinset.card : ℝ) := by
          rw [hsum_nat]
          push_cast
          ring

/-- Open question (`arXiv:2610.40486v1`, Section 3, Question 1): whether every non-negative,
non-decreasing, discrete-concave weight sequence $a_0, \dots, a_n$ has subcubes minimizing
$W(\mathcal{F})$ among all $\mathcal{F} \subseteq \{0, 1\}^n$ of size $2^{n-k}$ for
$k \in \{1, 2, 3, 4\}$. -/
def concaveWeightedSubcubeMinQuestion : Prop :=
  ∀ (n k : ℕ), k ∈ ({1, 2, 3, 4} : Finset ℕ) → k ≤ n →
    ∀ (a : ℕ → ℝ), (∀ i ≤ n, 0 ≤ a i) → (∀ i j, i ≤ j → j ≤ n → a i ≤ a j) →
      (∀ i, i + 2 ≤ n → a i + a (i + 2) ≤ 2 * a (i + 1)) →
      ∀ (F C : Finset (Fin n → Bool)), F.card = 2 ^ (n - k) → IsSubcubeWithDim (n - k) C →
        weightedHammingSum a C ≤ weightedHammingSum a F

/-- Definitional unfolding of `concaveWeightedSubcubeMinQuestion`. -/
lemma concaveWeightedSubcubeMinQuestion_def :
    concaveWeightedSubcubeMinQuestion =
      (∀ (n k : ℕ), k ∈ ({1, 2, 3, 4} : Finset ℕ) → k ≤ n →
        ∀ (a : ℕ → ℝ), (∀ i ≤ n, 0 ≤ a i) → (∀ i j, i ≤ j → j ≤ n → a i ≤ a j) →
          (∀ i, i + 2 ≤ n → a i + a (i + 2) ≤ 2 * a (i + 1)) →
          ∀ (F C : Finset (Fin n → Bool)), F.card = 2 ^ (n - k) → IsSubcubeWithDim (n - k) C →
            weightedHammingSum a C ≤ weightedHammingSum a F) := by
  unfold concaveWeightedSubcubeMinQuestion
  rfl

/-- Characterization of `concaveWeightedSubcubeMinQuestion`. -/
@[simp, grind =]
lemma concaveWeightedSubcubeMinQuestion_iff :
    concaveWeightedSubcubeMinQuestion ↔
      ∀ (n k : ℕ), k ∈ ({1, 2, 3, 4} : Finset ℕ) → k ≤ n →
        ∀ (a : ℕ → ℝ), (∀ i ≤ n, 0 ≤ a i) → (∀ i j, i ≤ j → j ≤ n → a i ≤ a j) →
          (∀ i, i + 2 ≤ n → a i + a (i + 2) ≤ 2 * a (i + 1)) →
          ∀ (F C : Finset (Fin n → Bool)), F.card = 2 ^ (n - k) → IsSubcubeWithDim (n - k) C →
            weightedHammingSum a C ≤ weightedHammingSum a F := by
  unfold concaveWeightedSubcubeMinQuestion
  rfl

/-- Property characterizing infinite weight sequences $\{a_i\}_{i \ge 0}$ (`arXiv:2610.40486v1`,
Section 3, Question 2) for which every $d$-dimensional subcube minimizes $W(\mathcal{F})$ among
all $\mathcal{F} \subseteq \{0, 1\}^n$ of cardinality $2^d$ across all $0 \le d \le n$. -/
def IsAllDimWeightedSubcubeMinimizer (a : ℕ → ℝ) : Prop :=
  ∀ (n d : ℕ), d ≤ n → ∀ (F C : Finset (Fin n → Bool)),
    F.card = 2 ^ d → IsSubcubeWithDim d C → weightedHammingSum a C ≤ weightedHammingSum a F

/-- Definitional unfolding of `IsAllDimWeightedSubcubeMinimizer`. -/
lemma isAllDimWeightedSubcubeMinimizer_def (a : ℕ → ℝ) :
    IsAllDimWeightedSubcubeMinimizer a =
      (∀ (n d : ℕ), d ≤ n → ∀ (F C : Finset (Fin n → Bool)),
        F.card = 2 ^ d → IsSubcubeWithDim d C →
          weightedHammingSum a C ≤ weightedHammingSum a F) := by
  unfold IsAllDimWeightedSubcubeMinimizer
  rfl

/-- Characterization of `IsAllDimWeightedSubcubeMinimizer`. -/
@[simp, grind =]
lemma isAllDimWeightedSubcubeMinimizer_iff (a : ℕ → ℝ) :
    IsAllDimWeightedSubcubeMinimizer a ↔
      ∀ (n d : ℕ), d ≤ n → ∀ (F C : Finset (Fin n → Bool)),
        F.card = 2 ^ d → IsSubcubeWithDim d C →
          weightedHammingSum a C ≤ weightedHammingSum a F := by
  unfold IsAllDimWeightedSubcubeMinimizer
  rfl

/-- Constant weight sequences satisfy `IsAllDimWeightedSubcubeMinimizer`. -/
theorem isAllDimWeightedSubcubeMinimizer_const (c : ℝ) :
    IsAllDimWeightedSubcubeMinimizer (fun _ ↦ c) := by
  intro n d _ F C hF hC
  rw [weightedHammingSum_const, weightedHammingSum_const, hF, hC.card_eq]

end WeightedHammingSum

end Papers.arxiv_2610_40486
