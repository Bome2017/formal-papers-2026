module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabee Grewal, Meghal Gupta, William He,
   Aniruddha Sen, Mihir Singhal, "Nearly Time-Optimal Pure State Tomography with Pauli
   Measurements", arXiv:2601.04444, https://arxiv.org/abs/2601.04444. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.Finset.Median
public import CslibFrontier.Probability.Product
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Basic
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concentration Bounds and Median Amplification

Formalizes the concentration inequalities in Section 3.2 of `arXiv:2601.04444`:
- Lemma `lem:chernoff-11`: Hoeffding's inequality for independent `[-1, 1]`-valued random variables.
- Equation `(eq:bernstein)` & Lemma `lem:chernoff-01`: Bernstein's inequality for independent
  `[0, B]`-valued random variables.
- Finite-`PMF` product-distribution specializations, majority-good amplification, and median
  amplification bounds used in the Rademacher norm, Frobenius distance, and pure-state tomography
  algorithms.
-/

public section

namespace Papers.arxiv_2601_04444

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal NNReal

section Hoeffding

/-- Sharp two-sided Hoeffding inequality for independent `[-1, 1]`-valued random variables
(`n ≥ 1`, `γ ≥ 0`), giving `Pr[|∑ (Yᵢ - E[Yᵢ])| ≥ γ √n] ≤ 2 exp (-γ² / 2)`. -/
theorem hoeffding_abs_sum_sub_mean_ge_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} (hn : 1 ≤ n) {Y : Fin n → Ω → ℝ}
    (h_indep : iIndepFun Y μ) (h_meas : ∀ i, AEMeasurable (Y i) μ)
    (h_bdd : ∀ i, ∀ᵐ ω ∂μ, Y i ω ∈ Set.Icc (-1 : ℝ) 1) {γ : ℝ} (hγ0 : 0 ≤ γ) :
    μ.real {ω | γ * Real.sqrt n ≤ |∑ i : Fin n, (Y i ω - ∫ ω', Y i ω' ∂μ)|} ≤
      2 * Real.exp (-(γ ^ 2 / 2)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  let Z : Fin n → Ω → ℝ := fun i ω ↦ Y i ω - ∫ ω', Y i ω' ∂μ
  have hZ_indep : iIndepFun Z μ :=
    h_indep.comp (fun i x ↦ x - ∫ ω', Y i ω' ∂μ) (fun _ ↦ measurable_id.sub measurable_const)
  have hZ_subG : ∀ i : Fin n, HasSubgaussianMGF (Z i) 1 μ := by
    intro i
    have hsub := hasSubgaussianMGF_of_mem_Icc (h_meas i) (h_bdd i)
    have hc : (‖(1 : ℝ) - (-1 : ℝ)‖₊ / 2) ^ 2 = (1 : ℝ≥0) := by
      ext
      norm_num
    rw [hc] at hsub
    exact hsub
  have hsum_subG : HasSubgaussianMGF (fun ω ↦ ∑ i : Fin n, Z i ω) (n : ℝ≥0) μ := by
    have h := HasSubgaussianMGF.sum_of_iIndepFun hZ_indep (s := Finset.univ) (fun i _ ↦ hZ_subG i)
    simpa using h
  have hneg_subG : HasSubgaussianMGF (fun ω ↦ -(∑ i : Fin n, Z i ω)) (n : ℝ≥0) μ :=
    hsum_subG.neg
  have ht : 0 ≤ γ * Real.sqrt n := by positivity
  have h_eq : -(γ * Real.sqrt n) ^ 2 / (2 * ((n : ℝ≥0) : ℝ)) = -(γ ^ 2 / 2) := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    push_cast
    field_simp [hn_pos.ne']
  have h_upper : μ.real {ω | γ * Real.sqrt n ≤ ∑ i : Fin n, Z i ω} ≤
      Real.exp (-(γ ^ 2 / 2)) := by
    calc μ.real {ω | γ * Real.sqrt n ≤ ∑ i : Fin n, Z i ω}
        ≤ Real.exp (-(γ * Real.sqrt n) ^ 2 / (2 * ((n : ℝ≥0) : ℝ))) := hsum_subG.measure_ge_le ht
      _ = Real.exp (-(γ ^ 2 / 2)) := by rw [h_eq]
  have h_lower : μ.real {ω | γ * Real.sqrt n ≤ -(∑ i : Fin n, Z i ω)} ≤
      Real.exp (-(γ ^ 2 / 2)) := by
    calc μ.real {ω | γ * Real.sqrt n ≤ -(∑ i : Fin n, Z i ω)}
        ≤ Real.exp (-(γ * Real.sqrt n) ^ 2 / (2 * ((n : ℝ≥0) : ℝ))) := hneg_subG.measure_ge_le ht
      _ = Real.exp (-(γ ^ 2 / 2)) := by rw [h_eq]
  have h_sub : {ω | γ * Real.sqrt n ≤ |∑ i : Fin n, Z i ω|} ⊆
      {ω | γ * Real.sqrt n ≤ ∑ i : Fin n, Z i ω} ∪
        {ω | γ * Real.sqrt n ≤ -(∑ i : Fin n, Z i ω)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    rcases le_or_gt 0 (∑ i : Fin n, Z i ω) with hnn | hneg
    · left; rwa [abs_of_nonneg hnn] at hω
    · right; rwa [abs_of_neg hneg] at hω
  have h_union : μ.real {ω | γ * Real.sqrt n ≤ |∑ i : Fin n, Z i ω|} ≤
      μ.real {ω | γ * Real.sqrt n ≤ ∑ i : Fin n, Z i ω} +
        μ.real {ω | γ * Real.sqrt n ≤ -(∑ i : Fin n, Z i ω)} :=
    (measureReal_mono h_sub).trans (measureReal_union_le _ _)
  linarith

/-- Lemma `lem:chernoff-11` (Hoeffding for `[-1, 1]` random variables):
If `Y₁, ..., Yₙ` are independent random variables on a probability space taking values in `[-1, 1]`
almost surely, then for every `γ ≥ 1`,
`Pr[|∑ i, (Y i - E[Y i])| > γ * √n] ≤ 2 * exp (-γ² / 8)`. -/
theorem hoeffding_abs_sum_sub_mean_gt_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {Y : Fin n → Ω → ℝ}
    (h_indep : iIndepFun Y μ) (h_meas : ∀ i, AEMeasurable (Y i) μ)
    (h_bdd : ∀ i, ∀ᵐ ω ∂μ, Y i ω ∈ Set.Icc (-1 : ℝ) 1) {γ : ℝ} (hγ : 1 ≤ γ) :
    μ.real {ω | γ * Real.sqrt n < |∑ i : Fin n, (Y i ω - ∫ ω', Y i ω' ∂μ)|} ≤
      2 * Real.exp (-(γ ^ 2 / 8)) := by
  by_cases hn : n = 0
  · subst hn
    have h_empty :
        {ω | γ * Real.sqrt (0 : ℕ) < |∑ i : Fin 0, (Y i ω - ∫ ω', Y i ω' ∂μ)|} = ∅ := by
      ext ω
      simp
    rw [h_empty, measureReal_empty]
    positivity
  have h_mono :
      μ.real {ω | γ * Real.sqrt n < |∑ i : Fin n, (Y i ω - ∫ ω', Y i ω' ∂μ)|} ≤
        μ.real {ω | γ * Real.sqrt n ≤ |∑ i : Fin n, (Y i ω - ∫ ω', Y i ω' ∂μ)|} := by
    refine measureReal_mono (fun ω h ↦ ?_)
    simp only [Set.mem_ofPred_eq] at h ⊢
    exact le_of_lt h
  have h_ge := hoeffding_abs_sum_sub_mean_ge_le (Nat.one_le_iff_ne_zero.mpr hn)
    h_indep h_meas h_bdd (γ := γ) (by linarith)
  have h_exp : Real.exp (-(γ ^ 2 / 2)) ≤ Real.exp (-(γ ^ 2 / 8)) := by
    apply Real.exp_le_exp.mpr
    nlinarith [sq_nonneg γ]
  linarith

end Hoeffding

section Bernstein

private lemma two_mul_three_pow_le_factorial (k : ℕ) : 2 * 3 ^ k ≤ (k + 2).factorial := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    calc 2 * 3 ^ (k + 1) = 3 * (2 * 3 ^ k) := by ring
      _ ≤ (k + 3) * (k + 2).factorial := Nat.mul_le_mul (by omega) ih
      _ = (k + 3).factorial := (Nat.factorial_succ (k + 2)).symm

private lemma exp_le_bernstein_quad {B t y : ℝ} (hB : 0 < B) (ht0 : 0 ≤ t)
    (htB : t * B < 3) (hy : |y| ≤ B) :
    Real.exp (t * y) ≤ 1 + t * y + t ^ 2 * y ^ 2 / (2 * (1 - t * B / 3)) := by
  have h_ratio_nonneg : 0 ≤ t * B / 3 := by positivity
  have h_ratio_lt : t * B / 3 < 1 := by linarith
  have h_exp_sum : HasSum (fun k : ℕ ↦ (t * y) ^ k / (k.factorial : ℝ)) (Real.exp (t * y)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (t * y)
  have h_tail_sum :
      HasSum (fun k : ℕ ↦ (t * y) ^ (k + 2) / ((k + 2).factorial : ℝ))
        (Real.exp (t * y) - (1 + t * y)) := by
    have h2 := (hasSum_nat_add_iff' 2).mpr h_exp_sum
    have hfin : ∑ i ∈ Finset.range 2, (t * y) ^ i / (i.factorial : ℝ) = 1 + t * y := by
      simp [Finset.sum_range_succ]
    simpa [hfin] using h2
  have h_geom :
      HasSum (fun k : ℕ ↦ (t ^ 2 * y ^ 2 / 2) * (t * B / 3) ^ k)
        ((t ^ 2 * y ^ 2 / 2) * (1 - t * B / 3)⁻¹) :=
    (hasSum_geometric_of_lt_one h_ratio_nonneg h_ratio_lt).mul_left (t ^ 2 * y ^ 2 / 2)
  have h_term_le : ∀ k : ℕ,
      (t * y) ^ (k + 2) / ((k + 2).factorial : ℝ) ≤
        (t ^ 2 * y ^ 2 / 2) * (t * B / 3) ^ k := by
    intro k
    have hfac_pos : (0 : ℝ) < ((k + 2).factorial : ℝ) := by positivity
    have hfac_lb : (2 : ℝ) * (3 : ℝ) ^ k ≤ ((k + 2).factorial : ℝ) := by
      exact_mod_cast two_mul_three_pow_le_factorial k
    have hty_abs : |t * y| ≤ t * B := by
      rw [abs_mul, abs_of_nonneg ht0]
      exact mul_le_mul_of_nonneg_left hy ht0
    have hpow_k : (t * y) ^ k ≤ (t * B) ^ k := by
      calc (t * y) ^ k ≤ |(t * y) ^ k| := le_abs_self _
        _ = |t * y| ^ k := abs_pow _ _
        _ ≤ (t * B) ^ k := pow_le_pow_left₀ (abs_nonneg _) hty_abs k
    have hpow_le : (t * y) ^ (k + 2) ≤ t ^ 2 * y ^ 2 * (t * B) ^ k := by
      calc (t * y) ^ (k + 2)
          = (t * y) ^ 2 * (t * y) ^ k := by ring
        _ ≤ (t * y) ^ 2 * (t * B) ^ k := mul_le_mul_of_nonneg_left hpow_k (sq_nonneg _)
        _ = t ^ 2 * y ^ 2 * (t * B) ^ k := by ring
    calc (t * y) ^ (k + 2) / ((k + 2).factorial : ℝ)
        ≤ (t ^ 2 * y ^ 2 * (t * B) ^ k) / ((k + 2).factorial : ℝ) :=
          div_le_div_of_nonneg_right hpow_le hfac_pos.le
      _ ≤ (t ^ 2 * y ^ 2 * (t * B) ^ k) / (2 * 3 ^ k) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hfac_lb
      _ = (t ^ 2 * y ^ 2 / 2) * (t * B / 3) ^ k := by
          rw [div_pow]
          ring
  have h_sum_le : Real.exp (t * y) - (1 + t * y) ≤
      (t ^ 2 * y ^ 2 / 2) * (1 - t * B / 3)⁻¹ := by
    rw [← h_tail_sum.tsum_eq, ← h_geom.tsum_eq]
    exact h_tail_sum.summable.tsum_le_tsum h_term_le h_geom.summable
  have h_eq : (t ^ 2 * y ^ 2 / 2) * (1 - t * B / 3)⁻¹ =
      t ^ 2 * y ^ 2 / (2 * (1 - t * B / 3)) := by
    field_simp
  linarith

private lemma integrable_finset_sum_real {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h_eq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω; exact Finset.sum_insert ha
    rw [h_eq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private lemma integral_finset_sum_real {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω, ∑ i ∈ s, f i ω ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h_fa : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have h_fs : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ :=
      integrable_finset_sum_real s f (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    have h_eq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω; exact Finset.sum_insert ha
    rw [h_eq, integral_add h_fa h_fs, Finset.sum_insert ha,
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

private lemma mgf_le_bernstein {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → ℝ} {B t : ℝ} (hB : 0 < B) (ht0 : 0 ≤ t)
    (htB : t * B < 3) (h_meas : AEMeasurable Y μ) (h_bdd : ∀ᵐ ω ∂μ, |Y ω| ≤ B)
    (h_mean : ∫ ω, Y ω ∂μ = 0) :
    mgf Y μ t ≤ Real.exp (t ^ 2 * (∫ ω, Y ω ^ 2 ∂μ) / (2 * (1 - t * B / 3))) := by
  have hIcc : ∀ᵐ ω ∂μ, Y ω ∈ Set.Icc (-B) B := by
    filter_upwards [h_bdd] with ω hω
    exact abs_le.mp hω
  have hY_int : Integrable Y μ := by
    refine Integrable.of_bound h_meas.aestronglyMeasurable B ?_
    filter_upwards [h_bdd] with ω hω
    simpa [Real.norm_eq_abs] using hω
  have hY2_int : Integrable (fun ω ↦ Y ω ^ 2) μ := by
    refine Integrable.of_bound (h_meas.aestronglyMeasurable.pow 2) (B ^ 2) ?_
    filter_upwards [h_bdd] with ω hω
    rw [Real.norm_eq_abs, abs_sq]
    exact sq_le_sq.mpr (by rwa [abs_of_nonneg hB.le])
  have hexp_int : Integrable (fun ω ↦ Real.exp (t * Y ω)) μ :=
    integrable_exp_mul_of_mem_Icc h_meas hIcc
  have h_const_int : Integrable (fun _ : Ω ↦ (1 : ℝ)) μ := integrable_const 1
  set c : ℝ := t ^ 2 / (2 * (1 - t * B / 3))
  have h_rhs_int : Integrable (fun ω ↦ (1 + t * Y ω) + c * Y ω ^ 2) μ :=
    (h_const_int.add (hY_int.const_mul t)).add (hY2_int.const_mul c)
  have h_pw : ∀ᵐ ω ∂μ, Real.exp (t * Y ω) ≤ (1 + t * Y ω) + c * Y ω ^ 2 := by
    filter_upwards [h_bdd] with ω hω
    have h := exp_le_bernstein_quad hB ht0 htB hω
    have h_rew : t ^ 2 * Y ω ^ 2 / (2 * (1 - t * B / 3)) = c * Y ω ^ 2 := by
      dsimp only [c]; ring
    linarith
  have h_mgf_le : mgf Y μ t ≤
      1 + t ^ 2 * (∫ ω, Y ω ^ 2 ∂μ) / (2 * (1 - t * B / 3)) := by
    unfold mgf
    calc ∫ ω, Real.exp (t * Y ω) ∂μ
        ≤ ∫ ω, ((1 + t * Y ω) + c * Y ω ^ 2) ∂μ :=
          integral_mono_ae hexp_int h_rhs_int h_pw
      _ = (∫ ω, (1 + t * Y ω) ∂μ) + ∫ ω, c * Y ω ^ 2 ∂μ :=
          integral_add (h_const_int.add (hY_int.const_mul t)) (hY2_int.const_mul c)
      _ = ((∫ _ : Ω, (1 : ℝ) ∂μ) + t * ∫ ω, Y ω ∂μ) + c * ∫ ω, Y ω ^ 2 ∂μ := by
          rw [integral_add h_const_int (hY_int.const_mul t), integral_const_mul, integral_const_mul]
      _ = 1 + t * (∫ ω, Y ω ∂μ) + c * ∫ ω, Y ω ^ 2 ∂μ := by
          simp
      _ = 1 + t ^ 2 * (∫ ω, Y ω ^ 2 ∂μ) / (2 * (1 - t * B / 3)) := by
          rw [h_mean]; dsimp only [c]; ring
  exact h_mgf_le.trans (by rw [add_comm]; exact add_one_le_exp _)

/-- Bernstein's inequality (Equation `(eq:bernstein)` in `arXiv:2601.04444`):
If `Y₁, ..., Yₘ` are independent mean-zero random variables with `|Yᵢ| ≤ B` almost surely and
`V = ∑ i, E[Yᵢ²]`, then for all `t > 0` and `B > 0`,
`Pr[∑ i, Yᵢ ≥ t] ≤ exp (-t² / (2 * (V + B * t / 3)))`. -/
theorem bernstein_sum_ge_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m : ℕ} {Y : Fin m → Ω → ℝ} {B t : ℝ}
    (hB : 0 < B) (ht : 0 < t)
    (h_indep : iIndepFun Y μ) (h_meas : ∀ i, AEMeasurable (Y i) μ)
    (h_bdd : ∀ i, ∀ᵐ ω ∂μ, |Y i ω| ≤ B) (h_mean : ∀ i, ∫ ω, Y i ω ∂μ = 0) :
    μ.real {ω | t ≤ ∑ i : Fin m, Y i ω} ≤
      Real.exp (-(t ^ 2 / (2 * ((∑ i : Fin m, ∫ ω, Y i ω ^ 2 ∂μ) + B * t / 3)))) := by
  set V : ℝ := ∑ i : Fin m, ∫ ω, Y i ω ^ 2 ∂μ
  have hV_nonneg : 0 ≤ V := Finset.sum_nonneg (fun i _ ↦ integral_nonneg (fun ω ↦ sq_nonneg _))
  by_cases hV0 : V = 0
  · have h_zero : ∀ i : Fin m, ∀ᵐ ω ∂μ, Y i ω = 0 := by
      intro i
      have h_i_le : ∫ ω, Y i ω ^ 2 ∂μ ≤ 0 := by
        have hle := Finset.single_le_sum (f := fun j : Fin m ↦ ∫ ω, Y j ω ^ 2 ∂μ)
          (fun j _ ↦ integral_nonneg (fun ω ↦ sq_nonneg _)) (Finset.mem_univ i)
        linarith [hV0]
      have h_i_eq : ∫ ω, Y i ω ^ 2 ∂μ = 0 :=
        le_antisymm h_i_le (integral_nonneg (fun ω ↦ sq_nonneg _))
      have hY2_int : Integrable (fun ω ↦ Y i ω ^ 2) μ := by
        refine Integrable.of_bound ((h_meas i).aestronglyMeasurable.pow 2) (B ^ 2) ?_
        filter_upwards [h_bdd i] with ω hω
        rw [Real.norm_eq_abs, abs_sq]
        exact sq_le_sq.mpr (by rwa [abs_of_nonneg hB.le])
      have h_sq_zero := (integral_eq_zero_iff_of_nonneg (fun ω ↦ sq_nonneg (Y i ω)) hY2_int).mp
        h_i_eq
      filter_upwards [h_sq_zero] with ω hω
      exact sq_eq_zero_iff.mp hω
    have h_sum_zero : ∀ᵐ ω ∂μ, ∑ i : Fin m, Y i ω = 0 := by
      have h_all : ∀ᵐ ω ∂μ, ∀ i : Fin m, Y i ω = 0 := ae_all_iff.mpr h_zero
      filter_upwards [h_all] with ω hω
      simp [hω]
    have h_ae_not : ∀ᵐ ω ∂μ, ¬ t ≤ ∑ i : Fin m, Y i ω := by
      filter_upwards [h_sum_zero] with ω hω
      rw [hω, not_le]
      exact ht
    have h_meas_zero : μ {ω | t ≤ ∑ i : Fin m, Y i ω} = 0 := by
      have h := ae_iff.mp h_ae_not
      simpa [not_not] using h
    rw [Measure.real, h_meas_zero, ENNReal.toReal_zero]
    positivity
  have hV_pos : 0 < V := lt_of_le_of_ne hV_nonneg (Ne.symm hV0)
  have h_denom_pos : 0 < V + B * t / 3 := by positivity
  set lam : ℝ := t / (V + B * t / 3)
  have hlam0 : 0 ≤ lam := by positivity
  have hlamB : lam * B < 3 := by
    have h1 : t * B < 3 * (V + B * t / 3) := by linarith
    rw [show lam * B = (t * B) / (V + B * t / 3) by ring]
    exact (div_lt_iff₀ h_denom_pos).mpr h1
  have h_sum_meas : AEMeasurable (fun ω ↦ ∑ i : Fin m, Y i ω) μ :=
    Finset.aemeasurable_fun_sum Finset.univ (fun i _ ↦ h_meas i)
  have h_sum_bdd : ∀ᵐ ω ∂μ, (∑ i : Fin m, Y i ω) ∈ Set.Icc (-(m * B)) (m * B) := by
    have h_all : ∀ᵐ ω ∂μ, ∀ i : Fin m, |Y i ω| ≤ B := ae_all_iff.mpr h_bdd
    filter_upwards [h_all] with ω hω
    apply abs_le.mp
    calc |∑ i : Fin m, Y i ω|
        ≤ ∑ i : Fin m, |Y i ω| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin m, B := Finset.sum_le_sum (fun i _ ↦ hω i)
      _ = m * B := by simp
  have h_int_exp : Integrable (fun ω ↦ Real.exp (lam * ∑ i : Fin m, Y i ω)) μ :=
    integrable_exp_mul_of_mem_Icc h_sum_meas h_sum_bdd
  have h_markov : μ.real {ω | t ≤ ∑ i : Fin m, Y i ω} ≤
      Real.exp (-lam * t) * mgf (fun ω ↦ ∑ i : Fin m, Y i ω) μ lam :=
    measure_ge_le_exp_mul_mgf t hlam0 h_int_exp
  have h_mgf_sum : mgf (fun ω ↦ ∑ i : Fin m, Y i ω) μ lam =
      ∏ i : Fin m, mgf (Y i) μ lam := by
    have h_fun : (fun ω ↦ ∑ i : Fin m, Y i ω) = ∑ i : Fin m, Y i := by
      ext ω; simp
    rw [h_fun]
    exact h_indep.mgf_sum₀ h_meas Finset.univ (t := lam)
  have h_prod_le : ∏ i : Fin m, mgf (Y i) μ lam ≤
      Real.exp (lam ^ 2 * V / (2 * (1 - lam * B / 3))) := by
    calc ∏ i : Fin m, mgf (Y i) μ lam
        ≤ ∏ i : Fin m,
            Real.exp (lam ^ 2 * (∫ ω, Y i ω ^ 2 ∂μ) / (2 * (1 - lam * B / 3))) := by
          gcongr with i
          · intro _ _; exact mgf_nonneg
          · exact mgf_le_bernstein hB hlam0 hlamB (h_meas i) (h_bdd i) (h_mean i)
      _ = Real.exp (∑ i : Fin m,
            lam ^ 2 * (∫ ω, Y i ω ^ 2 ∂μ) / (2 * (1 - lam * B / 3))) := by
          rw [Real.exp_sum]
      _ = Real.exp (lam ^ 2 * V / (2 * (1 - lam * B / 3))) := by
          congr 1
          rw [← Finset.sum_div, ← Finset.mul_sum]
  have h_exp_eq : -lam * t + lam ^ 2 * V / (2 * (1 - lam * B / 3)) =
      -(t ^ 2 / (2 * (V + B * t / 3))) := by
    have h1 : 1 - lam * B / 3 = V / (V + B * t / 3) := by
      dsimp only [lam]
      field_simp [h_denom_pos.ne']
      ring
    rw [h1]
    dsimp only [lam]
    field_simp [h_denom_pos.ne', hV_pos.ne']
    ring
  calc μ.real {ω | t ≤ ∑ i : Fin m, Y i ω}
      ≤ Real.exp (-lam * t) * Real.exp (lam ^ 2 * V / (2 * (1 - lam * B / 3))) := by
        rw [h_mgf_sum] at h_markov
        exact h_markov.trans (mul_le_mul_of_nonneg_left h_prod_le (Real.exp_pos _).le)
    _ = Real.exp (-lam * t + lam ^ 2 * V / (2 * (1 - lam * B / 3))) := by
        rw [← Real.exp_add]
    _ = Real.exp (-(t ^ 2 / (2 * (V + B * t / 3)))) := by rw [h_exp_eq]

/-- Lemma `lem:chernoff-01` (Bernstein for `[0, B]` random variables):
If `X₁, ..., Xₘ` are independent random variables taking values in `[0, B]` almost surely,
`S = ∑ i, X i`, and `μ_S = E[S]`, then for every `γ ≥ 1`,
`Pr[|S - μ_S| > γ * (√(B * μ_S) + B)] ≤ 2 * exp (-γ / 2)`. -/
theorem bernstein_abs_sum_sub_mean_gt_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m : ℕ} {X : Fin m → Ω → ℝ} {B : ℝ}
    (hB0 : 0 ≤ B)
    (h_indep : iIndepFun X μ) (h_meas : ∀ i, AEMeasurable (X i) μ)
    (h_bdd : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) B) {γ : ℝ} (hγ : 1 ≤ γ) :
    μ.real {ω | γ * (Real.sqrt (B * ∫ ω', ∑ i : Fin m, X i ω' ∂μ) + B) <
        |(∑ i : Fin m, X i ω) - ∫ ω', ∑ i : Fin m, X i ω' ∂μ|} ≤
      2 * Real.exp (-(γ / 2)) := by
  have hX_int : ∀ i, Integrable (X i) μ := by
    intro i
    refine Integrable.of_bound (h_meas i).aestronglyMeasurable B ?_
    filter_upwards [h_bdd i] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg hω.1]
    exact hω.2
  have h_mean_sum : ∫ ω', ∑ i : Fin m, X i ω' ∂μ = ∑ i : Fin m, ∫ ω', X i ω' ∂μ :=
    integral_finset_sum_real Finset.univ X (fun i _ ↦ hX_int i)
  set μS : ℝ := ∫ ω', ∑ i : Fin m, X i ω' ∂μ
  have hμS_nonneg : 0 ≤ μS := by
    rw [show μS = ∑ i : Fin m, ∫ ω', X i ω' ∂μ from h_mean_sum]
    refine Finset.sum_nonneg (fun i _ ↦ ?_)
    exact integral_nonneg_of_ae ((h_bdd i).mono (fun _ hω ↦ hω.1))
  by_cases hB : B = 0
  · subst hB
    have hX_zero : ∀ i, ∀ᵐ ω ∂μ, X i ω = 0 := by
      intro i
      filter_upwards [h_bdd i] with ω hω
      exact le_antisymm hω.2 hω.1
    have hS_zero : ∀ᵐ ω ∂μ, ∑ i : Fin m, X i ω = 0 := by
      have h_all : ∀ᵐ ω ∂μ, ∀ i : Fin m, X i ω = 0 := ae_all_iff.mpr hX_zero
      filter_upwards [h_all] with ω hω
      simp [hω]
    have hμS_zero : μS = 0 := by
      change ∫ ω', ∑ i : Fin m, X i ω' ∂μ = 0
      rw [integral_congr_ae hS_zero]
      simp
    have h_ae_not : ∀ᵐ ω ∂μ,
        ¬ (γ * (Real.sqrt (0 * μS) + 0) < |(∑ i : Fin m, X i ω) - μS|) := by
      filter_upwards [hS_zero] with ω hω
      simp [hω, hμS_zero]
    have h_meas_zero :
        μ {ω | γ * (Real.sqrt (0 * μS) + 0) < |(∑ i : Fin m, X i ω) - μS|} = 0 := by
      have h := ae_iff.mp h_ae_not
      simpa [not_not] using h
    rw [Measure.real, h_meas_zero, ENNReal.toReal_zero]
    positivity
  have hB_pos : 0 < B := lt_of_le_of_ne hB0 (Ne.symm hB)
  let Y : Fin m → Ω → ℝ := fun i ω ↦ X i ω - ∫ ω', X i ω' ∂μ
  have hY_indep : iIndepFun Y μ :=
    h_indep.comp (fun i x ↦ x - ∫ ω', X i ω' ∂μ) (fun _ ↦ measurable_id.sub measurable_const)
  have hY_meas : ∀ i, AEMeasurable (Y i) μ := fun i ↦ (h_meas i).sub aemeasurable_const
  have hX_mean_mem : ∀ i, ∫ ω', X i ω' ∂μ ∈ Set.Icc (0 : ℝ) B := by
    intro i
    refine ⟨integral_nonneg_of_ae ((h_bdd i).mono (fun _ hω ↦ hω.1)), ?_⟩
    calc ∫ ω', X i ω' ∂μ ≤ ∫ _ : Ω, B ∂μ :=
          integral_mono_ae (hX_int i) (integrable_const B) ((h_bdd i).mono (fun _ hω ↦ hω.2))
      _ = B := by simp
  have hY_bdd : ∀ i, ∀ᵐ ω ∂μ, |Y i ω| ≤ B := by
    intro i
    have hm := hX_mean_mem i
    filter_upwards [h_bdd i] with ω hω
    exact abs_le.mpr ⟨by linarith [hω.1, hm.2], by linarith [hω.2, hm.1]⟩
  have hY_mean : ∀ i, ∫ ω, Y i ω ∂μ = 0 := by
    intro i
    dsimp only [Y]
    rw [integral_sub (hX_int i) (integrable_const _)]
    simp
  have hY_var_le : ∀ i, ∫ ω, Y i ω ^ 2 ∂μ ≤ B * ∫ ω, X i ω ∂μ := by
    intro i
    have hX2_int : Integrable (fun ω ↦ X i ω ^ 2) μ := by
      refine Integrable.of_bound ((h_meas i).aestronglyMeasurable.pow 2) (B ^ 2) ?_
      filter_upwards [h_bdd i] with ω hω
      rw [Real.norm_eq_abs, abs_sq]
      nlinarith [hω.1, hω.2]
    have hY2_int : Integrable (fun ω ↦ Y i ω ^ 2) μ := by
      refine Integrable.of_bound ((hY_meas i).aestronglyMeasurable.pow 2) (B ^ 2) ?_
      filter_upwards [hY_bdd i] with ω hω
      rw [Real.norm_eq_abs, abs_sq]
      exact sq_le_sq.mpr (by rwa [abs_of_nonneg hB_pos.le])
    have h_var_eq : ∫ ω, Y i ω ^ 2 ∂μ = (∫ ω, X i ω ^ 2 ∂μ) - (∫ ω, X i ω ∂μ) ^ 2 := by
      set mi : ℝ := ∫ ω', X i ω' ∂μ
      have h_expand : (fun ω ↦ Y i ω ^ 2) =
          fun ω ↦ (X i ω ^ 2 - (2 * mi) * X i ω) + mi ^ 2 := by
        ext ω; dsimp only [Y]; ring
      have h_sub_int : Integrable (fun ω ↦ X i ω ^ 2 - (2 * mi) * X i ω) μ :=
        hX2_int.sub ((hX_int i).const_mul (2 * mi))
      rw [h_expand,
        integral_add h_sub_int (integrable_const (mi ^ 2)),
        integral_sub hX2_int ((hX_int i).const_mul (2 * mi)),
        integral_const_mul]
      simp only [integral_const, probReal_univ, one_smul]
      dsimp only [mi]
      ring
    have h_x2_le : ∫ ω, X i ω ^ 2 ∂μ ≤ B * ∫ ω, X i ω ∂μ := by
      calc ∫ ω, X i ω ^ 2 ∂μ
          ≤ ∫ ω, B * X i ω ∂μ := by
            refine integral_mono_ae hX2_int ((hX_int i).const_mul B) ?_
            filter_upwards [h_bdd i] with ω hω
            nlinarith [hω.1, hω.2]
        _ = B * ∫ ω, X i ω ∂μ := integral_const_mul B (X i)
    nlinarith [sq_nonneg (∫ ω, X i ω ∂μ)]
  have hV_le : ∑ i : Fin m, ∫ ω, Y i ω ^ 2 ∂μ ≤ B * μS := by
    calc ∑ i : Fin m, ∫ ω, Y i ω ^ 2 ∂μ
        ≤ ∑ i : Fin m, B * ∫ ω, X i ω ∂μ := Finset.sum_le_sum (fun i _ ↦ hY_var_le i)
      _ = B * ∑ i : Fin m, ∫ ω, X i ω ∂μ := by rw [← Finset.mul_sum]
      _ = B * μS := by rw [h_mean_sum]
  set t : ℝ := γ * (Real.sqrt (B * μS) + B)
  have ht_pos : 0 < t := by
    have : 0 ≤ Real.sqrt (B * μS) := Real.sqrt_nonneg _
    nlinarith
  have h_exp_bound :
      Real.exp (-(t ^ 2 / (2 * ((∑ i : Fin m, ∫ ω, Y i ω ^ 2 ∂μ) + B * t / 3)))) ≤
        Real.exp (-(γ / 2)) := by
    apply Real.exp_le_exp.mpr
    have h_denom1 : 0 < (∑ i : Fin m, ∫ ω, Y i ω ^ 2 ∂μ) + B * t / 3 := by
      have : 0 ≤ ∑ i : Fin m, ∫ ω, Y i ω ^ 2 ∂μ :=
        Finset.sum_nonneg (fun i _ ↦ integral_nonneg (fun ω ↦ sq_nonneg _))
      positivity
    have h_denom2 : 0 < B * μS + B * t / 3 := by positivity
    have h_step1 : t ^ 2 / (2 * (B * μS + B * t / 3)) ≤
        t ^ 2 / (2 * ((∑ i : Fin m, ∫ ω, Y i ω ^ 2 ∂μ) + B * t / 3)) :=
      div_le_div_of_nonneg_left (sq_nonneg t) (by linarith) (by linarith)
    have h_step2 : γ / 2 ≤ t ^ 2 / (2 * (B * μS + B * t / 3)) := by
      rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) (by linarith)]
      set a : ℝ := Real.sqrt (B * μS)
      have ha0 : 0 ≤ a := Real.sqrt_nonneg _
      have ha2 : a ^ 2 = B * μS := Real.sq_sqrt (by positivity)
      have ht_eq : t = γ * (a + B) := rfl
      rw [ht_eq, ← ha2]
      have h_diff : (γ * (a + B)) ^ 2 * 2 - γ * (2 * (a ^ 2 + B * (γ * (a + B)) / 3)) =
          2 * γ * ((γ - 1) * a ^ 2 + 5 / 3 * γ * a * B + 2 / 3 * γ * B ^ 2) := by ring
      have h_nonneg : 0 ≤ 2 * γ * ((γ - 1) * a ^ 2 + 5 / 3 * γ * a * B + 2 / 3 * γ * B ^ 2) := by
        have hγ1 : 0 ≤ γ - 1 := by linarith
        positivity
      linarith
    linarith
  have h_upper : μ.real {ω | t ≤ ∑ i : Fin m, Y i ω} ≤ Real.exp (-(γ / 2)) :=
    (bernstein_sum_ge_le hB_pos ht_pos hY_indep hY_meas hY_bdd hY_mean).trans h_exp_bound
  have h_neg_indep : iIndepFun (fun i ω ↦ -Y i ω) μ :=
    hY_indep.comp (fun _ x ↦ -x) (fun _ ↦ measurable_neg)
  have h_neg_meas : ∀ i, AEMeasurable (fun ω ↦ -Y i ω) μ := fun i ↦ (hY_meas i).neg
  have h_neg_bdd : ∀ i, ∀ᵐ ω ∂μ, |-Y i ω| ≤ B := by
    intro i; filter_upwards [hY_bdd i] with ω hω; simpa [abs_neg] using hω
  have h_neg_mean : ∀ i, ∫ ω, -Y i ω ∂μ = 0 := by
    intro i; rw [integral_neg, hY_mean i, neg_zero]
  have h_neg_var : (∑ i : Fin m, ∫ ω, (-Y i ω) ^ 2 ∂μ) = ∑ i : Fin m, ∫ ω, Y i ω ^ 2 ∂μ := by
    simp
  have h_lower : μ.real {ω | t ≤ -(∑ i : Fin m, Y i ω)} ≤ Real.exp (-(γ / 2)) := by
    have h1 := bernstein_sum_ge_le hB_pos ht_pos h_neg_indep h_neg_meas h_neg_bdd h_neg_mean
    rw [h_neg_var] at h1
    have h_eq_set : {ω | t ≤ -(∑ i : Fin m, Y i ω)} = {ω | t ≤ ∑ i : Fin m, -Y i ω} := by
      ext ω; simp [Finset.sum_neg_distrib]
    rw [h_eq_set]
    exact h1.trans h_exp_bound
  have h_sum_eq : ∀ ω, (∑ i : Fin m, X i ω) - μS = ∑ i : Fin m, Y i ω := by
    intro ω
    dsimp only [Y]
    rw [h_mean_sum, Finset.sum_sub_distrib]
  have h_sub : {ω | t < |(∑ i : Fin m, X i ω) - μS|} ⊆
      {ω | t ≤ ∑ i : Fin m, Y i ω} ∪ {ω | t ≤ -(∑ i : Fin m, Y i ω)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union, h_sum_eq] at hω ⊢
    rcases le_or_gt 0 (∑ i : Fin m, Y i ω) with hnn | hneg
    · left; rw [abs_of_nonneg hnn] at hω; exact hω.le
    · right; rw [abs_of_neg hneg] at hω; exact hω.le
  have h_union : μ.real {ω | t < |(∑ i : Fin m, X i ω) - μS|} ≤
      μ.real {ω | t ≤ ∑ i : Fin m, Y i ω} + μ.real {ω | t ≤ -(∑ i : Fin m, Y i ω)} :=
    (measureReal_mono h_sub).trans (measureReal_union_le _ _)
  linarith

end Bernstein

section PMFBridges

private lemma discreteMeasurableSpace_pi_of_finite {n : ℕ} {α : Fin n → Type*}
    [∀ i, Finite (α i)] [∀ i, MeasurableSpace (α i)] [∀ i, DiscreteMeasurableSpace (α i)] :
    DiscreteMeasurableSpace (∀ i, α i) := by
  refine ⟨fun s ↦ ?_⟩
  have h_sing : ∀ x : ∀ i, α i, MeasurableSet ({x} : Set (∀ i, α i)) := by
    intro x
    have h_eq : ({x} : Set (∀ i, α i)) = Set.univ.pi (fun i ↦ ({x i} : Set (α i))) := by
      ext y; simp [funext_iff]
    rw [h_eq]
    exact MeasurableSet.univ_pi (fun i ↦ MeasurableSet.of_discrete)
  have h_union : s = ⋃ x ∈ s, ({x} : Set (∀ i, α i)) := by
    ext y; simp
  rw [h_union]
  exact Set.Finite.measurableSet_biUnion (Set.toFinite s) (fun x _ ↦ h_sing x)

/-- Bridge from `PMF.toOuterMeasure` to `(PMF.toMeasure).real` for a `PMF` on a discrete
measurable space. -/
private theorem pmf_toOuterMeasure_toReal_eq_measureReal {α : Type*} [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (p : PMF α) (s : Set α) :
    (p.toOuterMeasure s).toReal = p.toMeasure.real s := by
  rw [Measure.real, PMF.toMeasure_apply_eq_toOuterMeasure_apply p MeasurableSet.of_discrete]

/-- Integral of a real function against a `PMF` on a finite type equals the finite expectation
sum `∑ a, (p a).toReal * f a`. -/
theorem pmf_integral_eq_sum {α : Type*} [Fintype α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (p : PMF α) (f : α → ℝ) :
    ∫ a, f a ∂p.toMeasure = ∑ a, (p a).toReal * f a := by
  rw [integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl (fun a _ ↦ ?_)
  rw [smul_eq_mul, Measure.real, PMF.toMeasure_apply_singleton _ _ MeasurableSet.of_discrete]

private theorem pmf_pi_apply_indep_bound {n : ℕ} {α : Fin n → Type*}
    [∀ i, Fintype (α i)] (p : ∀ i, PMF (α i)) (f : ∀ i, α i → ℝ)
    (S : Set (∀ i, α i)) {b : ℝ}
    (h : ∀ [∀ i, MeasurableSpace (α i)] [∀ i, DiscreteMeasurableSpace (α i)]
        [DiscreteMeasurableSpace (∀ i, α i)],
        iIndepFun (fun i (ω : ∀ j, α j) ↦ f i (ω i))
          (Cslib.Probability.PMF.pi p).toMeasure →
        (∀ i : Fin n, ∫ ω, f i (ω i) ∂(Cslib.Probability.PMF.pi p).toMeasure =
          ∑ a : α i, (p i a).toReal * f i a) →
        (∫ ω, (∑ i : Fin n, f i (ω i)) ∂(Cslib.Probability.PMF.pi p).toMeasure =
          ∑ i : Fin n, ∑ a : α i, (p i a).toReal * f i a) →
        (Cslib.Probability.PMF.pi p).toMeasure.real S ≤ b) :
    ((Cslib.Probability.PMF.pi p).toOuterMeasure S).toReal ≤ b := by
  let _ : ∀ i, MeasurableSpace (α i) := fun _ ↦ ⊤
  have _ : ∀ i, DiscreteMeasurableSpace (α i) := fun _ ↦ ⟨fun _ ↦ trivial⟩
  have _ : DiscreteMeasurableSpace (∀ i, α i) := discreteMeasurableSpace_pi_of_finite
  have h_indep : iIndepFun (fun i (ω : ∀ j, α j) ↦ f i (ω i))
      (Cslib.Probability.PMF.pi p).toMeasure :=
    (Cslib.Probability.PMF.iIndepFun_pi p).comp f (fun _ ↦ measurable_of_finite _)
  have h_mean : ∀ i : Fin n,
      ∫ ω, f i (ω i) ∂(Cslib.Probability.PMF.pi p).toMeasure =
        ∑ a : α i, (p i a).toReal * f i a := by
    intro i
    rw [pmf_integral_eq_sum]
    exact Cslib.Probability.PMF.sum_pi_mul_eval p i (f i)
  have h_sum :
      ∫ ω, (∑ i : Fin n, f i (ω i)) ∂(Cslib.Probability.PMF.pi p).toMeasure =
        ∑ i : Fin n, ∑ a : α i, (p i a).toReal * f i a := by
    rw [pmf_integral_eq_sum]
    exact Cslib.Probability.PMF.sum_pi_mul_sum p f
  rw [pmf_toOuterMeasure_toReal_eq_measureReal]
  exact h h_indep h_mean h_sum

/-- Product-`PMF` sharp Hoeffding inequality (`n ≥ 1`, `γ ≥ 0`, `≤ 2 exp (-γ² / 2)`). -/
theorem pmf_pi_hoeffding_abs_sum_sub_mean_ge_le {n : ℕ} (hn : 1 ≤ n) {α : Fin n → Type*}
    [∀ i, Fintype (α i)] (p : ∀ i, PMF (α i)) (f : ∀ i, α i → ℝ)
    (hf : ∀ i a, f i a ∈ Set.Icc (-1 : ℝ) 1) {γ : ℝ} (hγ0 : 0 ≤ γ) :
    ((Cslib.Probability.PMF.pi p).toOuterMeasure
      {ω | γ * Real.sqrt n ≤
        |∑ i : Fin n, (f i (ω i) - ∑ a : α i, (p i a).toReal * f i a)|}).toReal ≤
      2 * Real.exp (-(γ ^ 2 / 2)) := by
  refine pmf_pi_apply_indep_bound p f _ (fun h_indep h_mean _ ↦ ?_)
  have h := hoeffding_abs_sum_sub_mean_ge_le (μ := (Cslib.Probability.PMF.pi p).toMeasure)
    hn h_indep (fun _ ↦ (measurable_of_finite _).aemeasurable)
    (fun i ↦ Filter.Eventually.of_forall (fun ω ↦ hf i (ω i))) hγ0
  simpa [h_mean] using h

/-- Product-`PMF` specialization of Lemma `lem:chernoff-11` (Hoeffding for `[-1, 1]` random
variables). -/
theorem pmf_pi_hoeffding_abs_sum_sub_mean_gt_le {n : ℕ} {α : Fin n → Type*}
    [∀ i, Fintype (α i)] (p : ∀ i, PMF (α i)) (f : ∀ i, α i → ℝ)
    (hf : ∀ i a, f i a ∈ Set.Icc (-1 : ℝ) 1) {γ : ℝ} (hγ : 1 ≤ γ) :
    ((Cslib.Probability.PMF.pi p).toOuterMeasure
      {ω | γ * Real.sqrt n <
        |∑ i : Fin n, (f i (ω i) - ∑ a : α i, (p i a).toReal * f i a)|}).toReal ≤
      2 * Real.exp (-(γ ^ 2 / 8)) := by
  refine pmf_pi_apply_indep_bound p f _ (fun h_indep h_mean _ ↦ ?_)
  have h := hoeffding_abs_sum_sub_mean_gt_le (μ := (Cslib.Probability.PMF.pi p).toMeasure)
    h_indep (fun _ ↦ (measurable_of_finite _).aemeasurable)
    (fun i ↦ Filter.Eventually.of_forall (fun ω ↦ hf i (ω i))) hγ
  simpa [h_mean] using h

/-- Product-`PMF` specialization of Lemma `lem:chernoff-01` (Bernstein for `[0, B]` random
variables). -/
theorem pmf_pi_bernstein_abs_sum_sub_mean_gt_le {m : ℕ} {α : Fin m → Type*}
    [∀ i, Fintype (α i)] (p : ∀ i, PMF (α i)) (f : ∀ i, α i → ℝ) {B : ℝ} (hB0 : 0 ≤ B)
    (hf : ∀ i a, f i a ∈ Set.Icc (0 : ℝ) B) {γ : ℝ} (hγ : 1 ≤ γ) :
    ((Cslib.Probability.PMF.pi p).toOuterMeasure
      {ω | γ * (Real.sqrt (B * ∑ i : Fin m, ∑ a : α i, (p i a).toReal * f i a) + B) <
        |(∑ i : Fin m, f i (ω i)) -
          ∑ i : Fin m, ∑ a : α i, (p i a).toReal * f i a|}).toReal ≤
      2 * Real.exp (-(γ / 2)) := by
  refine pmf_pi_apply_indep_bound p f _ (fun h_indep _ h_mean_sum ↦ ?_)
  have h := bernstein_abs_sum_sub_mean_gt_le (μ := (Cslib.Probability.PMF.pi p).toMeasure)
    hB0 h_indep (fun _ ↦ (measurable_of_finite _).aemeasurable)
    (fun i ↦ Filter.Eventually.of_forall (fun ω ↦ hf i (ω i))) hγ
  simpa [h_mean_sum] using h

/-- Majority-good amplification for i.i.d. draws from a finite `PMF`:
If a single draw fails `good` with probability at most `1 / 3`, then among `R ≥ 1` independent
draws, the probability that at most `R / 2` draws satisfy `good` is at most
`2 * exp (-R / 18)`. -/
theorem pmf_pi_majority_good {α : Type*} [Finite α] (p : PMF α) (good : α → Prop)
    [DecidablePred good]
    (hfail : (p.toOuterMeasure {a | ¬ good a}).toReal ≤ 1 / 3)
    {R : ℕ} (hR : 1 ≤ R) :
    ((Cslib.Probability.PMF.pi (fun _ : Fin R ↦ p)).toOuterMeasure
      {ω | ¬ R < 2 * (Finset.univ.filter (fun i : Fin R ↦ good (ω i))).card}).toReal ≤
      2 * Real.exp (-(R : ℝ) / 18) := by
  let _ : Fintype α := Fintype.ofFinite α
  let bad : α → ℝ := fun a ↦ if good a then -1 else 1
  have hbad_mem : ∀ a, bad a ∈ Set.Icc (-1 : ℝ) 1 := by
    intro a; dsimp only [bad]; split_ifs <;> constructor <;> norm_num
  have hmean_bad : ∑ a : α, (p a).toReal * bad a ≤ -(1 / 3 : ℝ) := by
    have hsum_one : ∑ a : α, (p a).toReal = 1 := by
      have h1 := Cslib.Probability.PMF.toOuterMeasure_apply_toReal p Set.univ
      have huniv : p.toOuterMeasure Set.univ = 1 := by
        have h2 := Cslib.Probability.PMF.toOuterMeasure_add_compl_ennreal p Set.univ
        simpa using h2
      rw [huniv, ENNReal.toReal_one] at h1
      simpa using h1.symm
    have h_ev : (p.toOuterMeasure {a | ¬ good a}).toReal =
        ∑ a : α, if ¬ good a then (p a).toReal else 0 := by
      rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
      refine Finset.sum_congr rfl (fun a _ ↦ ?_)
      by_cases hg : good a <;> simp [hg]
    have h_eq : ∑ a : α, (p a).toReal * bad a =
        2 * (∑ a : α, if ¬ good a then (p a).toReal else 0) - ∑ a : α, (p a).toReal := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun a _ ↦ ?_)
      dsimp only [bad]; split_ifs <;> ring
    rw [h_eq, hsum_one, ← h_ev]
    linarith
  set γ : ℝ := Real.sqrt R / 3
  have hγ0 : 0 ≤ γ := by positivity
  have h_sub :
      {ω : Fin R → α | ¬ R < 2 * (Finset.univ.filter (fun i : Fin R ↦ good (ω i))).card} ⊆
      {ω : Fin R → α | γ * Real.sqrt R ≤
        |∑ i : Fin R, (bad (ω i) - ∑ a : α, (p a).toReal * bad a)|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, not_lt] at hω ⊢
    have h_split : ∑ i : Fin R, bad (ω i) =
        ((Finset.univ.filter (fun i : Fin R ↦ ¬ good (ω i))).card : ℝ) -
        ((Finset.univ.filter (fun i : Fin R ↦ good (ω i))).card : ℝ) := by
      have h1 : ∑ i : Fin R, bad (ω i) =
          ∑ i : Fin R, ((if ¬ good (ω i) then (1 : ℝ) else 0) -
            (if good (ω i) then (1 : ℝ) else 0)) := by
        refine Finset.sum_congr rfl (fun i _ ↦ ?_)
        dsimp only [bad]
        by_cases hg : good (ω i) <;> simp [hg]
      rw [h1, Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole]
    have h_compl :
        (Finset.univ.filter (fun i : Fin R ↦ ¬ good (ω i))).card +
        (Finset.univ.filter (fun i : Fin R ↦ good (ω i))).card = R := by
      have hdisj : Disjoint
          (Finset.univ.filter (fun i : Fin R ↦ ¬ good (ω i)))
          (Finset.univ.filter (fun i : Fin R ↦ good (ω i))) := by
        rw [Finset.disjoint_filter]; intro i _ h1 h2; exact h1 h2
      rw [← Finset.card_union_of_disjoint hdisj]
      have hunion :
          Finset.univ.filter (fun i : Fin R ↦ ¬ good (ω i)) ∪
          Finset.univ.filter (fun i : Fin R ↦ good (ω i)) = Finset.univ := by
        ext i; by_cases hg : good (ω i) <;> simp [hg]
      rw [hunion]; simp
    have hω' : 2 * ((Finset.univ.filter (fun i : Fin R ↦ good (ω i))).card : ℝ) ≤ (R : ℝ) := by
      exact_mod_cast hω
    have h_compl' : ((Finset.univ.filter (fun i : Fin R ↦ ¬ good (ω i))).card : ℝ) +
        ((Finset.univ.filter (fun i : Fin R ↦ good (ω i))).card : ℝ) = (R : ℝ) := by
      exact_mod_cast h_compl
    have h_bad_nn : (0 : ℝ) ≤ ∑ i : Fin R, bad (ω i) := by linarith
    have h_diff_ge : (R : ℝ) / 3 ≤
        ∑ i : Fin R, (bad (ω i) - ∑ a : α, (p a).toReal * bad a) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      nlinarith
    have hγ_mul : γ * Real.sqrt R = (R : ℝ) / 3 := by
      dsimp only [γ]
      rw [div_mul_eq_mul_div, Real.mul_self_sqrt (Nat.cast_nonneg R)]
    rw [hγ_mul]
    exact h_diff_ge.trans (le_abs_self _)
  have h_mono :
      ((Cslib.Probability.PMF.pi (fun _ : Fin R ↦ p)).toOuterMeasure
        {ω : Fin R → α | ¬ R < 2 * (Finset.univ.filter (fun i : Fin R ↦ good (ω i))).card}).toReal ≤
      ((Cslib.Probability.PMF.pi (fun _ : Fin R ↦ p)).toOuterMeasure
        {ω : Fin R → α | γ * Real.sqrt R ≤
          |∑ i : Fin R, (bad (ω i) - ∑ a : α, (p a).toReal * bad a)|}).toReal := by
    exact (ENNReal.toReal_le_toReal
      (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)).mpr
      ((Cslib.Probability.PMF.pi (fun _ : Fin R ↦ p)).toOuterMeasure.mono h_sub)
  have h_hoeff := pmf_pi_hoeffding_abs_sum_sub_mean_ge_le hR
    (fun _ : Fin R ↦ p) (fun _ ↦ bad) (fun _ a ↦ hbad_mem a) hγ0
  have h_exp_eq : -(γ ^ 2 / 2) = -(R : ℝ) / 18 := by
    dsimp only [γ]
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg R)]
    ring
  rw [h_exp_eq] at h_hoeff
  exact h_mono.trans h_hoeff

/-- Median amplification for i.i.d. draws from a finite `PMF`:
If a single draw `X ~ p` fails to lie within `ε` of `target` with probability at most `1 / 3`,
then `Cslib.median` of `R ≥ 1` independent draws fails with probability at most
`2 * exp (-R / 18)`. -/
theorem pmf_median_amplification {α : Type*} [Finite α] (p : PMF α) (est : α → ℝ)
    (target ε : ℝ) (hfail : (p.toOuterMeasure {a | ε < |est a - target|}).toReal ≤ 1 / 3)
    {R : ℕ} (hR : 1 ≤ R) :
    ((Cslib.Probability.PMF.pi (fun _ : Fin R ↦ p)).toOuterMeasure
      {ω | ε < |Cslib.median (fun i : Fin R ↦ est (ω i)) - target|}).toReal ≤
      2 * Real.exp (-(R : ℝ) / 18) := by
  classical
  have h_sub :
      {ω : Fin R → α | ε < |Cslib.median (fun i : Fin R ↦ est (ω i)) - target|} ⊆
      {ω : Fin R → α | ¬ R <
        2 * (Finset.univ.filter (fun i : Fin R ↦ |est (ω i) - target| ≤ ε)).card} := by
    intro ω hω hmaj
    simp only [Set.mem_ofPred_eq] at hω
    have hmed := Cslib.abs_median_sub_le (v := fun i : Fin R ↦ est (ω i)) (by simpa using hmaj)
    linarith
  have h_mono :
      ((Cslib.Probability.PMF.pi (fun _ : Fin R ↦ p)).toOuterMeasure
        {ω : Fin R → α | ε < |Cslib.median (fun i : Fin R ↦ est (ω i)) - target|}).toReal ≤
      ((Cslib.Probability.PMF.pi (fun _ : Fin R ↦ p)).toOuterMeasure
        {ω : Fin R → α | ¬ R <
          2 * (Finset.univ.filter (fun i : Fin R ↦ |est (ω i) - target| ≤ ε)).card}).toReal := by
    exact (ENNReal.toReal_le_toReal
      (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)).mpr
      ((Cslib.Probability.PMF.pi (fun _ : Fin R ↦ p)).toOuterMeasure.mono h_sub)
  have hfail' : (p.toOuterMeasure {a | ¬ |est a - target| ≤ ε}).toReal ≤ 1 / 3 := by
    simpa [not_le] using hfail
  exact h_mono.trans (pmf_pi_majority_good p (fun a ↦ |est a - target| ≤ ε) hfail' hR)

end PMFBridges

end Papers.arxiv_2601_04444
