module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhuowei Liu, "Weak mixing and
   non-recurrence along finitely generated multiplicative semigroups of $\mathbb N$",
   arXiv:2610.33710, https://arxiv.org/abs/2610.33710. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2610_33710.WalshOperators

import PaperLib.Analysis.LectureErgodicTransformations.MeanDecorrelation
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.ProductMeasure

/-!
# Coin-Flip Spectral Measures and Cesàro Decay of Unitary Walsh Products

This module proves that any infinite unitary Walsh product `U` on `HSpace` built from nonzero phases
`θ'` decaying by at least a factor of `1 / 4` at each step has vanishing Cesàro-averaged matrix
coefficients (`tendsto_cesaro_unitaryWalsh`), by identifying finite-product inner products on basis
vectors with integrals against the atomless infinite Bernoulli coin-flip measure and applying Wiener
mean decorrelation on `UnitAddCircle`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2610_33710.tendsto_cesaro_unitaryWalsh`:
  Cesàro decay `(N : ℝ)⁻¹ * ∑ n ∈ range N, |⟪(U ^ n) x, y⟫_ℝ| → 0` for all `x y : HSpace`.

## Source correspondence

- `main2.tex`, `\label{lem:grivaux}` (spectral weak-mixing input).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_33710

open Filter Finset MeasureTheory InnerProductSpace ContinuousLinearMap Complex
open scoped ENNReal NNReal Topology RealInnerProductSpace lp ProbabilityTheory symmDiff
  ComplexConjugate

private lemma integral_uniformBoolMeasure_complex (f : Bool → ℂ) :
    ∫ b : Bool, f b ∂MeasureTheory.uniformBoolMeasure = (f true + f false) / 2 := by
  have hf : Integrable f MeasureTheory.uniformBoolMeasure := .of_finite
  rw [integral_fintype hf]
  simp only [Fintype.sum_bool, MeasureTheory.measureReal_uniformBoolMeasure_singleton,
    Complex.real_smul]
  push_cast; ring

private noncomputable def coinMeasure : Measure (ℕ → Bool) :=
  Measure.infinitePi (fun _ : ℕ ↦ MeasureTheory.uniformBoolMeasure)

private instance : IsProbabilityMeasure coinMeasure := by
  dsimp [coinMeasure]; infer_instance

private lemma coinMeasure_singleton (a : ℕ → Bool) : coinMeasure {a} = 0 := by
  have hbound (M : ℕ) : coinMeasure {a} ≤ ((2 : ℝ≥0∞)⁻¹) ^ M := by
    have hsub : {a} ⊆ (Finset.range M : Set ℕ).pi (fun i ↦ {a i}) := fun ω hω i _ ↦ by
      rw [Set.mem_singleton_iff.mp hω]; exact Set.mem_singleton _
    refine (measure_mono hsub).trans_eq ?_
    rw [coinMeasure, Measure.infinitePi_pi _ (fun i _ ↦ MeasurableSet.singleton (a i))]
    simp [MeasureTheory.uniformBoolMeasure_singleton]
  exact nonpos_iff_eq_zero.mp (ge_of_tendsto'
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by rw [ENNReal.inv_lt_one]; norm_num)) hbound)

private lemma θ_decay_from_step {θ' : ℕ → ℝ} (hθ_step : ∀ j, |θ' (j + 1)| ≤ |θ' j| / 4)
    (k j : ℕ) : |θ' (k + j)| ≤ |θ' k| * ((4 : ℝ)⁻¹) ^ j := by
  induction j with
  | zero => simp
  | succ j ih => rw [Nat.add_succ, pow_succ]; linarith [hθ_step (k + j)]

private lemma summable_abs_θ {θ' : ℕ → ℝ} (hθ_step : ∀ j, |θ' (j + 1)| ≤ |θ' j| / 4) :
    Summable (fun j : ℕ ↦ |θ' j|) :=
  Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
    (fun j ↦ by simpa using θ_decay_from_step hθ_step 0 j)
    ((summable_geometric_of_lt_one (r := (4 : ℝ)⁻¹) (by norm_num) (by norm_num)).mul_left |θ' 0|)

private noncomputable def coinExpChar (θ₀ : ℝ) (θ' : ℕ → ℝ) (ω : ℕ → Bool) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I *
    ((θ₀ + ∑' j : ℕ, (if ω j then θ' j else 0) : ℝ) : ℂ))

private lemma continuous_coinExpChar (θ₀ : ℝ) {θ' : ℕ → ℝ}
    (hθ_step : ∀ j, |θ' (j + 1)| ≤ |θ' j| / 4) :
    Continuous (coinExpChar θ₀ θ') := by
  refine Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
    (continuous_const.add ?_)))
  refine continuous_tsum
    (fun j ↦ (continuous_of_discreteTopology
      (f := fun b : Bool ↦ if b then θ' j else 0)).comp (continuous_apply j))
    (summable_abs_θ hθ_step) (fun j ω ↦ ?_)
  by_cases h : ω j <;> simp [h]

private lemma norm_coinExpChar (θ₀ : ℝ) (θ' : ℕ → ℝ) (ω : ℕ → Bool) :
    ‖coinExpChar θ₀ θ' ω‖ = 1 := by
  dsimp [coinExpChar]
  have harg : 2 * Real.pi * Complex.I *
      ((θ₀ + ∑' j : ℕ, (if ω j then θ' j else 0) : ℝ) : ℂ) =
      ((2 * Real.pi * (θ₀ + ∑' j : ℕ, (if ω j then θ' j else 0)) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

private lemma coinExpChar_mul_conj_ne_one {θ₀ : ℝ} {θ' : ℕ → ℝ}
    (hθ_ne : ∀ j, θ' j ≠ 0) (hθ0 : |θ' 0| ≤ (8 : ℝ)⁻¹)
    (hθ_step : ∀ j, |θ' (j + 1)| ≤ |θ' j| / 4)
    {ω₁ ω₂ : ℕ → Bool} (hne : ω₁ ≠ ω₂) :
    coinExpChar θ₀ θ' ω₁ * conj (coinExpChar θ₀ θ' ω₂) ≠ 1 := by
  classical
  have hθ_sum := summable_abs_θ hθ_step
  have hsum_ω (ω : ℕ → Bool) : Summable (fun j : ℕ ↦ if ω j then θ' j else 0) :=
    .of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun j ↦ by by_cases h : ω j <;> simp [h]) hθ_sum
  let d : ℕ → ℝ := fun j ↦ (if ω₁ j then θ' j else 0) - (if ω₂ j then θ' j else 0)
  have hd_sum : Summable d := (hsum_ω ω₁).sub (hsum_ω ω₂)
  have hd_abs_le (j : ℕ) : |d j| ≤ |θ' j| := by
    dsimp [d]; cases ω₁ j <;> cases ω₂ j <;> simp
  intro heq1
  have hexp_diff :
      coinExpChar θ₀ θ' ω₁ * conj (coinExpChar θ₀ θ' ω₂) =
        Complex.exp (((2 * Real.pi * ∑' j : ℕ, d j : ℝ) : ℂ) * Complex.I) := by
    dsimp [coinExpChar]
    rw [← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    have htsum_sub :
        (∑' j : ℕ, (if ω₁ j then θ' j else 0)) - ∑' j : ℕ, (if ω₂ j then θ' j else 0) =
          ∑' j : ℕ, d j := (Summable.tsum_sub (hsum_ω ω₁) (hsum_ω ω₂)).symm
    rw [← htsum_sub]
    simp only [map_mul, map_add, Complex.conj_ofReal, Complex.conj_I, Complex.conj_ofNat,
      Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  rw [hexp_diff, Complex.exp_eq_one_iff] at heq1
  rcases heq1 with ⟨z, hz⟩
  have him := congrArg Complex.im hz
  have hzr : ((z : ℂ) * (2 * Real.pi * Complex.I)).im = 2 * Real.pi * (z : ℝ) := by
    have : (z : ℂ) * (2 * Real.pi * Complex.I) = ((2 * Real.pi * (z : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [this, Complex.mul_I_im, Complex.ofReal_re]
  rw [Complex.mul_I_im, Complex.ofReal_re, hzr] at him
  have hd_tsum : ∑' j : ℕ, d j = (z : ℝ) :=
    mul_left_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0) him
  have hz0 : z = 0 := by
    have habs_z : |(z : ℝ)| < 1 := by
      rw [← hd_tsum]
      have h1 : |∑' j : ℕ, d j| ≤ ∑' j : ℕ, |d j| := by
        simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hd_sum.norm
      have h2 : (∑' j : ℕ, |d j|) ≤ ∑' j : ℕ, |θ' j| :=
        hd_sum.abs.tsum_le_tsum hd_abs_le hθ_sum
      have h3 : (∑' j : ℕ, |θ' j|) ≤ |θ' 0| * (1 - (4 : ℝ)⁻¹)⁻¹ := by
        rw [← tsum_geometric_of_lt_one (r := (4 : ℝ)⁻¹) (by norm_num) (by norm_num),
          ← tsum_mul_left]
        exact hθ_sum.tsum_le_tsum (fun j ↦ by simpa using θ_decay_from_step hθ_step 0 j)
          ((summable_geometric_of_lt_one (r := (4 : ℝ)⁻¹) (by norm_num) (by norm_num)).mul_left _)
      linarith
    have hz_lt : (z : ℝ) < 1 ∧ -1 < (z : ℝ) := ⟨(abs_lt.mp habs_z).2, (abs_lt.mp habs_z).1⟩
    have h1 : z < 1 := by exact_mod_cast hz_lt.1
    have h2 : -1 < z := by exact_mod_cast hz_lt.2
    omega
  rw [hz0, Int.cast_zero] at hd_tsum
  have hex : ∃ j : ℕ, ω₁ j ≠ ω₂ j := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  let k : ℕ := Nat.find hex
  have hk_ne : ω₁ k ≠ ω₂ k := Nat.find_spec hex
  have hd_zero_lt : ∀ j < k, d j = 0 := fun j hj ↦ by
    dsimp [d]; rw [not_not.mp (Nat.find_min hex hj), sub_self]
  have hdk_abs : |d k| = |θ' k| := by
    dsimp [d]; cases h1 : ω₁ k <;> cases h2 : ω₂ k <;> simp_all
  have hshift := hd_sum.sum_add_tsum_nat_add (k + 1)
  rw [Finset.sum_range_succ, Finset.sum_eq_zero (fun j hj ↦ hd_zero_lt j (Finset.mem_range.mp hj)),
    zero_add, hd_tsum] at hshift
  have hdk_eq : |d k| = |∑' j : ℕ, d (j + (k + 1))| := by
    rw [eq_neg_of_add_eq_zero_left hshift, abs_neg]
  have ht_sum : Summable (fun j : ℕ ↦ d (j + (k + 1))) :=
    hd_sum.comp_injective (add_left_injective _)
  have ht_abs_sum : Summable (fun j : ℕ ↦ |θ' (j + (k + 1))|) :=
    hθ_sum.comp_injective (add_left_injective _)
  have htail_abs : |∑' j : ℕ, d (j + (k + 1))| ≤ |θ' k| / 3 := by
    have h1 : |∑' j : ℕ, d (j + (k + 1))| ≤ ∑' j : ℕ, |d (j + (k + 1))| := by
      simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm ht_sum.norm
    have h2 : (∑' j : ℕ, |d (j + (k + 1))|) ≤ ∑' j : ℕ, |θ' (j + (k + 1))| :=
      ht_sum.abs.tsum_le_tsum (fun j ↦ hd_abs_le _) ht_abs_sum
    have h3 : (∑' j : ℕ, |θ' (j + (k + 1))|) ≤
        (|θ' k| / 4) * ∑' j : ℕ, ((4 : ℝ)⁻¹) ^ j := by
      rw [← tsum_mul_left]
      refine ht_abs_sum.tsum_le_tsum (fun j ↦ ?_)
        ((summable_geometric_of_lt_one (r := (4 : ℝ)⁻¹) (by norm_num) (by norm_num)).mul_left _)
      have hdec := θ_decay_from_step hθ_step k (j + 1)
      rw [show k + (j + 1) = j + (k + 1) by omega, pow_succ'] at hdec
      linarith
    rw [tsum_geometric_of_lt_one (r := (4 : ℝ)⁻¹) (by norm_num) (by norm_num)] at h3
    linarith
  linarith [abs_pos.mpr (hθ_ne k)]

private lemma tendsto_cesaro_coinExpChar (θ₀ : ℝ) {θ' : ℕ → ℝ}
    (hθ_ne : ∀ j, θ' j ≠ 0) (hθ0 : |θ' 0| ≤ (8 : ℝ)⁻¹)
    (hθ_step : ∀ j, |θ' (j + 1)| ≤ |θ' j| / 4)
    (g : (ℕ → Bool) → ℂ) (hg : Continuous g) :
    Tendsto
      (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N,
        ‖∫ ω : ℕ → Bool, g ω * (coinExpChar θ₀ θ' ω) ^ n ∂coinMeasure‖ ^ 2)
      atTop (𝓝 0) := by
  have hcont_φ : Continuous (coinExpChar θ₀ θ') := continuous_coinExpChar θ₀ hθ_step
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  let B : ℝ := max (M ^ 2) 1
  have hB_pos : 0 ≤ B := by positivity
  have hg_le (ω : ℕ → Bool) : ‖g ω‖ ≤ B := by
    have h1 := hM ω (Set.mem_univ _)
    by_cases hM1 : M ≤ 1
    · exact h1.trans (hM1.trans (le_max_right _ _))
    · have : M ≤ M ^ 2 := by nlinarith
      exact h1.trans (this.trans (le_max_left _ _))
  have hg_prod_le (p : (ℕ → Bool) × (ℕ → Bool)) : ‖g p.1 * conj (g p.2)‖ ≤ B := by
    rw [norm_mul, RCLike.norm_conj]
    have h1 := hM p.1 (Set.mem_univ _)
    have h2 := hM p.2 (Set.mem_univ _)
    exact ((mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)).trans_eq (sq M).symm).trans
      (le_max_left _ _)
  have hprod_unit (p : (ℕ → Bool) × (ℕ → Bool)) :
      ‖coinExpChar θ₀ θ' p.1 * conj (coinExpChar θ₀ θ' p.2)‖ = 1 := by
    rw [norm_mul, RCLike.norm_conj, norm_coinExpChar, norm_coinExpChar, mul_one]
  have hsq (n : ℕ) :
      ‖∫ ω, g ω * (coinExpChar θ₀ θ' ω) ^ n ∂coinMeasure‖ ^ 2 =
        ∫ p : (ℕ → Bool) × (ℕ → Bool),
          (g p.1 * conj (g p.2) *
            (coinExpChar θ₀ θ' p.1 * conj (coinExpChar θ₀ θ' p.2)) ^ n).re
          ∂(coinMeasure.prod coinMeasure) := by
    have hint_n : Integrable (fun ω ↦ g ω * (coinExpChar θ₀ θ' ω) ^ n) coinMeasure :=
      Integrable.of_bound (hg.mul (hcont_φ.pow n)).aestronglyMeasurable B
        (Eventually.of_forall fun ω ↦ by
          rw [norm_mul, norm_pow, norm_coinExpChar, one_pow, mul_one]; exact hg_le ω)
    have hprod_int : Integrable (fun p : (ℕ → Bool) × (ℕ → Bool) ↦
        g p.1 * conj (g p.2) * (coinExpChar θ₀ θ' p.1 * conj (coinExpChar θ₀ θ' p.2)) ^ n)
        (coinMeasure.prod coinMeasure) :=
      Integrable.of_bound (((hg.comp continuous_fst).mul
        (continuous_star.comp (hg.comp continuous_snd)) |>.mul
        (((hcont_φ.comp continuous_fst).mul
          (continuous_star.comp (hcont_φ.comp continuous_snd))).pow n)).aestronglyMeasurable) B
        (Eventually.of_forall fun p ↦ by
          rw [norm_mul, norm_pow, hprod_unit p, one_pow, mul_one]; exact hg_prod_le p)
    have hmul :
        (∫ ω, g ω * (coinExpChar θ₀ θ' ω) ^ n ∂coinMeasure) *
          conj (∫ ω, g ω * (coinExpChar θ₀ θ' ω) ^ n ∂coinMeasure) =
          ∫ p : (ℕ → Bool) × (ℕ → Bool),
            g p.1 * conj (g p.2) *
              (coinExpChar θ₀ θ' p.1 * conj (coinExpChar θ₀ θ' p.2)) ^ n
            ∂(coinMeasure.prod coinMeasure) := by
      have hconj : conj (∫ ω, g ω * (coinExpChar θ₀ θ' ω) ^ n ∂coinMeasure) =
          ∫ ω, conj (g ω * (coinExpChar θ₀ θ' ω) ^ n) ∂coinMeasure :=
        (RCLike.conjCLE.toContinuousLinearMap.integral_comp_comm hint_n).symm
      rw [hconj, ← integral_prod_mul]
      refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
      dsimp only; rw [map_mul, map_pow, mul_pow]; ring
    have hre := congrArg Complex.re hmul
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq] at hre
    exact hre.trans (RCLike.reCLM.integral_comp_comm hprod_int).symm
  let termFn (n : ℕ) (p : (ℕ → Bool) × (ℕ → Bool)) : ℝ :=
    (g p.1 * conj (g p.2) * (coinExpChar θ₀ θ' p.1 * conj (coinExpChar θ₀ θ' p.2)) ^ n).re
  let F : ℕ → (ℕ → Bool) × (ℕ → Bool) → ℝ := fun N p ↦
    if N = 0 then 0 else (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, termFn n p
  have hcont_term (n : ℕ) : Continuous (termFn n) :=
    Complex.continuous_re.comp (((hg.comp continuous_fst).mul
      (continuous_star.comp (hg.comp continuous_snd))).mul
      (((hcont_φ.comp continuous_fst).mul
        (continuous_star.comp (hcont_φ.comp continuous_snd))).pow n))
  have hint_eq (N : ℕ) : ∫ p, F N p ∂(coinMeasure.prod coinMeasure) =
      (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N,
        ‖∫ ω, g ω * (coinExpChar θ₀ θ' ω) ^ n ∂coinMeasure‖ ^ 2 := by
    by_cases hN : N = 0
    · subst hN; simp [F]
    · have hfn : F N = fun p ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, termFn n p :=
        funext fun p ↦ by dsimp [F]; rw [ite_eq_right hN]
      rw [hfn, integral_const_mul, integral_finsetSum]
      · simp_rw [hsq]; rfl
      · intro n _
        exact Integrable.of_bound (hcont_term n).aestronglyMeasurable B
          (Eventually.of_forall fun p ↦ by
            rw [Real.norm_eq_abs]
            refine (Complex.abs_re_le_norm _).trans ?_
            rw [norm_mul, norm_pow, hprod_unit p, one_pow, mul_one]; exact hg_prod_le p)
  have hF_meas (N : ℕ) : AEStronglyMeasurable (F N) (coinMeasure.prod coinMeasure) := by
    by_cases hN : N = 0
    · subst hN; exact aestronglyMeasurable_const
    · have hfn : F N = fun p ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, termFn n p :=
        funext fun p ↦ by dsimp [F]; rw [ite_eq_right hN]
      have hsum_cont : ∀ s : Finset ℕ, Continuous (fun p ↦ ∑ n ∈ s, termFn n p) := by
        intro s; induction s using Finset.induction_on with
        | empty => exact by simpa using continuous_const
        | insert a s' ha ih =>
          have heq : (fun p ↦ ∑ n ∈ insert a s', termFn n p) =
              fun p ↦ termFn a p + ∑ n ∈ s', termFn n p :=
            funext fun p ↦ Finset.sum_insert ha
          rw [heq]; exact (hcont_term a).add ih
      rw [hfn]
      exact (continuous_const.mul (hsum_cont _)).aestronglyMeasurable
  have hF_bound (N : ℕ) : ∀ᵐ p ∂(coinMeasure.prod coinMeasure), ‖F N p‖ ≤ B := by
    refine Eventually.of_forall fun p ↦ ?_
    by_cases hN : N = 0
    · subst hN; simp [F, hB_pos]
    · have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
      have hval : F N p = (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, termFn n p := by
        dsimp [F]; rw [ite_eq_right hN]
      rw [hval, norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr hN_pos.le)]
      refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hN_pos.le)).trans ?_
      have hterm (n : ℕ) : ‖termFn n p‖ ≤ B := by
        rw [Real.norm_eq_abs]
        refine (Complex.abs_re_le_norm _).trans ?_
        rw [norm_mul, norm_pow, hprod_unit p, one_pow, mul_one]
        exact hg_prod_le p
      calc
        (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, ‖termFn n p‖
            ≤ (N : ℝ)⁻¹ * ∑ _n ∈ Finset.range N, B :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ hterm n)
                (inv_nonneg.mpr hN_pos.le)
        _ = B := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
                inv_mul_cancel₀ hN_pos.ne', one_mul]
  have hdiag_zero : (coinMeasure.prod coinMeasure) {p | p.1 = p.2} = 0 := by
    rw [Measure.prod_apply (isClosed_eq continuous_fst continuous_snd).measurableSet]
    have hslice (ω : ℕ → Bool) :
        Prod.mk ω ⁻¹' {p : (ℕ → Bool) × (ℕ → Bool) | p.1 = p.2} = {ω} := by
      ext ω'; simp [eq_comm]
    simp_rw [hslice, coinMeasure_singleton, lintegral_zero]
  have hF_lim : ∀ᵐ p ∂(coinMeasure.prod coinMeasure), Tendsto (fun N ↦ F N p) atTop (𝓝 0) := by
    have hae_ne : ∀ᵐ p ∂(coinMeasure.prod coinMeasure), p.1 ≠ p.2 := by
      rwa [ae_iff, show {p : (ℕ → Bool) × (ℕ → Bool) | ¬ p.1 ≠ p.2} = {p | p.1 = p.2} by
        ext p; simp]
    filter_upwards [hae_ne] with p hp_ne
    let z : ℂ := coinExpChar θ₀ θ' p.1 * conj (coinExpChar θ₀ θ' p.2)
    have hz_ne : z ≠ 1 := coinExpChar_mul_conj_ne_one hθ_ne hθ0 hθ_step hp_ne
    have hrhs : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * (2 * B / ‖z - 1‖)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      simpa only [zero_mul] using h0.mul_const (2 * B / ‖z - 1‖)
    refine squeeze_zero_norm' ?_ hrhs
    filter_upwards [eventually_ne_atTop 0] with N hN
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    have hval : F N p = (N : ℝ)⁻¹ * (g p.1 * conj (g p.2) * ((z ^ N - 1) / (z - 1))).re := by
      dsimp [F, termFn]; rw [ite_eq_right hN]
      congr 1
      rw [← Complex.re_sum, ← Finset.mul_sum, geom_sum_eq hz_ne]
    rw [hval, norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr hN_pos.le), Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hN_pos.le)
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, norm_div]
    have hzn : ‖z ^ N - 1‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_; rw [norm_pow, hprod_unit p, one_pow, norm_one]; norm_num
    have h1 := mul_le_mul (hg_prod_le p) (div_le_div_of_nonneg_right hzn (norm_nonneg (z - 1)))
      (div_nonneg (norm_nonneg (z ^ N - 1)) (norm_nonneg (z - 1))) hB_pos
    linarith [show B * (2 / ‖z - 1‖) = 2 * B / ‖z - 1‖ by ring]
  simpa only [hint_eq, integral_zero] using
    tendsto_integral_of_dominated_convergence (fun _ ↦ B) hF_meas (integrable_const B)
      hF_bound hF_lim

private lemma integral_finset_prod_coinMeasure (N : ℕ) (f : ℕ → Bool → ℂ) :
    ∫ ω : ℕ → Bool, (∏ j ∈ Finset.range N, f j (ω j)) ∂coinMeasure =
      ∏ j ∈ Finset.range N, ((f j true + f j false) / 2) := by
  let s : Finset ℕ := Finset.range N
  let φ : (Π i : s, Bool) → ℂ := fun y ↦ ∏ i : s, f i.1 (y i)
  have hφ_eq (ω : ℕ → Bool) :
      ∏ j ∈ s, f j (ω j) = φ (s.restrict ω) := by
    dsimp [φ, Finset.restrict_def]
    exact (Finset.prod_attach s fun j ↦ f j (ω j)).symm
  simp_rw [show Finset.range N = s from rfl, hφ_eq]
  have hmeas_φ : AEStronglyMeasurable φ (coinMeasure.map s.restrict) := by
    rw [coinMeasure, Measure.infinitePi_map_restrict]
    exact (continuous_of_discreteTopology (f := φ)).aestronglyMeasurable
  rw [← integral_map (Finset.measurable_restrict s).aemeasurable hmeas_φ,
    coinMeasure, Measure.infinitePi_map_restrict,
    MeasureTheory.integral_fintype_prod_eq_prod (fun i : s ↦ fun b : Bool ↦ f i.1 b)]
  simp_rw [integral_uniformBoolMeasure_complex]
  exact Finset.prod_attach s fun j ↦ (f j true + f j false) / 2

private lemma tendsto_prod_exp_two_pi_I {θ' : ℕ → ℝ}
    (hθ_step : ∀ j, |θ' (j + 1)| ≤ |θ' j| / 4) (ω : ℕ → Bool) :
    Tendsto
      (fun N : ℕ ↦ ∏ j ∈ Finset.range N,
        Complex.exp (2 * Real.pi * Complex.I * ((if ω j then θ' j else 0 : ℝ) : ℂ)))
      atTop
      (𝓝 (Complex.exp (2 * Real.pi * Complex.I *
        ((∑' j : ℕ, (if ω j then θ' j else 0) : ℝ) : ℂ)))) := by
  have hsum_ω : Summable (fun j : ℕ ↦ if ω j then θ' j else 0) :=
    .of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun j ↦ by by_cases h : ω j <;> simp [h]) (summable_abs_θ hθ_step)
  have hprod_eq (N : ℕ) :
      ∏ j ∈ Finset.range N,
          Complex.exp (2 * Real.pi * Complex.I * ((if ω j then θ' j else 0 : ℝ) : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I *
          ((∑ j ∈ Finset.range N, (if ω j then θ' j else 0) : ℝ) : ℂ)) := by
    rw [← Complex.exp_sum]
    congr 1
    rw [Complex.ofReal_sum, Finset.mul_sum]
  simp_rw [hprod_eq]
  have hcont : Continuous (fun r : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (r : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  exact hcont.continuousAt.tendsto.comp hsum_ω.hasSum.tendsto_sum_nat

private noncomputable def cesaroRealSubmodule {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    (Φ : ℕ → E →ₗ[ℝ] ℝ) : Submodule ℝ E where
  carrier := {x : E | Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, |Φ n x|) atTop (𝓝 0)}
  zero_mem' := by
    change Tendsto _ atTop (𝓝 0)
    simp_rw [map_zero, abs_zero, Finset.sum_const_zero, mul_zero]; exact tendsto_const_nhds
  add_mem' := fun {x y} hx hy ↦ by
    refine squeeze_zero
      (fun N ↦ mul_nonneg (inv_nonneg.mpr N.cast_nonneg)
        (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)) (fun N ↦ ?_) (by simpa using hx.add hy)
    rw [← mul_add, ← Finset.sum_add_distrib]
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun n _ ↦ by rw [map_add]; exact abs_add_le _ _)
      (inv_nonneg.mpr N.cast_nonneg)
  smul_mem' := fun c {x} hx ↦ by
    change Tendsto _ atTop (𝓝 0)
    have hsmul (n : ℕ) : |Φ n (c • x)| = |c| * |Φ n x| := by rw [map_smul, smul_eq_mul, abs_mul]
    simp_rw [hsmul, ← Finset.mul_sum, ← mul_assoc, mul_comm _ |c|, mul_assoc]
    simpa using hx.const_mul |c|

private lemma isClosed_cesaroRealSubmodule {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    (Φ : ℕ → E →ₗ[ℝ] ℝ) {K : ℝ} (hK : 0 ≤ K) (hbd : ∀ n x, |Φ n x| ≤ K * ‖x‖) :
    IsClosed (cesaroRealSubmodule Φ : Set E) := by
  rw [← closure_subset_iff_isClosed]
  intro x hx
  rw [SetLike.mem_coe]
  change Tendsto _ atTop (𝓝 0)
  rw [Metric.tendsto_atTop]
  intro ε hε
  let M_bd : ℝ := K + 1
  have hM_pos : 0 < M_bd := by positivity
  obtain ⟨y, hy_mem, hy_dist⟩ := Metric.mem_closure_iff.mp hx ((ε / 2) / M_bd) (by positivity)
  rw [dist_eq_norm] at hy_dist
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hy_mem (ε / 2) (half_pos hε)
  refine ⟨max M 1, fun N hN ↦ ?_⟩
  have hNM : M ≤ N := (le_max_left M 1).trans hN
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr ((le_max_right M 1).trans hN)
  have hdiff (n : ℕ) : |Φ n x| ≤ |Φ n y| + K * ‖x - y‖ := by
    have htri := abs_add_le (Φ n y) (Φ n (x - y))
    rw [← map_add, add_sub_cancel] at htri
    exact htri.trans (add_le_add le_rfl (hbd n (x - y)))
  have hnn : 0 ≤ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, |Φ n x| :=
    mul_nonneg (inv_nonneg.mpr hN_pos.le) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  have hy_lt : (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, |Φ n y| < ε / 2 :=
    (le_abs_self _).trans_lt (by simpa only [Real.dist_eq, sub_zero] using hM N hNM)
  have herr_lt : K * ‖x - y‖ < ε / 2 := calc
    K * ‖x - y‖ ≤ M_bd * ‖x - y‖ :=
      mul_le_mul_of_nonneg_right (by dsimp [M_bd]; linarith) (norm_nonneg _)
    _ < M_bd * ((ε / 2) / M_bd) := mul_lt_mul_of_pos_left hy_dist hM_pos
    _ = ε / 2 := mul_div_cancel₀ _ hM_pos.ne'
  calc
    (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, |Φ n x|
        ≤ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, (|Φ n y| + K * ‖x - y‖) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ hdiff n) (inv_nonneg.mpr hN_pos.le)
    _ = ((N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, |Φ n y|) + K * ‖x - y‖ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_add,
            ← mul_assoc (N : ℝ)⁻¹ N, inv_mul_cancel₀ hN_pos.ne', one_mul]
    _ < ε / 2 + ε / 2 := add_lt_add hy_lt herr_lt
    _ = ε := add_halves ε

private lemma tendsto_cesaro_abs_of_sq {f : ℕ → ℝ} (hf_nn : ∀ n, 0 ≤ f n)
    (hsq : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, f n ^ 2) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, f n) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop] at hsq ⊢
  intro ε hε
  obtain ⟨M, hM⟩ := hsq ((ε / 2) ^ 2 / (ε / 2 + 1)) (by positivity)
  refine ⟨max M 1, fun N hN ↦ ?_⟩
  have hNM : M ≤ N := (le_max_left M 1).trans hN
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr ((le_max_right M 1).trans hN)
  have hnn : 0 ≤ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, f n :=
    mul_nonneg (inv_nonneg.mpr hN_pos.le) (Finset.sum_nonneg fun n _ ↦ hf_nn n)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  have hpt (n : ℕ) : f n ≤ ε / 2 + (ε / 2)⁻¹ * f n ^ 2 := by
    have h := sq_nonneg (f n - ε / 2)
    have h2 : (ε / 2) * f n ≤ (ε / 2) ^ 2 + f n ^ 2 := by nlinarith
    have h3 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr (half_pos hε).le)
    rw [← mul_assoc, inv_mul_cancel₀ (half_pos hε).ne', one_mul, mul_add, sq (ε / 2),
      ← mul_assoc, inv_mul_cancel₀ (half_pos hε).ne', one_mul] at h3
    exact h3
  have hsq_lt : (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, f n ^ 2 < (ε / 2) ^ 2 / (ε / 2 + 1) :=
    (le_abs_self _).trans_lt (by simpa only [Real.dist_eq, sub_zero] using hM N hNM)
  have hinv_lt : (ε / 2)⁻¹ * ((N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, f n ^ 2) < ε / 2 := by
    have h1 := mul_lt_mul_of_pos_left hsq_lt (inv_pos.mpr (half_pos hε))
    have h2 : (ε / 2)⁻¹ * ((ε / 2) ^ 2 / (ε / 2 + 1)) < ε / 2 := by
      have heq : (ε / 2)⁻¹ * ((ε / 2) ^ 2 / (ε / 2 + 1)) = (ε / 2) / (ε / 2 + 1) := by
        field_simp [(half_pos hε).ne']
      rw [heq, div_lt_iff₀ (by linarith)]
      nlinarith
    exact h1.trans h2
  calc
    (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, f n
        ≤ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, (ε / 2 + (ε / 2)⁻¹ * f n ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ hpt n) (inv_nonneg.mpr hN_pos.le)
    _ = ε / 2 + (ε / 2)⁻¹ * ((N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, f n ^ 2) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            ← Finset.mul_sum, mul_add, ← mul_assoc (N : ℝ)⁻¹ N, inv_mul_cancel₀ hN_pos.ne',
            one_mul, ← mul_assoc, mul_comm (N : ℝ)⁻¹, mul_assoc]
    _ < ε / 2 + ε / 2 := add_lt_add_right hinv_lt (ε / 2)
    _ = ε := add_halves ε

/-- **Cesàro matrix-coefficient decay of unitary Walsh products.** -/
theorem tendsto_cesaro_unitaryWalsh {θ₀ : ℝ} {θ' : ℕ → ℝ}
    (hθ_ne : ∀ j, θ' j ≠ 0) (hθ0 : |θ' 0| ≤ (8 : ℝ)⁻¹)
    (hθ_step : ∀ j, |θ' (j + 1)| ≤ |θ' j| / 4)
    {U : HSpace →L[ℝ] HSpace}
    (hU_lim : Tendsto
      (fun K : ℕ ↦ mulScalarCLM (Complex.exp (2 * Real.pi * Complex.I * (θ₀ : ℂ))) ∘L
        finProdCLM (fun j ↦ uStepCLM j (Complex.exp (2 * Real.pi * Complex.I * (θ' j : ℂ)))) K)
      atTop (𝓝 U))
    (hU_iso : ∀ x : HSpace, ‖U x‖ = ‖x‖)
    (x y : HSpace) :
    Tendsto
      (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, |⟪(U ^ n) x, y⟫_ℝ|)
      atTop (𝓝 0) := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (θ₀ : ℂ))
  let μSeq : ℕ → ℂ := fun j ↦ Complex.exp (2 * Real.pi * Complex.I * (θ' j : ℂ))
  have hU_pow_norm (n : ℕ) (v : HSpace) : ‖(U ^ n) v‖ = ‖v‖ := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_apply_eq_comp, hU_iso, ih]
  have hsingle_decay (p q : Idx) :
      Tendsto
        (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N,
          |⟪(U ^ n) (stdBasis p), stdBasis q⟫_ℝ|)
        atTop (𝓝 0) := by
    rw [stdBasis_apply p, stdBasis_apply q]
    refine tendsto_cesaro_abs_of_sq (fun _ ↦ abs_nonneg _) ?_
    let c₁ : ℂ := if p.2 then Complex.I else 1
    let c₂ : ℂ := if q.2 then Complex.I else 1
    let g : (ℕ → Bool) → ℂ := fun ω ↦
      c₁ * conj c₂ * ∏ j ∈ q.1 ∆ p.1, (if ω j then (-1 : ℂ) else 1)
    have hg_cont : Continuous g := by
      refine continuous_const.mul ?_
      have hprod_cont : ∀ s : Finset ℕ,
          Continuous (fun ω : ℕ → Bool ↦ ∏ j ∈ s, (if ω j then (-1 : ℂ) else 1)) := by
        intro s; induction s using Finset.induction_on with
        | empty => exact by simpa using continuous_const
        | insert a s' ha ih =>
          have heq : (fun ω : ℕ → Bool ↦ ∏ j ∈ insert a s', (if ω j then (-1 : ℂ) else 1)) =
              fun ω ↦ (if ω a then (-1 : ℂ) else 1) * ∏ j ∈ s', (if ω j then (-1 : ℂ) else 1) :=
            funext fun ω ↦ Finset.prod_insert ha
          rw [heq]
          exact ((continuous_of_discreteTopology
            (f := fun b : Bool ↦ if b then (-1 : ℂ) else 1)).comp (continuous_apply a)).mul ih
      exact hprod_cont _
    have hg_norm (ω : ℕ → Bool) : ‖g ω‖ ≤ 1 := by
      dsimp [g]
      rw [norm_mul, norm_mul, RCLike.norm_conj, norm_prod]
      have hc1 : ‖c₁‖ = 1 := by dsimp [c₁]; split_ifs <;> simp
      have hc2 : ‖c₂‖ = 1 := by dsimp [c₂]; split_ifs <;> simp
      have hpr : ∏ j ∈ q.1 ∆ p.1, ‖if ω j then (-1 : ℂ) else 1‖ = 1 :=
        Finset.prod_eq_one fun j _ ↦ by by_cases h : ω j <;> simp [h]
      rw [hc1, hc2, hpr]; norm_num
    have hinner_eq_re (n : ℕ) :
        ⟪(U ^ n) (lp.single 2 p (1 : ℝ)), lp.single 2 q (1 : ℝ)⟫_ℝ =
          (∫ ω : ℕ → Bool, g ω * (coinExpChar θ₀ θ' ω) ^ n ∂coinMeasure).re := by
      let PK (K : ℕ) : HSpace →L[ℝ] HSpace :=
        mulScalarCLM ζ ∘L finProdCLM (fun j ↦ uStepCLM j (μSeq j)) K
      have hPK_pow (K : ℕ) :
          (PK K) ^ n =
            mulScalarCLM (ζ ^ n) ∘L finProdCLM (fun j ↦ uStepCLM j ((μSeq j) ^ n)) K := by
        induction n with
        | zero =>
          simp only [pow_zero, ContinuousLinearMap.one_def, mulScalarCLM_one,
            ContinuousLinearMap.id_comp]
          clear hU_lim
          induction K with
          | zero => simp [finProdCLM_zero]
          | succ K ihK => rw [finProdCLM_succ, ← ihK, uStepCLM_one, ContinuousLinearMap.comp_id]
        | succ m ihm =>
          rw [pow_succ, ihm, ContinuousLinearMap.mul_def]
          dsimp [PK]
          rw [ContinuousLinearMap.comp_assoc,
            ← ContinuousLinearMap.comp_assoc (finProdCLM _ K) (mulScalarCLM ζ),
            finProdCLM_uStep_comm_mulScalar _ K ζ,
            ContinuousLinearMap.comp_assoc (mulScalarCLM ζ), finProdCLM_uStep_mul,
            ← ContinuousLinearMap.comp_assoc, mulScalarCLM_comp]
          simp only [pow_succ]
      have hPK_tendsto : Tendsto (fun K ↦ ((PK K) ^ n) (lp.single 2 p (1 : ℝ))) atTop
          (𝓝 (((U ^ n) (lp.single 2 p (1 : ℝ))))) := by
        have hpow_lim : Tendsto (fun K ↦ (PK K) ^ n) atTop (𝓝 (U ^ n)) := by
          clear hPK_pow
          induction n with
          | zero => simp
          | succ m ihm =>
            simp only [pow_succ]
            exact ihm.mul hU_lim
        exact (ContinuousLinearMap.apply ℝ HSpace (lp.single 2 p (1 : ℝ))).continuous.tendsto _
          |>.comp hpow_lim
      have hlhs_lim :
          Tendsto
            (fun K ↦ ⟪((PK K) ^ n) (lp.single 2 p (1 : ℝ)), lp.single 2 q (1 : ℝ)⟫_ℝ)
            atTop
            (𝓝 ⟪(U ^ n) (lp.single 2 p (1 : ℝ)), lp.single 2 q (1 : ℝ)⟫_ℝ) :=
        Filter.Tendsto.inner hPK_tendsto tendsto_const_nhds
      have hp_vec : (lp.single 2 p (1 : ℝ) : HSpace) = singleComplexVec p.1 c₁ := by
        simpa [c₁] using single_eq_singleComplexVec p 1
      have hq_vec : (lp.single 2 q (1 : ℝ) : HSpace) = singleComplexVec q.1 c₂ := by
        simpa [c₂] using single_eq_singleComplexVec q 1
      let K₀ : ℕ := (q.1 ∆ p.1).sup id + 1
      have hK_eval (K : ℕ) (hK : K₀ ≤ K) :
          ⟪((PK K) ^ n) (lp.single 2 p (1 : ℝ)), lp.single 2 q (1 : ℝ)⟫_ℝ =
            (∫ ω : ℕ → Bool,
              g ω * (ζ ^ n * ∏ j ∈ Finset.range K, (if ω j then (μSeq j) ^ n else 1))
              ∂coinMeasure).re := by
        have hsub : q.1 ∆ p.1 ⊆ Finset.range K := fun j hj ↦
          Finset.mem_range.mpr (lt_of_lt_of_le
            (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj)) hK)
        rw [hp_vec, hq_vec, inner_hspace_eq_tsum_re_coordComplex,
          tsum_eq_single q.1 (fun F hFq ↦ by
            rw [coordComplex_singleComplexVec, ite_eq_right hFq, map_zero, mul_zero,
              Complex.zero_re]),
          coordComplex_singleComplexVec, ite_eq_left rfl, hPK_pow K,
          ContinuousLinearMap.comp_apply, coordComplex_mulScalarCLM,
          coordComplex_finProd_uStep_eq_prod, ite_eq_left hsub]
        have hint_K :
            ∫ ω : ℕ → Bool,
                g ω * (ζ ^ n * ∏ j ∈ Finset.range K, (if ω j then (μSeq j) ^ n else 1))
                ∂coinMeasure =
              (ζ ^ n * (c₁ * ∏ j ∈ Finset.range K,
                ((1 + (μSeq j) ^ n * (if j ∈ q.1 ∆ p.1 then -1 else 1)) / 2))) * conj c₂ := by
          let factorFn : ℕ → Bool → ℂ := fun j b ↦
            (if b then (μSeq j) ^ n else 1) * (if j ∈ q.1 ∆ p.1 ∧ b then (-1 : ℂ) else 1)
          have hrewrite (ω : ℕ → Bool) :
              g ω * (ζ ^ n * ∏ j ∈ Finset.range K, (if ω j then (μSeq j) ^ n else 1)) =
                (ζ ^ n * c₁ * conj c₂) * ∏ j ∈ Finset.range K, factorFn j (ω j) := by
            dsimp [g, factorFn]
            have hsub_pr :
                ∏ j ∈ q.1 ∆ p.1, (if ω j then (-1 : ℂ) else 1) =
                  ∏ j ∈ Finset.range K, (if j ∈ q.1 ∆ p.1 ∧ ω j then (-1 : ℂ) else 1) := by
              have h1 : ∏ j ∈ Finset.range K, (if j ∈ q.1 ∆ p.1 ∧ ω j then (-1 : ℂ) else 1) =
                  ∏ j ∈ Finset.range K,
                    (if j ∈ q.1 ∆ p.1 then (if ω j then (-1 : ℂ) else 1) else 1) :=
                Finset.prod_congr rfl fun j _ ↦ by
                  by_cases hj : j ∈ q.1 ∆ p.1 <;> by_cases hω : ω j <;> simp [hj, hω]
              have h2 : ∏ j ∈ q.1 ∆ p.1, (if ω j then (-1 : ℂ) else 1) =
                  ∏ j ∈ (Finset.range K).filter (· ∈ q.1 ∆ p.1),
                    (if ω j then (-1 : ℂ) else 1) := by
                rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]
              rw [h1, h2, Finset.prod_filter]
            rw [hsub_pr, Finset.prod_mul_distrib]
            ring
          simp_rw [hrewrite]
          rw [integral_const_mul, integral_finset_prod_coinMeasure K factorFn]
          have hfactors :
              ∏ j ∈ Finset.range K, ((factorFn j true + factorFn j false) / 2) =
                ∏ j ∈ Finset.range K,
                  ((1 + (μSeq j) ^ n * (if j ∈ q.1 ∆ p.1 then -1 else 1)) / 2) :=
            Finset.prod_congr rfl fun j _ ↦ by
              dsimp [factorFn]; by_cases hj : j ∈ q.1 ∆ p.1 <;> simp [hj] <;> ring
          rw [hfactors]; ring
        rw [hint_K]
      have hrhs_lim :
          Tendsto
            (fun K : ℕ ↦ (∫ ω : ℕ → Bool,
              g ω * (ζ ^ n * ∏ j ∈ Finset.range K, (if ω j then (μSeq j) ^ n else 1))
              ∂coinMeasure).re)
            atTop
            (𝓝 (∫ ω : ℕ → Bool, g ω * (coinExpChar θ₀ θ' ω) ^ n ∂coinMeasure).re) := by
        refine Complex.continuous_re.continuousAt.tendsto.comp ?_
        refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
          (fun K ↦ (hg_cont.mul (continuous_const.mul ?_)).aestronglyMeasurable)
          (integrable_const 1)
          (fun K ↦ Eventually.of_forall fun ω ↦ ?_)
          (Eventually.of_forall fun ω ↦ ?_)
        · clear hK_eval hlhs_lim hPK_tendsto hPK_pow
          induction K with
          | zero => exact by simpa using continuous_const
          | succ K ihK =>
            have heq : (fun ω : ℕ → Bool ↦ ∏ j ∈ Finset.range (K + 1),
                (if ω j then (μSeq j) ^ n else 1)) =
                fun ω ↦ (∏ j ∈ Finset.range K, (if ω j then (μSeq j) ^ n else 1)) *
                  (if ω K then (μSeq K) ^ n else 1) :=
              funext fun ω ↦ Finset.prod_range_succ _ K
            rw [heq]
            exact ihK.mul ((continuous_of_discreteTopology
              (f := fun b : Bool ↦ if b then (μSeq K) ^ n else 1)).comp (continuous_apply K))
        · have hζ_norm : ‖ζ‖ = 1 := by
            dsimp [ζ]
            have : 2 * Real.pi * Complex.I * (θ₀ : ℂ) =
                ((2 * Real.pi * θ₀ : ℝ) : ℂ) * Complex.I := by
              push_cast; ring
            rw [this, Complex.norm_exp_ofReal_mul_I]
          have hpr_norm : ‖∏ j ∈ Finset.range K, (if ω j then (μSeq j) ^ n else 1)‖ = 1 := by
            rw [norm_prod]
            refine Finset.prod_eq_one fun j _ ↦ ?_
            by_cases hω : ω j
            · rw [ite_eq_left hω, norm_pow]
              have hμ_norm : ‖μSeq j‖ = 1 := by
                dsimp [μSeq]
                have : 2 * Real.pi * Complex.I * (θ' j : ℂ) =
                    ((2 * Real.pi * θ' j : ℝ) : ℂ) * Complex.I := by push_cast; ring
                rw [this, Complex.norm_exp_ofReal_mul_I]
              rw [hμ_norm, one_pow]
            · rw [ite_eq_right hω, norm_one]
          change ‖g ω * (ζ ^ n * ∏ j ∈ Finset.range K, (if ω j then (μSeq j) ^ n else 1))‖ ≤ 1
          calc
            ‖g ω * (ζ ^ n * ∏ j ∈ Finset.range K, (if ω j then (μSeq j) ^ n else 1))‖
                = ‖g ω‖ * ‖ζ ^ n * ∏ j ∈ Finset.range K, (if ω j then (μSeq j) ^ n else 1)‖ :=
                  norm_mul _ _
            _ = ‖g ω‖ * (‖ζ‖ ^ n * ‖∏ j ∈ Finset.range K, (if ω j then (μSeq j) ^ n else 1)‖) := by
                  rw [norm_mul (ζ ^ n), norm_pow]
            _ = ‖g ω‖ := by rw [hζ_norm, one_pow, hpr_norm, mul_one, mul_one]
            _ ≤ 1 := hg_norm ω
        · have hpt := tendsto_prod_exp_two_pi_I hθ_step ω
          have hpow_pt := hpt.pow n
          have hfn_eq (K : ℕ) :
              ζ ^ n * ∏ j ∈ Finset.range K, (if ω j then (μSeq j) ^ n else 1) =
                ζ ^ n * (∏ j ∈ Finset.range K,
                  Complex.exp (2 * Real.pi * Complex.I *
                    ((if ω j then θ' j else 0 : ℝ) : ℂ))) ^ n := by
            congr 1; rw [← Finset.prod_pow]
            refine Finset.prod_congr rfl fun j _ ↦ ?_
            by_cases hω : ω j <;> simp [hω, μSeq]
          have hlim_eq :
              ζ ^ n * (Complex.exp (2 * Real.pi * Complex.I *
                ((∑' j : ℕ, (if ω j then θ' j else 0) : ℝ) : ℂ))) ^ n =
                (coinExpChar θ₀ θ' ω) ^ n := by
            dsimp [ζ, coinExpChar]
            rw [← mul_pow, ← Complex.exp_add]
            congr 2; push_cast; ring
          simp_rw [hfn_eq]
          rw [← hlim_eq]
          exact tendsto_const_nhds.mul (tendsto_const_nhds.mul hpow_pt)
      exact tendsto_nhds_unique
        (hlhs_lim.congr' (by filter_upwards [eventually_ge_atTop K₀] with K hK; exact hK_eval K hK))
        hrhs_lim
    refine squeeze_zero (fun N ↦ by positivity) (fun N ↦ ?_)
      (tendsto_cesaro_coinExpChar θ₀ hθ_ne hθ0 hθ_step g hg_cont)
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ ?_) (inv_nonneg.mpr N.cast_nonneg)
    rw [hinner_eq_re n]
    let zn := ∫ ω, g ω * (coinExpChar θ₀ θ' ω) ^ n ∂coinMeasure
    exact sq_le_sq' (by linarith [abs_nonneg zn.re, norm_nonneg zn]) (Complex.abs_re_le_norm zn)
  let rightMap (u : HSpace) (n : ℕ) : HSpace →ₗ[ℝ] ℝ :=
    (innerSL ℝ ((U ^ n) u)).toLinearMap
  have hright (p : Idx) (w : HSpace) :
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, |⟪(U ^ n) (stdBasis p), w⟫_ℝ|)
        atTop (𝓝 0) := by
    let SubR := cesaroRealSubmodule (rightMap (stdBasis p))
    have hclosedR : IsClosed (SubR : Set HSpace) :=
      isClosed_cesaroRealSubmodule (rightMap (stdBasis p)) (norm_nonneg (stdBasis p)) fun n v ↦ by
        dsimp [rightMap]
        rw [← Real.norm_eq_abs]
        exact (norm_inner_le_norm _ _).trans_eq (by rw [hU_pow_norm])
    have hcl : (Submodule.span ℝ (Set.range stdBasis)).topologicalClosure ≤ SubR :=
      Submodule.topologicalClosure_minimal _
        (Submodule.span_le.mpr (by rintro _ ⟨q, rfl⟩; exact hsingle_decay p q)) hclosedR
    rw [stdBasis.dense_span] at hcl
    exact hcl Submodule.mem_top
  let leftLin (w : HSpace) (n : ℕ) : HSpace →ₗ[ℝ] ℝ :=
    (innerSL ℝ w).toLinearMap.comp (U ^ n).toLinearMap
  let SubL := cesaroRealSubmodule (leftLin y)
  have hclosedL : IsClosed (SubL : Set HSpace) :=
    isClosed_cesaroRealSubmodule (leftLin y) (norm_nonneg y) fun n v ↦ by
      dsimp [leftLin]
      rw [real_inner_comm, ← Real.norm_eq_abs]
      exact (norm_inner_le_norm _ _).trans_eq (by rw [hU_pow_norm, mul_comm])
  have hclL : (Submodule.span ℝ (Set.range stdBasis)).topologicalClosure ≤ SubL :=
    Submodule.topologicalClosure_minimal _
      (Submodule.span_le.mpr (by
        rintro _ ⟨p, rfl⟩
        exact (hright p y).congr fun N ↦ by
          dsimp [leftLin]; simp_rw [real_inner_comm y])) hclosedL
  rw [stdBasis.dense_span] at hclL
  exact (hclL Submodule.mem_top : x ∈ SubL).congr fun N ↦ by
    dsimp [leftLin]; simp_rw [real_inner_comm y]


end Papers.arxiv_2610_33710
