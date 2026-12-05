module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hadi Zayyani, Felipe A. P. de Figueiredo,
   "Fluid Antenna Multiple Access for Noise Modulation", arXiv:2608.30104 (v1),
   https://arxiv.org/abs/2608.30104v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Moments.Basic
public import Papers.arxiv_2608_30104.Interference
public import Papers.arxiv_2608_30104.Model

import Mathlib.Probability.Independence.Integration

/-!
# Conditional Common-Scale Closure vs. Unconditional Mixture Non-Closure

This module formalizes the structural closure analysis in Section IV
of Zayyani and de Figueiredo (`arXiv:2608.30104v1`): conditioned on a fixed interferer bit
vector $\mathbf{b}$ under which all active users share a common realized transmit power $P_c$,
the aggregate interference $J_{\mathbf{b}} = \sum_{i \in \mathcal{I}} P_c G_i$ collapses to a
single common-scale integer-$\mu$ $\kappa$-$\mu$ MGF with cluster count $\mu|\mathcal{I}|$ and
scale $v P_c$, whereas unconditionally the two-level random-scale mixture MGF
$\frac{1}{2}(M_G(P_0 s) + M_G(P_1 s))$ ($0 < P_0 < P_1$) never equals any single-scale
$\kappa$-$\mu$ MGF.

## Main declarations

* `commonScale_aggregateInterference_mgf_eq`: conditional common-scale closure of
  $J_{\mathbf{b}}$ to `kappaMuMGF κ (μ * Iset.card) (v * Pc) s`.
* `twoLevelMixture_ne_singleKappaMu`: unconditional non-closure of equiprobable two-level
  random-scale mixtures under any single-scale integer-$\mu'$ $\kappa'$-$\mu'$ family.

## Source correspondence

* `fama_noisemod_fama_journal.tex` (`\label{sec:interference}`,
  lines 151 and 163):
  - Conditional common-scale closure: `commonScale_aggregateInterference_mgf_eq`.
  - Unconditional non-closure: `twoLevelMixture_ne_singleKappaMu`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2608_30104

/-! ### Conditional common-scale closure vs. unconditional non-closure -/

/-- Conditioned on a fixed interferer bit vector `b` under which all active users share a common
realized transmit power `P i (b i) = P_c`, the MGF of `J_b = ∑_{i ∈ Iset} P_c * G_i` collapses
to a single common-scale `κ`-`μ` MGF with cluster count `μ * Iset.card` and scale `v * P_c`. -/
theorem commonScale_aggregateInterference_mgf_eq {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {Prob : Measure Ω₀} {ι : Type*}
    {P : ι → Bool → ℝ} {b : ι → Bool} {G : ι → Ω₀ → ℝ}
    {Ω κ Pc : ℝ} {μ : ℕ} (hΩ : 0 < Ω) (hκ : 0 ≤ κ) (hμ : 1 ≤ μ)
    (Iset : Finset ι)
    (hPc : ∀ i ∈ Iset, P i (b i) = Pc)
    (hG_meas : ∀ i, Measurable (G i))
    (hG_law : ∀ i ∈ Iset, HasLaw (G i)
      ((kappaMuJointMeasure 1 μ Ω κ 0).map (fun Z ↦ kappaMuJointPower Ω κ μ Z 0)) Prob)
    (hG_indep : ProbabilityTheory.iIndepFun G Prob)
    {s : ℝ} (hs : kappaMuScatterVar Ω κ μ * (Pc * s) < 1) :
    ProbabilityTheory.mgf
        (fun ω ↦ aggregateInterference P b (fun i ↦ G i ω) Iset) Prob s =
      kappaMuMGF κ (μ * Iset.card) (kappaMuScatterVar Ω κ μ * Pc) s := by
  set v : ℝ := kappaMuScatterVar Ω κ μ
  have hG_pow_meas : Measurable (fun Z : Fin μ → Fin 1 → ℂ ↦ kappaMuJointPower Ω κ μ Z 0) := by
    simp_rw [kappaMuJointPower_def]
    fun_prop
  have hsum_fn :
      (fun ω ↦ aggregateInterference P b (fun i ↦ G i ω) Iset) =
        ∑ i ∈ Iset, (fun ω ↦ P i (b i) * G i ω) := by
    ext ω
    simp [aggregateInterference_def]
  have hind_scaled : ProbabilityTheory.iIndepFun (fun i (ω : Ω₀) ↦ P i (b i) * G i ω) Prob :=
    hG_indep.comp (fun i (x : ℝ) ↦ P i (b i) * x) (fun _ ↦ by fun_prop)
  rw [hsum_fn, hind_scaled.mgf_sum (fun i ↦ measurable_const.mul (hG_meas i)) Iset]
  have hterm : ∀ i ∈ Iset,
      ProbabilityTheory.mgf (fun ω ↦ P i (b i) * G i ω) Prob s =
        kappaMuMGF κ μ v (Pc * s) := by
    intro i hi
    rw [hPc i hi, ProbabilityTheory.mgf_const_mul, ProbabilityTheory.mgf,
      ← integral_map (hG_law i hi).aemeasurable (f := fun x : ℝ ↦ Real.exp (Pc * s * x))
        (by fun_prop),
      (hG_law i hi).map_eq, integral_map hG_pow_meas.aemeasurable (by fun_prop)]
    exact kappaMu_mgf_eq hΩ hκ hμ hs
  rw [Finset.prod_congr rfl hterm, Finset.prod_const, kappaMuMGF_def, kappaMuMGF_def]
  have hbase_pos : 0 < 1 - v * (Pc * s) := sub_pos.2 hs
  have hassoc : 1 - v * Pc * s = 1 - v * (Pc * s) := by ring
  rw [hassoc, mul_pow, ← Real.rpow_natCast ((1 - v * (Pc * s)) ^ (-(μ : ℝ))) Iset.card,
    ← Real.rpow_mul hbase_pos.le, ← Real.exp_nsmul]
  congr 1
  · congr 1
    push_cast
    ring
  · congr 1
    simp only [nsmul_eq_mul]
    push_cast
    ring

private lemma pow_div_factorial_le_exp {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    x ^ n / (n.factorial : ℝ) ≤ Real.exp x := by
  have hsum := Real.sum_le_exp_of_nonneg hx (n + 1)
  have hmem : n ∈ Finset.range (n + 1) := Finset.mem_range.2 (Nat.lt_succ_self n)
  have hterm := Finset.single_le_sum (f := fun k ↦ x ^ k / (k.factorial : ℝ))
    (fun k _ ↦ div_nonneg (pow_nonneg hx k) (Nat.cast_nonneg _)) hmem
  exact hterm.trans hsum

private lemma exp_dominates_pow_ratio (c B : ℝ) (a b : ℕ) (hc : 0 < c) (hB : 0 < B) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧
      B ≤ 2 * (δ ^ a * (δ ^ b)⁻¹) * Real.exp (c * (1 - δ) / δ) := by
  let K : ℝ := 2 * (c / 2) ^ (a + b + 1) / (((a + b + 1).factorial : ℝ))
  have hK : 0 < K := by positivity
  set δ : ℝ := min (1 / 2) (K / B)
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_KB : δ ≤ K / B := min_le_right _ _
  refine ⟨δ, hδ0, hδ_half, ?_⟩
  have hx_ge : c / 2 / δ ≤ c * (1 - δ) / δ := by
    apply div_le_div_of_nonneg_right _ hδ0.le
    nlinarith
  have hp := (pow_div_factorial_le_exp (by positivity : 0 ≤ c / 2 / δ) (a + b + 1)).trans
    (Real.exp_le_exp.2 hx_ge)
  have hδ_pow_le1 : δ ^ (2 * b) ≤ 1 := pow_le_one₀ hδ0.le (by linarith)
  have hδ_pow_pos : 0 < δ ^ (2 * b) := pow_pos hδ0 (2 * b)
  have hB_le_Kδ : B ≤ K / δ := (le_div_iff₀ hδ0).2 (by
    have := mul_le_mul_of_nonneg_right hδ_KB hB.le
    rw [div_mul_cancel₀ _ hB.ne'] at this
    linarith)
  have hKδ_le : K / δ ≤ (K / δ) / δ ^ (2 * b) :=
    (le_div_iff₀ hδ_pow_pos).2 (by nlinarith [div_nonneg hK.le hδ0.le])
  have hident : (K / δ) / δ ^ (2 * b) =
      2 * (δ ^ a * (δ ^ b)⁻¹) * ((c / 2 / δ) ^ (a + b + 1) / (((a + b + 1).factorial : ℝ))) := by
    dsimp [K]
    have hexp1 : δ ^ (a + b + 1) = δ ^ a * δ ^ b * δ := by
      rw [pow_succ, pow_add]
    have hexp2 : δ ^ (2 * b) = δ ^ b * δ ^ b := by
      rw [two_mul, pow_add]
    rw [div_pow, div_pow, div_pow, hexp1, hexp2]
    field_simp [pow_ne_zero a hδ0.ne', pow_ne_zero b hδ0.ne', hδ0.ne']
  calc
    B ≤ K / δ := hB_le_Kδ
    _ ≤ (K / δ) / δ ^ (2 * b) := hKδ_le
    _ = 2 * (δ ^ a * (δ ^ b)⁻¹) *
          ((c / 2 / δ) ^ (a + b + 1) / (((a + b + 1).factorial : ℝ))) := hident
    _ ≤ 2 * (δ ^ a * (δ ^ b)⁻¹) * Real.exp (c * (1 - δ) / δ) :=
          mul_le_mul_of_nonneg_left hp (by positivity)

private lemma twoLevelMixture_ne_singleKappaMu_boundary {P₀ P₁ v κ κ' : ℝ} {μ μ' : ℕ}
    (hP₀ : 0 < P₀) (hP₀₁ : P₀ < P₁) (hv : 0 < v) (hμ : 1 ≤ μ) (hκ : 0 ≤ κ)
    (_hκ' : 0 ≤ κ') (hμ' : 1 ≤ μ')
    (heq : ∀ s : ℝ, v * P₁ * s < 1 → v * P₁ * s < 1 →
      (kappaMuMGF κ μ v (P₀ * s) + kappaMuMGF κ μ v (P₁ * s)) / 2 =
        kappaMuMGF κ' μ' (v * P₁) s) : False := by
  have hP₁ : 0 < P₁ := hP₀.trans hP₀₁
  have hvP₁ : 0 < v * P₁ := mul_pos hv hP₁
  have hμ_pos : (0 : ℝ) < (μ : ℝ) := Nat.cast_pos.2 hμ
  have hμ'_pos : (0 : ℝ) < (μ' : ℝ) := Nat.cast_pos.2 hμ'
  set r : ℝ := P₀ / P₁
  have hr_pos : 0 < r := div_pos hP₀ hP₁
  have hr_lt : r < 1 := (div_lt_one hP₁).2 hP₀₁
  have h1r_pos : 0 < 1 - r := sub_pos.2 hr_lt
  have hkey : ∀ δ : ℝ, 0 < δ → δ < 1 →
      (δ / (1 - r * (1 - δ))) ^ μ *
          Real.exp ((μ : ℝ) * κ * (r * (1 - δ)) / (1 - r * (1 - δ))) +
        Real.exp ((μ : ℝ) * κ * (1 - δ) / δ) =
      2 * (δ ^ μ * (δ ^ μ')⁻¹) * Real.exp ((μ' : ℝ) * κ' * (1 - δ) / δ) := by
    intro δ hδ0 hδ1
    set s : ℝ := (1 - δ) / (v * P₁)
    have hvs1 : v * P₁ * s = 1 - δ := by
      dsimp [s]; field_simp [hvP₁.ne']
    have hvs0 : v * (P₀ * s) = r * (1 - δ) := by
      dsimp [s, r]; field_simp [hv.ne', hP₁.ne']
    have hden0 : 0 < 1 - r * (1 - δ) := by nlinarith
    have hmain := heq s (by linarith) (by linarith)
    rw [kappaMuMGF_def, kappaMuMGF_def, kappaMuMGF_def] at hmain
    have h1_eq : 1 - v * P₁ * s = δ := by linarith
    have h1_eq' : 1 - v * (P₁ * s) = δ := by linarith [show v * (P₁ * s) = v * P₁ * s by ring]
    rw [hvs0, h1_eq, h1_eq'] at hmain
    have hnum0 : (μ : ℝ) * κ * v * (P₀ * s) = (μ : ℝ) * κ * (r * (1 - δ)) := by
      have : (μ : ℝ) * κ * v * (P₀ * s) = ((μ : ℝ) * κ) * (v * (P₀ * s)) := by ring
      rw [this, hvs0]
    have hnum1 : (μ : ℝ) * κ * v * (P₁ * s) = (μ : ℝ) * κ * (1 - δ) := by
      have : (μ : ℝ) * κ * v * (P₁ * s) = ((μ : ℝ) * κ) * (v * P₁ * s) := by ring
      rw [this, hvs1]
    have hnum' : (μ' : ℝ) * κ' * (v * P₁) * s = (μ' : ℝ) * κ' * (1 - δ) := by
      have : (μ' : ℝ) * κ' * (v * P₁) * s = ((μ' : ℝ) * κ') * (v * P₁ * s) := by ring
      rw [this, hvs1]
    rw [hnum0, hnum1, hnum', Real.rpow_neg hden0.le, Real.rpow_neg hδ0.le,
      Real.rpow_neg hδ0.le, Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast] at hmain
    have hmul := congrArg (fun t ↦ 2 * δ ^ μ * t) hmain
    have hδμ_ne : δ ^ μ ≠ 0 := pow_ne_zero μ hδ0.ne'
    have hdivpow : δ ^ μ * ((1 - r * (1 - δ)) ^ μ)⁻¹ = (δ / (1 - r * (1 - δ))) ^ μ := by
      rw [div_pow, div_eq_mul_inv]
    calc
      (δ / (1 - r * (1 - δ))) ^ μ *
            Real.exp ((μ : ℝ) * κ * (r * (1 - δ)) / (1 - r * (1 - δ))) +
          Real.exp ((μ : ℝ) * κ * (1 - δ) / δ)
        = 2 * δ ^ μ *
            ((((1 - r * (1 - δ)) ^ μ)⁻¹ *
                Real.exp ((μ : ℝ) * κ * (r * (1 - δ)) / (1 - r * (1 - δ))) +
              (δ ^ μ)⁻¹ * Real.exp ((μ : ℝ) * κ * (1 - δ) / δ)) / 2) := by
            rw [← hdivpow]
            field_simp [hδμ_ne]
      _ = 2 * (δ ^ μ * (δ ^ μ')⁻¹) * Real.exp ((μ' : ℝ) * κ' * (1 - δ) / δ) := by
            rw [hmul]
            ring
  have hlhs_upper : ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 →
      (δ / (1 - r * (1 - δ))) ^ μ *
          Real.exp ((μ : ℝ) * κ * (r * (1 - δ)) / (1 - r * (1 - δ))) +
        Real.exp ((μ : ℝ) * κ * (1 - δ) / δ) ≤
      (Real.exp ((μ : ℝ) * κ * r / (1 - r)) + 1) * Real.exp ((μ : ℝ) * κ * (1 - δ) / δ) := by
    intro δ hδ0 hδ_half
    have hden0 : 0 < 1 - r * (1 - δ) := by nlinarith
    have hfrac_le : δ / (1 - r * (1 - δ)) ≤ 1 := by
      rw [div_le_one hden0]
      nlinarith
    have hpow_le : (δ / (1 - r * (1 - δ))) ^ μ ≤ 1 :=
      pow_le_one₀ (div_nonneg hδ0.le hden0.le) hfrac_le
    have hexp0_le : Real.exp ((μ : ℝ) * κ * (r * (1 - δ)) / (1 - r * (1 - δ))) ≤
        Real.exp ((μ : ℝ) * κ * r / (1 - r)) := by
      refine Real.exp_le_exp.2 ?_
      have hr_mul : r * (1 - δ) ≤ r := by nlinarith
      apply div_le_div₀ (by positivity)
      · exact mul_le_mul_of_nonneg_left hr_mul (mul_nonneg hμ_pos.le hκ)
      · exact h1r_pos
      · nlinarith
    have hexp1_ge : 1 ≤ Real.exp ((μ : ℝ) * κ * (1 - δ) / δ) :=
      Real.one_le_exp (div_nonneg (mul_nonneg (mul_nonneg hμ_pos.le hκ) (by linarith)) hδ0.le)
    nlinarith [pow_nonneg (div_nonneg hδ0.le hden0.le) μ, Real.exp_pos ((μ : ℝ) * κ * r / (1 - r))]
  rcases lt_trichotomy ((μ : ℝ) * κ) ((μ' : ℝ) * κ') with hkl | hkeq | hkg
  · let B0 : ℝ := Real.exp ((μ : ℝ) * κ * r / (1 - r)) + 1
    obtain ⟨δ, hδ0, hδ_half, hdom⟩ :=
      exp_dominates_pow_ratio ((μ' : ℝ) * κ' - (μ : ℝ) * κ) (B0 + 1) μ μ' (sub_pos.2 hkl)
        (by dsimp [B0]; positivity)
    have hδ1 : δ < 1 := lt_of_le_of_lt hδ_half (by norm_num)
    have hk := hkey δ hδ0 hδ1
    have hlhs := hlhs_upper δ hδ0 hδ_half
    have hexp_split : Real.exp ((μ' : ℝ) * κ' * (1 - δ) / δ) =
        Real.exp (((μ' : ℝ) * κ' - (μ : ℝ) * κ) * (1 - δ) / δ) *
          Real.exp ((μ : ℝ) * κ * (1 - δ) / δ) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hrhs :
        (B0 + 1) * Real.exp ((μ : ℝ) * κ * (1 - δ) / δ) ≤
          2 * (δ ^ μ * (δ ^ μ')⁻¹) * Real.exp ((μ' : ℝ) * κ' * (1 - δ) / δ) := by
      rw [hexp_split, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hdom (Real.exp_pos _).le
    have hE_pos : 0 < Real.exp ((μ : ℝ) * κ * (1 - δ) / δ) := Real.exp_pos _
    have hlt : B0 * Real.exp ((μ : ℝ) * κ * (1 - δ) / δ) <
        (B0 + 1) * Real.exp ((μ : ℝ) * κ * (1 - δ) / δ) :=
      mul_lt_mul_of_pos_right (by linarith) hE_pos
    exact absurd hk (ne_of_lt ((hlhs.trans_lt hlt).trans_le hrhs))
  · -- Subcase 3b: μ' * κ' = μ * κ.
    have hk_eq : ∀ δ : ℝ, 0 < δ → δ < 1 →
        (δ / (1 - r * (1 - δ))) ^ μ *
            Real.exp ((μ : ℝ) * κ * (r * (1 - δ)) / (1 - r * (1 - δ))) +
          Real.exp ((μ : ℝ) * κ * (1 - δ) / δ) =
        2 * (δ ^ μ * (δ ^ μ')⁻¹) * Real.exp ((μ : ℝ) * κ * (1 - δ) / δ) := by
      intro δ hδ0 hδ1
      have hk := hkey δ hδ0 hδ1
      rwa [← hkeq] at hk
    rcases lt_trichotomy μ' μ with hμlt | hμeq | hμgt
    · -- μ' < μ: at δ = 1/4, 2 * δ^(μ-μ') ≤ 1/2 < 1 so RHS < exp(c(1-δ)/δ) < LHS.
      have hk := hk_eq (1 / 4) (by norm_num) (by norm_num)
      have hden0 : 0 < 1 - r * (1 - (1 / 4 : ℝ)) := by nlinarith
      have hfirst_pos : 0 < ((1 / 4 : ℝ) / (1 - r * (1 - (1 / 4 : ℝ)))) ^ μ *
          Real.exp ((μ : ℝ) * κ * (r * (1 - (1 / 4 : ℝ))) / (1 - r * (1 - (1 / 4 : ℝ)))) :=
        mul_pos (pow_pos (div_pos (by norm_num) hden0) μ) (Real.exp_pos _)
      have hpow_le : (1 / 4 : ℝ) ^ μ * ((1 / 4 : ℝ) ^ μ')⁻¹ ≤ 1 / 4 := by
        have hsub : μ = μ' + (μ - μ') := (Nat.add_sub_of_le hμlt.le).symm
        rw [hsub, pow_add, mul_assoc, mul_comm ((1 / 4 : ℝ) ^ (μ - μ')), ← mul_assoc,
          mul_inv_cancel₀ (pow_ne_zero μ' (by norm_num)), one_mul]
        exact pow_le_of_le_one (by norm_num) (by norm_num) (by omega)
      have hE_pos : 0 < Real.exp ((μ : ℝ) * κ * (1 - (1 / 4 : ℝ)) / (1 / 4 : ℝ)) :=
        Real.exp_pos _
      have hrhs_le : 2 * ((1 / 4 : ℝ) ^ μ * ((1 / 4 : ℝ) ^ μ')⁻¹) *
            Real.exp ((μ : ℝ) * κ * (1 - (1 / 4 : ℝ)) / (1 / 4 : ℝ)) ≤
          (1 / 2) * Real.exp ((μ : ℝ) * κ * (1 - (1 / 4 : ℝ)) / (1 / 4 : ℝ)) := by
        exact mul_le_mul_of_nonneg_right (by linarith) hE_pos.le
      linarith
    · -- μ' = μ: RHS = 2 * exp(μ*κ*(1-δ)/δ); for small δ the first term of LHS is < exp(...)
      subst μ'
      let C : ℝ := Real.exp ((μ : ℝ) * κ * r / (1 - r))
      have hC_pos : 0 < C := Real.exp_pos _
      set δ : ℝ := min (1 / 2) ((1 - r) / (2 * (C + 1)))
      have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
      have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
      have hδ1 : δ < 1 := lt_of_le_of_lt hδ_half (by norm_num)
      have hδ_C : δ ≤ (1 - r) / (2 * (C + 1)) := min_le_right _ _
      have hk := hk_eq δ hδ0 hδ1
      rw [mul_inv_cancel₀ (pow_ne_zero μ hδ0.ne'), mul_one] at hk
      have hden0 : 0 < 1 - r * (1 - δ) := by nlinarith
      have hfrac_le : δ / (1 - r * (1 - δ)) ≤ 1 / (2 * (C + 1)) := by
        calc
          δ / (1 - r * (1 - δ)) ≤ δ / (1 - r) :=
            div_le_div_of_nonneg_left hδ0.le h1r_pos (by nlinarith)
          _ ≤ ((1 - r) / (2 * (C + 1))) / (1 - r) :=
            div_le_div_of_nonneg_right hδ_C h1r_pos.le
          _ = 1 / (2 * (C + 1)) := by
            rw [div_div_cancel_left₀ h1r_pos.ne', one_div]
      have hfrac_le1 : δ / (1 - r * (1 - δ)) ≤ 1 := by
        have h1lt : 1 / (2 * (C + 1)) ≤ 1 := by
          rw [one_div, inv_le_one_iff₀]
          right
          linarith
        exact hfrac_le.trans h1lt
      have hpow_le : (δ / (1 - r * (1 - δ))) ^ μ ≤ 1 / (2 * (C + 1)) :=
        (pow_le_of_le_one (div_nonneg hδ0.le hden0.le) hfrac_le1 (by omega)).trans hfrac_le
      have hexp0_le : Real.exp ((μ : ℝ) * κ * (r * (1 - δ)) / (1 - r * (1 - δ))) ≤ C := by
        dsimp [C]
        refine Real.exp_le_exp.2 ?_
        have hr_mul : r * (1 - δ) ≤ r := by nlinarith
        apply div_le_div₀ (by positivity)
        · exact mul_le_mul_of_nonneg_left hr_mul (mul_nonneg hμ_pos.le hκ)
        · exact h1r_pos
        · nlinarith
      have hprod_le :
          (δ / (1 - r * (1 - δ))) ^ μ *
            Real.exp ((μ : ℝ) * κ * (r * (1 - δ)) / (1 - r * (1 - δ))) ≤
          (1 / (2 * (C + 1))) * C :=
        mul_le_mul hpow_le hexp0_le (Real.exp_pos _).le (by positivity)
      have hC_lt : (1 / (2 * (C + 1))) * C < 1 := by
        rw [one_div, inv_mul_lt_iff₀ (by linarith)]
        linarith
      have hexp1_ge : 1 ≤ Real.exp ((μ : ℝ) * κ * (1 - δ) / δ) :=
        Real.one_le_exp (div_nonneg (mul_nonneg (mul_nonneg hμ_pos.le hκ) (by linarith)) hδ0.le)
      linarith
    · -- μ < μ': RHS = 2 * δ^(μ-μ') * exp(μ*κ*(1-δ)/δ) > B0 * exp(μ*κ*(1-δ)/δ) ≥ LHS.
      let B0 : ℝ := Real.exp ((μ : ℝ) * κ * r / (1 - r)) + 1
      have hB0_pos : 0 < B0 := by positivity
      set δ : ℝ := min (1 / 2) (1 / (B0 + 1))
      have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
      have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
      have hδ1 : δ < 1 := lt_of_le_of_lt hδ_half (by norm_num)
      have hδ_B : δ ≤ 1 / (B0 + 1) := min_le_right _ _
      have hk := hk_eq δ hδ0 hδ1
      have hlhs := hlhs_upper δ hδ0 hδ_half
      have hE_pos : 0 < Real.exp ((μ : ℝ) * κ * (1 - δ) / δ) := Real.exp_pos _
      have hrhs_ge : 2 * (B0 + 1) ≤ 2 * (δ ^ μ * (δ ^ μ')⁻¹) := by
        have hsub : μ' = μ + (μ' - μ) := (Nat.add_sub_of_le hμgt.le).symm
        have hinv_eq : δ ^ μ * (δ ^ μ')⁻¹ = (δ ^ (μ' - μ))⁻¹ := by
          conv_lhs => rw [hsub]
          rw [pow_add, mul_inv, ← mul_assoc,
            mul_inv_cancel₀ (pow_ne_zero μ hδ0.ne'), one_mul]
        rw [hinv_eq]
        have hpow_le_δ : δ ^ (μ' - μ) ≤ δ := pow_le_of_le_one hδ0.le hδ1.le (by omega)
        have hinv_ge : δ⁻¹ ≤ (δ ^ (μ' - μ))⁻¹ := inv_anti₀ (pow_pos hδ0 _) hpow_le_δ
        have hδ_inv : B0 + 1 ≤ δ⁻¹ := by
          rw [le_inv_comm₀ (by positivity) hδ0]
          simpa [one_div] using hδ_B
        linarith
      have hlt_coeff : B0 < 2 * (δ ^ μ * (δ ^ μ')⁻¹) := by linarith
      have hlt_prod :
          B0 * Real.exp ((μ : ℝ) * κ * (1 - δ) / δ) <
            2 * (δ ^ μ * (δ ^ μ')⁻¹) * Real.exp ((μ : ℝ) * κ * (1 - δ) / δ) :=
        mul_lt_mul_of_pos_right hlt_coeff hE_pos
      exact absurd hk (ne_of_lt (hlhs.trans_lt hlt_prod))
  · obtain ⟨δ, hδ0, hδ_half, hdom⟩ :=
      exp_dominates_pow_ratio ((μ : ℝ) * κ - (μ' : ℝ) * κ') 5 μ' μ (sub_pos.2 hkg)
        (by norm_num)
    have hδ1 : δ < 1 := lt_of_le_of_lt hδ_half (by norm_num)
    have hk := hkey δ hδ0 hδ1
    have hden0 : 0 < 1 - r * (1 - δ) := by nlinarith
    have hfirst_pos : 0 < (δ / (1 - r * (1 - δ))) ^ μ *
        Real.exp ((μ : ℝ) * κ * (r * (1 - δ)) / (1 - r * (1 - δ))) :=
      mul_pos (pow_pos (div_pos hδ0 hden0) μ) (Real.exp_pos _)
    have hexp_split : Real.exp ((μ : ℝ) * κ * (1 - δ) / δ) =
        Real.exp (((μ : ℝ) * κ - (μ' : ℝ) * κ') * (1 - δ) / δ) *
          Real.exp ((μ' : ℝ) * κ' * (1 - δ) / δ) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hratio_pos : 0 < δ ^ μ * (δ ^ μ')⁻¹ :=
      mul_pos (pow_pos hδ0 μ) (inv_pos.2 (pow_pos hδ0 μ'))
    have hratio_inv : (δ ^ μ * (δ ^ μ')⁻¹)⁻¹ = δ ^ μ' * (δ ^ μ)⁻¹ := by
      rw [mul_inv, inv_inv, mul_comm]
    have hdom' : 5 * (δ ^ μ * (δ ^ μ')⁻¹) ≤
        2 * Real.exp (((μ : ℝ) * κ - (μ' : ℝ) * κ') * (1 - δ) / δ) := by
      have h1 := mul_le_mul_of_nonneg_right hdom hratio_pos.le
      have hcancel_ratio :
          2 * (δ ^ μ' * (δ ^ μ)⁻¹) * Real.exp (((μ : ℝ) * κ - (μ' : ℝ) * κ') * (1 - δ) / δ) *
            (δ ^ μ * (δ ^ μ')⁻¹) =
          2 * Real.exp (((μ : ℝ) * κ - (μ' : ℝ) * κ') * (1 - δ) / δ) := by
        have : (δ ^ μ' * (δ ^ μ)⁻¹) * (δ ^ μ * (δ ^ μ')⁻¹) = 1 := by
          rw [← hratio_inv, inv_mul_cancel₀ hratio_pos.ne']
        calc
          2 * (δ ^ μ' * (δ ^ μ)⁻¹) * Real.exp (((μ : ℝ) * κ - (μ' : ℝ) * κ') * (1 - δ) / δ) *
              (δ ^ μ * (δ ^ μ')⁻¹)
            = 2 * ((δ ^ μ' * (δ ^ μ)⁻¹) * (δ ^ μ * (δ ^ μ')⁻¹)) *
                Real.exp (((μ : ℝ) * κ - (μ' : ℝ) * κ') * (1 - δ) / δ) := by ring
          _ = 2 * Real.exp (((μ : ℝ) * κ - (μ' : ℝ) * κ') * (1 - δ) / δ) := by
                rw [this, mul_one]
      linarith
    have hdom_exp :
        5 * (δ ^ μ * (δ ^ μ')⁻¹) * Real.exp ((μ' : ℝ) * κ' * (1 - δ) / δ) ≤
          2 * Real.exp ((μ : ℝ) * κ * (1 - δ) / δ) := by
      have h1 := mul_le_mul_of_nonneg_right hdom' (Real.exp_pos ((μ' : ℝ) * κ' * (1 - δ) / δ)).le
      have hmul_eq :
          2 * Real.exp (((μ : ℝ) * κ - (μ' : ℝ) * κ') * (1 - δ) / δ) *
            Real.exp ((μ' : ℝ) * κ' * (1 - δ) / δ) =
          2 * Real.exp ((μ : ℝ) * κ * (1 - δ) / δ) := by
        rw [hexp_split]
        ring
      linarith [h1, hmul_eq]
    have hrhs_pos : 0 < (δ ^ μ * (δ ^ μ')⁻¹) * Real.exp ((μ' : ℝ) * κ' * (1 - δ) / δ) :=
      mul_pos hratio_pos (Real.exp_pos _)
    have hlt_rhs : 2 * (δ ^ μ * (δ ^ μ')⁻¹) * Real.exp ((μ' : ℝ) * κ' * (1 - δ) / δ) <
        Real.exp ((μ : ℝ) * κ * (1 - δ) / δ) := by
      set P : ℝ := (δ ^ μ * (δ ^ μ')⁻¹) * Real.exp ((μ' : ℝ) * κ' * (1 - δ) / δ)
      set E : ℝ := Real.exp ((μ : ℝ) * κ * (1 - δ) / δ)
      have hP : 0 < P := hrhs_pos
      have hdom_P : 5 * P ≤ 2 * E := by
        dsimp [P, E]
        linarith [hdom_exp]
      have h2eq : 2 * (δ ^ μ * (δ ^ μ')⁻¹) * Real.exp ((μ' : ℝ) * κ' * (1 - δ) / δ) = 2 * P := by
        dsimp [P]; ring
      rw [h2eq]
      change 2 * P < E
      linarith
    exact absurd hk (ne_of_gt (by linarith [hfirst_pos, hlt_rhs]))

/-- Unconditional non-closure of random-scale mixtures: for any `0 < P₀ < P₁`, `0 < v`, `1 ≤ μ`,
and `0 ≤ κ`, the equiprobable two-level mixture MGF
`(M_G(P₀ * s) + M_G(P₁ * s)) / 2` does not equal `kappaMuMGF κ' μ' v' s` for any single-scale
`κ`-`μ` parameter triple `(κ', μ', v')` with `0 ≤ κ'`, `1 ≤ μ'`, `0 < v'`. -/
theorem twoLevelMixture_ne_singleKappaMu {P₀ P₁ v κ : ℝ} {μ : ℕ}
    (hP₀ : 0 < P₀) (hP₀₁ : P₀ < P₁) (hv : 0 < v) (hμ : 1 ≤ μ) (hκ : 0 ≤ κ) :
    ¬ ∃ (κ' : ℝ) (μ' : ℕ) (v' : ℝ),
      0 ≤ κ' ∧ 1 ≤ μ' ∧ 0 < v' ∧
        ∀ s : ℝ, v * P₁ * s < 1 → v' * s < 1 →
          (kappaMuMGF κ μ v (P₀ * s) + kappaMuMGF κ μ v (P₁ * s)) / 2 =
            kappaMuMGF κ' μ' v' s := by
  rintro ⟨κ', μ', v', hκ', hμ', hv', heq⟩
  have hP₁ : 0 < P₁ := hP₀.trans hP₀₁
  have hvP₁ : 0 < v * P₁ := mul_pos hv hP₁
  rcases lt_trichotomy v' (v * P₁) with hlt | hne
  · -- Case 1: v' < v * P₁. Blow up at s = (1 - δ) / (v * P₁) as δ → 0⁺.
    have hq_pos : 0 < v' / (v * P₁) := div_pos hv' hvP₁
    have hq_lt : v' / (v * P₁) < 1 := (div_lt_one hvP₁).2 hlt
    have hden_min : 0 < 1 - v' / (v * P₁) := sub_pos.2 hq_lt
    let M : ℝ := (1 - v' / (v * P₁)) ^ (-(μ' : ℝ)) *
      Real.exp ((μ' : ℝ) * κ' * (v' / (v * P₁)) / (1 - v' / (v * P₁)))
    have hM_pos : 0 < M := mul_pos (Real.rpow_pos_of_pos hden_min _) (Real.exp_pos _)
    set δ : ℝ := min (1 / 2) (1 / (2 * M + 2))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
    have hδ_lt_one : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hδ_le : δ ≤ 1 / (2 * M + 2) := min_le_right _ _
    set s : ℝ := (1 - δ) / (v * P₁)
    have hs_pos : 0 < s := div_pos (sub_pos.2 hδ_lt_one) hvP₁
    have hvs₁ : v * P₁ * s = 1 - δ := by
      dsimp [s]
      field_simp [hvP₁.ne']
    have hvs' : v' * s < v' / (v * P₁) := by
      have : v' * s = (v' / (v * P₁)) * (1 - δ) := by
        dsimp [s]
        ring
      rw [this]
      nlinarith
    have h_rhs_le : kappaMuMGF κ' μ' v' s ≤ M := by
      rw [kappaMuMGF_def]
      have h1 : 1 - v' / (v * P₁) ≤ 1 - v' * s := by linarith
      have hrpow : (1 - v' * s) ^ (-(μ' : ℝ)) ≤ (1 - v' / (v * P₁)) ^ (-(μ' : ℝ)) := by
        rw [Real.rpow_neg (by linarith), Real.rpow_neg hden_min.le,
          Real.rpow_natCast, Real.rpow_natCast]
        exact inv_anti₀ (pow_pos hden_min μ') (pow_le_pow_left₀ hden_min.le h1 μ')
      have hexp : Real.exp ((μ' : ℝ) * κ' * v' * s / (1 - v' * s)) ≤
          Real.exp ((μ' : ℝ) * κ' * (v' / (v * P₁)) / (1 - v' / (v * P₁))) := by
        refine Real.exp_le_exp.2 ?_
        have hnum : (μ' : ℝ) * κ' * v' * s ≤ (μ' : ℝ) * κ' * (v' / (v * P₁)) := by
          have : (μ' : ℝ) * κ' * v' * s = ((μ' : ℝ) * κ') * (v' * s) := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_left hvs'.le (by positivity)
        exact div_le_div₀ (by positivity) hnum hden_min h1
      exact mul_le_mul hrpow hexp (Real.exp_pos _).le (Real.rpow_nonneg hden_min.le _)
    have h_lhs_gt : M < (kappaMuMGF κ μ v (P₀ * s) + kappaMuMGF κ μ v (P₁ * s)) / 2 := by
      have h0_pos : 0 < kappaMuMGF κ μ v (P₀ * s) := kappaMuMGF_pos κ μ (by nlinarith)
      have h1_ge : δ⁻¹ ≤ kappaMuMGF κ μ v (P₁ * s) := by
        rw [kappaMuMGF_def]
        have harg : 1 - v * (P₁ * s) = δ := by linarith [show v * (P₁ * s) = v * P₁ * s by ring]
        rw [harg, Real.rpow_neg hδ_pos.le, Real.rpow_natCast]
        have hexp_ge : 1 ≤ Real.exp ((μ : ℝ) * κ * v * (P₁ * s) / δ) :=
          Real.one_le_exp (div_nonneg (by positivity) hδ_pos.le)
        have hpow_le : δ ^ μ ≤ δ := by
          simpa using pow_le_pow_of_le_one hδ_pos.le hδ_lt_one.le hμ
        have hinv_ge : δ⁻¹ ≤ (δ ^ μ)⁻¹ := inv_anti₀ (pow_pos hδ_pos μ) hpow_le
        nlinarith [inv_pos.2 hδ_pos]
      have hδ_inv : 2 * M + 2 ≤ δ⁻¹ := by
        rw [le_inv_comm₀ (by positivity) hδ_pos]
        simpa [one_div] using hδ_le
      linarith
    have hmain := heq s (by linarith) (by linarith)
    linarith
  · by_cases hveq : v' = v * P₁
    · subst hveq
      exact twoLevelMixture_ne_singleKappaMu_boundary hP₀ hP₀₁ hv hμ hκ hκ' hμ' heq
    · -- Case 2: v * P₁ < v'. Blow up at s = (1 - δ) / v' as δ → 0⁺.
      have hgt : v * P₁ < v' := hne.resolve_left hveq
      have hq_lt : (v * P₁) / v' < 1 := (div_lt_one hv').2 hgt
      have hden1 : 0 < 1 - (v * P₁) / v' := sub_pos.2 hq_lt
      have hden0 : 0 < 1 - (v * P₀) / v' := by
        have : v * P₀ < v * P₁ := mul_lt_mul_of_pos_left hP₀₁ hv
        linarith [(div_lt_one hv').2 (this.trans hgt)]
      let M₀ : ℝ := (1 - (v * P₀) / v') ^ (-(μ : ℝ)) *
        Real.exp ((μ : ℝ) * κ * ((v * P₀) / v') / (1 - (v * P₀) / v'))
      let M₁ : ℝ := (1 - (v * P₁) / v') ^ (-(μ : ℝ)) *
        Real.exp ((μ : ℝ) * κ * ((v * P₁) / v') / (1 - (v * P₁) / v'))
      let M : ℝ := (M₀ + M₁) / 2
      have hM_pos : 0 < M := by
        have : 0 < M₀ := mul_pos (Real.rpow_pos_of_pos hden0 _) (Real.exp_pos _)
        have : 0 < M₁ := mul_pos (Real.rpow_pos_of_pos hden1 _) (Real.exp_pos _)
        dsimp [M]; linarith
      set δ : ℝ := min (1 / 2) (1 / (M + 2))
      have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
      have hδ_lt_one : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      have hδ_le : δ ≤ 1 / (M + 2) := min_le_right _ _
      set s : ℝ := (1 - δ) / v'
      have hs_pos : 0 < s := div_pos (sub_pos.2 hδ_lt_one) hv'
      have hvs' : v' * s = 1 - δ := by
        dsimp [s]
        field_simp [hv'.ne']
      have hvs₁_lt : v * (P₁ * s) < (v * P₁) / v' := by
        have hq1_pos : 0 < (v * P₁) / v' := div_pos hvP₁ hv'
        have : v * (P₁ * s) = ((v * P₁) / v') * (1 - δ) := by
          dsimp [s]; ring
        rw [this]
        nlinarith
      have hvs₀_lt : v * (P₀ * s) < (v * P₀) / v' := by
        have hq0_pos : 0 < (v * P₀) / v' := div_pos (mul_pos hv hP₀) hv'
        have : v * (P₀ * s) = ((v * P₀) / v') * (1 - δ) := by
          dsimp [s]; ring
        rw [this]
        nlinarith
      have hle0 : kappaMuMGF κ μ v (P₀ * s) ≤ M₀ := by
        rw [kappaMuMGF_def]
        have h1 : 1 - (v * P₀) / v' ≤ 1 - v * (P₀ * s) := by linarith
        have hrpow : (1 - v * (P₀ * s)) ^ (-(μ : ℝ)) ≤ (1 - (v * P₀) / v') ^ (-(μ : ℝ)) := by
          rw [Real.rpow_neg (by linarith), Real.rpow_neg hden0.le,
            Real.rpow_natCast, Real.rpow_natCast]
          exact inv_anti₀ (pow_pos hden0 μ) (pow_le_pow_left₀ hden0.le h1 μ)
        have hexp : Real.exp ((μ : ℝ) * κ * v * (P₀ * s) / (1 - v * (P₀ * s))) ≤
            Real.exp ((μ : ℝ) * κ * ((v * P₀) / v') / (1 - (v * P₀) / v')) := by
          refine Real.exp_le_exp.2 ?_
          have hnum : (μ : ℝ) * κ * v * (P₀ * s) ≤ (μ : ℝ) * κ * ((v * P₀) / v') := by
            have : (μ : ℝ) * κ * v * (P₀ * s) = ((μ : ℝ) * κ) * (v * (P₀ * s)) := by ring
            rw [this]
            exact mul_le_mul_of_nonneg_left hvs₀_lt.le (by positivity)
          exact div_le_div₀ (by positivity) hnum hden0 h1
        exact mul_le_mul hrpow hexp (Real.exp_pos _).le (Real.rpow_nonneg hden0.le _)
      have hle1 : kappaMuMGF κ μ v (P₁ * s) ≤ M₁ := by
        rw [kappaMuMGF_def]
        have h1 : 1 - (v * P₁) / v' ≤ 1 - v * (P₁ * s) := by linarith
        have hrpow : (1 - v * (P₁ * s)) ^ (-(μ : ℝ)) ≤ (1 - (v * P₁) / v') ^ (-(μ : ℝ)) := by
          rw [Real.rpow_neg (by linarith), Real.rpow_neg hden1.le,
            Real.rpow_natCast, Real.rpow_natCast]
          exact inv_anti₀ (pow_pos hden1 μ) (pow_le_pow_left₀ hden1.le h1 μ)
        have hexp : Real.exp ((μ : ℝ) * κ * v * (P₁ * s) / (1 - v * (P₁ * s))) ≤
            Real.exp ((μ : ℝ) * κ * ((v * P₁) / v') / (1 - (v * P₁) / v')) := by
          refine Real.exp_le_exp.2 ?_
          have hnum : (μ : ℝ) * κ * v * (P₁ * s) ≤ (μ : ℝ) * κ * ((v * P₁) / v') := by
            have : (μ : ℝ) * κ * v * (P₁ * s) = ((μ : ℝ) * κ) * (v * (P₁ * s)) := by ring
            rw [this]
            exact mul_le_mul_of_nonneg_left hvs₁_lt.le (by positivity)
          exact div_le_div₀ (by positivity) hnum hden1 h1
        exact mul_le_mul hrpow hexp (Real.exp_pos _).le (Real.rpow_nonneg hden1.le _)
      have hrhs_gt : M < kappaMuMGF κ' μ' v' s := by
        rw [kappaMuMGF_def]
        have harg : 1 - v' * s = δ := by linarith
        rw [harg, Real.rpow_neg hδ_pos.le, Real.rpow_natCast]
        have hexp_ge : 1 ≤ Real.exp ((μ' : ℝ) * κ' * v' * s / δ) :=
          Real.one_le_exp (div_nonneg (by positivity) hδ_pos.le)
        have hpow_le : δ ^ μ' ≤ δ := by
          simpa using pow_le_pow_of_le_one hδ_pos.le hδ_lt_one.le hμ'
        have hinv_ge : δ⁻¹ ≤ (δ ^ μ')⁻¹ := inv_anti₀ (pow_pos hδ_pos μ') hpow_le
        have hδ_inv : M + 2 ≤ δ⁻¹ := by
          rw [le_inv_comm₀ (by positivity) hδ_pos]
          simpa [one_div] using hδ_le
        nlinarith [inv_pos.2 hδ_pos]
      have hmain := heq s (by linarith [show v * P₁ * s = v * (P₁ * s) by ring]) (by linarith)
      dsimp [M] at hrhs_gt
      linarith

end Papers.arxiv_2608_30104

end
