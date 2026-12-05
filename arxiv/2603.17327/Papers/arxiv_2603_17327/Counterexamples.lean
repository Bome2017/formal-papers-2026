module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sreelakshmi N, Saparya Suresh, Sudheesh K.
   Kattumannil, "Empirical Likelihood Inference for Sen and Sen--Shorrocks--Thon Indices",
   arXiv:2603.17327 (v1), https://arxiv.org/abs/2603.17327. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_17327.SenInference
public import Papers.arxiv_2603_17327.SenELInference
public import Papers.arxiv_2603_17327.SSTInference
public import Papers.arxiv_2603_17327.SSTELInference

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Counterexamples on $\mathrm{Uniform}(0, 2)$ and Joint Non-Vacuity

This module instantiates the Sen and Sen--Shorrocks--Thon (SST) index frameworks on the continuous
uniform income distribution $\mu = \mathrm{Uniform}(0, 2)$ with poverty line $z = 1$, serving two
purposes:

1. **Counterexamples to four uncalibrated/misstated formulas in `arXiv:2603.17327v1`**:
   - **Theorem 3 (lines 204--214)**: the paper's formula for $h_1(x)$ uses $X(F(X) - F(z))$
     instead of $(z - X)(F(z) - F(X))$, omits the $1/2$ factor, $+\frac{1}{2}z F(z)$, and
     $\mathbf{1}_{x \le z}$, and scales by $4/z^2$ instead of $16/z^2$, yielding asymptotic
     variance $61/180$ instead of the true $7/45$.
   - **Theorem 4 (`\label{thm:el}`, lines 303--308)**: plugging $F_n$ into $\widehat{K}(X_i, S)$
     without variance calibration scales the Wilks limit to $(\sigma_3^2 / \sigma_4^2)\chi^2_1 =
     (7/8)\chi^2_1 \neq \chi^2_1$.
   - **Theorem 6 (lines 448--454 vs. Appendix line 1612)**: the main-text expression for
     $\sigma_2^2$ contradicts the Appendix derivation and yields $4\sigma_{2,\mathrm{main}}^2 =
     47/90 \neq 37/180 = 4\sigma_2^2$.
   - **Theorem 7 (`\label{thm_sstel}`, lines 483--497)**: $M(X_i, S_h)$ omits
     $\mathbf{1}_{X_i \le z}$ (giving negative expectation $-1/12 \neq 0$), and even after
     restoring $\mathbf{1}_{X_i \le z}$, plugging in $F_n$ scales the Wilks limit to
     $(148/247)\chi^2_1 \neq \chi^2_1$.
2. **Joint intended-domain non-vacuity**: proves that $\mathrm{Uniform}(0, 2)$ at $z = 1$
   simultaneously satisfies every hypothesis of Theorems 1--8.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Interval

namespace Papers.arxiv_2603_17327

section Uniform02

/-- The continuous $\mathrm{Uniform}(0, 2)$ probability measure on $\mathbb{R}$, supported on
$(0, 2) \subset (0, \infty)$ with density $\frac{1}{2}\mathbf{1}_{(0, 2)}$. -/
noncomputable def unif02 : Measure ℝ :=
  ((1 / 2 : ℝ≥0∞)) • volume.restrict (Set.Ioo (0 : ℝ) 2)

lemma unif02_univ_eq : unif02 Set.univ = 1 := by
  simp only [unif02, smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    Real.volume_Ioo, sub_zero, ENNReal.ofReal_ofNat, one_div]
  exact ENNReal.inv_mul_cancel (a := (2 : ℝ≥0∞)) (by norm_num) (by norm_num)

instance instIsProbabilityMeasureUnif02 : IsProbabilityMeasure unif02 :=
  ⟨unif02_univ_eq⟩

instance instNullSingletonClassUnif02 : NullSingletonClass unif02 where
  measure_singleton x := by
    simp only [unif02, smul_apply, smul_eq_mul]
    have hle : volume.restrict (Set.Ioo (0 : ℝ) 2) {x} ≤ volume {x} :=
      Measure.restrict_apply_le _ _
    have h0 : volume.restrict (Set.Ioo (0 : ℝ) 2) {x} = 0 :=
      le_antisymm (hle.trans_eq (measure_singleton x)) zero_le
    rw [h0, mul_zero]

lemma unif02_Iic_zero : unif02 (Set.Iic 0) = 0 := by
  simp only [unif02, smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_Iic]
  have hinter : Set.Iic (0 : ℝ) ∩ Set.Ioo 0 2 = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioo, Set.mem_empty_iff_false,
      iff_false, not_and]
    intro h1 h2 _
    exact absurd (lt_of_lt_of_le h2 h1) (lt_irrefl 0)
  rw [hinter, measure_empty, mul_zero]

lemma ae_mem_Ioo_unif02 : ∀ᵐ x ∂unif02, x ∈ Set.Ioo (0 : ℝ) 2 := by
  rw [ae_iff]
  have hcompl : {a : ℝ | ¬ a ∈ Set.Ioo (0 : ℝ) 2} = (Set.Ioo (0 : ℝ) 2)ᶜ := rfl
  rw [hcompl]
  simp only [unif02, smul_apply, smul_eq_mul,
    Measure.restrict_apply measurableSet_Ioo.compl, Set.compl_inter_self, measure_empty, mul_zero]

lemma unif02_pos_ae : ∀ᵐ a ∂unif02, 0 ≤ a := by
  filter_upwards [ae_mem_Ioo_unif02] with a ha using ha.1.le

lemma unif02_real_Iic {x : ℝ} (hx0 : 0 ≤ x) (hx2 : x ≤ 2) :
    unif02.real (Set.Iic x) = x / 2 := by
  rw [Measure.real]
  simp only [unif02, smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_Iic]
  have hsub1 : Set.Ioo (0 : ℝ) x ⊆ Set.Iic x ∩ Set.Ioo 0 2 := by
    intro y hy
    exact ⟨hy.2.le, hy.1, lt_of_lt_of_le hy.2 hx2⟩
  have hsub2 : Set.Iic x ∩ Set.Ioo (0 : ℝ) 2 ⊆ Set.Ioc 0 x := by
    intro y hy
    exact ⟨hy.2.1, hy.1⟩
  have hvol_ioo : volume (Set.Ioo (0 : ℝ) x) = ENNReal.ofReal x := by
    rw [Real.volume_Ioo, sub_zero]
  have hvol_ioc : volume (Set.Ioc (0 : ℝ) x) = ENNReal.ofReal x := by
    rw [Real.volume_Ioc, sub_zero]
  have hvol : volume (Set.Iic x ∩ Set.Ioo (0 : ℝ) 2) = ENNReal.ofReal x :=
    le_antisymm ((measure_mono hsub2).trans_eq hvol_ioc)
      (hvol_ioo.symm.trans_le (measure_mono hsub1))
  rw [hvol, ENNReal.toReal_mul, ENNReal.toReal_ofReal hx0]
  norm_num
  ring

lemma cdf_unif02_of_mem_Icc {x : ℝ} (hx0 : 0 ≤ x) (hx2 : x ≤ 2) :
    cdf unif02 x = x / 2 := by
  rw [cdf_eq_real, unif02_real_Iic hx0 hx2]

lemma cdf_unif02_one : cdf unif02 1 = 1 / 2 :=
  cdf_unif02_of_mem_Icc zero_le_one one_le_two

/-- Integral against `unif02` reduces to `(1/2) * ∫ x in (0 : ℝ)..2, f x`. -/
lemma integral_unif02_eq_half_interval (f : ℝ → ℝ) :
    ∫ x, f x ∂unif02 = (1 / 2) * ∫ x in (0 : ℝ)..2, f x := by
  have h1 : ∫ x, f x ∂unif02 =
      ((1 / 2 : ℝ≥0∞)).toReal * ∫ x in Set.Ioo (0 : ℝ) 2, f x := by
    unfold unif02
    rw [integral_smul_measure, smul_eq_mul]
  rw [h1, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- Set integral on `(0, c]` (`0 ≤ c ≤ 2`) against `unif02` reduces to
`(1/2) * ∫ x in (0 : ℝ)..c, f x`. -/
lemma setIntegral_unif02_Ioc {c : ℝ} (hc0 : 0 ≤ c) (hc2 : c ≤ 2) (f : ℝ → ℝ) :
    ∫ x in Set.Ioc 0 c, f x ∂unif02 = (1 / 2) * ∫ x in (0 : ℝ)..c, f x := by
  have hrest : unif02.restrict (Set.Ioc 0 c) =
      ((1 / 2 : ℝ≥0∞)) • volume.restrict (Set.Ioc 0 c) := by
    unfold unif02
    rw [Measure.restrict_smul, Measure.restrict_restrict measurableSet_Ioc]
    have hinter : Set.Ioc (0 : ℝ) c ∩ Set.Ioo 0 2 =ᵐ[volume] Set.Ioc 0 c := by
      have hne2 : ∀ᵐ y ∂volume, y ≠ (2 : ℝ) := by
        rw [ae_iff]; simp
      filter_upwards [hne2] with y hy
      simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioo]
      exact Iff.intro (fun h ↦ h.1) (fun h ↦ ⟨h, h.1, lt_of_le_of_ne (h.2.trans hc2) hy⟩)
    rw [Measure.restrict_congr_set hinter]
  rw [hrest, integral_smul_measure, smul_eq_mul, intervalIntegral.integral_of_le hc0]
  norm_num

lemma memLp_id_unif02_two : MemLp id 2 unif02 := by
  refine memLp_of_bounded (a := 0) (b := 2) ?_ aestronglyMeasurable_id 2
  filter_upwards [ae_mem_Ioo_unif02] with x hx
  exact ⟨hx.1.le, hx.2.le⟩

/-- Piecewise continuous functions split at `x = 1` are `IntervalIntegrable` on `0..1` and
`1..2`. -/
lemma intervalIntegrable_ite_le_one {p q : ℝ → ℝ} (hp : Continuous p) (hq : Continuous q) :
    IntervalIntegrable (fun x : ℝ ↦ if x ≤ 1 then p x else q x) volume 0 1 ∧
      IntervalIntegrable (fun x : ℝ ↦ if x ≤ 1 then p x else q x) volume 1 2 := by
  refine ⟨⟨(hp.intervalIntegrable 0 1).1.congr_fun (fun x hx ↦ ?_) measurableSet_Ioc,
      (hp.intervalIntegrable 0 1).2.congr_fun (fun x hx ↦ ?_) measurableSet_Ioc⟩,
    ⟨(hq.intervalIntegrable 1 2).1.congr_fun (fun x hx ↦ ?_) measurableSet_Ioc,
      (hq.intervalIntegrable 1 2).2.congr_fun (fun x hx ↦ ?_) measurableSet_Ioc⟩⟩
  · simp [hx.2]
  · simp at hx
  · simp [not_le.mpr hx.1]
  · simp at hx

private lemma intervalIntegral_pow_zero_right (k : ℕ) (c : ℝ) :
    ∫ x in (0 : ℝ)..c, x ^ k = c ^ (k + 1) / ((k : ℝ) + 1) := by
  rw [integral_pow, zero_pow (Nat.succ_ne_zero k), sub_zero]

private lemma intervalIntegral_id_zero_right (c : ℝ) :
    ∫ x in (0 : ℝ)..c, x = c ^ 2 / 2 := by
  have h1 := intervalIntegral_pow_zero_right 1 c
  simp only [pow_one, Nat.cast_one] at h1
  rw [h1]
  norm_num

private lemma intervalIntegral_const_zero_right (a c : ℝ) :
    ∫ _ in (0 : ℝ)..c, a = c * a := by
  simp [intervalIntegral.integral_const, smul_eq_mul]

private lemma intervalIntegral_poly4 (u v a b c d e : ℝ) :
    ∫ x in u..v, (a + b * x + c * x ^ 2 + d * x ^ 3 + e * x ^ 4) =
      a * (v - u) + (b / 2) * (v ^ 2 - u ^ 2) + (c / 3) * (v ^ 3 - u ^ 3) +
        (d / 4) * (v ^ 4 - u ^ 4) + (e / 5) * (v ^ 5 - u ^ 5) := by
  rw [intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, integral_id,
    integral_pow, integral_pow, integral_pow]
  simp only [smul_eq_mul, Nat.cast_ofNat]
  ring

private lemma intervalIntegral_quad_zero_one (a b c : ℝ) :
    ∫ x in (0 : ℝ)..1, (a + b * x + c * x ^ 2) = a + b / 2 + c / 3 := by
  have h := intervalIntegral_poly4 0 1 a b c 0 0
  simp only [zero_mul, add_zero] at h
  linarith

private lemma intervalIntegral_poly4_zero_one (a b c d e : ℝ) :
    ∫ x in (0 : ℝ)..1, (a + b * x + c * x ^ 2 + d * x ^ 3 + e * x ^ 4) =
      a + b / 2 + c / 3 + d / 4 + e / 5 := by
  linarith [intervalIntegral_poly4 0 1 a b c d e]

private lemma intervalIntegral_poly4_zero_two (a b c d e : ℝ) :
    ∫ x in (0 : ℝ)..2, (a + b * x + c * x ^ 2 + d * x ^ 3 + e * x ^ 4) =
      2 * a + 2 * b + (8 / 3) * c + 4 * d + (32 / 5) * e := by
  linarith [intervalIntegral_poly4 0 2 a b c d e]

private lemma intervalIntegral_poly4_one_two (a b c d e : ℝ) :
    ∫ x in (1 : ℝ)..2, (a + b * x + c * x ^ 2 + d * x ^ 3 + e * x ^ 4) =
      a + (3 / 2) * b + (7 / 3) * c + (15 / 4) * d + (31 / 5) * e := by
  linarith [intervalIntegral_poly4 1 2 a b c d e]

private lemma integral_unif02_ite_le_one {p : ℝ → ℝ} (hp : Continuous p) :
    ∫ x, (if x ≤ 1 then p x else 0) ∂unif02 = (1 / 2) * ∫ x in (0 : ℝ)..1, p x := by
  rw [integral_unif02_eq_half_interval]
  have hints := intervalIntegrable_ite_le_one hp (continuous_const : Continuous fun _ : ℝ ↦ (0 : ℝ))
  rw [← intervalIntegral.integral_add_adjacent_intervals hints.1 hints.2]
  have hi1 : ∫ x in (0 : ℝ)..1, (if x ≤ 1 then p x else 0) = ∫ x in (0 : ℝ)..1, p x := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hx
    exact ite_eq_left hx.2
  have hi2 : ∫ x in (1 : ℝ)..2, (if x ≤ 1 then p x else 0) = 0 := by
    rw [intervalIntegral.integral_of_le one_le_two,
      setIntegral_congr_fun measurableSet_Ioc (fun x hx ↦ ite_eq_right (not_le.mpr hx.1)),
      integral_zero]
  rw [hi1, hi2, add_zero]

private lemma integral_unif02_ite_le_one_sq {p : ℝ → ℝ} (hp : Continuous p) :
    ∫ x, (if x ≤ 1 then p x else 0) ^ 2 ∂unif02 = (1 / 2) * ∫ x in (0 : ℝ)..1, (p x) ^ 2 := by
  have hfun : (fun x : ℝ ↦ (if x ≤ 1 then p x else 0) ^ 2) =
      fun x ↦ if x ≤ 1 then (p x) ^ 2 else 0 := by
    funext x; split_ifs <;> norm_num
  rw [hfun]
  exact integral_unif02_ite_le_one (hp.pow 2)

end Uniform02

section ExactIndices

/-- For $\mathrm{Uniform}(0, 2)$ and $z = 1$,
$\delta_1 = \int_0^1 (1 - x)(1/2 - x/2)\,dF(x) = 1/12$. -/
theorem senDelta1_unif02_one : senDelta1 unif02 1 = 1 / 12 := by
  rw [senDelta1_eq_setIntegral unif02 unif02_Iic_zero zero_lt_one]
  have hcongr : ∀ x ∈ Set.Ioc (0 : ℝ) 1,
      (1 - x) * (cdf unif02 1 - cdf unif02 x) = (1 / 2) * (1 + (-2) * x + 1 * x ^ 2) := by
    intro x hx
    rw [cdf_unif02_one, cdf_unif02_of_mem_Icc hx.1.le (hx.2.trans one_le_two)]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioc hcongr,
    setIntegral_unif02_Ioc zero_le_one one_le_two _,
    intervalIntegral.integral_const_mul, intervalIntegral_quad_zero_one]
  norm_num

/-- For $\mathrm{Uniform}(0, 2)$ and $z = 1$, $\delta_2 = F(1) = 1/2$. -/
theorem senDelta2_unif02_one : senDelta2 unif02 1 = 1 / 2 := by
  rw [senDelta2_def, cdf_unif02_one]

/-- For $\mathrm{Uniform}(0, 2)$ and $z = 1$,
the Sen index is $S = 2\delta_1 / (z\delta_2) = 1/3$. -/
theorem senIndexRatio_unif02_one : senIndexRatio unif02 1 = 1 / 3 := by
  rw [senIndexRatio_def, senDelta1_unif02_one, senDelta2_unif02_one]
  norm_num

/-- For $\mathrm{Uniform}(0, 2)$ and $z = 1$, the SST index is
$S_h = 2\int_0^1 (1 - x)(1 - x/2)\,dF(x) = 5/12$. -/
theorem sstIndex_unif02_one : sstIndex unif02 1 = 5 / 12 := by
  rw [sstIndex_def]
  have hcongr : ∀ x ∈ Set.Ioc (0 : ℝ) 1,
      (1 - x / 1) * (1 - cdf unif02 x) = 1 + (-3 / 2) * x + (1 / 2) * x ^ 2 := by
    intro x hx
    rw [cdf_unif02_of_mem_Icc hx.1.le (hx.2.trans one_le_two)]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioc hcongr,
    setIntegral_unif02_Ioc zero_le_one one_le_two _,
    intervalIntegral_quad_zero_one]
  norm_num

end ExactIndices

section Counterexamples

/-- Helper: $\mathrm{Var}[f; \mathrm{Uniform}(0, 2)] = \mathbb{E}[f^2] - (\mathbb{E}[f])^2$. -/
lemma variance_unif02_eq_sub_sq {f : ℝ → ℝ} (hf2 : MemLp f 2 unif02) :
    Var[f; unif02] = (∫ x, (f x) ^ 2 ∂unif02) - (∫ x, f x ∂unif02) ^ 2 := by
  rw [variance_eq_sub hf2]
  simp [Pi.pow_apply]

/-- Helper: $\mathrm{Cov}[f, g; \mathrm{Uniform}(0, 2)] =
\mathbb{E}[fg] - \mathbb{E}[f]\mathbb{E}[g]$. -/
lemma covariance_unif02_eq_sub_mul {f g : ℝ → ℝ} (hf2 : MemLp f 2 unif02) (hg2 : MemLp g 2 unif02) :
    cov[f, g; unif02] =
      (∫ x, f x * g x ∂unif02) - (∫ x, f x ∂unif02) * (∫ x, g x ∂unif02) := by
  rw [covariance_eq_sub hf2 hg2]
  rfl

/-- Closed-form evaluation of `senProj1 unif02 1 x` on $(0, 2)$. -/
lemma senProj1_unif02_one_of_mem_Ioo {x : ℝ} (hx0 : 0 < x) (hx2 : x < 2) :
    senProj1 unif02 1 x = if x ≤ 1 then 1 / 4 - (1 / 4) * x + (1 / 8) * x ^ 2 else 0 := by
  rw [senProj1_def]
  split_ifs with hxz
  · rw [cdf_unif02_one, cdf_unif02_of_mem_Icc hx0.le hx2.le,
      setIntegral_unif02_Ioc hx0.le hx2.le _,
      intervalIntegral_id_zero_right]
    ring
  · rfl

/-- Closed-form evaluation of `senProj2 unif02 1 x`. -/
lemma senProj2_unif02_one (x : ℝ) :
    senProj2 unif02 1 x = if x ≤ 1 then (3 / 4 : ℝ) else 1 / 4 := by
  rw [senProj2_def, cdf_unif02_one]
  split_ifs <;> norm_num

private lemma integral_unif02_ite_34_14 :
    ∫ x, (if x ≤ 1 then (3 / 4 : ℝ) else 1 / 4) ∂unif02 = 1 / 2 := by
  have hsplit : (fun x : ℝ ↦ if x ≤ 1 then (3 / 4 : ℝ) else 1 / 4) =
      fun x ↦ (1 / 4 : ℝ) + (Set.Iic 1).indicator (fun _ ↦ (1 / 2 : ℝ)) x := by
    funext x; by_cases h : x ≤ 1 <;> simp [h]; norm_num
  rw [hsplit, integral_add (integrable_const _)
    ((integrable_const _).indicator measurableSet_Iic),
    integral_const, probReal_univ, one_smul,
    integral_indicator measurableSet_Iic, integral_const,
    Measure.real, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    smul_eq_mul, ← Measure.real, unif02_real_Iic zero_le_one one_le_two]
  norm_num

/-- Exact first-order projection variance $\sigma_1^2 = \mathrm{Var}(g_1(X)) = 11/1440$ for
$\mathrm{Uniform}(0, 2)$ at $z = 1$. -/
theorem var_senProj1_unif02_one : Var[senProj1 unif02 1; unif02] = 11 / 1440 := by
  have h1_ae : senProj1 unif02 1 =ᵐ[unif02]
      fun x ↦ if x ≤ 1 then 1 / 4 - (1 / 4) * x + (1 / 8) * x ^ 2 else 0 := by
    filter_upwards [ae_mem_Ioo_unif02] with x hx
    exact senProj1_unif02_one_of_mem_Ioo hx.1 hx.2
  have hmeas_g : Measurable
      (fun x : ℝ ↦ if x ≤ 1 then 1 / 4 - (1 / 4) * x + (1 / 8) * x ^ 2 else 0) :=
    Measurable.ite measurableSet_Iic (by fun_prop) measurable_const
  have hmem2_g : MemLp
      (fun x : ℝ ↦ if x ≤ 1 then 1 / 4 - (1 / 4) * x + (1 / 8) * x ^ 2 else 0) 2 unif02 :=
    memLp_of_bounded (a := -2) (b := 2)
      (by
        filter_upwards [ae_mem_Ioo_unif02] with x hx
        split_ifs with hxz
        · constructor <;> nlinarith [hx.1]
        · norm_num)
      hmeas_g.aestronglyMeasurable 2
  rw [variance_congr h1_ae, variance_unif02_eq_sub_sq hmem2_g]
  have hsq_eq :
      ∫ x, (if x ≤ 1 then 1 / 4 - (1 / 4) * x + (1 / 8) * x ^ 2 else 0) ^ 2 ∂unif02 =
        7 / 480 := by
    rw [integral_unif02_ite_le_one_sq (by fun_prop)]
    have hpoly : (fun x : ℝ ↦ (1 / 4 - (1 / 4) * x + (1 / 8) * x ^ 2) ^ 2) =
        fun x ↦ 1 / 16 + (-1 / 8) * x + (1 / 8) * x ^ 2 + (-1 / 16) * x ^ 3 + (1 / 64) * x ^ 4 := by
      funext x; ring
    rw [hpoly, intervalIntegral_poly4_zero_one]
    norm_num
  have hmean_eq :
      ∫ x, (if x ≤ 1 then 1 / 4 - (1 / 4) * x + (1 / 8) * x ^ 2 else 0) ∂unif02 = 1 / 12 := by
    rw [integral_unif02_ite_le_one (by fun_prop)]
    have hpoly : (fun x : ℝ ↦ 1 / 4 - (1 / 4) * x + (1 / 8) * x ^ 2) =
        fun x ↦ 1 / 4 + (-1 / 4) * x + (1 / 8) * x ^ 2 := by
      funext x; ring
    rw [hpoly, intervalIntegral_quad_zero_one]
    norm_num
  rw [hsq_eq, hmean_eq]
  norm_num

/-- Exact second-order projection variance $\sigma_2^2 = \mathrm{Var}(g_2(X)) = 1 / 16$ for
$\mathrm{Uniform}(0, 2)$ at $z = 1$. -/
theorem var_senProj2_unif02_one : Var[senProj2 unif02 1; unif02] = 1 / 16 := by
  have h2_ae : senProj2 unif02 1 =ᵐ[unif02]
      fun x ↦ if x ≤ 1 then (3 / 4 : ℝ) else 1 / 4 :=
    ae_of_all _ senProj2_unif02_one
  have hmeas_g : Measurable (fun x : ℝ ↦ if x ≤ 1 then (3 / 4 : ℝ) else 1 / 4) :=
    Measurable.ite measurableSet_Iic measurable_const measurable_const
  have hmem2_g : MemLp (fun x : ℝ ↦ if x ≤ 1 then (3 / 4 : ℝ) else 1 / 4) 2 unif02 :=
    memLp_of_bounded (a := 0) (b := 1)
      (ae_of_all _ fun x ↦ by split_ifs <;> norm_num)
      hmeas_g.aestronglyMeasurable 2
  rw [variance_congr h2_ae, variance_unif02_eq_sub_sq hmem2_g]
  have hsq_eq : ∫ x, (if x ≤ 1 then (3 / 4 : ℝ) else 1 / 4) ^ 2 ∂unif02 = 5 / 16 := by
    have hsplit : (fun x : ℝ ↦ (if x ≤ 1 then (3 / 4 : ℝ) else 1 / 4) ^ 2) =
        fun x ↦ (1 / 16 : ℝ) + (Set.Iic 1).indicator (fun _ ↦ (1 / 2 : ℝ)) x := by
      funext x; by_cases h : x ≤ 1 <;> simp [h] <;> norm_num
    rw [hsplit, integral_add (integrable_const _)
      ((integrable_const _).indicator measurableSet_Iic),
      integral_const, probReal_univ, one_smul,
      integral_indicator measurableSet_Iic, integral_const,
      Measure.real, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
      smul_eq_mul, ← Measure.real, unif02_real_Iic zero_le_one one_le_two]
    norm_num
  rw [hsq_eq, integral_unif02_ite_34_14]
  norm_num

/-- Exact covariance $\sigma_{12} = \mathrm{Cov}(g_1(X), g_2(X)) = 1 / 48$ for
$\mathrm{Uniform}(0, 2)$ at $z = 1$. -/
theorem senCov12_unif02_one : senCov12 unif02 1 = 1 / 48 := by
  rw [senCov12_def, senDelta1_unif02_one, cdf_unif02_one]
  norm_num

/-- **True asymptotic variance $\sigma^2 = 7 / 45$** of $\sqrt{n}(\widehat{S} - S)$ for
$\mathrm{Uniform}(0, 2)$ at $z = 1$. -/
theorem senAsympVar_unif02_one : senAsympVar unif02 1 = 7 / 45 := by
  have hm1 : AEStronglyMeasurable (senProj1 unif02 1) unif02 := by
    have h1_ae : senProj1 unif02 1 =ᵐ[unif02]
        fun x ↦ if x ≤ 1 then 1 / 4 - (1 / 4) * x + (1 / 8) * x ^ 2 else 0 := by
      filter_upwards [ae_mem_Ioo_unif02] with x hx
      exact senProj1_unif02_one_of_mem_Ioo hx.1 hx.2
    exact (Measurable.ite measurableSet_Iic (by fun_prop)
      measurable_const).aestronglyMeasurable.congr h1_ae.symm
  have hm2 : AEStronglyMeasurable (senProj2 unif02 1) unif02 := by
    rw [funext senProj2_unif02_one]
    exact (Measurable.ite measurableSet_Iic measurable_const measurable_const).aestronglyMeasurable
  have hc1 : senCenteredProj1 unif02 1 = fun x ↦ senProj1 unif02 1 x - senDelta1 unif02 1 := rfl
  have hc2 : senCenteredProj2 unif02 1 = fun x ↦ senProj2 unif02 1 x - senDelta2 unif02 1 := rfl
  rw [senAsympVar_def, hc1, hc2,
    variance_sub_const hm1, variance_sub_const hm2,
    var_senProj1_unif02_one, var_senProj2_unif02_one, senCov12_unif02_one,
    senIndexRatio_unif02_one, cdf_unif02_one]
  norm_num

/-- **Erratum 1 (`arXiv:2603.17327v1`, Theorem 3, lines 204--214)**:
the paper's projection function $h_1^{\mathrm{paper}}(x) = x(F(x) - F(z)) - \int_0^x y\,dF(y)$
uses $x(F(x) - F(z))$ instead of $(z - x)(F(z) - F(x))$ and omits the $1/2$ factor,
the $+\frac{1}{2}z F(z)$ constant, and $\mathbf{1}_{x \le z}$. -/
noncomputable def paperSenProj1 (μ : Measure ℝ) (z x : ℝ) : ℝ :=
  x * (cdf μ x - cdf μ z) - ∫ y in Set.Ioc 0 x, y ∂μ

/-- The paper's stated covariance $\sigma_{12,\mathrm{paper}} =
\frac{1}{2} \int_0^z \big[x(F(x) - F(z)) - \int_0^x y\,dF(y)\big]\,dF(x)$ in Theorem 3. -/
noncomputable def paperSenCov12 (μ : Measure ℝ) (z : ℝ) : ℝ :=
  (1 / 2) * ∫ x in Set.Ioc 0 z, paperSenProj1 μ z x ∂μ

/-- The paper's stated asymptotic variance $\sigma_{\mathrm{paper}}^2$ in Theorem 3
(`Final_04_March.tex`, lines 204--214). -/
noncomputable def paperSenAsympVar (μ : Measure ℝ) (z : ℝ) : ℝ :=
  let D1 := senDelta1 μ z
  let Fz := cdf μ z
  (4 / z ^ 2) * ((1 / Fz ^ 2) * Var[paperSenProj1 μ z; μ] +
    (D1 ^ 2 / Fz ^ 4) * ((1 / 4) * Fz * (1 - Fz)) -
    (2 * D1 / Fz ^ 3) * paperSenCov12 μ z)

/-- **Counterexample to Theorem 3**: on $\mathrm{Uniform}(0, 2)$ with $z = 1$,
the paper's formula yields $61/180$ whereas the true asymptotic variance is $7/45$. -/
theorem counterexample_theorem3_asympVar :
    paperSenAsympVar unif02 1 = 61 / 180 ∧
      paperSenAsympVar unif02 1 ≠ senAsympVar unif02 1 := by
  have hp_ae : paperSenProj1 unif02 1 =ᵐ[unif02]
      fun x : ℝ ↦ x ^ 2 / 4 - x / 2 := by
    filter_upwards [ae_mem_Ioo_unif02] with x hx
    unfold paperSenProj1
    rw [cdf_unif02_one, cdf_unif02_of_mem_Icc hx.1.le hx.2.le,
      setIntegral_unif02_Ioc hx.1.le hx.2.le _,
      intervalIntegral_id_zero_right]
    ring
  have hcont_p : Continuous fun x : ℝ ↦ x ^ 2 / 4 - x / 2 := by fun_prop
  have hmem_p : MemLp (fun x : ℝ ↦ x ^ 2 / 4 - x / 2) 2 unif02 :=
    memLp_of_bounded (a := -4) (b := 4)
      (by
        filter_upwards [ae_mem_Ioo_unif02] with x hx
        constructor <;> nlinarith [hx.1, hx.2])
      hcont_p.aestronglyMeasurable 2
  have hmean_p : ∫ x, (x ^ 2 / 4 - x / 2) ∂unif02 = -(1 / 6) := by
    rw [integral_unif02_eq_half_interval]
    have hpoly : (fun x : ℝ ↦ x ^ 2 / 4 - x / 2) =
        fun x : ℝ ↦ 0 + (-1 / 2) * x + (1 / 4) * x ^ 2 + 0 * x ^ 3 + 0 * x ^ 4 := by
      funext x; ring
    rw [hpoly, intervalIntegral_poly4_zero_two]
    norm_num
  have hvar_p : Var[paperSenProj1 unif02 1; unif02] = 1 / 180 := by
    rw [variance_congr hp_ae, variance_unif02_eq_sub_sq hmem_p]
    have hsq_p : ∫ x, (x ^ 2 / 4 - x / 2) ^ 2 ∂unif02 = 1 / 30 := by
      rw [integral_unif02_eq_half_interval]
      have hpoly : (fun x : ℝ ↦ (x ^ 2 / 4 - x / 2) ^ 2) =
          fun x : ℝ ↦
            0 + 0 * x + (1 / 4) * x ^ 2 + (-1 / 4) * x ^ 3 + (1 / 16) * x ^ 4 := by
        funext x; ring
      rw [hpoly, intervalIntegral_poly4_zero_two]
      norm_num
    rw [hsq_p, hmean_p]
    norm_num
  have hcov_p : paperSenCov12 unif02 1 = -(1 / 24) := by
    unfold paperSenCov12
    have hcongr : ∀ x ∈ Set.Ioc (0 : ℝ) 1,
        paperSenProj1 unif02 1 x = x ^ 2 / 4 - x / 2 := by
      intro x hx
      unfold paperSenProj1
      rw [cdf_unif02_one, cdf_unif02_of_mem_Icc hx.1.le (hx.2.trans one_le_two),
        setIntegral_unif02_Ioc hx.1.le (hx.2.trans one_le_two) _,
        intervalIntegral_id_zero_right]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr,
      setIntegral_unif02_Ioc zero_le_one one_le_two _]
    have hpoly : (fun x : ℝ ↦ x ^ 2 / 4 - x / 2) =
        fun x : ℝ ↦ 0 + (-1 / 2) * x + (1 / 4) * x ^ 2 := by
      funext x; ring
    rw [hpoly, intervalIntegral_quad_zero_one]
    norm_num
  have hval : paperSenAsympVar unif02 1 = 61 / 180 := by
    dsimp [paperSenAsympVar]
    rw [hvar_p, hcov_p, senDelta1_unif02_one, cdf_unif02_one]
    norm_num
  refine ⟨hval, ?_⟩
  rw [hval, senAsympVar_unif02_one]
  norm_num

/-- **Counterexample to Theorem 4 (`arXiv:2603.17327v1`, `\label{thm:el}`, lines 303--308)**:
on $\mathrm{Uniform}(0, 2)$ with $z = 1$, $\sigma_3^2 = 7/180$ while $\sigma_4^2 = 2/45 = 8/180$,
so $-2\log L(S)$ converges to $(7/8)\chi^2_1 \neq \chi^2_1$. -/
theorem counterexample_theorem4_wilks_scale :
    senELNumVar unif02 1 = 7 / 180 ∧
      senELDenomMoment unif02 1 = 2 / 45 ∧
      senELNumVar unif02 1 / senELDenomMoment unif02 1 ≠ 1 := by
  have hnum_ae :
      (fun x : ℝ ↦ if x ≤ 1 then 4 * senProj1 unif02 1 x - 1 * senIndexRatio unif02 1 else 0)
        =ᵐ[unif02] fun x : ℝ ↦ if x ≤ 1 then 2 / 3 - x + (1 / 2) * x ^ 2 else 0 := by
    filter_upwards [ae_mem_Ioo_unif02] with x hx
    rw [senProj1_unif02_one_of_mem_Ioo hx.1 hx.2, senIndexRatio_unif02_one]
    split_ifs <;> ring
  have hmeas_num : Measurable
      (fun x : ℝ ↦ if x ≤ 1 then 2 / 3 - x + (1 / 2) * x ^ 2 else 0) :=
    Measurable.ite measurableSet_Iic (by fun_prop) measurable_const
  have hmem_num : MemLp
      (fun x : ℝ ↦ if x ≤ 1 then 2 / 3 - x + (1 / 2) * x ^ 2 else 0) 2 unif02 :=
    memLp_of_bounded (a := -4) (b := 4)
      (by
        filter_upwards [ae_mem_Ioo_unif02] with x hx
        split_ifs <;> constructor <;> nlinarith [hx.1, hx.2])
      hmeas_num.aestronglyMeasurable 2
  have hs3 : senELNumVar unif02 1 = 7 / 180 := by
    rw [senELNumVar_def, variance_congr hnum_ae, variance_unif02_eq_sub_sq hmem_num]
    have hmean_num :
        ∫ x, (if x ≤ 1 then 2 / 3 - x + (1 / 2) * x ^ 2 else 0) ∂unif02 = 1 / 6 := by
      rw [integral_unif02_ite_le_one (by fun_prop)]
      have hpoly : (fun x : ℝ ↦ 2 / 3 - x + (1 / 2) * x ^ 2) =
          fun x ↦ 2 / 3 + (-1) * x + (1 / 2) * x ^ 2 := by
        funext x; ring
      rw [hpoly, intervalIntegral_quad_zero_one]
      norm_num
    have hsq_num :
        ∫ x, (if x ≤ 1 then 2 / 3 - x + (1 / 2) * x ^ 2 else 0) ^ 2 ∂unif02 = 1 / 15 := by
      rw [integral_unif02_ite_le_one_sq (by fun_prop)]
      have hpoly : (fun x : ℝ ↦ (2 / 3 - x + (1 / 2) * x ^ 2) ^ 2) =
          fun x ↦ 4 / 9 + (-4 / 3) * x + (5 / 3) * x ^ 2 + (-1) * x ^ 3 + (1 / 4) * x ^ 4 := by
        funext x; ring
      rw [hpoly, intervalIntegral_poly4_zero_one]
      norm_num
    rw [hsq_num, hmean_num]
    norm_num
  have hden_ae : (fun x : ℝ ↦ (senELScoreFn unif02 1 (senIndexRatio unif02 1) x) ^ 2) =ᵐ[unif02]
      fun x : ℝ ↦ if x ≤ 1 then ((1 - x) ^ 2 - 1 / 3) ^ 2 else 0 := by
    filter_upwards [ae_mem_Ioo_unif02] with x hx
    rw [senELScoreFn_def, senIndexRatio_unif02_one, cdf_unif02_one,
      cdf_unif02_of_mem_Icc hx.1.le hx.2.le]
    by_cases hxz : x ≤ 1 <;> simp only [hxz, ↓reduceIte] <;> ring
  have hmeas_den : Measurable (fun x : ℝ ↦ if x ≤ 1 then ((1 - x) ^ 2 - 1 / 3) ^ 2 else 0) :=
    Measurable.ite measurableSet_Iic (by fun_prop) measurable_const
  have hs4 : senELDenomMoment unif02 1 = 2 / 45 := by
    rw [senELDenomMoment_def, integral_congr_ae hden_ae,
      integral_unif02_ite_le_one (by fun_prop)]
    have hpoly : (fun x : ℝ ↦ ((1 - x) ^ 2 - 1 / 3) ^ 2) =
        fun x ↦ 4 / 9 + (-8 / 3) * x + (16 / 3) * x ^ 2 + (-4) * x ^ 3 + 1 * x ^ 4 := by
      funext x; ring
    rw [hpoly, intervalIntegral_poly4_zero_one]
    norm_num
  refine ⟨hs3, hs4, ?_⟩
  rw [hs3, hs4]
  norm_num

/-- **Erratum 3 (`arXiv:2603.17327v1`, Theorem 6, lines 448--454 vs. Appendix line 1612)**:
the main-text projection formula in Theorem 6 uses $F(X)$ instead of $F(z)$ and adds an extra
$F(X) - X/z$ inside $I(X \le z)$. -/
noncomputable def paperSSTMainTextProj (μ : Measure ℝ) (z x : ℝ) : ℝ :=
  if x ≤ z then
    1 - x / z + cdf μ x - (1 / z) * (x + ∫ y in Set.Ioc 0 x, y ∂μ)
  else
    cdf μ x - (1 / z) * ∫ y in Set.Ioc 0 x, y ∂μ

/-- **Counterexample to Theorem 6 (main-text variance formula, lines 448--454)**:
on $\mathrm{Uniform}(0, 2)$ with $z = 1$, $4\,\mathrm{Var}(g_{2,\mathrm{main}}(X)) = 47/90$,
whereas the true asymptotic variance (and the paper's own Appendix line 1612) is $37/180$. -/
theorem counterexample_theorem6_mainText_asympVar :
    4 * Var[paperSSTMainTextProj unif02 1; unif02] = 47 / 90 ∧
      sstAsympVar unif02 1 = 37 / 180 ∧
      4 * Var[paperSSTMainTextProj unif02 1; unif02] ≠ sstAsympVar unif02 1 := by
  have htrue_ae : sstProj1 unif02 1 =ᵐ[unif02]
      fun x : ℝ ↦ if x ≤ 1 then 1 - x + x ^ 2 / 4 else 1 / 4 := by
    filter_upwards [ae_mem_Ioo_unif02] with x hx
    rw [sstProj1_def]
    split_ifs with hxz
    · rw [cdf_unif02_of_mem_Icc hx.1.le hx.2.le,
        setIntegral_unif02_Ioc hx.1.le hx.2.le _,
        intervalIntegral_id_zero_right]
      ring
    · rw [cdf_unif02_one,
        setIntegral_unif02_Ioc zero_le_one one_le_two _,
        intervalIntegral_id_zero_right]
      norm_num
  have hmain_ae : paperSSTMainTextProj unif02 1 =ᵐ[unif02]
      fun x : ℝ ↦ if x ≤ 1 then 1 - (3 / 2) * x - x ^ 2 / 4 else x / 2 - x ^ 2 / 4 := by
    filter_upwards [ae_mem_Ioo_unif02] with x hx
    unfold paperSSTMainTextProj
    rw [cdf_unif02_of_mem_Icc hx.1.le hx.2.le,
      setIntegral_unif02_Ioc hx.1.le hx.2.le _,
      intervalIntegral_id_zero_right]
    by_cases hxz : x ≤ 1 <;> simp only [hxz, ↓reduceIte] <;> ring
  have hmeas_true : Measurable (fun x : ℝ ↦ if x ≤ 1 then 1 - x + x ^ 2 / 4 else 1 / 4) :=
    Measurable.ite measurableSet_Iic (by fun_prop) measurable_const
  have hmem_true : MemLp (fun x : ℝ ↦ if x ≤ 1 then 1 - x + x ^ 2 / 4 else 1 / 4) 2 unif02 :=
    memLp_of_bounded (a := -4) (b := 4)
      (by
        filter_upwards [ae_mem_Ioo_unif02] with x hx
        split_ifs <;> constructor <;> nlinarith [hx.1, hx.2])
      hmeas_true.aestronglyMeasurable 2
  have hmeas_main : Measurable (fun x : ℝ ↦
      if x ≤ 1 then 1 - (3 / 2) * x - x ^ 2 / 4 else x / 2 - x ^ 2 / 4) :=
    Measurable.ite measurableSet_Iic (by fun_prop) (by fun_prop)
  have hmem_main : MemLp (fun x : ℝ ↦
      if x ≤ 1 then 1 - (3 / 2) * x - x ^ 2 / 4 else x / 2 - x ^ 2 / 4) 2 unif02 :=
    memLp_of_bounded (a := -4) (b := 4)
      (by
        filter_upwards [ae_mem_Ioo_unif02] with x hx
        split_ifs <;> constructor <;> nlinarith [hx.1, hx.2])
      hmeas_main.aestronglyMeasurable 2
  have hsst_var : sstAsympVar unif02 1 = 37 / 180 := by
    rw [sstAsympVar_def, variance_congr htrue_ae, variance_unif02_eq_sub_sq hmem_true]
    have hmean_true : ∫ x, (if x ≤ 1 then 1 - x + x ^ 2 / 4 else 1 / 4) ∂unif02 = 5 / 12 := by
      rw [integral_unif02_eq_half_interval]
      have hints := intervalIntegrable_ite_le_one
        (by fun_prop : Continuous fun x : ℝ ↦ 1 - x + x ^ 2 / 4)
        (continuous_const : Continuous fun _ : ℝ ↦ (1 / 4 : ℝ))
      rw [← intervalIntegral.integral_add_adjacent_intervals hints.1 hints.2]
      have hi1 : ∫ x in (0 : ℝ)..1, (if x ≤ 1 then 1 - x + x ^ 2 / 4 else 1 / 4) =
          ∫ x in (0 : ℝ)..1, (1 + (-1) * x + (1 / 4) * x ^ 2) := by
        refine intervalIntegral.integral_congr fun x hx ↦ ?_
        rw [Set.uIcc_of_le zero_le_one] at hx
        rw [ite_eq_left hx.2]; ring
      have hi2 : ∫ x in (1 : ℝ)..2, (if x ≤ 1 then 1 - x + x ^ 2 / 4 else 1 / 4) =
          ∫ _ in (1 : ℝ)..2, (1 / 4 : ℝ) := by
        rw [intervalIntegral.integral_of_le one_le_two, intervalIntegral.integral_of_le one_le_two]
        exact setIntegral_congr_fun measurableSet_Ioc
          fun x hx ↦ ite_eq_right (not_le.mpr hx.1)
      rw [hi1, hi2, intervalIntegral_quad_zero_one, intervalIntegral.integral_const]
      norm_num
    have hsq_true : ∫ x, (if x ≤ 1 then 1 - x + x ^ 2 / 4 else 1 / 4) ^ 2 ∂unif02 = 9 / 40 := by
      rw [integral_unif02_eq_half_interval]
      have hfun : (fun x : ℝ ↦ (if x ≤ 1 then 1 - x + x ^ 2 / 4 else 1 / 4) ^ 2) =
          fun x ↦ if x ≤ 1 then (1 - x + x ^ 2 / 4) ^ 2 else (1 / 4 : ℝ) ^ 2 := by
        funext x; split_ifs <;> norm_num
      rw [hfun]
      have hints := intervalIntegrable_ite_le_one
        (by fun_prop : Continuous fun x : ℝ ↦ (1 - x + x ^ 2 / 4) ^ 2)
        (continuous_const : Continuous fun _ : ℝ ↦ (1 / 4 : ℝ) ^ 2)
      rw [← intervalIntegral.integral_add_adjacent_intervals hints.1 hints.2]
      have hi1 : ∫ x in (0 : ℝ)..1, (if x ≤ 1 then (1 - x + x ^ 2 / 4) ^ 2 else (1 / 4 : ℝ) ^ 2) =
          ∫ x in (0 : ℝ)..1,
            (1 + (-2) * x + (3 / 2) * x ^ 2 + (-1 / 2) * x ^ 3 + (1 / 16) * x ^ 4) := by
        refine intervalIntegral.integral_congr fun x hx ↦ ?_
        rw [Set.uIcc_of_le zero_le_one] at hx
        rw [ite_eq_left hx.2]; ring
      have hi2 : ∫ x in (1 : ℝ)..2, (if x ≤ 1 then (1 - x + x ^ 2 / 4) ^ 2 else (1 / 4 : ℝ) ^ 2) =
          ∫ _ in (1 : ℝ)..2, (1 / 16 : ℝ) := by
        rw [intervalIntegral.integral_of_le one_le_two, intervalIntegral.integral_of_le one_le_two]
        refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
        rw [ite_eq_right (not_le.mpr hx.1)]; norm_num
      rw [hi1, hi2, intervalIntegral_poly4_zero_one, intervalIntegral.integral_const]
      norm_num
    rw [hsq_true, hmean_true]
    norm_num
  have hmain_var : 4 * Var[paperSSTMainTextProj unif02 1; unif02] = 47 / 90 := by
    rw [variance_congr hmain_ae, variance_unif02_eq_sub_sq hmem_main]
    have hmean_main :
        ∫ x, (if x ≤ 1 then 1 - (3 / 2) * x - x ^ 2 / 4 else x / 2 - x ^ 2 / 4) ∂unif02 =
          1 / 6 := by
      rw [integral_unif02_eq_half_interval]
      have hints := intervalIntegrable_ite_le_one
        (by fun_prop : Continuous fun x : ℝ ↦ 1 - (3 / 2) * x - x ^ 2 / 4)
        (by fun_prop : Continuous fun x : ℝ ↦ x / 2 - x ^ 2 / 4)
      rw [← intervalIntegral.integral_add_adjacent_intervals hints.1 hints.2]
      have hi1 : ∫ x in (0 : ℝ)..1,
          (if x ≤ 1 then 1 - (3 / 2) * x - x ^ 2 / 4 else x / 2 - x ^ 2 / 4) =
          ∫ x in (0 : ℝ)..1, (1 + (-3 / 2) * x + (-1 / 4) * x ^ 2) := by
        refine intervalIntegral.integral_congr fun x hx ↦ ?_
        rw [Set.uIcc_of_le zero_le_one] at hx
        rw [ite_eq_left hx.2]; ring
      have hi2 : ∫ x in (1 : ℝ)..2,
          (if x ≤ 1 then 1 - (3 / 2) * x - x ^ 2 / 4 else x / 2 - x ^ 2 / 4) =
          ∫ x in (1 : ℝ)..2, (0 + (1 / 2) * x + (-1 / 4) * x ^ 2 + 0 * x ^ 3 + 0 * x ^ 4) := by
        rw [intervalIntegral.integral_of_le one_le_two, intervalIntegral.integral_of_le one_le_two]
        refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
        rw [ite_eq_right (not_le.mpr hx.1)]; ring
      rw [hi1, hi2, intervalIntegral_quad_zero_one, intervalIntegral_poly4_one_two]
      norm_num
    have hsq_main :
        ∫ x, (if x ≤ 1 then 1 - (3 / 2) * x - x ^ 2 / 4 else x / 2 - x ^ 2 / 4) ^ 2 ∂unif02 =
          19 / 120 := by
      rw [integral_unif02_eq_half_interval]
      have hfun :
          (fun x : ℝ ↦ (if x ≤ 1 then 1 - (3 / 2) * x - x ^ 2 / 4 else x / 2 - x ^ 2 / 4) ^ 2) =
            fun x ↦ if x ≤ 1 then (1 - (3 / 2) * x - x ^ 2 / 4) ^ 2
              else (x / 2 - x ^ 2 / 4) ^ 2 := by
        funext x; split_ifs <;> norm_num
      rw [hfun]
      have hints := intervalIntegrable_ite_le_one
        (by fun_prop : Continuous fun x : ℝ ↦ (1 - (3 / 2) * x - x ^ 2 / 4) ^ 2)
        (by fun_prop : Continuous fun x : ℝ ↦ (x / 2 - x ^ 2 / 4) ^ 2)
      rw [← intervalIntegral.integral_add_adjacent_intervals hints.1 hints.2]
      have hi1 : ∫ x in (0 : ℝ)..1,
          (if x ≤ 1 then (1 - (3 / 2) * x - x ^ 2 / 4) ^ 2 else (x / 2 - x ^ 2 / 4) ^ 2) =
          ∫ x in (0 : ℝ)..1,
            (1 + (-3) * x + (7 / 4) * x ^ 2 + (3 / 4) * x ^ 3 + (1 / 16) * x ^ 4) := by
        refine intervalIntegral.integral_congr fun x hx ↦ ?_
        rw [Set.uIcc_of_le zero_le_one] at hx
        rw [ite_eq_left hx.2]; ring
      have hi2 : ∫ x in (1 : ℝ)..2,
          (if x ≤ 1 then (1 - (3 / 2) * x - x ^ 2 / 4) ^ 2 else (x / 2 - x ^ 2 / 4) ^ 2) =
          ∫ x in (1 : ℝ)..2,
            (0 + 0 * x + (1 / 4) * x ^ 2 + (-1 / 4) * x ^ 3 + (1 / 16) * x ^ 4) := by
        rw [intervalIntegral.integral_of_le one_le_two, intervalIntegral.integral_of_le one_le_two]
        refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
        rw [ite_eq_right (not_le.mpr hx.1)]; ring
      rw [hi1, hi2, intervalIntegral_poly4_zero_one, intervalIntegral_poly4_one_two]
      norm_num
    rw [hsq_main, hmean_main]
    norm_num
  refine ⟨hmain_var, hsst_var, ?_⟩
  rw [hmain_var, hsst_var]
  norm_num

/-- **Erratum 4 (`arXiv:2603.17327v1`, Theorem 7, `\label{thm_sstel}`, lines 483--497)**:
the paper defines $M(X_i, S_h) = 2(z - X_i)(1 - F(X_i)) - z S_h$ without
$\mathbf{1}_{X_i \le z}$. -/
noncomputable def paperSSTScoreFn (μ : Measure ℝ) (z Sh x : ℝ) : ℝ :=
  2 * (z - x) * (1 - cdf μ x) - z * Sh

/-- **Counterexample to Theorem 7 (`\label{thm_sstel}`)**:
1. Without $\mathbf{1}_{X_i \le z}$, $\mathbb{E}[M(X, S_h)] = -1/12 \neq 0$ on
   $\mathrm{Uniform}(0, 2)$ ($z = 1$).
2. Even after restoring $\mathbf{1}_{X_i \le z}$,
   $\sigma_{3,\mathrm{SST}}^2 = z^2 \cdot 4\sigma_2^2 = 37/180$
   while $\sigma_{4,\mathrm{SST}}^2 = 247/720$, so $-2\log \widetilde{EL}(S_h)$ converges
   to $(148/247)\chi^2_1 \neq \chi^2_1$. -/
theorem counterexample_theorem7_sstel :
    (∫ x, paperSSTScoreFn unif02 1 (sstIndex unif02 1) x ∂unif02) = -(1 / 12) ∧
      (∫ x, paperSSTScoreFn unif02 1 (sstIndex unif02 1) x ∂unif02) ≠ 0 ∧
      sstELNumVar unif02 1 = 37 / 180 ∧
      sstELDenomMoment unif02 1 = 247 / 720 ∧
      sstELNumVar unif02 1 / sstELDenomMoment unif02 1 ≠ 1 := by
  have hM_ae : paperSSTScoreFn unif02 1 (sstIndex unif02 1) =ᵐ[unif02]
      fun x : ℝ ↦ 2 * (1 - x) * (1 - x / 2) - 5 / 12 := by
    filter_upwards [ae_mem_Ioo_unif02] with x hx
    unfold paperSSTScoreFn
    rw [sstIndex_unif02_one, cdf_unif02_of_mem_Icc hx.1.le hx.2.le]
    ring
  have hM_mean : (∫ x, paperSSTScoreFn unif02 1 (sstIndex unif02 1) x ∂unif02) = -(1 / 12) := by
    rw [integral_congr_ae hM_ae, integral_unif02_eq_half_interval]
    have hpoly : (fun x : ℝ ↦ 2 * (1 - x) * (1 - x / 2) - 5 / 12) =
        fun x : ℝ ↦ 19 / 12 + (-3) * x + 1 * x ^ 2 + 0 * x ^ 3 + 0 * x ^ 4 := by
      funext x; ring
    rw [hpoly, intervalIntegral_poly4_zero_two]
    norm_num
  have hs3 : sstELNumVar unif02 1 = 37 / 180 := by
    rw [sstELNumVar_def, counterexample_theorem6_mainText_asympVar.2.1]
    norm_num
  have hden_ae : (fun x : ℝ ↦ (sstELScoreFn unif02 1 (sstIndex unif02 1) x) ^ 2) =ᵐ[unif02]
      fun x : ℝ ↦ if x ≤ 1 then (19 / 12 - 3 * x + x ^ 2) ^ 2 else (5 / 12 : ℝ) ^ 2 := by
    filter_upwards [ae_mem_Ioo_unif02] with x hx
    rw [sstELScoreFn_def, sstIndex_unif02_one, cdf_unif02_of_mem_Icc hx.1.le hx.2.le]
    by_cases hxz : x ≤ 1 <;> simp only [hxz, ↓reduceIte] <;> ring
  have hs4 : sstELDenomMoment unif02 1 = 247 / 720 := by
    rw [sstELDenomMoment_def, integral_congr_ae hden_ae, integral_unif02_eq_half_interval]
    have hints := intervalIntegrable_ite_le_one
      (by fun_prop : Continuous fun x : ℝ ↦ (19 / 12 - 3 * x + x ^ 2) ^ 2)
      (continuous_const : Continuous fun _ : ℝ ↦ (5 / 12 : ℝ) ^ 2)
    rw [← intervalIntegral.integral_add_adjacent_intervals hints.1 hints.2]
    have hi1 : ∫ x in (0 : ℝ)..1,
        (if x ≤ 1 then (19 / 12 - 3 * x + x ^ 2) ^ 2 else (5 / 12 : ℝ) ^ 2) =
        ∫ x in (0 : ℝ)..1,
          (361 / 144 + (-19 / 2) * x + (73 / 6) * x ^ 2 + (-6) * x ^ 3 + 1 * x ^ 4) := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at hx
      rw [ite_eq_left hx.2]; ring
    have hi2 : ∫ x in (1 : ℝ)..2,
        (if x ≤ 1 then (19 / 12 - 3 * x + x ^ 2) ^ 2 else (5 / 12 : ℝ) ^ 2) =
        ∫ _ in (1 : ℝ)..2, (25 / 144 : ℝ) := by
      rw [intervalIntegral.integral_of_le one_le_two, intervalIntegral.integral_of_le one_le_two]
      refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
      rw [ite_eq_right (not_le.mpr hx.1)]; norm_num
    rw [hi1, hi2, intervalIntegral_poly4_zero_one, intervalIntegral.integral_const]
    norm_num
  refine ⟨hM_mean, ?_, hs3, hs4, ?_⟩
  · rw [hM_mean]; norm_num
  · rw [hs3, hs4]; norm_num

/-- **Joint intended-domain non-vacuity**: $\mathrm{Uniform}(0, 2)$ at $z = 1$ simultaneously
satisfies every hypothesis of Theorems 1--8 (atomless probability measure supported on
$(0, \infty)$, $0 < F(z) < 1$, finite second moment, and strictly positive asymptotic
variances). -/
theorem joint_nonvacuity_unif02_one :
    IsProbabilityMeasure unif02 ∧
      NullSingletonClass unif02 ∧
      unif02 (Set.Iic 0) = 0 ∧
      0 < (1 : ℝ) ∧
      0 < cdf unif02 1 ∧
      cdf unif02 1 < 1 ∧
      MemLp id 2 unif02 ∧
      0 < senAsympVar unif02 1 ∧
      0 < senELNumVar unif02 1 ∧
      0 < senELDenomMoment unif02 1 ∧
      0 < sstAsympVar unif02 1 ∧
      0 < sstELNumVar unif02 1 ∧
      0 < sstELDenomMoment unif02 1 := by
  refine ⟨inferInstance, inferInstance, unif02_Iic_zero, zero_lt_one, ?_, ?_, memLp_id_unif02_two,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [cdf_unif02_one]; norm_num
  · rw [cdf_unif02_one]; norm_num
  · rw [senAsympVar_unif02_one]; norm_num
  · rw [counterexample_theorem4_wilks_scale.1]; norm_num
  · rw [counterexample_theorem4_wilks_scale.2.1]; norm_num
  · rw [counterexample_theorem6_mainText_asympVar.2.1]; norm_num
  · rw [counterexample_theorem7_sstel.2.2.1]; norm_num
  · rw [counterexample_theorem7_sstel.2.2.2.1]; norm_num

end Counterexamples

end Papers.arxiv_2603_17327
