module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Songyan Luo, Yunxin Zhang, "Minkowski-Type
   Wasserstein Metrics and Barycenters for Location-Scale Mixtures with Application to Domain
   Adaptation", arXiv:2606.26482v1, https://arxiv.org/abs/2606.26482. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_26482.GaussianWeightedTransport
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.KummerAsymptotics
public import PaperLib.MeasureTheory.OptimalTransport.MixtureWasserstein.MatkowskiMinkowski.Generators
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Kummer
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Closed-Form Weighted Gaussian Transport Formulas

This module formalizes Remarks 5.7 and 5.8 from Section 5.2 of Luo and Zhang (*Minkowski-Type
Wasserstein Metrics and Barycenters for Location-Scale Mixtures with Application to Domain
Adaptation*, `arXiv:2606.26482v1`) under standard Lean axioms inside
`namespace Papers.«arxiv-2606.26482»`.

## Main declarations

- **Remark 5.7 (Kummer ${}_1F_1$ formula for $\varphi_p(x) = x^p$)** (`ex_article_my.tex`,
  lines 1091–1099):
  `Papers.«arxiv-2606.26482».integral_abs_rpow_gaussianReal_eq_kummerM`,
  `Papers.«arxiv-2606.26482».weightedPhiWasserstein_gaussian_rpow_eq`.
- **Remark 5.8 (Piecewise quadratic-linear generator $\varphi_{2,x_0}$ and $\mathrm{erf}$
  formula)** (`ex_article_my.tex`, lines 1100–1130):
  `Papers.«arxiv-2606.26482».isMatkowskiMinkowski_piecewiseQuadLinear'`,
  `Papers.«arxiv-2606.26482».piecewiseQuadLinear_eq_integral_exp_inv`,
  `Papers.«arxiv-2606.26482».integral_piecewiseQuadLinear_gaussianReal_eq_erf`,
  `Papers.«arxiv-2606.26482».weightedPhiWasserstein_gaussian_piecewiseQuadLinear_eq`.

## Source correspondence

- `ex_article_my.tex` (`arXiv:2606.26482v1`), Section 5.2
  (Remarks 5.7 and 5.8, lines 1091–1130).
-/

public section

namespace Papers.arxiv_2606_26482

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal BigOperators Matrix MatrixOrder Pointwise Ring

/-! ### 1. Remark 5.7: Kummer ${}_1F_1$ Formula for $\varphi_p(x) = x^p$ -/

section Remark57

private lemma Gamma_add_nat_eq_mul_ascPochhammer {a : ℝ} (ha : 0 < a) (k : ℕ) :
    Real.Gamma (a + k) = Real.Gamma a * (ascPochhammer ℝ k).eval a := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpos : a + (k : ℝ) ≠ 0 := by positivity
    rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one hpos, ih, ascPochhammer_succ_eval]
    ring

private lemma ascPochhammer_half_mul_factorial (k : ℕ) :
    (ascPochhammer ℝ k).eval (1 / 2 : ℝ) * (Nat.factorial k : ℝ) =
      (Nat.factorial (2 * k) : ℝ) / (4 : ℝ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    have h1 : (ascPochhammer ℝ k).eval (1 / 2) * (1 / 2 + (k : ℝ)) *
        (((k : ℝ) + 1) * (Nat.factorial k : ℝ)) =
        ((ascPochhammer ℝ k).eval (1 / 2) * (Nat.factorial k : ℝ)) *
          ((1 / 2 + (k : ℝ)) * ((k : ℝ) + 1)) := by ring
    rw [h1, ih]
    have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
    rw [h2, Nat.factorial_succ, Nat.factorial_succ, pow_succ]
    push_cast
    ring

private lemma integral_rpow_mul_exp_neg_sq_Ioi {q : ℝ} (hq : -1 < q) :
    ∫ t in Ioi (0 : ℝ), t ^ q * Real.exp (-t ^ 2) = (1 / 2 : ℝ) * Real.Gamma ((q + 1) / 2) := by
  have ha : 0 < (q + 1) / 2 := by linarith
  have hGamma : Real.Gamma ((q + 1) / 2) =
      ∫ x in Ioi (0 : ℝ), Real.exp (-x) * x ^ ((q + 1) / 2 - 1) :=
    Real.Gamma_eq_integral ha
  have hsub :
      ∫ x in Ioi (0 : ℝ), Real.exp (-x) * x ^ ((q + 1) / 2 - 1) =
        ∫ t in Ioi (0 : ℝ), (2 * t) * (Real.exp (-t ^ 2) * (t ^ 2) ^ ((q + 1) / 2 - 1)) := by
    have himg : (fun t : ℝ ↦ t ^ 2) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
      ext y; simp only [mem_image, mem_Ioi]
      constructor
      · rintro ⟨t, ht, rfl⟩; positivity
      · intro hy; exact ⟨√y, Real.sqrt_pos.mpr hy, Real.sq_sqrt hy.le⟩
    have hinj : InjOn (fun t : ℝ ↦ t ^ 2) (Ioi (0 : ℝ)) := by
      intro x hx y hy hxy
      have h1 : x ^ 2 = y ^ 2 := hxy
      nlinarith [mem_Ioi.mp hx, mem_Ioi.mp hy]
    have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun u : ℝ ↦ u ^ 2) (2 * t) (Ioi 0) t :=
      fun t _ ↦ (hasDerivAt_pow 2 t).hasDerivWithinAt.congr_deriv (by ring)
    have hnn : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ 2 * t := fun t ht ↦ by linarith [mem_Ioi.mp ht]
    have h1 := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      (measurableSet_Ioi (a := (0 : ℝ))) hderiv hinj
      (fun x : ℝ ↦ Real.exp (-x) * x ^ ((q + 1) / 2 - 1))
    rw [himg] at h1
    rw [h1]
    refine MeasureTheory.setIntegral_congr_fun (measurableSet_Ioi (a := (0 : ℝ))) fun t ht ↦ ?_
    rw [abs_of_nonneg (hnn t ht), smul_eq_mul]
  rw [hGamma, hsub, ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have ht_pos : 0 < t := mem_Ioi.mp ht
  have hpow : (t ^ 2) ^ ((q + 1) / 2 - 1) = t ^ (q - 1) := by
    rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht_pos.le]
    congr 1; ring
  have hmul : t * t ^ (q - 1) = t ^ q := by
    conv_lhs => arg 1; rw [← Real.rpow_one t]
    rw [← Real.rpow_add ht_pos]
    congr 1; ring
  rw [hpow]
  calc
    t ^ q * Real.exp (-t ^ 2) = t * t ^ (q - 1) * Real.exp (-t ^ 2) := by rw [hmul]
    _ = 1 / 2 * (2 * t * (Real.exp (-t ^ 2) * t ^ (q - 1))) := by ring

private lemma integrableOn_rpow_mul_exp_neg_sq_Ioi {q : ℝ} (hq : -1 < q) :
    IntegrableOn (fun t : ℝ ↦ t ^ q * Real.exp (-t ^ 2)) (Ioi 0) volume := by
  have ha : 0 < (q + 1) / 2 := by linarith
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ q * Real.exp (-t ^ 2)) (Ioi 0) :=
    (continuousOn_id.rpow_const fun _ ht ↦ Or.inl (ne_of_gt (mem_Ioi.mp ht))).mul
      (continuous_exp.comp (continuous_neg.comp (continuous_pow 2))).continuousOn
  have haesm : AEStronglyMeasurable (fun t : ℝ ↦ t ^ q * Real.exp (-t ^ 2))
      (volume.restrict (Ioi 0)) := hcont.aestronglyMeasurable measurableSet_Ioi
  have hIoc : IntegrableOn (fun t : ℝ ↦ t ^ q * Real.exp (-t ^ 2)) (Ioc 0 1) volume := by
    have hpow_int : IntegrableOn (fun t : ℝ ↦ t ^ q) (Ioc 0 1) volume :=
      (intervalIntegral.intervalIntegrable_rpow' hq).1
    refine hpow_int.mono' (haesm.mono_measure (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl))
      ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ ?_)
    have ht_pos : 0 < t := ht.1
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht_pos.le _) (Real.exp_pos _).le)]
    exact mul_le_of_le_one_right (Real.rpow_nonneg ht_pos.le _)
      (Real.exp_le_one_iff.mpr (by nlinarith))
  have hIoi1 : IntegrableOn (fun t : ℝ ↦ t ^ q * Real.exp (-t ^ 2)) (Ioi 1) volume := by
    let N : ℕ := Nat.ceil (max q 0)
    have hqN : q ≤ N := le_trans (le_max_left q 0) (Nat.le_ceil _)
    have hexp : IntegrableOn (fun t : ℝ ↦ t ^ N * Real.exp (-t)) (Ioi 1) volume := by
      have hG : IntegrableOn (fun t : ℝ ↦ Real.exp (-t) * t ^ ((N + 1 : ℝ) - 1)) (Ioi 0) volume :=
        Real.GammaIntegral_convergent (by positivity)
      refine (hG.mono_set (Ioi_subset_Ioi zero_le_one)).congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
      dsimp only
      rw [add_sub_cancel_right, Real.rpow_natCast, mul_comm]
    refine hexp.mono'
      (haesm.mono_measure (Measure.restrict_mono (Ioi_subset_Ioi zero_le_one) le_rfl))
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ ?_)
    have ht1 : 1 < t := mem_Ioi.mp ht
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.exp_pos _).le)]
    refine mul_le_mul ?_ (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_pos _).le (by positivity)
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le ht1.le hqN
  have hunion : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hunion]
  exact hIoc.union hIoi1

private lemma hasSum_exp_add_exp_neg (y : ℝ) :
    HasSum (fun k : ℕ ↦ 2 * (y ^ (2 * k) / (Nat.factorial (2 * k) : ℝ)))
      (Real.exp y + Real.exp (-y)) := by
  have h1 : HasSum (fun n : ℕ ↦ y ^ n / (Nat.factorial n : ℝ)) (Real.exp y) := by
    simpa only [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (x := y)
  have h2 : HasSum (fun n : ℕ ↦ (-y) ^ n / (Nat.factorial n : ℝ)) (Real.exp (-y)) := by
    simpa only [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (x := -y)
  have hadd := h1.add h2
  have hterm : ∀ n : ℕ,
      (y ^ n / (Nat.factorial n : ℝ) + (-y) ^ n / (Nat.factorial n : ℝ)) =
        if Even n then 2 * (y ^ n / (Nat.factorial n : ℝ)) else 0 := fun n ↦ by
    by_cases hn : Even n
    · simp only [hn, ↓reduceIte, hn.neg_pow]; ring
    · have hodd : Odd n := Nat.not_even_iff_odd.mp hn
      simp only [hn, ↓reduceIte, hodd.neg_pow]; ring
  simp_rw [hterm] at hadd
  have hinj : Function.Injective (fun k : ℕ ↦ 2 * k) := fun a b h ↦ by
    dsimp only at h; omega
  have hsupp : ∀ n : ℕ, n ∉ Set.range (fun k : ℕ ↦ 2 * k) →
      (if Even n then 2 * (y ^ n / (Nat.factorial n : ℝ)) else 0) = 0 := fun n hn ↦ by
    have hnot : ¬ Even n := by
      rintro ⟨k, rfl⟩
      exact hn ⟨k, by dsimp only; omega⟩
    simp [hnot]
  have hcomp := (Function.Injective.hasSum_iff hinj hsupp).mpr hadd
  simpa only [Function.comp_def, even_two, Even.mul_right, ↓reduceIte] using hcomp

private lemma hasSum_kummerM_real (a : ℝ) {b : ℝ} (hb : ∀ n : ℕ, b + n ≠ 0) (x : ℝ) :
    HasSum (fun n : ℕ ↦
      (ascPochhammer ℝ n).eval a / ((ascPochhammer ℝ n).eval b * (Nat.factorial n : ℝ)) * x ^ n)
      (Real.kummerM a b x) := by
  have hbc : ∀ n : ℕ, (b : ℂ) + (n : ℂ) ≠ 0 := fun n ↦ by
    exact_mod_cast hb n
  have hc := Complex.hasSum_kummerM (a : ℂ) hbc (x : ℂ)
  have hre := Complex.reCLM.hasSum hc
  rw [show Complex.reCLM (Complex.kummerM (a : ℂ) (b : ℂ) (x : ℂ)) = Real.kummerM a b x from
    (Real.kummerM_def a b x).symm] at hre
  refine hre.congr_fun fun n ↦ ?_
  have hpoch : ∀ r : ℝ,
      (((ascPochhammer ℝ n).eval r : ℝ) : ℂ) = (ascPochhammer ℂ n).eval (r : ℂ) := by
    intro r
    induction n with
    | zero => simp
    | succ m ih =>
      simp only [ascPochhammer_succ_eval, Complex.ofReal_mul, Complex.ofReal_add,
        Complex.ofReal_natCast, ih]
  symm
  change (((ascPochhammer ℂ n).eval (a : ℂ) /
    ((ascPochhammer ℂ n).eval (b : ℂ) * (Nat.factorial n : ℂ)) * (x : ℂ) ^ n).re) = _
  rw [← hpoch a, ← hpoch b]
  norm_cast

/-- **Remark 5.7 (1D absolute Gaussian $p$-th moment via Kummer's ${}_1F_1$)**
(`ex_article_my.tex`, lines 1091–1099). For every $p \ge 0$, $s > 0$, and $m \in \mathbb{R}$,
$$\int_{\mathbb{R}} |z|^p \, \mathrm{d}\mathcal{N}(m, s^2)(z)
  = \frac{2^{p/2} \Gamma\!\bigl(\tfrac{p+1}{2}\bigr)}{\sqrt{\pi}} \, s^p \,
    {}_1F_1\!\left(-\frac{p}{2}; \frac{1}{2}; -\frac{m^2}{2 s^2}\right).$$ -/
theorem integral_abs_rpow_gaussianReal_eq_kummerM {p s : ℝ} (hp : 0 ≤ p) (hs : 0 < s) (m : ℝ) :
    ∫ z : ℝ, |z| ^ p ∂gaussianReal m ⟨s ^ 2, sq_nonneg s⟩ =
      (2 ^ (p / 2) * Real.Gamma ((p + 1) / 2) / √π) * s ^ p *
        Real.kummerM (-(p / 2)) (1 / 2) (-(m ^ 2) / (2 * s ^ 2)) := by
  let v : ℝ≥0 := ⟨s ^ 2, sq_nonneg s⟩
  have hv_ne : v ≠ 0 := by
    intro h
    have : s ^ 2 = 0 := congrArg NNReal.toReal h
    nlinarith
  let α : ℝ := m / (√2 * s)
  let u : ℝ := m ^ 2 / (2 * s ^ 2)
  have hu_nn : 0 ≤ u := by positivity
  have hα_sq : α ^ 2 = u := by
    dsimp only [α, u]
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hb_ne : ∀ n : ℕ, (1 / 2 : ℝ) + n ≠ 0 := fun n ↦ by positivity
  have hkummer_tr :
      Real.kummerM (-(p / 2)) (1 / 2) (-(m ^ 2) / (2 * s ^ 2)) =
        Real.exp (-u) * Real.kummerM ((p + 1) / 2) (1 / 2) u := by
    have hneg : -(m ^ 2) / (2 * s ^ 2) = -u := by dsimp only [u]; ring
    rw [hneg, Real.kummerM_kummer_transform (-(p / 2)) hb_ne (-u)]
    congr 2 <;> ring
  have hseries : HasSum (fun k : ℕ ↦
      Real.Gamma ((p + 1) / 2) *
        ((ascPochhammer ℝ k).eval ((p + 1) / 2) /
          ((ascPochhammer ℝ k).eval (1 / 2) * (Nat.factorial k : ℝ)) * u ^ k))
      (Real.Gamma ((p + 1) / 2) * Real.kummerM ((p + 1) / 2) (1 / 2) u) :=
    (hasSum_kummerM_real ((p + 1) / 2) hb_ne u).mul_left (Real.Gamma ((p + 1) / 2))
  have hpoch_nn : ∀ (r : ℝ), 0 ≤ r → ∀ k : ℕ, 0 ≤ (ascPochhammer ℝ k).eval r := by
    intro r hr k
    induction k with
    | zero => simp
    | succ k ih => rw [ascPochhammer_succ_eval]; positivity
  have hterm_nn : ∀ k : ℕ,
      0 ≤ Real.Gamma ((p + 1) / 2) *
        ((ascPochhammer ℝ k).eval ((p + 1) / 2) /
          ((ascPochhammer ℝ k).eval (1 / 2) * (Nat.factorial k : ℝ)) * u ^ k) := fun k ↦ by
    have hG : 0 ≤ Real.Gamma ((p + 1) / 2) := (Real.Gamma_pos_of_pos (by linarith)).le
    have h1 := hpoch_nn ((p + 1) / 2) (by linarith) k
    have h2 := hpoch_nn (1 / 2) (by norm_num) k
    positivity
  have hsum_nn : 0 ≤ Real.Gamma ((p + 1) / 2) * Real.kummerM ((p + 1) / 2) (1 / 2) u :=
    hseries.nonneg hterm_nn
  let F : ℝ → ℝ :=
    fun t ↦ t ^ p * Real.exp (-t ^ 2) * (Real.exp (2 * α * t) + Real.exp (-(2 * α * t)))
  let fk : ℕ → ℝ → ℝ := fun k t ↦
    t ^ p * Real.exp (-t ^ 2) * (2 * ((2 * α * t) ^ (2 * k) / (Nat.factorial (2 * k) : ℝ)))
  have hfk_nn : ∀ k : ℕ, ∀ t ∈ Ioi (0 : ℝ), 0 ≤ fk k t := fun k t ht ↦ by
    dsimp only [fk]
    have ht_pos : 0 < t := mem_Ioi.mp ht
    have heven : 0 ≤ (2 * α * t) ^ (2 * k) := by
      rw [pow_mul]; exact pow_nonneg (sq_nonneg _) k
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg ht_pos.le _) (Real.exp_pos _).le)
      (mul_nonneg (by norm_num) (div_nonneg heven (Nat.cast_nonneg _)))
  have hfk_meas : ∀ k : ℕ, Measurable (fun t : ℝ ↦ ENNReal.ofReal (fk k t)) := fun k ↦ by
    dsimp only [fk]
    fun_prop
  have hF_lint :
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (F t) =
        ENNReal.ofReal (Real.Gamma ((p + 1) / 2) * Real.kummerM ((p + 1) / 2) (1 / 2) u) := by
    have hpt : ∀ t ∈ Ioi (0 : ℝ),
        ENNReal.ofReal (F t) = ∑' k : ℕ, ENNReal.ofReal (fk k t) := fun t ht ↦ by
      have hhs : HasSum (fun k : ℕ ↦ fk k t) (F t) :=
        (hasSum_exp_add_exp_neg (2 * α * t)).mul_left (t ^ p * Real.exp (-t ^ 2))
      rw [← hhs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun k ↦ hfk_nn k t ht) hhs.summable]
    rw [MeasureTheory.setLIntegral_congr_fun measurableSet_Ioi hpt,
      MeasureTheory.lintegral_tsum (fun k ↦ (hfk_meas k).aemeasurable)]
    have hterm_int : ∀ k : ℕ,
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (fk k t) =
          ENNReal.ofReal (Real.Gamma ((p + 1) / 2) *
            ((ascPochhammer ℝ k).eval ((p + 1) / 2) /
              ((ascPochhammer ℝ k).eval (1 / 2) * (Nat.factorial k : ℝ)) * u ^ k)) := fun k ↦ by
      have hfk_eq : ∀ t ∈ Ioi (0 : ℝ),
          fk k t = (2 * (2 * α) ^ (2 * k) / (Nat.factorial (2 * k) : ℝ)) *
            (t ^ (p + (2 * k : ℕ)) * Real.exp (-t ^ 2)) := fun t ht ↦ by
        dsimp only [fk]
        have ht_pos : 0 < t := mem_Ioi.mp ht
        rw [mul_pow, Real.rpow_add ht_pos, Real.rpow_natCast]
        ring
      have hq : -1 < p + (2 * k : ℕ) := by linarith [Nat.cast_nonneg (α := ℝ) (2 * k)]
      have hint_base : IntegrableOn
          (fun t : ℝ ↦ (2 * (2 * α) ^ (2 * k) / (Nat.factorial (2 * k) : ℝ)) *
            (t ^ (p + (2 * k : ℕ)) * Real.exp (-t ^ 2))) (Ioi 0) volume :=
        (integrableOn_rpow_mul_exp_neg_sq_Ioi hq).const_mul _
      have hint_k : IntegrableOn (fk k) (Ioi 0) volume :=
        hint_base.congr_fun (fun t ht ↦ (hfk_eq t ht).symm) measurableSet_Ioi
      rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_k
        ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ hfk_nn k t ht)]
      congr 1
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hfk_eq,
        MeasureTheory.integral_const_mul, integral_rpow_mul_exp_neg_sq_Ioi hq]
      have hadd : (p + (2 * k : ℕ) + 1) / 2 = (p + 1) / 2 + (k : ℕ) := by
        push_cast; ring
      rw [hadd, Gamma_add_nat_eq_mul_ascPochhammer (by linarith : 0 < (p + 1) / 2) k]
      have h4 : (2 * α) ^ (2 * k) = (4 : ℝ) ^ k * u ^ k := by
        rw [pow_mul, mul_pow, hα_sq, mul_pow]; norm_num
      have hfact := ascPochhammer_half_mul_factorial k
      have hfac_pos : (0 : ℝ) < (Nat.factorial (2 * k) : ℝ) := by positivity
      have hden_pos : (0 : ℝ) < (ascPochhammer ℝ k).eval (1 / 2) * (Nat.factorial k : ℝ) := by
        rw [hfact]; positivity
      rw [h4, hfact]
      field_simp [hfac_pos.ne', hden_pos.ne']
    simp_rw [hterm_int]
    rw [← ENNReal.ofReal_tsum_of_nonneg hterm_nn hseries.summable, hseries.tsum_eq]
  have hF_nn : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ F t := fun t ht ↦ by
    dsimp only [F]
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp ht).le _) (Real.exp_pos _).le)
      (add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
  have hF_aesm : AEStronglyMeasurable F (volume.restrict (Ioi 0)) := by
    have hcont : ContinuousOn F (Ioi 0) :=
      ((continuousOn_id.rpow_const fun _ ht ↦ Or.inl (ne_of_gt (mem_Ioi.mp ht))).mul
        (continuous_exp.comp (continuous_neg.comp (continuous_pow 2))).continuousOn).mul
        ((continuous_exp.comp (continuous_const.mul continuous_id)).add
          (continuous_exp.comp (continuous_neg.comp
            (continuous_const.mul continuous_id)))).continuousOn
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  have hF_int_val : ∫ t in Ioi (0 : ℝ), F t =
      Real.Gamma ((p + 1) / 2) * Real.kummerM ((p + 1) / 2) (1 / 2) u := by
    rw [MeasureTheory.integral_eq_lintegral_of_nonneg_ae
      ((ae_restrict_mem measurableSet_Ioi).mono hF_nn) hF_aesm, hF_lint,
      ENNReal.toReal_ofReal hsum_nn]
  have hF_integrable : IntegrableOn F (Ioi 0) volume := by
    refine ⟨hF_aesm, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal ((ae_restrict_mem measurableSet_Ioi).mono hF_nn), hF_lint]
    exact ENNReal.ofReal_lt_top
  -- Now relate the Gaussian integral on `ℝ` to `∫ t in Ioi 0, F t` via `z = √2 * s * t`
  rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul hv_ne]
  have hsub :
      ∫ z : ℝ, gaussianPDFReal m v z • |z| ^ p =
        (√2 * s) * ∫ t : ℝ, gaussianPDFReal m v ((√2 * s) * t) * |√2 * s * t| ^ p := by
    have hc : (0 : ℝ) < √2 * s := by positivity
    have hcomp := MeasureTheory.Measure.integral_comp_mul_left
      (fun z : ℝ ↦ gaussianPDFReal m v z * |z| ^ p) (√2 * s)
    simp only [smul_eq_mul, abs_of_pos (inv_pos.mpr hc)] at hcomp ⊢
    rw [hcomp, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
  rw [hsub]
  have hv_val : (v : ℝ) = s ^ 2 := rfl
  have hfactor : ∀ t : ℝ,
      (√2 * s) * (gaussianPDFReal m v ((√2 * s) * t) * |√2 * s * t| ^ p) =
        (2 ^ (p / 2) * s ^ p / √π * Real.exp (-u)) *
          (|t| ^ p * Real.exp (-t ^ 2) * Real.exp (2 * α * t)) := fun t ↦ by
    rw [ProbabilityTheory.gaussianPDFReal_def]
    dsimp only
    have hsqrt_den : √(2 * π * (v : ℝ)) = √2 * s * √π := by
      rw [hv_val, show (2 : ℝ) * π * s ^ 2 = (2 * s ^ 2) * π by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
        Real.sqrt_sq hs.le]
    have habs_mul : |√2 * s * t| ^ p = 2 ^ (p / 2) * s ^ p * |t| ^ p := by
      have hc_nn : 0 ≤ √2 * s := by positivity
      rw [abs_mul, abs_of_nonneg hc_nn, Real.mul_rpow hc_nn (abs_nonneg t),
        Real.mul_rpow (Real.sqrt_nonneg 2) hs.le, Real.sqrt_eq_rpow,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), one_div, inv_mul_eq_div]
    have hexp_split :
        Real.exp (-(√2 * s * t - m) ^ 2 / (2 * (v : ℝ))) =
          Real.exp (-u) * (Real.exp (-t ^ 2) * Real.exp (2 * α * t)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      rw [hv_val]
      dsimp only [u, α]
      have hsq2 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hsqrt2_ne : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
      have hexp : (√2 * s * t - m) ^ 2 = 2 * s ^ 2 * t ^ 2 - 2 * √2 * s * m * t + m ^ 2 := by
        calc
          (√2 * s * t - m) ^ 2 = (√2) ^ 2 * s ^ 2 * t ^ 2 - 2 * √2 * s * m * t + m ^ 2 := by ring
          _ = 2 * s ^ 2 * t ^ 2 - 2 * √2 * s * m * t + m ^ 2 := by rw [hsq2]
      rw [hexp]
      field_simp [hs.ne', hsqrt2_ne]
      ring_nf
      rw [hsq2]
      ring
    rw [hsqrt_den, habs_mul, hexp_split]
    have hne1 : √2 * s ≠ 0 := by positivity
    have hne2 : √π ≠ 0 := by positivity
    field_simp [hne1, hne2]
  rw [← MeasureTheory.integral_const_mul]
  simp_rw [hfactor]
  rw [MeasureTheory.integral_const_mul]
  -- Split `∫ t : ℝ` into `Iio 0` and `Ioi 0`, reflect `Iio 0`, combine into `∫ t in Ioi 0, F t`
  let g : ℝ → ℝ := fun t ↦ |t| ^ p * Real.exp (-t ^ 2) * Real.exp (2 * α * t)
  have hg_pos_int : IntegrableOn g (Ioi 0) volume := by
    refine hF_integrable.mono' ?_ ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ ?_)
    · exact ((continuous_abs.rpow_const fun _ ↦ Or.inr hp).mul
        (continuous_exp.comp (continuous_neg.comp (continuous_pow 2)))).mul
        (continuous_exp.comp (continuous_const.mul continuous_id)) |>.aestronglyMeasurable
    · dsimp only [g, F]
      have ht_pos : 0 < t := mem_Ioi.mp ht
      rw [abs_of_pos ht_pos, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.exp_pos _).le)
        (mul_nonneg (Real.rpow_nonneg ht_pos.le _) (Real.exp_pos _).le)
  have hg_neg_int : IntegrableOn g (Iio 0) volume := by
    have hcomp : IntegrableOn (fun t ↦ g (-t)) (Ioi 0) volume := by
      refine hF_integrable.mono' ?_ ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ ?_)
      · exact (((continuous_abs.comp continuous_neg).rpow_const fun _ ↦ Or.inr hp).mul
          (continuous_exp.comp (continuous_neg.comp ((continuous_pow 2).comp continuous_neg)))).mul
          (continuous_exp.comp (continuous_const.mul continuous_neg)) |>.aestronglyMeasurable
      · dsimp only [g, F]
        have ht_pos : 0 < t := mem_Ioi.mp ht
        rw [abs_neg, abs_of_pos ht_pos, neg_sq,
          show 2 * α * -t = -(2 * α * t) by ring,
          Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.exp_pos _).le)
          (mul_nonneg (Real.rpow_nonneg ht_pos.le _) (Real.exp_pos _).le)
    have hneg := hcomp.comp_neg
    have himg : -Ioi (0 : ℝ) = Iio (0 : ℝ) := by ext t; simp
    rw [himg] at hneg
    exact hneg.congr_fun (fun t _ ↦ by simp) measurableSet_Iio
  have hg_split : ∫ t : ℝ, g t = ∫ t in Ioi (0 : ℝ), F t := by
    have huniv : (Set.univ : Set ℝ) =ᵐ[volume] (Iio 0 ∪ Ioi 0 : Set ℝ) := by
      rw [MeasureTheory.ae_eq_set]; simp
    rw [← MeasureTheory.setIntegral_univ, MeasureTheory.setIntegral_congr_set huniv,
      MeasureTheory.setIntegral_union
        (Set.disjoint_left.mpr fun t h1 h2 ↦ by linarith [mem_Iio.mp h1, mem_Ioi.mp h2])
        measurableSet_Ioi hg_neg_int hg_pos_int]
    have hrefl : ∫ t in Iio (0 : ℝ), g t = ∫ t in Ioi (0 : ℝ), g (-t) := by
      rw [← MeasureTheory.integral_Iic_eq_integral_Iio]
      simpa only [neg_zero] using (integral_comp_neg_Ioi (0 : ℝ) g).symm
    have hneg_Ioi : IntegrableOn (fun t ↦ g (-t)) (Ioi 0) volume := by
      have h1 := hg_neg_int.comp_neg
      have himg : -Iio (0 : ℝ) = Ioi (0 : ℝ) := by ext t; simp
      rwa [himg] at h1
    rw [hrefl, ← MeasureTheory.integral_add hneg_Ioi hg_pos_int]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have ht_pos : 0 < t := mem_Ioi.mp ht
    dsimp only [g, F]
    rw [abs_neg, abs_of_pos ht_pos, neg_sq, show 2 * α * -t = -(2 * α * t) by ring]
    ring
  rw [hg_split, hF_int_val, hkummer_tr]
  ring

/-- **Remark 5.7 (Weighted $\varphi_p$-Wasserstein formula for diagonal Gaussians)**
(`ex_article_my.tex`, lines 1091–1099). When $p \ge 1$, $\varphi_p(x) = x^p$, the affine
transport matrix $A = \Sigma_0^{-1/2}(\Sigma_0^{1/2}\Sigma_1\Sigma_0^{1/2})^{1/2}\Sigma_0^{-1/2}$
is diagonal, and $s_i = \sqrt{((I - A)\Sigma_0(I - A))_{ii}} > 0$ for every coordinate $i$,
$$\bigl(W_{\varphi_p}^{\boldsymbol{\lambda}, \boldsymbol{\eta}}(\mu_0, \mu_1)\bigr)^p
  = \frac{2^{p/2} \Gamma\!\bigl(\tfrac{p+1}{2}\bigr)}{\sqrt{\pi}}
    \sum_i \lambda_i \eta_i^p s_i^p \,
    {}_1F_1\!\left(-\frac{p}{2}; \frac{1}{2}; -\frac{(m_{0,i} - m_{1,i})^2}{2 s_i^2}\right).$$ -/
theorem weightedPhiWasserstein_gaussian_rpow_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp : 1 ≤ p) {lam eta : ι → ℝ} (hlam : IsPosWeightVec lam) (heta : ∀ i, 0 < eta i)
    (m₀ m₁ : EuclideanSpace ℝ ι) {S₀ S₁ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) (hS₁ : S₁.PosDef)
    (hdiag : (TauCeti.geometricMean S₀⁻¹ʳ S₁).IsDiag)
    (hs_pos : ∀ i, 0 < ((1 - TauCeti.geometricMean S₀⁻¹ʳ S₁) * S₀ *
      (1 - TauCeti.geometricMean S₀⁻¹ʳ S₁)) i i) :
    let A := TauCeti.geometricMean S₀⁻¹ʳ S₁
    let S := (1 - A) * S₀ * (1 - A)
    let s : ι → ℝ := fun i ↦ √(S i i)
    (weightedPhiWassersteinDist (Real.isMatkowskiMinkowski_rpow hp) hlam heta
      (multivariateGaussian m₀ S₀) (multivariateGaussian m₁ S₁)) ^ p =
      (2 ^ (p / 2) * Real.Gamma ((p + 1) / 2) / √π) *
        ∑ i : ι, lam i * eta i ^ p * s i ^ p *
          Real.kummerM (-(p / 2)) (1 / 2) (-((m₀ i - m₁ i) ^ 2) / (2 * s i ^ 2)) := by
  intro A S s
  have hφ := Real.isMatkowskiMinkowski_rpow hp
  have hint : ∀ i, Integrable (fun z : ℝ ↦ (eta i * |z|) ^ p)
      (gaussianReal (m₀ i - m₁ i) (S i i).toNNReal) := fun i ↦ by
    refine integrable_phi_abs_gaussianReal hφ (fun ε hε ↦ ?_) (heta i) _ _
    have hq : -1 < p := by linarith
    have hbase := integrableOn_rpow_mul_exp_neg_sq_Ioi hq
    have hscale := (integrable_indicator_iff measurableSet_Ioi).mpr hbase
    have hcomp := hscale.comp_mul_left' (Real.sqrt_pos.mpr hε).ne'
    rw [← integrable_indicator_iff measurableSet_Ioi]
    refine (hcomp.const_mul ((√ε) ^ p)⁻¹).congr (Eventually.of_forall fun t ↦ ?_)
    simp only [Set.indicator_apply, mem_Ioi]
    by_cases ht : 0 < t
    · have hst : 0 < √ε * t := mul_pos (Real.sqrt_pos.mpr hε) ht
      simp only [ht, hst, ↓reduceIte]
      rw [Real.mul_rpow (Real.sqrt_nonneg ε) ht.le, mul_pow, Real.sq_sqrt hε.le]
      have hne : (√ε) ^ p ≠ 0 := (Real.rpow_pos_of_pos (Real.sqrt_pos.mpr hε) p).ne'
      field_simp [hne]
    · have hnot : ¬ 0 < √ε * t := fun h ↦ ht (pos_of_mul_pos_right h (Real.sqrt_nonneg ε))
      simp [ht, hnot]
  have hmain := weightedPhiWasserstein_gaussian_diagonal_eq hφ hlam heta m₀ m₁ hS₀ hS₁ hdiag hint
  dsimp only at hmain
  rw [hmain, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsi_pos : 0 < s i := Real.sqrt_pos.mpr (hs_pos i)
  have hv_eq : (S i i).toNNReal = ⟨s i ^ 2, sq_nonneg (s i)⟩ := by
    apply Subtype.ext
    change ((S i i).toNNReal : ℝ) = s i ^ 2
    rw [Real.coe_toNNReal _ (hs_pos i).le, Real.sq_sqrt (hs_pos i).le]
  change lam i * ∫ z : ℝ, (eta i * |z|) ^ p ∂gaussianReal (m₀ i - m₁ i) (S i i).toNNReal = _
  rw [hv_eq]
  have hmul_rpow : (fun z : ℝ ↦ (eta i * |z|) ^ p) = fun z ↦ eta i ^ p * |z| ^ p :=
    funext fun z ↦ Real.mul_rpow (heta i).le (abs_nonneg z)
  rw [hmul_rpow, MeasureTheory.integral_const_mul,
    integral_abs_rpow_gaussianReal_eq_kummerM (by linarith) hsi_pos (m₀ i - m₁ i)]
  ring

end Remark57

/-! ### 2. Remark 5.8: Piecewise Quadratic-Linear Generator and $\mathrm{erf}$ Closed Form -/

section Remark58

/-- **Remark 5.8 (Matkowski–Minkowski property of $\varphi_{2,x_0}$)**
(`ex_article_my.tex`, lines 1109–1115). Wraps `Real.isMatkowskiMinkowski_piecewiseQuadLinear`
for the paper's `piecewiseQuadLinear` carrier. -/
theorem isMatkowskiMinkowski_piecewiseQuadLinear' {x₀ : ℝ} (hx₀ : 0 < x₀) :
    Real.IsMatkowskiMinkowski (piecewiseQuadLinear x₀) := by
  rw [piecewiseQuadLinear_def]
  exact Real.isMatkowskiMinkowski_piecewiseQuadLinear hx₀

/-- **Remark 5.8 (Exponential-integral generator representation of $\varphi_{2,x_0}$)**
(`ex_article_my.tex`, lines 1102–1115). With $\phi(u) = u$ on $(0, x_0)$ and $\phi(u) = +\infty$
on $[x_0, +\infty)$, for every $x_0 > 0$ and $x \ge 0$,
$$x_0 \int_0^x \exp\!\left(\int_{x_0/2}^t \frac{1}{\phi(u)}\,\mathrm{d}u\right)\mathrm{d}t
  = \varphi_{2, x_0}(x).$$ -/
theorem piecewiseQuadLinear_eq_integral_exp_inv {x₀ x : ℝ} (hx₀ : 0 < x₀) (hx : 0 ≤ x) :
    let ϕ : ℝ → ℝ≥0∞ := fun u ↦ if u < x₀ then ENNReal.ofReal u else ⊤
    x₀ * ∫ t in (0 : ℝ)..x, Real.exp (∫ u in (x₀ / 2)..t, (ϕ u)⁻¹.toReal) =
      piecewiseQuadLinear x₀ x := by
  intro ϕ
  have hinner_lt : ∀ t : ℝ, 0 < t → t ≤ x₀ →
      Real.exp (∫ u in (x₀ / 2)..t, (ϕ u)⁻¹.toReal) = 2 * t / x₀ := fun t ht htx ↦ by
    have hcongr : ∫ u in (x₀ / 2)..t, (ϕ u)⁻¹.toReal = ∫ u in (x₀ / 2)..t, u⁻¹ := by
      refine intervalIntegral.integral_congr_ae ?_
      have hne : ({x₀} : Set ℝ)ᶜ ∈ ae volume := by
        rw [mem_ae_iff, compl_compl]; exact measure_singleton x₀
      filter_upwards [hne] with u hu hmem
      have hu_lt : u < x₀ := by
        have hle : u ≤ max (x₀ / 2) t :=
          (Set.mem_uIoc.mp hmem).elim (fun h ↦ le_trans h.2 (le_max_right _ _))
            (fun h ↦ le_trans h.2 (le_max_left _ _))
        have hmax : max (x₀ / 2) t ≤ x₀ := max_le (by linarith) htx
        exact lt_of_le_of_ne (le_trans hle hmax) (by simpa using hu)
      have hu_pos : 0 < u := by
        rcases Set.mem_uIoc.mp hmem with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
      simp only [ϕ, hu_lt, ↓reduceIte, ← ENNReal.ofReal_inv_of_pos hu_pos,
        ENNReal.toReal_ofReal (inv_pos.mpr hu_pos).le]
    rw [hcongr, integral_inv_of_pos (by linarith) ht, Real.exp_log (by positivity)]
    field_simp [hx₀.ne']
  have hinner_ge : ∀ t : ℝ, x₀ ≤ t →
      Real.exp (∫ u in (x₀ / 2)..t, (ϕ u)⁻¹.toReal) = 2 := fun t hxt ↦ by
    have hint1 : IntervalIntegrable (fun u ↦ (ϕ u)⁻¹.toReal) volume (x₀ / 2) x₀ := by
      have hinv : IntervalIntegrable (fun u : ℝ ↦ u⁻¹) volume (x₀ / 2) x₀ :=
        intervalIntegral.intervalIntegrable_inv (fun u hu ↦ by
          rw [Set.uIcc_of_le (by linarith : x₀ / 2 ≤ x₀)] at hu; linarith [hu.1])
          continuousOn_id
      refine hinv.congr_ae ?_
      have hne : ({x₀} : Set ℝ)ᶜ ∈ ae volume := by
        rw [mem_ae_iff, compl_compl]; exact measure_singleton x₀
      filter_upwards [ae_restrict_of_ae hne, ae_restrict_mem measurableSet_uIoc] with u hu hmem
      rw [Set.uIoc_of_le (by linarith : x₀ / 2 ≤ x₀)] at hmem
      have hu_lt : u < x₀ := lt_of_le_of_ne hmem.2 (by simpa using hu)
      have hu_pos : 0 < u := by linarith [hmem.1]
      simp only [ϕ, hu_lt, ↓reduceIte, ← ENNReal.ofReal_inv_of_pos hu_pos,
        ENNReal.toReal_ofReal (inv_pos.mpr hu_pos).le]
    have hint2 : IntervalIntegrable (fun u ↦ (ϕ u)⁻¹.toReal) volume x₀ t := by
      refine (intervalIntegrable_const (c := (0 : ℝ))).congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
      rw [Set.uIoc_of_le hxt] at hu
      have hnot : ¬ u < x₀ := not_lt.mpr hu.1.le
      simp [ϕ, hnot]
    have hzero : ∫ u in x₀..t, (ϕ u)⁻¹.toReal = 0 := by
      have hc : ∫ u in x₀..t, (ϕ u)⁻¹.toReal = ∫ _u in x₀..t, (0 : ℝ) := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards with u hu
        rw [Set.uIoc_of_le hxt] at hu
        have hnot : ¬ u < x₀ := not_lt.mpr hu.1.le
        simp [ϕ, hnot]
      rw [hc, intervalIntegral.integral_zero]
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, hzero, add_zero,
      hinner_lt x₀ hx₀ le_rfl]
    field_simp [hx₀.ne']
  have houter_congr :
      ∫ t in (0 : ℝ)..x, Real.exp (∫ u in (x₀ / 2)..t, (ϕ u)⁻¹.toReal) =
        ∫ t in (0 : ℝ)..x, (if t < x₀ then 2 * t / x₀ else 2) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with t ht
    rw [Set.uIoc_of_le hx] at ht
    by_cases hlt : t < x₀
    · simp only [hlt, ↓reduceIte]; exact hinner_lt t ht.1 hlt.le
    · simp only [hlt, ↓reduceIte]; exact hinner_ge t (not_lt.mp hlt)
  rw [houter_congr, piecewiseQuadLinear_apply]
  by_cases hlt : x < x₀
  · simp only [hlt, ↓reduceIte]
    have hcon : ∫ t in (0 : ℝ)..x, (if t < x₀ then 2 * t / x₀ else 2) =
        ∫ t in (0 : ℝ)..x, (2 / x₀) * t := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le hx] at ht
      have ht_lt : t < x₀ := lt_of_le_of_lt ht.2 hlt
      simp only [ht_lt, ↓reduceIte]; ring
    rw [hcon, intervalIntegral.integral_const_mul, integral_id]
    field_simp [hx₀.ne']
    ring
  · have hge : x₀ ≤ x := not_lt.mp hlt
    simp only [hlt, ↓reduceIte]
    have hint_left : IntervalIntegrable (fun t : ℝ ↦ if t < x₀ then 2 * t / x₀ else 2)
        volume 0 x₀ := by
      have hlin : IntervalIntegrable (fun t : ℝ ↦ 2 * t / x₀) volume 0 x₀ :=
        ((continuous_const.mul continuous_id).div_const x₀).intervalIntegrable 0 x₀
      refine hlin.congr_ae ?_
      have hne : ({x₀} : Set ℝ)ᶜ ∈ ae volume := by
        rw [mem_ae_iff, compl_compl]; exact measure_singleton x₀
      filter_upwards [ae_restrict_of_ae hne, ae_restrict_mem measurableSet_uIoc] with t ht hmem
      rw [Set.uIoc_of_le hx₀.le] at hmem
      have ht_lt : t < x₀ := lt_of_le_of_ne hmem.2 (by simpa using ht)
      simp [ht_lt]
    have hint_right : IntervalIntegrable (fun t : ℝ ↦ if t < x₀ then 2 * t / x₀ else 2)
        volume x₀ x := by
      refine (intervalIntegrable_const (c := (2 : ℝ))).congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
      rw [Set.uIoc_of_le hge] at ht
      simp [not_lt.mpr ht.1.le]
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_left hint_right]
    have h1 : ∫ t in (0 : ℝ)..x₀, (if t < x₀ then 2 * t / x₀ else 2) =
        ∫ t in (0 : ℝ)..x₀, (2 / x₀) * t := by
      refine intervalIntegral.integral_congr_ae ?_
      have hne : ({x₀} : Set ℝ)ᶜ ∈ ae volume := by
        rw [mem_ae_iff, compl_compl]; exact measure_singleton x₀
      filter_upwards [hne] with t ht hmem
      rw [Set.uIoc_of_le hx₀.le] at hmem
      have ht_lt : t < x₀ := lt_of_le_of_ne hmem.2 (by simpa using ht)
      simp only [ht_lt, ↓reduceIte]; ring
    have h2 : ∫ t in x₀..x, (if t < x₀ then 2 * t / x₀ else 2) = ∫ _t in x₀..x, (2 : ℝ) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le hge] at ht
      simp [not_lt.mpr ht.1]
    rw [h1, h2, intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const,
      smul_eq_mul]
    field_simp [hx₀.ne']
    ring

private lemma integrable_pow_mul_exp_neg_sq (k : ℕ) :
    Integrable (fun u : ℝ ↦ u ^ k * Real.exp (-u ^ 2)) volume := by
  have hpos : IntegrableOn (fun u : ℝ ↦ u ^ k * Real.exp (-u ^ 2)) (Ioi 0) volume := by
    have hq : -1 < (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have h1 := integrableOn_rpow_mul_exp_neg_sq_Ioi hq
    refine h1.congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
    dsimp only; rw [Real.rpow_natCast]
  have hneg : IntegrableOn (fun u : ℝ ↦ u ^ k * Real.exp (-u ^ 2)) (Iio 0) volume := by
    have hpos_m : IntegrableOn (fun u : ℝ ↦ (-1 : ℝ) ^ k * (u ^ k * Real.exp (-u ^ 2)))
        (Ioi 0) volume := hpos.const_mul ((-1 : ℝ) ^ k)
    have h1 := hpos_m.comp_neg
    have himg : -Ioi (0 : ℝ) = Iio (0 : ℝ) := by ext u; simp
    rw [himg] at h1
    refine h1.congr_fun (fun u _ ↦ ?_) measurableSet_Iio
    dsimp only
    rw [neg_sq, show (-u) ^ k = (-1 : ℝ) ^ k * u ^ k by rw [← mul_pow, neg_one_mul],
      ← mul_assoc, ← mul_assoc, ← mul_pow]
    norm_num
  rw [← integrableOn_univ]
  have huniv : (Set.univ : Set ℝ) =ᵐ[volume] (Iio 0 ∪ Ioi 0 : Set ℝ) := by
    rw [MeasureTheory.ae_eq_set]; simp
  rw [MeasureTheory.integrableOn_congr_set_ae huniv, integrableOn_union]
  exact ⟨hneg, hpos⟩

private lemma tendsto_exp_neg_sq_atTop :
    Tendsto (fun u : ℝ ↦ Real.exp (-u ^ 2)) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp <|
    tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop (α := ℝ) (by norm_num : 2 ≠ 0))

private lemma tendsto_exp_neg_sq_atBot :
    Tendsto (fun u : ℝ ↦ Real.exp (-u ^ 2)) atBot (𝓝 0) := by
  have hsq : Tendsto (fun u : ℝ ↦ u ^ 2) atBot atTop := by
    have h := (tendsto_pow_atTop (α := ℝ) (by norm_num : 2 ≠ 0)).comp tendsto_neg_atBot_atTop
    simpa only [Function.comp_def, neg_sq] using h
  exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hsq)

private lemma hasDerivAt_half_sqrt_pi_mul_erf (u : ℝ) :
    HasDerivAt (fun t ↦ (√π / 2) * TauCeti.Real.erf t) (Real.exp (-u ^ 2)) u := by
  have h := (TauCeti.Real.hasDerivAt_erf u).const_mul (√π / 2)
  refine h.congr_deriv ?_
  have hne : √π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hne]

private lemma integral_exp_neg_sq_Ioo {a b : ℝ} (hab : a ≤ b) :
    ∫ u in Ioo a b, Real.exp (-u ^ 2) = (√π / 2) * (TauCeti.Real.erf b - TauCeti.Real.erf a) := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hab]
  have hderiv : ∀ u ∈ Set.uIcc a b,
      HasDerivAt (fun t ↦ (√π / 2) * TauCeti.Real.erf t) (Real.exp (-u ^ 2)) u :=
    fun u _ ↦ hasDerivAt_half_sqrt_pi_mul_erf u
  have hcont : Continuous (fun x : ℝ ↦ Real.exp (-x ^ 2)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable a b)]
  ring

private lemma integral_mul_exp_neg_sq_Ioo {a b : ℝ} (hab : a ≤ b) :
    ∫ u in Ioo a b, u * Real.exp (-u ^ 2) = (Real.exp (-a ^ 2) - Real.exp (-b ^ 2)) / 2 := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hab]
  have hderiv : ∀ u ∈ Set.uIcc a b,
      HasDerivAt (fun t ↦ -(1 / 2) * Real.exp (-t ^ 2)) (u * Real.exp (-u ^ 2)) u := fun u _ ↦ by
    have h := ((hasDerivAt_pow 2 u).neg.exp).const_mul (-(1 / 2 : ℝ))
    refine h.congr_deriv ?_
    simp only [Pi.neg_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring
  have hcont : Continuous (fun x : ℝ ↦ x * Real.exp (-x ^ 2)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable a b)]
  ring

private lemma integral_sq_mul_exp_neg_sq_Ioo {a b : ℝ} (hab : a ≤ b) :
    ∫ u in Ioo a b, u ^ 2 * Real.exp (-u ^ 2) =
      (√π / 4) * (TauCeti.Real.erf b - TauCeti.Real.erf a) +
        (a * Real.exp (-a ^ 2) - b * Real.exp (-b ^ 2)) / 2 := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hab]
  let F : ℝ → ℝ := fun t ↦ (√π / 4) * TauCeti.Real.erf t - (1 / 2) * (t * Real.exp (-t ^ 2))
  have hderiv : ∀ u ∈ Set.uIcc a b, HasDerivAt F (u ^ 2 * Real.exp (-u ^ 2)) u := fun u _ ↦ by
    have h1 := (TauCeti.Real.hasDerivAt_erf u).const_mul (√π / 4)
    have h2 := ((hasDerivAt_id u).mul ((hasDerivAt_pow 2 u).neg.exp)).const_mul (1 / 2 : ℝ)
    refine (h1.sub h2).congr_deriv ?_
    simp only [Pi.neg_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    have hne : √π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp [hne]
    ring
  have hcont : Continuous (fun x : ℝ ↦ x ^ 2 * Real.exp (-x ^ 2)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable a b)]
  dsimp only [F]
  ring

private lemma integral_exp_neg_sq_Ioi (a : ℝ) :
    ∫ u in Ioi a, Real.exp (-u ^ 2) = (√π / 2) * (1 - TauCeti.Real.erf a) := by
  have hderiv : ∀ u ∈ Ici a,
      HasDerivAt (fun t ↦ (√π / 2) * TauCeti.Real.erf t) (Real.exp (-u ^ 2)) u :=
    fun u _ ↦ hasDerivAt_half_sqrt_pi_mul_erf u
  have hint : IntegrableOn (fun u : ℝ ↦ Real.exp (-u ^ 2)) (Ioi a) volume := by
    simpa only [pow_zero, one_mul] using (integrable_pow_mul_exp_neg_sq 0).integrableOn
  have htend : Tendsto (fun t ↦ (√π / 2) * TauCeti.Real.erf t) atTop (𝓝 ((√π / 2) * 1)) :=
    TauCeti.Real.tendsto_erf_atTop.const_mul (√π / 2)
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend]
  ring

private lemma integral_mul_exp_neg_sq_Ioi (a : ℝ) :
    ∫ u in Ioi a, u * Real.exp (-u ^ 2) = Real.exp (-a ^ 2) / 2 := by
  have hderiv : ∀ u ∈ Ici a,
      HasDerivAt (fun t ↦ -(1 / 2) * Real.exp (-t ^ 2)) (u * Real.exp (-u ^ 2)) u := fun u _ ↦ by
    have h := ((hasDerivAt_pow 2 u).neg.exp).const_mul (-(1 / 2 : ℝ))
    refine h.congr_deriv ?_
    simp only [Pi.neg_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring
  have hint : IntegrableOn (fun u : ℝ ↦ u * Real.exp (-u ^ 2)) (Ioi a) volume := by
    simpa only [pow_one] using (integrable_pow_mul_exp_neg_sq 1).integrableOn
  have htend : Tendsto (fun t ↦ -(1 / 2 : ℝ) * Real.exp (-t ^ 2)) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_exp_neg_sq_atTop.const_mul (-(1 / 2 : ℝ))
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend]
  ring

private lemma integral_exp_neg_sq_Iio (b : ℝ) :
    ∫ u in Iio b, Real.exp (-u ^ 2) = (√π / 2) * (1 + TauCeti.Real.erf b) := by
  rw [← MeasureTheory.integral_Iic_eq_integral_Iio]
  have hderiv : ∀ u ∈ Iic b,
      HasDerivAt (fun t ↦ (√π / 2) * TauCeti.Real.erf t) (Real.exp (-u ^ 2)) u :=
    fun u _ ↦ hasDerivAt_half_sqrt_pi_mul_erf u
  have hint : IntegrableOn (fun u : ℝ ↦ Real.exp (-u ^ 2)) (Iic b) volume := by
    simpa only [pow_zero, one_mul] using (integrable_pow_mul_exp_neg_sq 0).integrableOn
  have htend : Tendsto (fun t ↦ (√π / 2) * TauCeti.Real.erf t) atBot (𝓝 ((√π / 2) * (-1))) :=
    TauCeti.Real.tendsto_erf_atBot.const_mul (√π / 2)
  rw [MeasureTheory.integral_Iic_of_hasDerivAt_of_tendsto' hderiv hint htend]
  ring

private lemma integral_mul_exp_neg_sq_Iio (b : ℝ) :
    ∫ u in Iio b, u * Real.exp (-u ^ 2) = -Real.exp (-b ^ 2) / 2 := by
  rw [← MeasureTheory.integral_Iic_eq_integral_Iio]
  have hderiv : ∀ u ∈ Iic b,
      HasDerivAt (fun t ↦ -(1 / 2) * Real.exp (-t ^ 2)) (u * Real.exp (-u ^ 2)) u := fun u _ ↦ by
    have h := ((hasDerivAt_pow 2 u).neg.exp).const_mul (-(1 / 2 : ℝ))
    refine h.congr_deriv ?_
    simp only [Pi.neg_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring
  have hint : IntegrableOn (fun u : ℝ ↦ u * Real.exp (-u ^ 2)) (Iic b) volume := by
    simpa only [pow_one] using (integrable_pow_mul_exp_neg_sq 1).integrableOn
  have htend : Tendsto (fun t ↦ -(1 / 2 : ℝ) * Real.exp (-t ^ 2)) atBot (𝓝 0) := by
    simpa only [mul_zero] using tendsto_exp_neg_sq_atBot.const_mul (-(1 / 2 : ℝ))
  rw [MeasureTheory.integral_Iic_of_hasDerivAt_of_tendsto' hderiv hint htend]
  ring

/-- **Remark 5.8 (1D Gaussian integral of $\varphi_{2, x_0}(\eta |z|)$ in closed $\mathrm{erf}$
form)** (`ex_article_my.tex`, lines 1117–1128). For every $x_0 > 0$, $\eta > 0$, $s > 0$, and
$m \in \mathbb{R}$, with $C_1 = \mathrm{erf}\!\bigl(\frac{x_0 - \eta m}{\sqrt{2}\eta s}\bigr)$,
$C_2 = \mathrm{erf}\!\bigl(\frac{x_0 + \eta m}{\sqrt{2}\eta s}\bigr)$,
$C_3 = \exp\!\bigl(-\frac{(x_0 - \eta m)^2}{2\eta^2 s^2}\bigr)$, and
$C_4 = \exp\!\bigl(-\frac{(x_0 + \eta m)^2}{2\eta^2 s^2}\bigr)$,
$$\int_{\mathbb{R}} \varphi_{2, x_0}(\eta |z|)\,\mathrm{d}\mathcal{N}(m, s^2)(z)
  = \frac{\eta^2 (C_1 + C_2)}{2}(m^2 + s^2)
  + \frac{\eta^2 (C_4 - C_3)}{\sqrt{2\pi}} m s
  + \eta x_0 (C_2 - C_1) m
  + \frac{\eta x_0 (C_3 + C_4)}{\sqrt{2\pi}} s
  + \frac{C_1 + C_2 - 2}{2} x_0^2.$$ -/
theorem integral_piecewiseQuadLinear_gaussianReal_eq_erf {x₀ η s : ℝ} (hx₀ : 0 < x₀)
    (hη : 0 < η) (hs : 0 < s) (m : ℝ) :
    let C₁ := TauCeti.Real.erf ((x₀ - η * m) / (√2 * η * s))
    let C₂ := TauCeti.Real.erf ((x₀ + η * m) / (√2 * η * s))
    let C₃ := Real.exp (-((x₀ - η * m) ^ 2) / (2 * η ^ 2 * s ^ 2))
    let C₄ := Real.exp (-((x₀ + η * m) ^ 2) / (2 * η ^ 2 * s ^ 2))
    ∫ z : ℝ, piecewiseQuadLinear x₀ (η * |z|) ∂gaussianReal m ⟨s ^ 2, sq_nonneg s⟩ =
      η ^ 2 * (C₁ + C₂) / 2 * (m ^ 2 + s ^ 2) +
        η ^ 2 * (C₄ - C₃) / √(2 * π) * m * s +
        η * x₀ * (C₂ - C₁) * m +
        η * x₀ * (C₃ + C₄) / √(2 * π) * s +
        (C₁ + C₂ - 2) / 2 * x₀ ^ 2 := by
  intro C₁ C₂ C₃ C₄
  let v : ℝ≥0 := ⟨s ^ 2, sq_nonneg s⟩
  have hv_ne : v ≠ 0 := by
    intro h
    have : s ^ 2 = 0 := congrArg NNReal.toReal h
    nlinarith
  have hv_val : (v : ℝ) = s ^ 2 := rfl
  let a : ℝ := (x₀ - η * m) / (√2 * η * s)
  let b : ℝ := (x₀ + η * m) / (√2 * η * s)
  have hba : -b < a := by
    have hsum : a + b = 2 * x₀ / (√2 * η * s) := by dsimp only [a, b]; ring
    have hpos : 0 < a + b := by rw [hsum]; positivity
    linarith
  have hC₁ : C₁ = TauCeti.Real.erf a := rfl
  have hC₂ : C₂ = TauCeti.Real.erf b := rfl
  have hC₃ : C₃ = Real.exp (-a ^ 2) := by
    dsimp only [C₃, a]; congr 1
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
  have hC₄ : C₄ = Real.exp (-b ^ 2) := by
    dsimp only [C₄, b]; congr 1
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
  -- Change of variable `z = m + √2 * s * u`
  rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul hv_ne]
  have hshift :
      ∫ z : ℝ, gaussianPDFReal m v z • piecewiseQuadLinear x₀ (η * |z|) =
        (√π)⁻¹ * ∫ u : ℝ, piecewiseQuadLinear x₀ (η * |m + √2 * s * u|) * Real.exp (-u ^ 2) := by
    have h1 := MeasureTheory.integral_add_left_eq_self (μ := volume)
      (fun z : ℝ ↦ gaussianPDFReal m v z * piecewiseQuadLinear x₀ (η * |z|)) m
    have hc : (0 : ℝ) < √2 * s := by positivity
    have h2 := MeasureTheory.Measure.integral_comp_mul_left
      (fun y : ℝ ↦ gaussianPDFReal m v (m + y) * piecewiseQuadLinear x₀ (η * |m + y|)) (√2 * s)
    simp only [smul_eq_mul, abs_of_pos (inv_pos.mpr hc)] at h1 h2 ⊢
    rw [← h1]
    have h3 : ∫ y : ℝ, gaussianPDFReal m v (m + y) * piecewiseQuadLinear x₀ (η * |m + y|) =
        (√2 * s) * ∫ u : ℝ, gaussianPDFReal m v (m + √2 * s * u) *
          piecewiseQuadLinear x₀ (η * |m + √2 * s * u|) := by
      rw [h2, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
    rw [h3, ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    rw [ProbabilityTheory.gaussianPDFReal_def]
    dsimp only
    rw [hv_val]
    have hsqrt_den : √(2 * π * s ^ 2) = √2 * s * √π := by
      rw [show (2 : ℝ) * π * s ^ 2 = (2 * s ^ 2) * π by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num), Real.sqrt_sq hs.le]
    have hexp_u : -((m + √2 * s * u - m) ^ 2) / (2 * s ^ 2) = -u ^ 2 := by
      have hsq2 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hsub : m + √2 * s * u - m = √2 * s * u := by ring
      rw [hsub, mul_pow, mul_pow, hsq2]
      field_simp [hs.ne']
    rw [hsqrt_den, hexp_u]
    have hne1 : √2 * s ≠ 0 := hc.ne'
    have hne2 : √π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp [hne1, hne2]
  rw [hshift]
  -- Split `ℝ` into `Iio (-b)`, `Ioo (-b) a`, `Ioi a`
  let H : ℝ → ℝ := fun u ↦ piecewiseQuadLinear x₀ (η * |m + √2 * s * u|) * Real.exp (-u ^ 2)
  have hH_le : ∀ u : ℝ, ‖H u‖ ≤ (η ^ 2 * (m + √2 * s * u) ^ 2) * Real.exp (-u ^ 2) := fun u ↦ by
    dsimp only [H]
    have hpql_nn : 0 ≤ piecewiseQuadLinear x₀ (η * |m + √2 * s * u|) := by
      rw [piecewiseQuadLinear_apply]
      split_ifs with hlt
      · positivity
      · nlinarith [not_lt.mp hlt]
    have hpql_le : piecewiseQuadLinear x₀ (η * |m + √2 * s * u|) ≤
        η ^ 2 * (m + √2 * s * u) ^ 2 := by
      rw [piecewiseQuadLinear_apply]
      have hsq : (η * |m + √2 * s * u|) ^ 2 = η ^ 2 * (m + √2 * s * u) ^ 2 := by
        rw [mul_pow, sq_abs]
      rw [← hsq]
      split_ifs with hlt
      · exact le_rfl
      · nlinarith [sq_nonneg (η * |m + √2 * s * u| - x₀)]
    rw [Real.norm_of_nonneg (mul_nonneg hpql_nn (Real.exp_pos _).le)]
    exact mul_le_mul_of_nonneg_right hpql_le (Real.exp_pos _).le
  have hdom_int : Integrable (fun u : ℝ ↦ (η ^ 2 * (m + √2 * s * u) ^ 2) * Real.exp (-u ^ 2))
      volume := by
    have h0 : Integrable (fun u : ℝ ↦ Real.exp (-u ^ 2)) volume := by
      simpa only [pow_zero, one_mul] using integrable_pow_mul_exp_neg_sq 0
    have h1 : Integrable (fun u : ℝ ↦ u * Real.exp (-u ^ 2)) volume := by
      simpa only [pow_one] using integrable_pow_mul_exp_neg_sq 1
    have h2 : Integrable (fun u : ℝ ↦ u ^ 2 * Real.exp (-u ^ 2)) volume :=
      integrable_pow_mul_exp_neg_sq 2
    have hcomb := ((h0.const_mul (η ^ 2 * m ^ 2)).add
      (h1.const_mul (2 * √2 * η ^ 2 * m * s))).add (h2.const_mul (2 * η ^ 2 * s ^ 2))
    refine hcomb.congr (Eventually.of_forall fun u ↦ ?_)
    have hsq2 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    calc
      η ^ 2 * m ^ 2 * Real.exp (-u ^ 2) + 2 * √2 * η ^ 2 * m * s * (u * Real.exp (-u ^ 2)) +
          2 * η ^ 2 * s ^ 2 * (u ^ 2 * Real.exp (-u ^ 2))
        = (η ^ 2 * m ^ 2 + 2 * √2 * η ^ 2 * m * s * u + (√2) ^ 2 * η ^ 2 * s ^ 2 * u ^ 2) *
            Real.exp (-u ^ 2) := by rw [hsq2]; ring
      _ = η ^ 2 * (m + √2 * s * u) ^ 2 * Real.exp (-u ^ 2) := by ring
  have hH_cont : Continuous H := by
    have hpql_cont : ContinuousOn (piecewiseQuadLinear x₀) (Ici 0) :=
      (isMatkowskiMinkowski_piecewiseQuadLinear' hx₀).continuousOn_Ici
    exact (hpql_cont.comp_continuous (continuous_const.mul
      (continuous_const.add (continuous_const.mul continuous_id)).abs)
      fun _ ↦ mul_nonneg hη.le (abs_nonneg _)).mul
      (continuous_exp.comp (continuous_neg.comp (continuous_pow 2)))
  have hH_int : Integrable H volume :=
    hdom_int.mono' hH_cont.aestronglyMeasurable (Eventually.of_forall hH_le)
  have hsplit : ∫ u : ℝ, H u =
      (∫ u in Iio (-b), H u) + (∫ u in Ioo (-b) a, H u) + (∫ u in Ioi a, H u) := by
    have huniv : (Set.univ : Set ℝ) =ᵐ[volume] ((Iio (-b) ∪ Ioo (-b) a) ∪ Ioi a : Set ℝ) := by
      rw [MeasureTheory.ae_eq_set]
      have hdiff1 : (Set.univ : Set ℝ) \ ((Iio (-b) ∪ Ioo (-b) a) ∪ Ioi a) ⊆ {-b, a} := by
        intro u hu
        simp only [Set.mem_sdiff, mem_univ, true_and, mem_union, mem_Iio, mem_Ioo, mem_Ioi,
          not_or, not_lt, not_and] at hu
        by_cases h1 : u = -b
        · left; exact h1
        · right
          have hgt : -b < u := lt_of_le_of_ne hu.1.1 (Ne.symm h1)
          exact le_antisymm hu.2 (hu.1.2 hgt)
      have hdiff2 : ((Iio (-b) ∪ Ioo (-b) a) ∪ Ioi a : Set ℝ) \ Set.univ = ∅ := by simp
      exact ⟨measure_mono_null hdiff1 (Set.Finite.measure_zero (Set.toFinite _) volume),
        by rw [hdiff2, measure_empty]⟩
    rw [← MeasureTheory.setIntegral_univ, MeasureTheory.setIntegral_congr_set huniv,
      MeasureTheory.setIntegral_union
        (Set.disjoint_left.mpr fun u hu1 hu2 ↦ by
          rcases hu1 with h1 | h1
          · linarith [mem_Iio.mp h1, mem_Ioi.mp hu2]
          · linarith [(mem_Ioo.mp h1).2, mem_Ioi.mp hu2])
        measurableSet_Ioi hH_int.integrableOn hH_int.integrableOn,
      MeasureTheory.setIntegral_union
        (Set.disjoint_left.mpr fun u hu1 hu2 ↦ by linarith [mem_Iio.mp hu1, (mem_Ioo.mp hu2).1])
        measurableSet_Ioo hH_int.integrableOn hH_int.integrableOn]
  -- Evaluate each piece
  have h0_int : Integrable (fun u : ℝ ↦ Real.exp (-u ^ 2)) volume := by
    simpa only [pow_zero, one_mul] using integrable_pow_mul_exp_neg_sq 0
  have h1_int : Integrable (fun u : ℝ ↦ u * Real.exp (-u ^ 2)) volume := by
    simpa only [pow_one] using integrable_pow_mul_exp_neg_sq 1
  have h2_int : Integrable (fun u : ℝ ↦ u ^ 2 * Real.exp (-u ^ 2)) volume :=
    integrable_pow_mul_exp_neg_sq 2
  have hLeft : ∫ u in Iio (-b), H u =
      (-2 * η * x₀ * m - x₀ ^ 2) * ((√π / 2) * (1 - C₂)) +
        (-2 * √2 * η * x₀ * s) * (-C₄ / 2) := by
    have heq : ∀ u ∈ Iio (-b), H u =
        (-2 * η * x₀ * m - x₀ ^ 2) * Real.exp (-u ^ 2) +
          (-2 * √2 * η * x₀ * s) * (u * Real.exp (-u ^ 2)) := fun u hu ↦ by
      have hu_lt : u < -b := mem_Iio.mp hu
      have h1 : √2 * η * s * u < -(x₀ + η * m) := by
        have hpos : 0 < √2 * η * s := by positivity
        have hmul := mul_lt_mul_of_pos_left hu_lt hpos
        dsimp only [b] at hmul
        field_simp [hpos.ne'] at hmul
        linarith
      have h2 : η * (m + √2 * s * u) < -x₀ := by linarith
      have hval_neg : m + √2 * s * u < 0 := by nlinarith
      have hnot_lt : ¬ η * |m + √2 * s * u| < x₀ := by
        rw [abs_of_neg hval_neg]; linarith
      dsimp only [H]
      rw [piecewiseQuadLinear_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot_lt),
        abs_of_neg hval_neg]
      ring
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Iio heq,
      MeasureTheory.integral_add (h0_int.integrableOn.const_mul _)
        (h1_int.integrableOn.const_mul _),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      integral_exp_neg_sq_Iio (-b), integral_mul_exp_neg_sq_Iio (-b),
      TauCeti.Real.erf_neg, neg_sq, ← hC₂, ← hC₄]
    ring
  have hRight : ∫ u in Ioi a, H u =
      (2 * η * x₀ * m - x₀ ^ 2) * ((√π / 2) * (1 - C₁)) +
        (2 * √2 * η * x₀ * s) * (C₃ / 2) := by
    have heq : ∀ u ∈ Ioi a, H u =
        (2 * η * x₀ * m - x₀ ^ 2) * Real.exp (-u ^ 2) +
          (2 * √2 * η * x₀ * s) * (u * Real.exp (-u ^ 2)) := fun u hu ↦ by
      have hu_gt : a < u := mem_Ioi.mp hu
      have h1 : x₀ - η * m < √2 * η * s * u := by
        have hpos : 0 < √2 * η * s := by positivity
        have hmul := mul_lt_mul_of_pos_left hu_gt hpos
        dsimp only [a] at hmul
        field_simp [hpos.ne'] at hmul
        linarith
      have h2 : x₀ < η * (m + √2 * s * u) := by linarith
      have hval_pos : 0 < m + √2 * s * u := by nlinarith
      have hnot_lt : ¬ η * |m + √2 * s * u| < x₀ := by
        rw [abs_of_pos hval_pos]; linarith
      dsimp only [H]
      rw [piecewiseQuadLinear_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot_lt),
        abs_of_pos hval_pos]
      ring
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi heq,
      MeasureTheory.integral_add (h0_int.integrableOn.const_mul _)
        (h1_int.integrableOn.const_mul _),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      integral_exp_neg_sq_Ioi a, integral_mul_exp_neg_sq_Ioi a, ← hC₁, ← hC₃]
  have hMid : ∫ u in Ioo (-b) a, H u =
      (η ^ 2 * m ^ 2) * ((√π / 2) * (C₁ + C₂)) +
        (2 * √2 * η ^ 2 * m * s) * ((C₄ - C₃) / 2) +
        (2 * η ^ 2 * s ^ 2) * ((√π / 4) * (C₁ + C₂) + ((-b) * C₄ - a * C₃) / 2) := by
    have heq : ∀ u ∈ Ioo (-b) a, H u =
        ((η ^ 2 * m ^ 2) * Real.exp (-u ^ 2) +
          (2 * √2 * η ^ 2 * m * s) * (u * Real.exp (-u ^ 2))) +
          (2 * η ^ 2 * s ^ 2) * (u ^ 2 * Real.exp (-u ^ 2)) := fun u hu ↦ by
      have hpos : 0 < √2 * η * s := by positivity
      have h1 : -(x₀ + η * m) < √2 * η * s * u := by
        have hmul := mul_lt_mul_of_pos_left hu.1 hpos
        dsimp only [b] at hmul; field_simp [hpos.ne'] at hmul; linarith
      have h2 : √2 * η * s * u < x₀ - η * m := by
        have hmul := mul_lt_mul_of_pos_left hu.2 hpos
        dsimp only [a] at hmul; field_simp [hpos.ne'] at hmul; linarith
      have habs_lt : η * |m + √2 * s * u| < x₀ := by
        rw [show η * |m + √2 * s * u| = |η * (m + √2 * s * u)| by
          rw [abs_mul, abs_of_pos hη]]
        rw [abs_lt]
        constructor <;> linarith
      dsimp only [H]
      rw [piecewiseQuadLinear_apply, ite_eq_left_iff.mpr (fun h ↦ absurd habs_lt h),
        mul_pow, sq_abs]
      have hsq2 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      calc
        η ^ 2 * (m + √2 * s * u) ^ 2 * Real.exp (-u ^ 2)
          = (η ^ 2 * m ^ 2 + 2 * √2 * η ^ 2 * m * s * u +
              (√2) ^ 2 * η ^ 2 * s ^ 2 * u ^ 2) * Real.exp (-u ^ 2) := by ring
        _ = ((η ^ 2 * m ^ 2) * Real.exp (-u ^ 2) +
              (2 * √2 * η ^ 2 * m * s) * (u * Real.exp (-u ^ 2))) +
              (2 * η ^ 2 * s ^ 2) * (u ^ 2 * Real.exp (-u ^ 2)) := by rw [hsq2]; ring
    have h01 : IntegrableOn
        (fun u : ℝ ↦ (η ^ 2 * m ^ 2) * Real.exp (-u ^ 2) +
          (2 * √2 * η ^ 2 * m * s) * (u * Real.exp (-u ^ 2))) (Ioo (-b) a) volume :=
      (h0_int.integrableOn.const_mul _).add (h1_int.integrableOn.const_mul _)
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo heq,
      MeasureTheory.integral_add h01 (h2_int.integrableOn.const_mul _),
      MeasureTheory.integral_add (h0_int.integrableOn.const_mul _)
        (h1_int.integrableOn.const_mul _),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul,
      integral_exp_neg_sq_Ioo hba.le, integral_mul_exp_neg_sq_Ioo hba.le,
      integral_sq_mul_exp_neg_sq_Ioo hba.le,
      TauCeti.Real.erf_neg, neg_sq, ← hC₁, ← hC₂, ← hC₃, ← hC₄]
    ring
  change (√π)⁻¹ * ∫ u : ℝ, H u = _
  rw [hsplit, hLeft, hMid, hRight]
  have hsqrt2pi : √(2 * π) = √2 * √π := Real.sqrt_mul (by norm_num) π
  have hsq2 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne_pi : √π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hne_2 : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  rw [hsqrt2pi]
  dsimp only [a, b]
  field_simp [hne_pi, hne_2, hη.ne', hs.ne']
  ring_nf
  rw [hsq2]
  ring

/-- **Remark 5.8 (Weighted $\varphi_{2, x_0}$-Wasserstein formula for diagonal Gaussians)**
(`ex_article_my.tex`, lines 1117–1128). For $x_0 > 0$, diagonal positive-definite
$A = \Sigma_0^{-1/2}(\Sigma_0^{1/2}\Sigma_1\Sigma_0^{1/2})^{1/2}\Sigma_0^{-1/2}$, and
$s_i = \sqrt{((I - A)\Sigma_0(I - A))_{ii}} > 0$,
$\varphi_{2, x_0}(W_{\varphi_{2, x_0}}^{\boldsymbol{\lambda}, \boldsymbol{\eta}}(\mu_0, \mu_1))$
equals the exact closed-form sum of $\mathrm{erf}$ and exponential terms. -/
theorem weightedPhiWasserstein_gaussian_piecewiseQuadLinear_eq {ι : Type*} [Fintype ι]
    [DecidableEq ι] {x₀ : ℝ} (hx₀ : 0 < x₀) {lam eta : ι → ℝ} (hlam : IsPosWeightVec lam)
    (heta : ∀ i, 0 < eta i) (m₀ m₁ : EuclideanSpace ℝ ι) {S₀ S₁ : Matrix ι ι ℝ}
    (hS₀ : S₀.PosDef) (hS₁ : S₁.PosDef)
    (hdiag : (TauCeti.geometricMean S₀⁻¹ʳ S₁).IsDiag)
    (hs_pos : ∀ i, 0 < ((1 - TauCeti.geometricMean S₀⁻¹ʳ S₁) * S₀ *
      (1 - TauCeti.geometricMean S₀⁻¹ʳ S₁)) i i) :
    let A := TauCeti.geometricMean S₀⁻¹ʳ S₁
    let S := (1 - A) * S₀ * (1 - A)
    let m : ι → ℝ := fun i ↦ m₀ i - m₁ i
    let s : ι → ℝ := fun i ↦ √(S i i)
    let C₁ : ι → ℝ := fun i ↦ TauCeti.Real.erf ((x₀ - eta i * m i) / (√2 * eta i * s i))
    let C₂ : ι → ℝ := fun i ↦ TauCeti.Real.erf ((x₀ + eta i * m i) / (√2 * eta i * s i))
    let C₃ : ι → ℝ := fun i ↦ Real.exp (-((x₀ - eta i * m i) ^ 2) / (2 * eta i ^ 2 * s i ^ 2))
    let C₄ : ι → ℝ := fun i ↦ Real.exp (-((x₀ + eta i * m i) ^ 2) / (2 * eta i ^ 2 * s i ^ 2))
    piecewiseQuadLinear x₀
      (weightedPhiWassersteinDist (isMatkowskiMinkowski_piecewiseQuadLinear' hx₀) hlam heta
        (multivariateGaussian m₀ S₀) (multivariateGaussian m₁ S₁)) =
      ∑ i : ι, lam i *
        (eta i ^ 2 * (C₁ i + C₂ i) / 2 * (m i ^ 2 + s i ^ 2) +
          eta i ^ 2 * (C₄ i - C₃ i) / √(2 * π) * m i * s i +
          eta i * x₀ * (C₂ i - C₁ i) * m i +
          eta i * x₀ * (C₃ i + C₄ i) / √(2 * π) * s i +
          (C₁ i + C₂ i - 2) / 2 * x₀ ^ 2) := by
  intro A S m s C₁ C₂ C₃ C₄
  have hφ := isMatkowskiMinkowski_piecewiseQuadLinear' hx₀
  have hint : ∀ i, Integrable (fun z : ℝ ↦ piecewiseQuadLinear x₀ (eta i * |z|))
      (gaussianReal (m i) (S i i).toNNReal) := fun i ↦ by
    refine integrable_phi_abs_gaussianReal hφ (fun ε hε ↦ ?_) (heta i) _ _
    have hdom : IntegrableOn (fun t : ℝ ↦ t ^ 2 * Real.exp (-ε * t ^ 2)) (Ioi 0) volume := by
      have hbase := integrableOn_rpow_mul_exp_neg_sq_Ioi (q := 2) (by norm_num)
      have hscale := (integrable_indicator_iff measurableSet_Ioi).mpr hbase
      have hcomp := hscale.comp_mul_left' (Real.sqrt_pos.mpr hε).ne'
      rw [← integrable_indicator_iff measurableSet_Ioi]
      refine (hcomp.const_mul ε⁻¹).congr (Eventually.of_forall fun t ↦ ?_)
      simp only [Set.indicator_apply, mem_Ioi]
      by_cases ht : 0 < t
      · have hst : 0 < √ε * t := mul_pos (Real.sqrt_pos.mpr hε) ht
        simp only [ht, hst, ↓reduceIte]
        rw [Real.rpow_ofNat, mul_pow, Real.sq_sqrt hε.le]
        field_simp [hε.ne']
      · have hnot : ¬ 0 < √ε * t := fun h ↦ ht (pos_of_mul_pos_right h (Real.sqrt_nonneg ε))
        simp [ht, hnot]
    have hcont_on : ContinuousOn (fun t : ℝ ↦ piecewiseQuadLinear x₀ t * Real.exp (-ε * t ^ 2))
        (Ioi 0) :=
      (hφ.continuousOn_Ici.mono Ioi_subset_Ici_self).mul
        (continuous_exp.comp (continuous_const.mul (continuous_pow 2))).continuousOn
    refine hdom.mono' (hcont_on.aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ ?_)
    have ht_pos : 0 < t := mem_Ioi.mp ht
    have hnn : 0 ≤ piecewiseQuadLinear x₀ t := by
      rw [piecewiseQuadLinear_apply]; split_ifs with hlt
      · positivity
      · nlinarith [not_lt.mp hlt]
    have hle : piecewiseQuadLinear x₀ t ≤ t ^ 2 := by
      rw [piecewiseQuadLinear_apply]; split_ifs with hlt
      · exact le_rfl
      · nlinarith [sq_nonneg (t - x₀)]
    rw [Real.norm_of_nonneg (mul_nonneg hnn (Real.exp_pos _).le)]
    exact mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
  have hmain := weightedPhiWasserstein_gaussian_diagonal_eq hφ hlam heta m₀ m₁ hS₀ hS₁ hdiag hint
  dsimp only at hmain
  rw [hmain]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsi_pos : 0 < s i := Real.sqrt_pos.mpr (hs_pos i)
  have hv_eq : (S i i).toNNReal = ⟨s i ^ 2, sq_nonneg (s i)⟩ := by
    apply Subtype.ext
    change ((S i i).toNNReal : ℝ) = s i ^ 2
    rw [Real.coe_toNNReal _ (hs_pos i).le, Real.sq_sqrt (hs_pos i).le]
  change lam i * ∫ z : ℝ, piecewiseQuadLinear x₀ (eta i * |z|)
    ∂gaussianReal (m i) (S i i).toNNReal = _
  rw [hv_eq, integral_piecewiseQuadLinear_gaussianReal_eq_erf hx₀ (heta i) hsi_pos (m i)]

end Remark58

end Papers.arxiv_2606_26482

end
