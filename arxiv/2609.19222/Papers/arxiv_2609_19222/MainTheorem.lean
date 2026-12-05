module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gleb Smirnov, "TV between Bernoulli
   products, up to constants", arXiv:2609.19222, https://arxiv.org/abs/2609.19222. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_19222.Defs
public import Papers.arxiv_2609_19222.UpperBound
public import Papers.arxiv_2609_19222.LowerBound

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Main Two-Sided Total Variation Bounds and Lévy Integral Representation

This module combines the upper bound of Section 2 (`UpperBound`) and the mirror-pair lower
bound of Section 3 (`LowerBound`) to establish Smirnov's main two-sided total variation
bound (Theorem 1) between product Bernoulli measures $\mathrm{Ber}(p)$ and
$\mathrm{Ber}(q)$, sharpness of the upper constant $1$ at $n = 1$, the Laplace transform of
the one-half stable Lévy density, and the equivalent one-dimensional
integral representation.

## Main declarations

* Main theorem and $n = 1$ sharpness (Section 1 & Section 4):
  `Papers.arxiv_2609_19222.probTvDist_condMirror_ge`,
  `Papers.arxiv_2609_19222.one_fortieth_integral_min_one_sqrt_le_probTvDist_bernoulliProd`,
  `Papers.arxiv_2609_19222.tv_bernoulliProd_bounds`,
  `Papers.arxiv_2609_19222.tv_bernoulliProd_bounds_real`,
  `Papers.arxiv_2609_19222.tv_bernoulliProd_one_eq_abs_sub`,
  `Papers.arxiv_2609_19222.integral_min_one_sqrt_one_eq_abs_sub`.
* Lévy density normalization, Laplace transform, and integral representation:
  `Papers.arxiv_2609_19222.integrableOn_levyDensity_Ioi`,
  `Papers.arxiv_2609_19222.integral_levyDensity_Ioi`,
  `Papers.arxiv_2609_19222.integrableOn_levyDensity_mul_exp_Ioi`,
  `Papers.arxiv_2609_19222.integral_levyDensity_mul_exp_Ioi`,
  `Papers.arxiv_2609_19222.min_one_asymp_one_sub_exp`,
  `Papers.arxiv_2609_19222.integral_one_sub_exp_sqrt_eq_levyIntegralScore`,
  `Papers.arxiv_2609_19222.tv_bernoulliProd_integral_equiv`.
* Non-vacuity witness:
  `Papers.arxiv_2609_19222.exists_bernoulliProd_tv_bounds_pos`.

## Source correspondence

* `main.tex` (`arXiv:2609.19222`):
  Section 1,
  Section 4.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped unitInterval BigOperators ENNReal NNReal

namespace Papers.arxiv_2609_19222

/-! ### Conditional lower bound and proof of Theorem 1 -/

/-- For each realization $d \in \{0, 1\}^n$, the conditional mirror-pair total variation
distance $\tau_d = d_{\mathrm{TV}}(R_d^+, R_d^-)$ satisfies
$\tau_d \ge \frac{1}{20}\min\{1, \sqrt{G_d}\}$. -/
theorem probTvDist_condMirror_ge {n : ℕ} (p q : Fin n → unitInterval) (d : Fin n → Bool) :
    (1 / 20 : ℝ) * min 1 (Real.sqrt (weightedDisagreementSum p q d)) ≤
      probTvDist (condMirrorPlus p q d) (condMirrorMinus p q d) := by
  let S := {i : Fin n // d i = true}
  let m := Fintype.card S
  let e : Fin m ≃ S := (Fintype.equivFin S).symm
  let α : Fin m → ℝ := fun k ↦ mirrorBias (p (e k).1) (q (e k).1)
  have hα : ∀ k, α k ∈ Icc (-1 : ℝ) 1 := fun k ↦
    abs_le.mp (abs_mirrorBias_le_one (p (e k).1) (q (e k).1))
  let me : (Fin m → Bool) ≃ᵐ (S → Bool) := MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) e
  have hmap_plus : (mirrorBernoulliPlus α hα).map me = condMirrorPlus p q d := by
    rw [mirrorBernoulliPlus_def, condMirrorPlus_def]
    simpa [me, α] using
      (map_piCongrLeft_bernoulliProdMeasure
        (fun s : S ↦ mirrorBiasUnitInterval (mirrorBias (p s.1) (q s.1))
          (abs_le.mp (abs_mirrorBias_le_one (p s.1) (q s.1)))) e)
  have hmap_minus : (mirrorBernoulliMinus α hα).map me = condMirrorMinus p q d := by
    rw [mirrorBernoulliMinus_def, condMirrorMinus_def]
    simpa [me, α] using
      (map_piCongrLeft_bernoulliProdMeasure
        (fun s : S ↦ mirrorBiasUnitInterval (-mirrorBias (p s.1) (q s.1))
          ⟨by linarith [(abs_le.mp (abs_mirrorBias_le_one (p s.1) (q s.1))).2],
           by linarith [(abs_le.mp (abs_mirrorBias_le_one (p s.1) (q s.1))).1]⟩) e)
  have htv_eq : probTvDist (mirrorBernoulliPlus α hα) (mirrorBernoulliMinus α hα) =
      probTvDist (condMirrorPlus p q d) (condMirrorMinus p q d) := by
    rw [← hmap_plus, ← hmap_minus, probTvDist_map_eq_of_measurableEquiv]
  have hsum : ∑ k : Fin m, α k ^ 2 = weightedDisagreementSum p q d := by
    rw [weightedDisagreementSum_def]
    calc
      ∑ k : Fin m, α k ^ 2
        = ∑ s : S, mirrorBias (p s.1) (q s.1) ^ 2 :=
            Equiv.sum_comp e (fun s : S ↦ mirrorBias (p s.1) (q s.1) ^ 2)
      _ = ∑ s : S, mirrorAmp (p s.1) (q s.1) ^ 2 := by
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            rw [mirrorAmp_eq_abs_mirrorBias, sq_abs]
      _ = ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ d i = true),
            mirrorAmp (p i) (q i) ^ 2 := by
            symm
            exact Finset.sum_subtype (Finset.univ.filter (fun i : Fin n ↦ d i = true))
              (fun i ↦ by simp) (fun i ↦ mirrorAmp (p i) (q i) ^ 2)
      _ = ∑ i : Fin n,
            if d i = true then mirrorAmp (p i) (q i) ^ 2 else 0 := by
            rw [Finset.sum_filter]
  rw [← htv_eq, ← hsum]
  exact one_twentieth_min_one_sqrt_le_probTvDist_mirrorBernoulli α hα

/-- Explicit lower bound with constant $c = 1/40$:
$\frac{1}{40}\,\mathbb{E}\min\{1, \sqrt{G}\} \le
d_{\mathrm{TV}}(\mathrm{Ber}(p), \mathrm{Ber}(q))$. -/
theorem one_fortieth_integral_min_one_sqrt_le_probTvDist_bernoulliProd {n : ℕ}
    (p q : Fin n → unitInterval) :
    (1 / 40 : ℝ) *
      (∫ d, min 1
        (Real.sqrt (weightedDisagreementSum p q d))
        ∂bernoulliProdMeasure (disagreementVec p q)) ≤
      probTvDist (bernoulliProdMeasure p) (bernoulliProdMeasure q) := by
  set mu := bernoulliProdMeasure (disagreementVec p q)
  have havg :
      (1 / 20 : ℝ) *
        (∫ d, min 1 (Real.sqrt (weightedDisagreementSum p q d)) ∂mu) ≤
        ∫ d, probTvDist (condMirrorPlus p q d) (condMirrorMinus p q d) ∂mu := by
    rw [integral_bernoulliProdMeasure_fintype, integral_bernoulliProdMeasure_fintype,
      tsum_fintype, tsum_fintype, Finset.mul_sum]
    refine Finset.sum_le_sum fun d _ ↦ ?_
    have hw : 0 ≤ ∏ i : Fin n,
        if d i = true then (disagreementVec p q i : ℝ)
        else 1 - (disagreementVec p q i : ℝ) := by
      refine Finset.prod_nonneg fun i _ ↦ ?_
      split_ifs
      · exact (disagreementVec p q i).2.1
      · linarith [(disagreementVec p q i).2.2]
    calc
      (1 / 20 : ℝ) *
          ((∏ i : Fin n, if d i = true then (disagreementVec p q i : ℝ)
            else 1 - (disagreementVec p q i : ℝ)) *
            min 1 (Real.sqrt (weightedDisagreementSum p q d)))
        = (∏ i : Fin n, if d i = true then (disagreementVec p q i : ℝ)
            else 1 - (disagreementVec p q i : ℝ)) *
            ((1 / 20 : ℝ) * min 1 (Real.sqrt (weightedDisagreementSum p q d))) := by ring
      _ ≤ (∏ i : Fin n, if d i = true then (disagreementVec p q i : ℝ)
            else 1 - (disagreementVec p q i : ℝ)) *
            probTvDist (condMirrorPlus p q d) (condMirrorMinus p q d) :=
          mul_le_mul_of_nonneg_left (probTvDist_condMirror_ge p q d) hw
  have hhat := probTvDist_prod_bernoulliProd_eq_integral_condMirror p q
  have hdbl := (doubling_bounds (bernoulliProdMeasure p) (bernoulliProdMeasure q)).2
  linarith

/-- **Theorem 1** of Smirnov (2026): there exists an absolute constant
$c > 0$ such that for every $n \ge 0$ and all $p, q \in [0, 1]^n$,
$$c\,\mathbb{E}\min\{1, \sqrt{G}\}
  \le d_{\mathrm{TV}}(\mathrm{Ber}(p), \mathrm{Ber}(q))
  \le \mathbb{E}\min\{1, \sqrt{G}\}.$$ -/
theorem tv_bernoulliProd_bounds :
    ∃ c > (0 : ℝ), ∀ (n : ℕ) (p q : Fin n → unitInterval),
      c * (∫ d, min 1 (Real.sqrt (weightedDisagreementSum p q d))
        ∂(bernoulliProdMeasure (disagreementVec p q))) ≤
        probTvDist (bernoulliProdMeasure p) (bernoulliProdMeasure q) ∧
      probTvDist (bernoulliProdMeasure p) (bernoulliProdMeasure q) ≤
        ∫ d, min 1 (Real.sqrt (weightedDisagreementSum p q d))
          ∂(bernoulliProdMeasure (disagreementVec p q)) := by
  refine ⟨1 / 40, by norm_num, fun n p q ↦ ?_⟩
  exact ⟨one_fortieth_integral_min_one_sqrt_le_probTvDist_bernoulliProd p q,
    probTvDist_bernoulliProd_le p q⟩

/-- Coordinatewise `[0, 1]^n` statement of Theorem 1 for real-valued
vectors $p, q : \mathrm{Fin}\,n \to \mathbb{R}$ satisfying $p_i, q_i \in [0, 1]$. -/
theorem tv_bernoulliProd_bounds_real :
    ∃ c > (0 : ℝ), ∀ (n : ℕ) (p q : Fin n → ℝ)
      (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1) (hq : ∀ i, q i ∈ Icc (0 : ℝ) 1),
      let p' : Fin n → unitInterval := fun i ↦ ⟨p i, hp i⟩
      let q' : Fin n → unitInterval := fun i ↦ ⟨q i, hq i⟩
      c * (∫ d, min 1 (Real.sqrt (weightedDisagreementSum p' q' d))
        ∂(bernoulliProdMeasure (disagreementVec p' q'))) ≤
        probTvDist (bernoulliProdMeasure p') (bernoulliProdMeasure q') ∧
      probTvDist (bernoulliProdMeasure p') (bernoulliProdMeasure q') ≤
        ∫ d, min 1 (Real.sqrt (weightedDisagreementSum p' q' d))
          ∂(bernoulliProdMeasure (disagreementVec p' q')) := by
  obtain ⟨c, hc, hmain⟩ := tv_bernoulliProd_bounds
  exact ⟨c, hc, fun n p q hp hq ↦ hmain n (fun i ↦ ⟨p i, hp i⟩) (fun i ↦ ⟨q i, hq i⟩)⟩

/-! ### Sharpness of the upper constant $1$ for $n = 1$ -/

/-- For $n = 1$, the total variation distance between $\mathrm{Ber}(p)$ and $\mathrm{Ber}(q)$
equals $|p_0 - q_0|$. -/
theorem tv_bernoulliProd_one_eq_abs_sub (p q : Fin 1 → unitInterval) :
    probTvDist (bernoulliProdMeasure p) (bernoulliProdMeasure q) =
      |(p 0 : ℝ) - (q 0 : ℝ)| := by
  rw [InformationTheory.probTvDist_eq_half_sum_abs]
  have huniv : (Finset.univ : Finset (Fin 1 → Bool)) =
      {fun _ ↦ true, fun _ ↦ false} := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    cases hx : x 0
    · right; ext i; fin_cases i; exact hx
    · left; ext i; fin_cases i; exact hx
  have hne : (fun _ : Fin 1 ↦ true) ≠ (fun _ : Fin 1 ↦ false) := by
    intro h
    exact Bool.noConfusion (congrFun h 0)
  rw [huniv, Finset.sum_pair hne,
    bernoulliProdMeasure_real_singleton, bernoulliProdMeasure_real_singleton,
    bernoulliProdMeasure_real_singleton, bernoulliProdMeasure_real_singleton]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton, ↓reduceIte,
    Bool.false_eq_true]
  have habs : |(1 - (p 0 : ℝ)) - (1 - (q 0 : ℝ))| = |(p 0 : ℝ) - (q 0 : ℝ)| := by
    rw [← abs_neg]
    ring_nf
  rw [habs]
  ring

/-- For $n = 1$, the upper bound $\mathbb{E}\min\{1, \sqrt{G}\}$ also equals $|p_0 - q_0|$,
demonstrating sharpness of the constant $1$ in Theorem 1. -/
theorem integral_min_one_sqrt_one_eq_abs_sub (p q : Fin 1 → unitInterval) :
    ∫ d, min 1 (Real.sqrt (weightedDisagreementSum p q d))
      ∂(bernoulliProdMeasure (disagreementVec p q)) = |(p 0 : ℝ) - (q 0 : ℝ)| := by
  rw [integral_bernoulliProdMeasure_fintype, tsum_fintype]
  have huniv : (Finset.univ : Finset (Fin 1 → Bool)) =
      {fun _ ↦ true, fun _ ↦ false} := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    cases hx : x 0
    · right; ext i; fin_cases i; exact hx
    · left; ext i; fin_cases i; exact hx
  have hne : (fun _ : Fin 1 ↦ true) ≠ (fun _ : Fin 1 ↦ false) := by
    intro h
    exact Bool.noConfusion (congrFun h 0)
  rw [huniv, Finset.sum_pair hne]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton, ↓reduceIte,
    Bool.false_eq_true, weightedDisagreementSum_def, Finset.sum_singleton, Real.sqrt_zero,
    disagreementVec_apply]
  rw [min_eq_right (zero_le_one : (0 : ℝ) ≤ 1),
    Real.sqrt_sq (mirrorAmp_nonneg (p 0) (q 0)),
    min_eq_right (mirrorAmp_le_one (p 0) (q 0)),
    disagreementProb_mul_mirrorAmp]
  ring

/-! ### Lévy density normalization, Laplace transform, and 1D integral equivalence -/

/-- The Lévy density $w(t)$ is integrable on $(0, \infty)$. -/
theorem integrableOn_levyDensity_Ioi : IntegrableOn levyDensity (Ioi (0 : ℝ)) := by
  have hint : IntegrableOn
      (fun t : ℝ ↦ (1 / (2 * Real.sqrt Real.pi)) * (t ^ (-((1 / 2 : ℝ) + 1)) *
        Real.exp (-((1 / 4 : ℝ) / t)))) (Ioi (0 : ℝ)) :=
    (TauCeti.integrableOn_rpow_mul_exp_neg_div_Ioi (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 1 / 4)).const_mul _
  refine IntegrableOn.congr_fun hint (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi
  rw [levyDensity_of_pos ht]
  have hpow : -(3 / 2 : ℝ) = -((1 / 2 : ℝ) + 1) := by norm_num
  have hdiv : 1 / (4 * t) = (1 / 4 : ℝ) / t := by ring
  rw [hpow, hdiv]
  ring

/-- The Lévy density $w(t)$ integrates to $1$ on $(0, \infty)$. -/
theorem integral_levyDensity_Ioi : ∫ t in Ioi (0 : ℝ), levyDensity t = 1 := by
  have hcongr : ∫ t in Ioi (0 : ℝ), levyDensity t =
      (1 / (2 * Real.sqrt Real.pi)) *
        ∫ t in Ioi (0 : ℝ), t ^ (-((1 / 2 : ℝ) + 1)) * Real.exp (-((1 / 4 : ℝ) / t)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    rw [levyDensity_of_pos ht]
    have hpow : -(3 / 2 : ℝ) = -((1 / 2 : ℝ) + 1) := by norm_num
    have hdiv : 1 / (4 * t) = (1 / 4 : ℝ) / t := by ring
    rw [hpow, hdiv]
    ring
  rw [hcongr, TauCeti.integral_rpow_mul_exp_neg_div_Ioi (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 4), Real.Gamma_one_half_eq]
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hfour : (1 / (1 / 4 : ℝ)) ^ (1 / 2 : ℝ) = 2 := by
    rw [show (1 / (1 / 4 : ℝ)) = (4 : ℝ) by norm_num, ← Real.sqrt_eq_rpow, hsqrt4]
  rw [hfour]
  have hpi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  field_simp [hpi]

/-- For every $u \ge 0$, $t \mapsto w(t) e^{-t u}$ is integrable on $(0, \infty)$. -/
theorem integrableOn_levyDensity_mul_exp_Ioi {u : ℝ} (hu : 0 ≤ u) :
    IntegrableOn (fun t : ℝ ↦ levyDensity t * Real.exp (-t * u)) (Ioi (0 : ℝ)) := by
  refine integrableOn_levyDensity_Ioi.mono' ?_ ?_
  · exact (measurable_levyDensity.mul (by fun_prop)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    rw [Real.norm_of_nonneg (mul_nonneg (levyDensity_nonneg t) (Real.exp_nonneg _))]
    have hexp : Real.exp (-t * u) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    exact mul_le_of_le_one_right (levyDensity_nonneg t) hexp

private lemma integral_rpow_inv_involution {u : ℝ} (hu : 0 < u) :
    ∫ t in Ioi (0 : ℝ), t ^ (-(3 / 2 : ℝ)) * Real.exp (-1 / (4 * t) - u * t) =
      2 * Real.sqrt u *
        ∫ t in Ioi (0 : ℝ), t ^ (-(1 / 2 : ℝ)) * Real.exp (-1 / (4 * t) - u * t) := by
  let g : ℝ → ℝ := fun s ↦ 1 / (4 * u * s)
  have hg_inj : InjOn g (Ioi (0 : ℝ)) := by
    intro x hx y hy hxy
    dsimp [g] at hxy
    have hu_ne : 4 * u ≠ 0 := by linarith
    have hx_ne : (x : ℝ) ≠ 0 := ne_of_gt hx
    have hy_ne : (y : ℝ) ≠ 0 := ne_of_gt hy
    field_simp [hu_ne, hx_ne, hy_ne] at hxy
    linarith
  have hg_img : g '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext t
    simp only [mem_image, mem_Ioi]
    constructor
    · rintro ⟨s, hs, rfl⟩
      dsimp [g]
      positivity
    · intro ht
      refine ⟨1 / (4 * u * t), by positivity, ?_⟩
      dsimp [g]
      have hu_ne : 4 * u ≠ 0 := by linarith
      have ht_ne : t ≠ 0 := ne_of_gt ht
      field_simp [hu_ne, ht_ne]
  have hg_deriv : ∀ s ∈ Ioi (0 : ℝ),
      HasDerivWithinAt g (-(1 / (4 * u * s ^ 2))) (Ioi (0 : ℝ)) s := by
    intro s (hs : 0 < s)
    have h1 : HasDerivAt (fun x : ℝ ↦ (4 * u * x)⁻¹) (-(4 * u * 1) / (4 * u * s) ^ 2) s := by
      have hlin : HasDerivAt (fun x : ℝ ↦ 4 * u * x) (4 * u * 1) s :=
        (hasDerivAt_id s).const_mul (4 * u)
      exact hlin.inv (by positivity)
    have h2 : HasDerivAt g (-(1 / (4 * u * s ^ 2))) s := by
      convert h1 using 1
      · ext x; simp [g, one_div]
      · have hu_ne : 4 * u ≠ 0 := by linarith
        have hs_ne : s ≠ 0 := ne_of_gt hs
        field_simp [hu_ne, hs_ne]
    exact h2.hasDerivWithinAt
  have hcov := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioi hg_deriv hg_inj
    (fun t : ℝ ↦ t ^ (-(3 / 2 : ℝ)) * Real.exp (-1 / (4 * t) - u * t))
  rw [hg_img] at hcov
  rw [hcov, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
  have habs : |-(1 / (4 * u * s ^ 2))| = 1 / (4 * u * s ^ 2) := by
    rw [abs_neg, abs_of_pos (by positivity)]
  rw [habs, smul_eq_mul]
  have hpow : (g s) ^ (-(3 / 2 : ℝ)) = (4 * u) ^ (3 / 2 : ℝ) * s ^ (3 / 2 : ℝ) := by
    dsimp [g]
    rw [one_div, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
      neg_neg, Real.mul_rpow (by positivity) (by positivity)]
  have hexp : -1 / (4 * g s) - u * g s = -1 / (4 * s) - u * s := by
    dsimp [g]
    have hu_ne : u ≠ 0 := ne_of_gt hu
    have hs_ne : s ≠ 0 := ne_of_gt hs
    field_simp [hu_ne, hs_ne]
    ring
  have hs_pow : s ^ (3 / 2 : ℝ) * s ^ (-(2 : ℝ)) = s ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_add hs]
    norm_num
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h4u : (4 * u) ^ (3 / 2 : ℝ) * (4 * u)⁻¹ = 2 * Real.sqrt u := by
    have h1 : (4 * u) ^ (3 / 2 : ℝ) * (4 * u)⁻¹ = (4 * u) ^ (1 / 2 : ℝ) := by
      conv_rhs => rw [show (1 / 2 : ℝ) = 3 / 2 + (-1) by norm_num]
      rw [Real.rpow_add (by positivity), Real.rpow_neg_one]
    rw [h1, ← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num), hsqrt4]
  have hs2 : 1 / (4 * u * s ^ 2) = (4 * u)⁻¹ * s ^ (-(2 : ℝ)) := by
    rw [Real.rpow_neg (le_of_lt hs), Real.rpow_two]
    ring
  rw [hpow, hexp]
  calc
    1 / (4 * u * s ^ 2) * ((4 * u) ^ (3 / 2 : ℝ) * s ^ (3 / 2 : ℝ) *
        Real.exp (-1 / (4 * s) - u * s))
      = ((4 * u) ^ (3 / 2 : ℝ) * (4 * u)⁻¹) * (s ^ (3 / 2 : ℝ) * s ^ (-(2 : ℝ))) *
          Real.exp (-1 / (4 * s) - u * s) := by rw [hs2]; ring
    _ = 2 * Real.sqrt u * (s ^ (-(1 / 2 : ℝ)) * Real.exp (-1 / (4 * s) - u * s)) := by
          rw [h4u, hs_pow]; ring

private lemma integral_levy_gaussian_subst {u : ℝ} (hu : 0 < u) :
    ∫ t in Ioi (0 : ℝ),
      ((1 / 4 : ℝ) * (t ^ (-(3 / 2 : ℝ)) + 2 * Real.sqrt u * t ^ (-(1 / 2 : ℝ)))) *
        Real.exp (-1 / (4 * t) - u * t) =
      Real.sqrt Real.pi * Real.exp (-Real.sqrt u) := by
  set c := Real.sqrt u
  have hc_pos : 0 < c := Real.sqrt_pos.mpr hu
  have hc_sq : c ^ 2 = u := Real.sq_sqrt (le_of_lt hu)
  have hsq_deriv : ∀ s ∈ Ioi (0 : ℝ),
      HasDerivWithinAt (fun x : ℝ ↦ x ^ 2) (2 * s) (Ioi (0 : ℝ)) s := by
    intro s _
    have hmul : HasDerivAt (fun x : ℝ ↦ x * x) (1 * s + s * 1) s :=
      (hasDerivAt_id s).mul (hasDerivAt_id s)
    have hpow : (fun x : ℝ ↦ x ^ 2) = (fun x : ℝ ↦ x * x) := by
      ext x; ring
    rw [hpow]
    convert hmul.hasDerivWithinAt using 1
    ring
  have hsq_inj : InjOn (fun x : ℝ ↦ x ^ 2) (Ioi (0 : ℝ)) := by
    intro x hx y hy hxy
    have hx' : 0 ≤ x := le_of_lt hx
    have hy' : 0 ≤ y := le_of_lt hy
    nlinarith
  have hsq_img : (fun x : ℝ ↦ x ^ 2) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext t
    simp only [mem_image, mem_Ioi]
    constructor
    · rintro ⟨s, hs, rfl⟩; positivity
    · intro ht; exact ⟨Real.sqrt t, Real.sqrt_pos.mpr ht, Real.sq_sqrt (le_of_lt ht)⟩
  have hcov1 := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioi hsq_deriv hsq_inj
    (fun t : ℝ ↦ ((1 / 4 : ℝ) * (t ^ (-(3 / 2 : ℝ)) + 2 * c * t ^ (-(1 / 2 : ℝ)))) *
      Real.exp (-1 / (4 * t) - u * t))
  rw [hsq_img] at hcov1
  have hstep1 : ∫ t in Ioi (0 : ℝ),
      ((1 / 4 : ℝ) * (t ^ (-(3 / 2 : ℝ)) + 2 * c * t ^ (-(1 / 2 : ℝ)))) *
        Real.exp (-1 / (4 * t) - u * t) =
      ∫ s in Ioi (0 : ℝ),
        (c + 1 / (2 * s ^ 2)) * Real.exp (-1 / (4 * s ^ 2) - u * s ^ 2) := by
    rw [hcov1]
    refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
    rw [abs_of_pos (by positivity), smul_eq_mul]
    have hs_ne : s ≠ 0 := ne_of_gt hs
    have hp1 : (s ^ 2) ^ (-(3 / 2 : ℝ)) = s⁻¹ ^ 3 := by
      have hcast : ((2 : ℕ) : ℝ) * -(3 / 2 : ℝ) = -(3 : ℝ) := by norm_num
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hs), hcast,
        Real.rpow_neg (le_of_lt hs), ← Real.rpow_natCast, Real.rpow_natCast, inv_pow]
      norm_cast
    have hp2 : (s ^ 2) ^ (-(1 / 2 : ℝ)) = s⁻¹ := by
      have hcast : ((2 : ℕ) : ℝ) * -(1 / 2 : ℝ) = -(1 : ℝ) := by norm_num
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hs), hcast, Real.rpow_neg_one]
    rw [hp1, hp2]
    field_simp [hs_ne]
    ring
  let φ : ℝ → ℝ := fun s ↦ c * s - (2 * s)⁻¹
  have hφ_deriv : ∀ s ∈ Ioi (0 : ℝ),
      HasDerivWithinAt φ (c + 1 / (2 * s ^ 2)) (Ioi (0 : ℝ)) s := by
    intro s (hs : 0 < s)
    have hs_ne : s ≠ 0 := ne_of_gt hs
    have h2s_ne : 2 * s ≠ 0 := mul_ne_zero two_ne_zero hs_ne
    have h1 : HasDerivAt (fun x : ℝ ↦ c * x) (c * 1) s := (hasDerivAt_id s).const_mul c
    have h2 : HasDerivAt (fun x : ℝ ↦ (2 * x)⁻¹) (-(2 * 1) / (2 * s) ^ 2) s :=
      ((hasDerivAt_id s).const_mul 2).inv h2s_ne
    have h3 : HasDerivAt φ (c * 1 - -(2 * 1) / (2 * s) ^ 2) s := h1.sub h2
    have hval : c * 1 - -(2 * 1) / (2 * s) ^ 2 = c + 1 / (2 * s ^ 2) := by
      field_simp [hs_ne]
      ring
    rw [hval] at h3
    exact h3.hasDerivWithinAt
  have hφ_strict : StrictMonoOn φ (Ioi (0 : ℝ)) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (f' := fun s ↦ c + 1 / (2 * s ^ 2))
      (convex_Ioi 0) (fun s hs ↦ (hφ_deriv s hs).continuousWithinAt)
      (fun s hs ↦ (hφ_deriv s (interior_subset hs)).mono interior_subset) fun s hs ↦ ?_
    simp only [interior_Ioi, mem_Ioi] at hs
    positivity
  have hφ_img : φ '' Ioi (0 : ℝ) = univ := by
    ext y
    simp only [mem_image, mem_Ioi, mem_univ, iff_true]
    have hdisc : 0 < y ^ 2 + 2 * c := by positivity
    let s := (y + Real.sqrt (y ^ 2 + 2 * c)) / (2 * c)
    have hs_pos : 0 < s := by
      dsimp [s]
      have hlt : |y| < Real.sqrt (y ^ 2 + 2 * c) := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_lt_sqrt (sq_nonneg y) (by linarith)
      have hneg : -y ≤ |y| := neg_le_abs y
      have hnum : 0 < y + Real.sqrt (y ^ 2 + 2 * c) := by linarith
      positivity
    refine ⟨s, hs_pos, ?_⟩
    dsimp [φ]
    have hs_ne : s ≠ 0 := ne_of_gt hs_pos
    have hc_ne : c ≠ 0 := ne_of_gt hc_pos
    have hsq : Real.sqrt (y ^ 2 + 2 * c) ^ 2 = y ^ 2 + 2 * c :=
      Real.sq_sqrt (le_of_lt hdisc)
    have hquad : 2 * c * s ^ 2 - 2 * y * s - 1 = 0 := by
      dsimp [s]
      field_simp [hc_ne]
      nlinarith [hsq]
    field_simp [hs_ne]
    linarith [hquad]
  have hcov2 := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioi hφ_deriv hφ_strict.injOn (fun y : ℝ ↦ Real.exp (-1 * y ^ 2))
  rw [hφ_img, Measure.restrict_univ, integral_gaussian 1, div_one] at hcov2
  rw [hstep1]
  have hscale : ∫ s in Ioi (0 : ℝ),
      (c + 1 / (2 * s ^ 2)) * Real.exp (-1 / (4 * s ^ 2) - u * s ^ 2) =
      Real.exp (-c) * ∫ s in Ioi (0 : ℝ),
        |c + 1 / (2 * s ^ 2)| • Real.exp (-1 * (φ s) ^ 2) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
    have hpos : 0 < c + 1 / (2 * s ^ 2) := by positivity
    rw [abs_of_pos hpos, smul_eq_mul]
    have hs_ne : s ≠ 0 := ne_of_gt hs
    have hquad : -c + -1 * (φ s) ^ 2 = -1 / (4 * s ^ 2) - u * s ^ 2 := by
      dsimp [φ]
      rw [← hc_sq]
      field_simp [hs_ne]
      ring
    calc
      (c + 1 / (2 * s ^ 2)) * Real.exp (-1 / (4 * s ^ 2) - u * s ^ 2)
        = Real.exp (-c) * ((c + 1 / (2 * s ^ 2)) * Real.exp (-1 * (φ s) ^ 2)) := by
            rw [← mul_assoc, mul_comm (Real.exp (-c)), mul_assoc, ← Real.exp_add, hquad]
      _ = _ := rfl
  rw [hscale, ← hcov2, mul_comm]

/-- **Laplace transform of the Lévy density**: for every $u \ge 0$,
$$\int_0^\infty w(t)\,e^{-t u}\,dt = e^{-\sqrt{u}}.$$ -/
theorem integral_levyDensity_mul_exp_Ioi {u : ℝ} (hu : 0 ≤ u) :
    ∫ t in Ioi (0 : ℝ), levyDensity t * Real.exp (-t * u) = Real.exp (-Real.sqrt u) := by
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · simp [integral_levyDensity_Ioi]
  · have h1 := integral_rpow_inv_involution hu_pos
    have h2 := integral_levy_gaussian_subst hu_pos
    have h_int1 : IntegrableOn
        (fun t : ℝ ↦ t ^ (-(3 / 2 : ℝ)) * Real.exp (-1 / (4 * t) - u * t)) (Ioi (0 : ℝ)) := by
      have h := (integrableOn_levyDensity_mul_exp_Ioi hu).const_mul (2 * Real.sqrt Real.pi)
      refine IntegrableOn.congr_fun h (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi
      rw [levyDensity_of_pos ht]
      have hpi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
      have hexp : Real.exp (-(1 / (4 * t))) * Real.exp (-t * u) =
          Real.exp (-1 / (4 * t) - u * t) := by
        rw [← Real.exp_add]
        ring_nf
      calc
        2 * Real.sqrt Real.pi *
            (1 / (2 * Real.sqrt Real.pi) * t ^ (-(3 / 2 : ℝ)) *
              Real.exp (-(1 / (4 * t))) * Real.exp (-t * u))
          = t ^ (-(3 / 2 : ℝ)) * (Real.exp (-(1 / (4 * t))) * Real.exp (-t * u)) := by
              field_simp [hpi]
        _ = t ^ (-(3 / 2 : ℝ)) * Real.exp (-1 / (4 * t) - u * t) := by rw [hexp]
    have h_int2 : IntegrableOn
        (fun t : ℝ ↦ 2 * Real.sqrt u * t ^ (-(1 / 2 : ℝ)) * Real.exp (-1 / (4 * t) - u * t))
        (Ioi (0 : ℝ)) := by
      have h := (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi
        (by norm_num : (0 : ℝ) < 1 / 2) hu_pos).const_mul (2 * Real.sqrt u)
      refine h.mono' ?_ ?_
      · fun_prop
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
        rw [Real.norm_of_nonneg (by positivity)]
        have hneg_div : -1 / (4 * t) < 0 := div_neg_of_neg_of_pos (by norm_num) (by positivity)
        have hexp1 : Real.exp (-1 / (4 * t) - u * t) ≤ Real.exp (-(u * t)) :=
          Real.exp_le_exp.mpr (by linarith)
        have hpow : t ^ (-(1 / 2 : ℝ)) = t ^ ((1 / 2 : ℝ) - 1) := by norm_num
        rw [hpow]
        calc
          2 * Real.sqrt u * t ^ ((1 / 2 : ℝ) - 1) * Real.exp (-1 / (4 * t) - u * t)
            ≤ 2 * Real.sqrt u * t ^ ((1 / 2 : ℝ) - 1) * Real.exp (-(u * t)) :=
              mul_le_mul_of_nonneg_left hexp1 (by positivity)
          _ = 2 * Real.sqrt u * (t ^ ((1 / 2 : ℝ) - 1) * Real.exp (-(u * t))) := by ring
    have hsplit : ∫ t in Ioi (0 : ℝ),
        ((1 / 4 : ℝ) * (t ^ (-(3 / 2 : ℝ)) + 2 * Real.sqrt u * t ^ (-(1 / 2 : ℝ)))) *
          Real.exp (-1 / (4 * t) - u * t) =
        (1 / 4 : ℝ) *
          ((∫ t in Ioi (0 : ℝ), t ^ (-(3 / 2 : ℝ)) * Real.exp (-1 / (4 * t) - u * t)) +
           (∫ t in Ioi (0 : ℝ),
             2 * Real.sqrt u * t ^ (-(1 / 2 : ℝ)) * Real.exp (-1 / (4 * t) - u * t))) := by
      rw [← integral_add h_int1 h_int2, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      ring
    have hmul2 : ∫ t in Ioi (0 : ℝ),
        2 * Real.sqrt u * t ^ (-(1 / 2 : ℝ)) * Real.exp (-1 / (4 * t) - u * t) =
        2 * Real.sqrt u *
          ∫ t in Ioi (0 : ℝ), t ^ (-(1 / 2 : ℝ)) * Real.exp (-1 / (4 * t) - u * t) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      ring
    rw [hsplit, hmul2, ← h1] at h2
    have hI : ∫ t in Ioi (0 : ℝ),
        t ^ (-(3 / 2 : ℝ)) * Real.exp (-1 / (4 * t) - u * t) =
        2 * Real.sqrt Real.pi * Real.exp (-Real.sqrt u) := by
      linarith
    have hcongr : ∫ t in Ioi (0 : ℝ), levyDensity t * Real.exp (-t * u) =
        (1 / (2 * Real.sqrt Real.pi)) *
          ∫ t in Ioi (0 : ℝ), t ^ (-(3 / 2 : ℝ)) * Real.exp (-1 / (4 * t) - u * t) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
      rw [levyDensity_of_pos ht]
      have hexp : Real.exp (-(1 / (4 * t))) * Real.exp (-t * u) =
          Real.exp (-1 / (4 * t) - u * t) := by
        rw [← Real.exp_add]
        ring_nf
      calc
        1 / (2 * Real.sqrt Real.pi) * t ^ (-(3 / 2 : ℝ)) *
            Real.exp (-(1 / (4 * t))) * Real.exp (-t * u)
          = 1 / (2 * Real.sqrt Real.pi) * (t ^ (-(3 / 2 : ℝ)) *
              (Real.exp (-(1 / (4 * t))) * Real.exp (-t * u))) := by ring
        _ = 1 / (2 * Real.sqrt Real.pi) *
              (t ^ (-(3 / 2 : ℝ)) * Real.exp (-1 / (4 * t) - u * t)) := by rw [hexp]
    rw [hcongr, hI]
    have hpi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
    field_simp [hpi]

/-- Elementary two-sided equivalence $\min\{1, u\} \asymp 1 - e^{-u}$ on $[0, \infty)$:
$(1 - e^{-1})\min\{1, u\} \le 1 - e^{-u} \le \min\{1, u\}$. -/
theorem min_one_asymp_one_sub_exp {u : ℝ} (hu : 0 ≤ u) :
    (1 - Real.exp (-1)) * min 1 u ≤ 1 - Real.exp (-u) ∧ 1 - Real.exp (-u) ≤ min 1 u := by
  constructor
  · rcases le_total u 1 with hu1 | hu1
    · rw [min_eq_right hu1]
      have hconv := convexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ (-1 : ℝ))
        (by linarith : (0 : ℝ) ≤ 1 - u) hu (by ring : (1 - u) + u = 1)
      simp only [smul_eq_mul, mul_zero, mul_neg, mul_one, zero_add, Real.exp_zero] at hconv
      linarith
    · rw [min_eq_left hu1]
      have hexp : Real.exp (-u) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
      linarith
  · apply le_min
    · have : 0 ≤ Real.exp (-u) := Real.exp_nonneg _
      linarith
    · have := Real.add_one_le_exp (-u)
      linarith

private lemma prod_bernoulli_exp_weighted_sum {n : ℕ} (p q : Fin n → unitInterval) (t : ℝ) :
    ∑ d : Fin n → Bool,
      (∏ i : Fin n, if d i = true then (disagreementVec p q i : ℝ)
        else 1 - (disagreementVec p q i : ℝ)) *
        Real.exp (-t * weightedDisagreementSum p q d) =
      ∏ i : Fin n, (1 - (disagreementProb (p i) (q i) : ℝ) +
        (disagreementProb (p i) (q i) : ℝ) * Real.exp (-t * mirrorAmp (p i) (q i) ^ 2)) := by
  let f : Fin n → Bool → ℝ := fun i b ↦
    if b = true then
      (disagreementProb (p i) (q i) : ℝ) * Real.exp (-t * mirrorAmp (p i) (q i) ^ 2)
    else 1 - (disagreementProb (p i) (q i) : ℝ)
  have hterm (d : Fin n → Bool) :
      (∏ i : Fin n, if d i = true then (disagreementVec p q i : ℝ)
        else 1 - (disagreementVec p q i : ℝ)) *
        Real.exp (-t * weightedDisagreementSum p q d) =
      ∏ i : Fin n, f i (d i) := by
    rw [weightedDisagreementSum_def, Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    dsimp [f]
    cases hd : d i
    · simp
    · simp
  simp_rw [hterm]
  rw [← Fintype.prod_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_bool]
  simp only [f, ↓reduceIte, Bool.false_eq_true]
  ring

private lemma setIntegral_finset_sum_Ioi {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, IntegrableOn (f i) (Ioi (0 : ℝ))) :
    ∫ t in Ioi (0 : ℝ), ∑ i ∈ s, f i t = ∑ i ∈ s, ∫ t in Ioi (0 : ℝ), f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hsum_ins : (fun t ↦ ∑ i ∈ insert a s, f i t) = (fun t ↦ f a t + ∑ i ∈ s, f i t) := by
      ext t
      exact Finset.sum_insert ha
    have hfa : IntegrableOn (f a) (Ioi (0 : ℝ)) := hf a (Finset.mem_insert_self a s)
    have hfs : IntegrableOn (fun t ↦ ∑ i ∈ s, f i t) (Ioi (0 : ℝ)) := by
      have hs_sub : ∀ k ∈ s, IntegrableOn (f k) (Ioi (0 : ℝ)) :=
        fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)
      clear ih hf ha hsum_ins
      induction s using Finset.induction_on with
      | empty => simp
      | @insert b t hb ih2 =>
        have hfb : IntegrableOn (f b) (Ioi (0 : ℝ)) :=
          hs_sub b (Finset.mem_insert_self b t)
        have hft : IntegrableOn (fun x ↦ ∑ i ∈ t, f i x) (Ioi (0 : ℝ)) :=
          ih2 (fun (k : ι) hk ↦ hs_sub k (Finset.mem_insert_of_mem hk))
        refine IntegrableOn.congr_fun (hfb.add hft) (fun x _ ↦ ?_) measurableSet_Ioi
        exact (Finset.sum_insert (f := fun i ↦ f i x) hb).symm
    rw [hsum_ins, integral_add hfa hfs, Finset.sum_insert ha,
      ih (fun (k : ι) hk ↦ hf k (Finset.mem_insert_of_mem hk))]

/-- Identity relating $\mathbb{E}[1 - e^{-\sqrt{G}}]$ to the one-dimensional Lévy integral
score (`\label{int_TV}`, main.tex:200–206). -/
theorem integral_one_sub_exp_sqrt_eq_levyIntegralScore {n : ℕ}
    (p q : Fin n → unitInterval) :
    ∫ d, (1 - Real.exp (-Real.sqrt (weightedDisagreementSum p q d)))
      ∂(bernoulliProdMeasure (disagreementVec p q)) = levyIntegralScore p q := by
  rw [integral_bernoulliProdMeasure_fintype, tsum_fintype, levyIntegralScore_def]
  have hterm (d : Fin n → Bool) :
      (∏ i : Fin n, if d i = true then (disagreementVec p q i : ℝ)
        else 1 - (disagreementVec p q i : ℝ)) *
        (1 - Real.exp (-Real.sqrt (weightedDisagreementSum p q d))) =
      ∫ t in Ioi (0 : ℝ),
        (∏ i : Fin n, if d i = true then (disagreementVec p q i : ℝ)
          else 1 - (disagreementVec p q i : ℝ)) *
          (levyDensity t * (1 - Real.exp (-t * weightedDisagreementSum p q d))) := by
    rw [integral_const_mul]
    refine congrArg _ ?_
    have hG : 0 ≤ weightedDisagreementSum p q d := weightedDisagreementSum_nonneg p q d
    have hsub : ∫ t in Ioi (0 : ℝ),
        levyDensity t * (1 - Real.exp (-t * weightedDisagreementSum p q d)) =
        (∫ t in Ioi (0 : ℝ), levyDensity t) -
          (∫ t in Ioi (0 : ℝ), levyDensity t * Real.exp (-t * weightedDisagreementSum p q d)) := by
      have hsub' := integral_sub integrableOn_levyDensity_Ioi
        (integrableOn_levyDensity_mul_exp_Ioi hG)
      rw [← hsub']
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      ring
    rw [hsub, integral_levyDensity_Ioi, integral_levyDensity_mul_exp_Ioi hG]
  simp_rw [hterm]
  have hint : ∀ d ∈ (Finset.univ : Finset (Fin n → Bool)),
      IntegrableOn (fun t : ℝ ↦
        (∏ i : Fin n, if d i = true then (disagreementVec p q i : ℝ)
          else 1 - (disagreementVec p q i : ℝ)) *
          (levyDensity t * (1 - Real.exp (-t * weightedDisagreementSum p q d))))
        (Ioi (0 : ℝ)) := by
    intro d _
    have hG : 0 ≤ weightedDisagreementSum p q d := weightedDisagreementSum_nonneg p q d
    have hsub := integrableOn_levyDensity_Ioi.sub (integrableOn_levyDensity_mul_exp_Ioi hG)
    let c_d : ℝ := ∏ i : Fin n,
      if d i = true then (disagreementVec p q i : ℝ) else 1 - (disagreementVec p q i : ℝ)
    refine IntegrableOn.congr_fun (hsub.const_mul c_d) (fun t _ ↦ ?_) measurableSet_Ioi
    dsimp [c_d]
    ring
  rw [← setIntegral_finset_sum_Ioi Finset.univ _ hint]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  have hsum_w : ∑ d : Fin n → Bool,
      (∏ i : Fin n, if d i = true then (disagreementVec p q i : ℝ)
        else 1 - (disagreementVec p q i : ℝ)) = 1 := by
    let g : Fin n → Bool → ℝ := fun i b ↦
      if b = true then (disagreementVec p q i : ℝ) else 1 - (disagreementVec p q i : ℝ)
    change ∑ d : Fin n → Bool, ∏ i : Fin n, g i (d i) = 1
    rw [← Fintype.prod_sum]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    rw [Fintype.sum_bool]
    simp [g]
  calc
    ∑ d : Fin n → Bool,
        (∏ i : Fin n, if d i = true then (disagreementVec p q i : ℝ)
          else 1 - (disagreementVec p q i : ℝ)) *
          (levyDensity t * (1 - Real.exp (-t * weightedDisagreementSum p q d)))
      = ∑ d : Fin n → Bool,
          (levyDensity t *
            (∏ i : Fin n, if d i = true then (disagreementVec p q i : ℝ)
              else 1 - (disagreementVec p q i : ℝ)) -
           levyDensity t *
            ((∏ i : Fin n, if d i = true then (disagreementVec p q i : ℝ)
              else 1 - (disagreementVec p q i : ℝ)) *
              Real.exp (-t * weightedDisagreementSum p q d))) := by
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          ring
    _ = levyDensity t *
          ((∑ d : Fin n → Bool,
            ∏ i : Fin n, if d i = true then (disagreementVec p q i : ℝ)
              else 1 - (disagreementVec p q i : ℝ)) -
           (∑ d : Fin n → Bool,
            (∏ i : Fin n, if d i = true then (disagreementVec p q i : ℝ)
              else 1 - (disagreementVec p q i : ℝ)) *
              Real.exp (-t * weightedDisagreementSum p q d))) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← mul_sub]
    _ = levyDensity t * (1 - ∏ i : Fin n,
          (1 - (disagreementProb (p i) (q i) : ℝ) +
            (disagreementProb (p i) (q i) : ℝ) *
              Real.exp (-t * mirrorAmp (p i) (q i) ^ 2))) := by
          rw [hsum_w, prod_bernoulli_exp_weighted_sum]

/-- **One-dimensional integral equivalence**: there exist absolute
constants $c_1, c_2 > 0$ such that for all $n \ge 0$ and all $p, q \in [0, 1]^n$,
$c_1 \int_0^\infty w(t)(1 - \prod_{i=1}^n (1 - \lambda_i + \lambda_i e^{-t a_i^2}))\,dt$
and $c_2 \int_0^\infty w(t)(1 - \prod_{i=1}^n (1 - \lambda_i + \lambda_i e^{-t a_i^2}))\,dt$
bound $d_{\mathrm{TV}}(\mathrm{Ber}(p), \mathrm{Ber}(q))$ from below and above. -/
theorem tv_bernoulliProd_integral_equiv :
    ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∀ (n : ℕ) (p q : Fin n → unitInterval),
      c₁ * levyIntegralScore p q ≤
        probTvDist (bernoulliProdMeasure p) (bernoulliProdMeasure q) ∧
      probTvDist (bernoulliProdMeasure p) (bernoulliProdMeasure q) ≤
        c₂ * levyIntegralScore p q := by
  have hc_pos : 0 < 1 - Real.exp (-1) := by
    have : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  refine ⟨1 / 40, by norm_num, (1 - Real.exp (-1))⁻¹, inv_pos.mpr hc_pos, fun n p q ↦ ?_⟩
  set mu := bernoulliProdMeasure (disagreementVec p q)
  have hcomp :
      (1 - Real.exp (-1)) *
        (∫ d, min 1 (Real.sqrt (weightedDisagreementSum p q d)) ∂mu) ≤
        ∫ d, (1 - Real.exp (-Real.sqrt (weightedDisagreementSum p q d))) ∂mu ∧
      ∫ d, (1 - Real.exp (-Real.sqrt (weightedDisagreementSum p q d))) ∂mu ≤
        ∫ d, min 1 (Real.sqrt (weightedDisagreementSum p q d)) ∂mu := by
    rw [integral_bernoulliProdMeasure_fintype, integral_bernoulliProdMeasure_fintype,
      tsum_fintype, tsum_fintype, Finset.mul_sum]
    constructor
    · refine Finset.sum_le_sum fun d _ ↦ ?_
      have hw : 0 ≤ ∏ i : Fin n,
          if d i = true then (disagreementVec p q i : ℝ)
          else 1 - (disagreementVec p q i : ℝ) := by
        refine Finset.prod_nonneg fun i _ ↦ ?_
        split_ifs
        · exact (disagreementVec p q i).2.1
        · linarith [(disagreementVec p q i).2.2]
      have hpt := (min_one_asymp_one_sub_exp (Real.sqrt_nonneg (weightedDisagreementSum p q d))).1
      calc
        (1 - Real.exp (-1)) *
            ((∏ i : Fin n, if d i = true then (disagreementVec p q i : ℝ)
              else 1 - (disagreementVec p q i : ℝ)) *
              min 1 (Real.sqrt (weightedDisagreementSum p q d)))
          = (∏ i : Fin n, if d i = true then (disagreementVec p q i : ℝ)
              else 1 - (disagreementVec p q i : ℝ)) *
              ((1 - Real.exp (-1)) * min 1 (Real.sqrt (weightedDisagreementSum p q d))) := by
            ring
        _ ≤ (∏ i : Fin n, if d i = true then (disagreementVec p q i : ℝ)
              else 1 - (disagreementVec p q i : ℝ)) *
              (1 - Real.exp (-Real.sqrt (weightedDisagreementSum p q d))) :=
            mul_le_mul_of_nonneg_left hpt hw
    · refine Finset.sum_le_sum fun d _ ↦ ?_
      have hw : 0 ≤ ∏ i : Fin n,
          if d i = true then (disagreementVec p q i : ℝ)
          else 1 - (disagreementVec p q i : ℝ) := by
        refine Finset.prod_nonneg fun i _ ↦ ?_
        split_ifs
        · exact (disagreementVec p q i).2.1
        · linarith [(disagreementVec p q i).2.2]
      have hpt := (min_one_asymp_one_sub_exp (Real.sqrt_nonneg (weightedDisagreementSum p q d))).2
      exact mul_le_mul_of_nonneg_left hpt hw
  rw [integral_one_sub_exp_sqrt_eq_levyIntegralScore] at hcomp
  constructor
  · have hlow := one_fortieth_integral_min_one_sqrt_le_probTvDist_bernoulliProd p q
    have hle : levyIntegralScore p q ≤
        ∫ d, min 1 (Real.sqrt (weightedDisagreementSum p q d)) ∂mu := hcomp.2
    linarith
  · have hup := probTvDist_bernoulliProd_le p q
    have hmul : ∫ d, min 1 (Real.sqrt (weightedDisagreementSum p q d)) ∂mu ≤
        (1 - Real.exp (-1))⁻¹ * levyIntegralScore p q := by
      rw [le_inv_mul_iff₀ hc_pos]
      exact hcomp.1
    linarith

/-! ### Non-vacuity witness on a non-degenerate product Bernoulli pair -/

private lemma sum_fin2_bool_eq (f : (Fin 2 → Bool) → ℝ) :
    ∑ d : Fin 2 → Bool, f d =
      f (fun i ↦ if i = 0 then true else true) +
      f (fun i ↦ if i = 0 then true else false) +
      f (fun i ↦ if i = 0 then false else true) +
      f (fun i ↦ if i = 0 then false else false) := by
  let e : Bool × Bool ≃ (Fin 2 → Bool) :=
    { toFun := fun b i ↦ if i = 0 then b.1 else b.2
      invFun := fun d ↦ (d 0, d 1)
      left_inv := fun ⟨b1, b2⟩ ↦ rfl
      right_inv := fun d ↦ by ext i; fin_cases i <;> rfl }
  rw [← Equiv.sum_comp e f, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, e, Equiv.coe_fn_mk]
  ring

/-- Non-vacuity witness showing that the total variation distance, expectation score, and
Lévy integral score are all strictly positive on a concrete non-degenerate two-coordinate
product Bernoulli pair $p = (1/2, 1/4)$, $q = (1/4, 1/2)$. -/
theorem exists_bernoulliProd_tv_bounds_pos :
    ∃ (p q : Fin 2 → unitInterval),
      0 < probTvDist (bernoulliProdMeasure p) (bernoulliProdMeasure q) ∧
      0 < (∫ d, min 1 (Real.sqrt (weightedDisagreementSum p q d))
        ∂(bernoulliProdMeasure (disagreementVec p q))) ∧
      0 < levyIntegralScore p q := by
  let p0 : unitInterval := ⟨1 / 2, ⟨by norm_num, by norm_num⟩⟩
  let q0 : unitInterval := ⟨1 / 4, ⟨by norm_num, by norm_num⟩⟩
  have hp0 : (p0 : ℝ) = 1 / 2 := rfl
  have hq0 : (q0 : ℝ) = 1 / 4 := rfl
  let p : Fin 2 → unitInterval := fun i ↦ if i = 0 then p0 else q0
  let q : Fin 2 → unitInterval := fun i ↦ if i = 0 then q0 else p0
  have htv : probTvDist (bernoulliProdMeasure p) (bernoulliProdMeasure q) = 1 / 4 := by
    rw [InformationTheory.probTvDist_eq_half_sum_abs, sum_fin2_bool_eq]
    simp only [bernoulliProdMeasure_real_singleton, Fin.prod_univ_two, p, q]
    simp only [↓reduceIte, Bool.false_eq_true, Fin.isValue, one_ne_zero, hp0, hq0]
    norm_num
  refine ⟨p, q, by linarith, ?_, ?_⟩
  · have hint : (∫ d, min 1 (Real.sqrt (weightedDisagreementSum p q d))
        ∂(bernoulliProdMeasure (disagreementVec p q))) =
        (1 / 4 : ℝ) * Real.sqrt (1 / 2) + 1 / 4 := by
      rw [integral_bernoulliProdMeasure_fintype, tsum_fintype, sum_fin2_bool_eq]
      have ha0 : mirrorAmp p0 q0 = 1 / 2 := by
        rw [mirrorAmp_def, coe_disagreementProb, hp0, hq0]
        norm_num
      have ha1 : mirrorAmp q0 p0 = 1 / 2 := by
        rw [mirrorAmp_def, coe_disagreementProb, hp0, hq0]
        norm_num
      have hlam0 : (disagreementProb p0 q0 : ℝ) = 1 / 2 := by
        rw [coe_disagreementProb, hp0, hq0]; norm_num
      have hlam1 : (disagreementProb q0 p0 : ℝ) = 1 / 2 := by
        rw [coe_disagreementProb, hp0, hq0]; norm_num
      simp only [Fin.prod_univ_two, weightedDisagreementSum_def, Fin.sum_univ_two,
        disagreementVec_apply, p, q]
      simp only [↓reduceIte, Bool.false_eq_true, Fin.isValue, one_ne_zero, ha0, ha1, hlam0, hlam1]
      have h14 : (1 / 2 : ℝ) ^ 2 = 1 / 4 := by norm_num
      have h12 : (1 / 4 : ℝ) + 1 / 4 = 1 / 2 := by norm_num
      have h14_0 : (1 / 4 : ℝ) + 0 = 1 / 4 := by norm_num
      have h0_14 : (0 : ℝ) + 1 / 4 = 1 / 4 := by norm_num
      have h00 : (0 : ℝ) + 0 = 0 := by norm_num
      rw [h14, h12, h14_0, h0_14, h00]
      have hsqrt1 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
        rw [← h14, Real.sqrt_sq (by norm_num)]
      have hmin1 : min (1 : ℝ) (1 / 2) = 1 / 2 := min_eq_right (by norm_num)
      have hmin2 : min (1 : ℝ) (Real.sqrt (1 / 2 : ℝ)) = Real.sqrt (1 / 2 : ℝ) :=
        min_eq_right (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num))
      have hmin0 : min (1 : ℝ) (Real.sqrt (0 : ℝ)) = 0 := by simp
      rw [hsqrt1, hmin1, hmin2, hmin0]
      ring
    have hpos12 : 0 < Real.sqrt (1 / 2) := Real.sqrt_pos.mpr (by norm_num)
    linarith
  · obtain ⟨c₁, hc₁, c₂, hc₂, heq⟩ := tv_bernoulliProd_integral_equiv
    have hup := (heq 2 p q).2
    nlinarith

end Papers.arxiv_2609_19222
