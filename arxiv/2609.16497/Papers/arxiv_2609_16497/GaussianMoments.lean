module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henock Mwanza Lubukayi, Mechack Kabanga
   Ntolo, "Locally calibrated and mesh-free inference for spatial point distributions:
   closed-form null, contamination law, and detectability threshold", arXiv:2609.16497 (v1),
   https://arxiv.org/abs/2609.16497. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_16497.Defs

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Multivariate Gaussian Product Moments and Diagonal Spectrum Helpers

This module provides reusable integrability and closed-form zeroth, first, and second moment
identities for anisotropic product Gaussian kernels on `EuclideanSpace ℝ (Fin d)`, together with
spectral multiplicity and ascending-eigenvalue lemmas for real diagonal matrices.

## Main declarations

- `gaussProd`, `gaussProd_def`: unnormalized product Gaussian density with coordinate variances
  `v : Fin d → ℝ` centered at `x : EuclideanSpace ℝ (Fin d)`.
- `integrable_gaussProd`, `integral_gaussProd`: integrability and closed-form zeroth moment
  `∏ i, sqrt(2 * π * v i)`.
- `integrable_gaussProd_mul_sub`, `integral_gaussProd_mul_sub`, `integrable_gaussProd_smul_sub`,
  `integral_gaussProd_smul`: centered and uncentered first-moment identities.
- `integrable_gaussProd_mul_sub_mul_sub`, `integral_gaussProd_mul_sub_mul_sub`: pairwise
  centered second-moment identity `δ_{ac} * v a * ∫ gaussProd v x`.
- `normGaussianKernel_eq_gaussProd`: factorization of `normGaussianKernel d σ (x - y)` in terms
  of `gaussProd (fun _ ↦ σ ^ 2) x y`.
- `isHermitian_diagonal_real`, `eigenvalues_diagonal_count_eq`, `diagonal_filter_card_eq`,
  `eigenvaluesInc_diagonal_two_block`: Hermitian property, eigenvalue counting identities, and
  explicit ascending eigenvalues for two-block real diagonal matrices.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Real Set
open scoped BigOperators ENNReal Matrix Topology

namespace Papers.arxiv_2609_16497

/-! ### 1. One-Dimensional Shifted Gaussian Moments (Internal) -/

section OneDimGaussian

private lemma integrable_exp_neg_mul_sub_sq {b : ℝ} (hb : 0 < b) (c : ℝ) :
    Integrable (fun t : ℝ ↦ Real.exp (-b * (t - c) ^ 2)) :=
  (integrable_exp_neg_mul_sq hb).comp_sub_right c

private lemma integral_exp_neg_mul_sub_sq {b : ℝ} (_hb : 0 < b) (c : ℝ) :
    ∫ t : ℝ, Real.exp (-b * (t - c) ^ 2) = Real.sqrt (Real.pi / b) := by
  rw [integral_sub_right_eq_self (fun t : ℝ ↦ Real.exp (-b * t ^ 2)) c, integral_gaussian]

private lemma integrable_sub_mul_exp_neg_mul_sub_sq {b : ℝ} (hb : 0 < b) (c : ℝ) :
    Integrable (fun t : ℝ ↦ (t - c) * Real.exp (-b * (t - c) ^ 2)) := by
  have h1 : Integrable (fun t : ℝ ↦ t * Real.exp (-b * t ^ 2)) :=
    (integrable_rpow_mul_exp_neg_mul_sq hb (by norm_num : (-1 : ℝ) < 1)).congr
      (Filter.Eventually.of_forall fun t ↦ by simp [Real.rpow_one])
  exact h1.comp_sub_right c

private lemma integral_sub_mul_exp_neg_mul_sub_sq {b : ℝ} (_hb : 0 < b) (c : ℝ) :
    ∫ t : ℝ, (t - c) * Real.exp (-b * (t - c) ^ 2) = 0 := by
  rw [integral_sub_right_eq_self (fun t : ℝ ↦ t * Real.exp (-b * t ^ 2)) c]
  have hodd : ∫ t : ℝ, (-t) * Real.exp (-b * (-t) ^ 2) =
      ∫ t : ℝ, t * Real.exp (-b * t ^ 2) :=
    MeasureTheory.integral_neg_eq_self (μ := (volume : Measure ℝ))
      fun t : ℝ ↦ t * Real.exp (-b * t ^ 2)
  have hneg : (fun t : ℝ ↦ (-t) * Real.exp (-b * (-t) ^ 2)) =
      fun t : ℝ ↦ -(t * Real.exp (-b * t ^ 2)) := by
    ext t; ring_nf
  rw [hneg, integral_neg] at hodd
  linarith

private lemma integrable_sq_sub_mul_exp_neg_mul_sub_sq {b : ℝ} (hb : 0 < b) (c : ℝ) :
    Integrable (fun t : ℝ ↦ (t - c) ^ 2 * Real.exp (-b * (t - c) ^ 2)) := by
  have h2 : Integrable (fun t : ℝ ↦ t ^ 2 * Real.exp (-b * t ^ 2)) :=
    (integrable_rpow_mul_exp_neg_mul_sq hb (by norm_num : (-1 : ℝ) < 2)).congr
      (Filter.Eventually.of_forall fun t ↦ by norm_cast)
  exact h2.comp_sub_right c

private lemma integral_sq_mul_exp_neg_mul_sub_sq {b : ℝ} (hb : 0 < b) :
    ∫ t : ℝ, t ^ 2 * Real.exp (-b * t ^ 2) = Real.sqrt (Real.pi / b) / (2 * b) := by
  have hb0 : b ≠ 0 := hb.ne'
  let f : ℝ → ℝ := fun t ↦ t ^ 2 * Real.exp (-b * t ^ 2) - (1 / (2 * b)) * Real.exp (-b * t ^ 2)
  let F : ℝ → ℝ := fun t ↦ -(1 / (2 * b)) * t * Real.exp (-b * t ^ 2)
  have hf_int : Integrable f := by
    have h2 : Integrable (fun t : ℝ ↦ t ^ 2 * Real.exp (-b * t ^ 2)) := by
      simpa using integrable_sq_sub_mul_exp_neg_mul_sub_sq hb 0
    exact h2.sub ((integrable_exp_neg_mul_sq hb).const_mul _)
  have hderiv : ∀ t : ℝ, HasDerivAt F (f t) t := by
    intro t
    have hd1 : HasDerivAt (fun s : ℝ ↦ -(1 / (2 * b)) * s) (-(1 / (2 * b))) t := by
      simpa using (hasDerivAt_id t).const_mul (-(1 / (2 * b)))
    have hd2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-b * s ^ 2))
        (Real.exp (-b * t ^ 2) * (-b * (2 * t))) t := by
      have hp : HasDerivAt (fun s : ℝ ↦ -b * s ^ 2) (-b * (2 * t)) t := by
        simpa using ((hasDerivAt_pow 2 t).const_mul (-b))
      simpa using hp.exp
    convert hd1.mul hd2 using 1
    dsimp only [f]
    field_simp
    ring
  have hlim_pos : Tendsto (fun R : ℝ ↦ R * Real.exp (-b * R ^ 2)) atTop (nhds 0) := by
    have hlo := (rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg hb 1).tendsto_div_nhds_zero
    have h0 : Tendsto (fun x : ℝ ↦ Real.exp (-(1 / 2) * x)) atTop (nhds 0) := by
      have : Tendsto (fun x : ℝ ↦ -(1 / 2) * x) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (by norm_num) tendsto_id
      exact Real.tendsto_exp_atBot.comp this
    have hmul : Tendsto (fun R : ℝ ↦ (R ^ (1 : ℝ) * Real.exp (-b * R ^ 2) /
        Real.exp (-(1 / 2) * R)) * Real.exp (-(1 / 2) * R)) atTop (nhds 0) := by
      simpa only [mul_zero] using hlo.mul h0
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R _hR
    have hexp : Real.exp (-(1 / 2) * R) ≠ 0 := Real.exp_ne_zero _
    simp only [Real.rpow_one]
    field_simp [hexp]
  have hlim_F : Tendsto (fun R : ℝ ↦ F R - F (-R)) atTop (nhds 0) := by
    have heq : (fun R : ℝ ↦ F R - F (-R)) =
        fun R : ℝ ↦ -(1 / b) * (R * Real.exp (-b * R ^ 2)) := by
      ext R; dsimp only [F]; field_simp; ring
    rw [heq]
    simpa using hlim_pos.const_mul (-(1 / b))
  have hint_tend : Tendsto (fun R : ℝ ↦ ∫ t in (-R)..R, f t) atTop (nhds (∫ t : ℝ, f t)) :=
    intervalIntegral_tendsto_integral hf_int tendsto_neg_atTop_atBot tendsto_id
  have hint_eq : (fun R : ℝ ↦ ∫ t in (-R)..R, f t) = fun R : ℝ ↦ F R - F (-R) := by
    ext R
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
      hf_int.intervalIntegrable
  rw [hint_eq] at hint_tend
  have hzero : ∫ t : ℝ, f t = 0 := tendsto_nhds_unique hint_tend hlim_F
  have h2int : Integrable (fun t : ℝ ↦ t ^ 2 * Real.exp (-b * t ^ 2)) := by
    simpa using integrable_sq_sub_mul_exp_neg_mul_sub_sq hb 0
  have heint : Integrable (fun t : ℝ ↦ (1 / (2 * b)) * Real.exp (-b * t ^ 2)) :=
    (integrable_exp_neg_mul_sq hb).const_mul _
  rw [integral_sub h2int heint, sub_eq_zero, integral_const_mul, integral_gaussian] at hzero
  linarith [show (1 / (2 * b)) * Real.sqrt (Real.pi / b) =
    Real.sqrt (Real.pi / b) / (2 * b) by ring]

private lemma integral_sq_sub_mul_exp_neg_mul_sub_sq {b : ℝ} (hb : 0 < b) (c : ℝ) :
    ∫ t : ℝ, (t - c) ^ 2 * Real.exp (-b * (t - c) ^ 2) = Real.sqrt (Real.pi / b) / (2 * b) := by
  rw [integral_sub_right_eq_self (fun t : ℝ ↦ t ^ 2 * Real.exp (-b * t ^ 2)) c]
  exact integral_sq_mul_exp_neg_mul_sub_sq hb

private lemma integrable_prod_euclidean {d : ℕ} (f : Fin d → ℝ → ℝ) (hf : ∀ i, Integrable (f i)) :
    Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ∏ i : Fin d, f i (y i)) := by
  have hp : Integrable (fun z : Fin d → ℝ ↦ ∏ i : Fin d, f i (z i)) :=
    Integrable.fintype_prod hf
  exact (PiLp.volume_preserving_ofLp (Fin d)).integrable_comp_emb
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding |>.mpr hp

private lemma integral_prod_euclidean {d : ℕ} (f : Fin d → ℝ → ℝ) :
    ∫ y : EuclideanSpace ℝ (Fin d), ∏ i : Fin d, f i (y i) = ∏ i : Fin d, ∫ t : ℝ, f i t := by
  have hcomp := (PiLp.volume_preserving_ofLp (Fin d)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding
    (fun z : Fin d → ℝ ↦ ∏ i : Fin d, f i (z i))
  exact hcomp.trans (MeasureTheory.integral_fintype_prod_eq_prod f)

end OneDimGaussian

/-! ### 2. Multivariate Product Gaussian Kernel Moments -/

section MultivariateGaussian

/-- Unnormalized product Gaussian kernel `∏ i, exp(-(y_i - x_i)^2 / (2 * v_i))` on
`EuclideanSpace ℝ (Fin d)` with coordinate variances `v : Fin d → ℝ`. -/
def gaussProd {d : ℕ} (v : Fin d → ℝ) (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∏ i : Fin d, Real.exp (-(1 / (2 * v i)) * (y i - x i) ^ 2)

/-- Definitional unfolding of `gaussProd`. -/
lemma gaussProd_def {d : ℕ} (v : Fin d → ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    gaussProd v x y = ∏ i : Fin d, Real.exp (-(1 / (2 * v i)) * (y i - x i) ^ 2) := by
  unfold gaussProd; rfl

/-- Integrability of `gaussProd v x` with respect to Lebesgue measure when `0 < v i`. -/
lemma integrable_gaussProd {d : ℕ} {v : Fin d → ℝ} (hv : ∀ i, 0 < v i)
    (x : EuclideanSpace ℝ (Fin d)) : Integrable (gaussProd v x) :=
  integrable_prod_euclidean _ fun i ↦
    integrable_exp_neg_mul_sub_sq (by positivity [hv i]) (x i)

/-- Closed-form zeroth moment `∫ y, gaussProd v x y = ∏ i, sqrt(2 * π * v i)`. -/
lemma integral_gaussProd {d : ℕ} {v : Fin d → ℝ} (hv : ∀ i, 0 < v i)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫ y : EuclideanSpace ℝ (Fin d), gaussProd v x y =
      ∏ i : Fin d, Real.sqrt (2 * Real.pi * v i) := by
  have hgp : (fun y : EuclideanSpace ℝ (Fin d) ↦ gaussProd v x y) =
      fun y : EuclideanSpace ℝ (Fin d) ↦
        ∏ i : Fin d, Real.exp (-(1 / (2 * v i)) * (y i - x i) ^ 2) := rfl
  rw [hgp, integral_prod_euclidean (fun i t ↦ Real.exp (-(1 / (2 * v i)) * (t - x i) ^ 2))]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [integral_exp_neg_mul_sub_sq (by positivity [hv i]) (x i)]
  congr 1
  have hvi : v i ≠ 0 := (hv i).ne'
  field_simp

/-- Integrability of `gaussProd v x y * (y k - x k)` with respect to Lebesgue measure. -/
lemma integrable_gaussProd_mul_sub {d : ℕ} {v : Fin d → ℝ} (hv : ∀ i, 0 < v i)
    (x : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    Integrable (fun y ↦ gaussProd v x y * (y k - x k)) := by
  let f : Fin d → ℝ → ℝ := fun i t ↦
    if i = k then (t - x i) * Real.exp (-(1 / (2 * v i)) * (t - x i) ^ 2)
    else Real.exp (-(1 / (2 * v i)) * (t - x i) ^ 2)
  have hf : ∀ i, Integrable (f i) := fun i ↦ by
    dsimp only [f]; split_ifs
    · exact integrable_sub_mul_exp_neg_mul_sub_sq (by positivity [hv i]) (x i)
    · exact integrable_exp_neg_mul_sub_sq (by positivity [hv i]) (x i)
  refine (integrable_prod_euclidean f hf).congr (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only [gaussProd, f]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
  simp only [↓reduceIte]
  have hrest : ∏ i ∈ Finset.univ.erase k,
      (if i = k then (y i - x i) * Real.exp (-(1 / (2 * v i)) * (y i - x i) ^ 2)
       else Real.exp (-(1 / (2 * v i)) * (y i - x i) ^ 2)) =
      ∏ i ∈ Finset.univ.erase k, Real.exp (-(1 / (2 * v i)) * (y i - x i) ^ 2) :=
    Finset.prod_congr rfl fun i hi ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hi)
  rw [hrest]; ring

/-- Vanishing of the centered coordinate first moment `∫ y, gaussProd v x y * (y k - x k) = 0`. -/
lemma integral_gaussProd_mul_sub {d : ℕ} {v : Fin d → ℝ} (hv : ∀ i, 0 < v i)
    (x : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    ∫ y : EuclideanSpace ℝ (Fin d), gaussProd v x y * (y k - x k) = 0 := by
  let f : Fin d → ℝ → ℝ := fun i t ↦
    if i = k then (t - x i) * Real.exp (-(1 / (2 * v i)) * (t - x i) ^ 2)
    else Real.exp (-(1 / (2 * v i)) * (t - x i) ^ 2)
  have heq : (fun y ↦ gaussProd v x y * (y k - x k)) = fun y ↦ ∏ i : Fin d, f i (y i) := by
    ext y
    dsimp only [gaussProd, f]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
    simp only [↓reduceIte]
    have hrest : ∏ i ∈ Finset.univ.erase k,
        (if i = k then (y i - x i) * Real.exp (-(1 / (2 * v i)) * (y i - x i) ^ 2)
         else Real.exp (-(1 / (2 * v i)) * (y i - x i) ^ 2)) =
        ∏ i ∈ Finset.univ.erase k, Real.exp (-(1 / (2 * v i)) * (y i - x i) ^ 2) :=
      Finset.prod_congr rfl fun i hi ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hi)
    rw [hrest]; ring
  rw [heq, integral_prod_euclidean f]
  refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
  simp only [f, ↓reduceIte]
  exact integral_sub_mul_exp_neg_mul_sub_sq (by positivity [hv k]) (x k)

/-- Integrability of the vector-valued centered first moment `gaussProd v x y • (y - x)`. -/
lemma integrable_gaussProd_smul_sub {d : ℕ} {v : Fin d → ℝ} (hv : ∀ i, 0 < v i)
    (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ gaussProd v x y • (y - x)) := by
  let L : Fin d → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun k y ↦
    (gaussProd v x y * (y k - x k)) • EuclideanSpace.single k (1 : ℝ)
  have hsum : (fun y : EuclideanSpace ℝ (Fin d) ↦ gaussProd v x y • (y - x)) =
      fun y ↦ ∑ k : Fin d, L k y := by
    ext y k
    have hadd : ∀ (s : Finset (Fin d)) (g : Fin d → EuclideanSpace ℝ (Fin d)),
        (∑ j ∈ s, g j) k = ∑ j ∈ s, g j k := by
      intro s g
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih => simp [Finset.sum_insert ha, PiLp.add_apply, ih]
    rw [hadd]
    simp only [L, PiLp.smul_apply, PiLp.sub_apply, EuclideanSpace.single,
      PiLp.single_apply, smul_eq_mul]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; simp [hjk.symm]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  rw [hsum]
  exact integrable_finsetSum Finset.univ fun k _ ↦
    (integrable_gaussProd_mul_sub hv x k).smul_const _

/-- Vector-valued first-moment identity `∫ y, gaussProd v x y • y = (∫ y, gaussProd v x y) • x`. -/
lemma integral_gaussProd_smul {d : ℕ} {v : Fin d → ℝ} (hv : ∀ i, 0 < v i)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫ y : EuclideanSpace ℝ (Fin d), gaussProd v x y • y =
      (∫ y : EuclideanSpace ℝ (Fin d), gaussProd v x y) • x := by
  have hint_sub : ∫ y : EuclideanSpace ℝ (Fin d), gaussProd v x y • (y - x) = 0 := by
    ext k
    have hproj := (EuclideanSpace.proj (𝕜 := ℝ) k).integral_comp_comm
      (integrable_gaussProd_smul_sub hv x)
    have hval : (∫ y : EuclideanSpace ℝ (Fin d),
        (EuclideanSpace.proj (𝕜 := ℝ) k) (gaussProd v x y • (y - x))) = 0 := by
      simpa [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] using
        integral_gaussProd_mul_sub hv x k
    exact hproj.symm.trans hval
  have hint_x : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ gaussProd v x y • x) :=
    (integrable_gaussProd hv x).smul_const x
  have hint_y : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ gaussProd v x y • y) := by
    refine ((integrable_gaussProd_smul_sub hv x).add hint_x).congr ?_
    exact Filter.Eventually.of_forall fun y ↦ by simp [smul_sub]
  have hsub_eq : (fun y : EuclideanSpace ℝ (Fin d) ↦ gaussProd v x y • (y - x)) =
      fun y ↦ gaussProd v x y • y - gaussProd v x y • x := by
    ext y k; simp [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, mul_sub]
  rw [hsub_eq, integral_sub hint_y hint_x, sub_eq_zero, integral_smul_const] at hint_sub
  exact hint_sub

/-- Integrability of `gaussProd v x y * (y a - x a) * (y c - x c)` for any `a, c : Fin d`. -/
lemma integrable_gaussProd_mul_sub_mul_sub {d : ℕ} {v : Fin d → ℝ} (hv : ∀ i, 0 < v i)
    (x : EuclideanSpace ℝ (Fin d)) (a c : Fin d) :
    Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
      gaussProd v x y * (y a - x a) * (y c - x c)) := by
  by_cases hac : a = c
  · subst hac
    let f : Fin d → ℝ → ℝ := fun i t ↦
      if i = a then (t - x i) ^ 2 * Real.exp (-(1 / (2 * v i)) * (t - x i) ^ 2)
      else Real.exp (-(1 / (2 * v i)) * (t - x i) ^ 2)
    have hf : ∀ i, Integrable (f i) := fun i ↦ by
      dsimp only [f]; split_ifs
      · exact integrable_sq_sub_mul_exp_neg_mul_sub_sq (by positivity [hv i]) (x i)
      · exact integrable_exp_neg_mul_sub_sq (by positivity [hv i]) (x i)
    refine (integrable_prod_euclidean f hf).congr (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only [gaussProd, f]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ a)]
    simp only [↓reduceIte]
    have hrest : ∏ i ∈ Finset.univ.erase a,
        (if i = a then (y i - x i) ^ 2 * Real.exp (-(1 / (2 * v i)) * (y i - x i) ^ 2)
         else Real.exp (-(1 / (2 * v i)) * (y i - x i) ^ 2)) =
        ∏ i ∈ Finset.univ.erase a, Real.exp (-(1 / (2 * v i)) * (y i - x i) ^ 2) :=
      Finset.prod_congr rfl fun i hi ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hi)
    rw [hrest]; ring
  · let f : Fin d → ℝ → ℝ := fun i t ↦
      if i = a then (t - x i) * Real.exp (-(1 / (2 * v i)) * (t - x i) ^ 2)
      else if i = c then (t - x i) * Real.exp (-(1 / (2 * v i)) * (t - x i) ^ 2)
      else Real.exp (-(1 / (2 * v i)) * (t - x i) ^ 2)
    have hf : ∀ i, Integrable (f i) := fun i ↦ by
      dsimp only [f]; split_ifs
      · exact integrable_sub_mul_exp_neg_mul_sub_sq (by positivity [hv i]) (x i)
      · exact integrable_sub_mul_exp_neg_mul_sub_sq (by positivity [hv i]) (x i)
      · exact integrable_exp_neg_mul_sub_sq (by positivity [hv i]) (x i)
    refine (integrable_prod_euclidean f hf).congr (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only [gaussProd]
    have hca : c ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨Ne.symm hac, Finset.mem_univ c⟩
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a), ← Finset.mul_prod_erase _ _ hca,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ a), ← Finset.mul_prod_erase _ _ hca]
    have hca_ne : c ≠ a := Ne.symm hac
    have hfc : f c (y c) = (y c - x c) * Real.exp (-(1 / (2 * v c)) * (y c - x c) ^ 2) := by
      simp [f, hca_ne]
    have hfa : f a (y a) = (y a - x a) * Real.exp (-(1 / (2 * v a)) * (y a - x a) ^ 2) := by
      simp [f]
    have hrest : ∏ i ∈ (Finset.univ.erase a).erase c, f i (y i) =
        ∏ i ∈ (Finset.univ.erase a).erase c, Real.exp (-(1 / (2 * v i)) * (y i - x i) ^ 2) :=
      Finset.prod_congr rfl fun i hi ↦ by
        have hia : i ≠ a := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
        have hic : i ≠ c := Finset.ne_of_mem_erase hi
        simp [f, hia, hic]
    rw [hfa, hfc, hrest]
    ring

/-- Closed-form pairwise centered second moment
`∫ y, gaussProd v x y * (y a - x a) * (y c - x c) = if a = c then v a * ∫ gaussProd v x else 0`. -/
lemma integral_gaussProd_mul_sub_mul_sub {d : ℕ} {v : Fin d → ℝ} (hv : ∀ i, 0 < v i)
    (x : EuclideanSpace ℝ (Fin d)) (a c : Fin d) :
    ∫ y : EuclideanSpace ℝ (Fin d), gaussProd v x y * (y a - x a) * (y c - x c) =
      if a = c then v a * ∫ y : EuclideanSpace ℝ (Fin d), gaussProd v x y else 0 := by
  by_cases hac : a = c
  · subst hac
    simp only [↓reduceIte]
    let f : Fin d → ℝ → ℝ := fun i t ↦
      if i = a then (t - x i) ^ 2 * Real.exp (-(1 / (2 * v i)) * (t - x i) ^ 2)
      else Real.exp (-(1 / (2 * v i)) * (t - x i) ^ 2)
    have heq : (fun y ↦ gaussProd v x y * (y a - x a) * (y a - x a)) =
        fun y ↦ ∏ i : Fin d, f i (y i) := by
      ext y; dsimp only [gaussProd, f]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a),
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ a)]
      simp only [↓reduceIte]
      have hrest : ∏ i ∈ Finset.univ.erase a,
          (if i = a then (y i - x i) ^ 2 * Real.exp (-(1 / (2 * v i)) * (y i - x i) ^ 2)
           else Real.exp (-(1 / (2 * v i)) * (y i - x i) ^ 2)) =
          ∏ i ∈ Finset.univ.erase a, Real.exp (-(1 / (2 * v i)) * (y i - x i) ^ 2) :=
        Finset.prod_congr rfl fun i hi ↦
          ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hi)
      rw [hrest]; ring
    rw [heq, integral_prod_euclidean f, integral_gaussProd hv x,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ a),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ a)]
    simp only [f, ↓reduceIte]
    have hrest : ∏ i ∈ Finset.univ.erase a,
        ∫ t : ℝ, f i t =
        ∏ i ∈ Finset.univ.erase a, Real.sqrt (2 * Real.pi * v i) := by
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hia : i ≠ a := Finset.ne_of_mem_erase hi
      have hfi : f i = fun t ↦ Real.exp (-(1 / (2 * v i)) * (t - x i) ^ 2) := by
        ext t; simp [f, hia]
      rw [hfi, integral_exp_neg_mul_sub_sq (by positivity [hv i]) (x i)]
      congr 1; have hvi : v i ≠ 0 := (hv i).ne'; field_simp
    have hrest' : ∏ i ∈ Finset.univ.erase a,
        ∫ t : ℝ, (if i = a then (t - x i) ^ 2 * Real.exp (-(1 / (2 * v i)) * (t - x i) ^ 2)
                  else Real.exp (-(1 / (2 * v i)) * (t - x i) ^ 2)) =
        ∏ i ∈ Finset.univ.erase a, Real.sqrt (2 * Real.pi * v i) := hrest
    rw [hrest', integral_sq_sub_mul_exp_neg_mul_sub_sq (by positivity [hv a]) (x a)]
    have hva : v a ≠ 0 := (hv a).ne'
    have hsq : Real.pi / (1 / (2 * v a)) = 2 * Real.pi * v a := by field_simp
    rw [hsq]; field_simp
  · simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h hac)]
    let f : Fin d → ℝ → ℝ := fun i t ↦
      if i = a then (t - x i) * Real.exp (-(1 / (2 * v i)) * (t - x i) ^ 2)
      else if i = c then (t - x i) * Real.exp (-(1 / (2 * v i)) * (t - x i) ^ 2)
      else Real.exp (-(1 / (2 * v i)) * (t - x i) ^ 2)
    have heq : (fun y ↦ gaussProd v x y * (y a - x a) * (y c - x c)) =
        fun y ↦ ∏ i : Fin d, f i (y i) := by
      ext y; dsimp only [gaussProd]
      have hca : c ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨Ne.symm hac, Finset.mem_univ c⟩
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a), ← Finset.mul_prod_erase _ _ hca,
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ a), ← Finset.mul_prod_erase _ _ hca]
      have hca_ne : c ≠ a := Ne.symm hac
      have hfc : f c (y c) = (y c - x c) * Real.exp (-(1 / (2 * v c)) * (y c - x c) ^ 2) := by
        simp [f, hca_ne]
      have hfa : f a (y a) = (y a - x a) * Real.exp (-(1 / (2 * v a)) * (y a - x a) ^ 2) := by
        simp [f]
      have hrest : ∏ i ∈ (Finset.univ.erase a).erase c, f i (y i) =
          ∏ i ∈ (Finset.univ.erase a).erase c, Real.exp (-(1 / (2 * v i)) * (y i - x i) ^ 2) :=
        Finset.prod_congr rfl fun i hi ↦ by
          have hia : i ≠ a := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
          have hic : i ≠ c := Finset.ne_of_mem_erase hi
          simp [f, hia, hic]
      rw [hfa, hfc, hrest]
      ring
    rw [heq, integral_prod_euclidean f]
    refine Finset.prod_eq_zero (Finset.mem_univ a) ?_
    simp only [f, ↓reduceIte]
    exact integral_sub_mul_exp_neg_mul_sub_sq (by positivity [hv a]) (x a)

/-- Factorization of `normGaussianKernel d σ (x - y)` in terms of
`gaussProd (fun _ ↦ σ ^ 2) x y`. -/
lemma normGaussianKernel_eq_gaussProd {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    normGaussianKernel d σ (x - y) =
      (∏ _i : Fin d, Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ *
        gaussProd (fun _ : Fin d ↦ σ ^ 2) x y := by
  have hnorm_sq : ‖x - y‖ ^ 2 = ∑ i : Fin d, (y i - x i) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, PiLp.sub_apply, sub_sq, sub_sq]
    ring
  rw [normGaussianKernel_def, gaussianKernel_def, hnorm_sq]
  have hpi : 0 < 2 * Real.pi * σ ^ 2 := by positivity
  have hprod : (∏ _i : Fin d, Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ =
      (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Real.sqrt_eq_rpow,
      ← Real.rpow_natCast _ d, ← Real.rpow_mul hpi.le, neg_div, Real.rpow_neg hpi.le]
    congr 1; ring
  have hexp : gaussProd (fun _ : Fin d ↦ σ ^ 2) x y =
      Real.exp (-∑ i : Fin d, (y i - x i) ^ 2 / (2 * σ ^ 2)) := by
    dsimp only [gaussProd]
    rw [← Real.exp_sum, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hprod, hexp, ← Finset.sum_div]
  ring

end MultivariateGaussian

/-! ### 3. Real Diagonal Matrix Eigenvalue Helpers -/

section DiagonalSpectrum

/-- Every real diagonal matrix `Matrix.diagonal diag` is Hermitian. -/
lemma isHermitian_diagonal_real {d : ℕ} (diag : Fin d → ℝ) :
    (Matrix.diagonal diag).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply, star_trivial]
  split_ifs with h1 h2 h3 <;> simp_all

/-- The number of eigenvalues of `Matrix.diagonal diag` satisfying `P` equals the number of
diagonal entries satisfying `P`. -/
lemma eigenvalues_diagonal_count_eq {d : ℕ} {diag : Fin d → ℝ}
    (hD : (Matrix.diagonal diag).IsHermitian) (P : ℝ → Prop) [DecidablePred P] :
    (Finset.univ.filter fun i : Fin d ↦ P (hD.eigenvalues i)).card =
      (Finset.univ.filter fun i : Fin d ↦ P (diag i)).card := by
  have hpoly : (Matrix.diagonal diag).charpoly =
      ∏ k : Fin d, (Polynomial.X - Polynomial.C (diag k)) := Matrix.charpoly_diagonal diag
  have hnz : ∏ k : Fin d, (Polynomial.X - Polynomial.C (diag k)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _
  have hroots1 : (Matrix.diagonal diag).charpoly.roots = Finset.univ.val.map diag := by
    rw [hpoly, Polynomial.roots_prod _ _ hnz]
    simp_rw [Polynomial.roots_X_sub_C]
    exact Multiset.bind_singleton Finset.univ.val diag
  have hroots2 : (Matrix.diagonal diag).charpoly.roots = Finset.univ.val.map hD.eigenvalues := by
    rw [hD.roots_charpoly_eq_eigenvalues]
    simp
  have hm : Finset.univ.val.map hD.eigenvalues = Finset.univ.val.map diag :=
    hroots2.symm.trans hroots1
  have hcard : ∀ f : Fin d → ℝ,
      (Finset.univ.filter fun i : Fin d ↦ P (f i)).card =
        ((Finset.univ.val.map f).filter P).card := fun f ↦ by
    rw [Finset.card_def, Finset.filter_val, Multiset.filter_map, Multiset.card_map]
    rfl
  rw [hcard hD.eigenvalues, hcard diag, hm]

/-- The number of ascending eigenvalues `hD.eigenvaluesInc k` satisfying `P` equals the number of
diagonal entries `diag i` satisfying `P`. -/
lemma diagonal_filter_card_eq {d : ℕ} {diag : Fin d → ℝ}
    (hD : (Matrix.diagonal diag).IsHermitian) (P : ℝ → Prop) [DecidablePred P] :
    (Finset.univ.filter fun k : Fin (Fintype.card (Fin d)) ↦ P (hD.eigenvaluesInc k)).card =
      (Finset.univ.filter fun i : Fin d ↦ P (diag i)).card := by
  have hpoly : (Matrix.diagonal diag).charpoly =
      ∏ k : Fin d, (Polynomial.X - Polynomial.C (diag k)) := Matrix.charpoly_diagonal diag
  have hnz : ∏ k : Fin d, (Polynomial.X - Polynomial.C (diag k)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _
  have hroots1 : (Matrix.diagonal diag).charpoly.roots = Finset.univ.val.map diag := by
    rw [hpoly, Polynomial.roots_prod _ _ hnz]
    simp_rw [Polynomial.roots_X_sub_C]
    exact Multiset.bind_singleton Finset.univ.val diag
  have hmap_inc : Finset.univ.val.map hD.eigenvaluesInc = Finset.univ.val.map hD.eigenvalues₀ := by
    have hperm : (Finset.univ : Finset (Fin (Fintype.card (Fin d)))).val.map Fin.rev =
        (Finset.univ : Finset (Fin (Fintype.card (Fin d)))).val :=
      congrArg Finset.val (Finset.map_univ_equiv Fin.revPerm)
    calc Finset.univ.val.map hD.eigenvaluesInc
        = (Finset.univ.val.map Fin.rev).map hD.eigenvalues₀ := by
            rw [Multiset.map_map]; rfl
      _ = Finset.univ.val.map hD.eigenvalues₀ := by rw [hperm]
  have hsort1 : List.ofFn hD.eigenvalues₀ =
      ((Matrix.diagonal diag).charpoly.roots.map RCLike.re).sort (· ≥ ·) :=
    hD.sort_roots_charpoly_eq_eigenvalues₀.symm
  have hcoe : (↑(List.ofFn hD.eigenvalues₀) : Multiset ℝ) =
      (Matrix.diagonal diag).charpoly.roots.map RCLike.re := by
    rw [hsort1]
    exact Multiset.sort_eq _ (fun x1 x2 : ℝ ↦ x1 ≥ x2)
  have hroots3 : Finset.univ.val.map hD.eigenvalues₀ =
      (Matrix.diagonal diag).charpoly.roots.map RCLike.re := by
    simpa using hcoe
  have hroots1_re : (Matrix.diagonal diag).charpoly.roots.map RCLike.re =
      Finset.univ.val.map diag := by
    rw [hroots1, Multiset.map_map]
    simp
  have hm : Finset.univ.val.map hD.eigenvaluesInc = Finset.univ.val.map diag :=
    hmap_inc.trans (hroots3.trans hroots1_re)
  have hcard : ∀ (n : ℕ) (f : Fin n → ℝ),
      (Finset.univ.filter fun i : Fin n ↦ P (f i)).card =
        ((Finset.univ.val.map f).filter P).card := fun n f ↦ by
    rw [Finset.card_def, Finset.filter_val, Multiset.filter_map, Multiset.card_map]
    rfl
  rw [hcard (Fintype.card (Fin d)) (fun k ↦ hD.eigenvaluesInc k), hcard d diag, hm]

/-- Explicit ascending eigenvalues of a two-block real diagonal matrix with `m` entries equal to
`a` and `d - m` entries equal to `b ≤ a`. -/
lemma eigenvaluesInc_diagonal_two_block {d m : ℕ} (hm : m ≤ d) {a b : ℝ} (hab : b ≤ a)
    (hD : (Matrix.diagonal fun i : Fin d ↦ if i.val < m then a else b).IsHermitian)
    (k : Fin (Fintype.card (Fin d))) :
    hD.eigenvaluesInc k = if k.val < d - m then b else a := by
  let diagInc : Fin d → ℝ := fun j ↦ if j.val < d - m then b else a
  have hmono : Monotone diagInc := fun i j hij ↦ by
    dsimp only [diagInc]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact hab
    · exact absurd (Nat.lt_of_le_of_lt hij h2) h1
    · exact le_rfl
  let Dinc : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal diagInc
  have hDinc : Dinc.IsHermitian := isHermitian_diagonal_real diagInc
  have hchar : (Matrix.diagonal fun i : Fin d ↦ if i.val < m then a else b).charpoly =
      Dinc.charpoly := by
    rw [Matrix.charpoly_diagonal, Matrix.charpoly_diagonal]
    refine (Equiv.prod_comp Fin.revPerm fun j : Fin d ↦
      Polynomial.X - Polynomial.C (if j.val < m then a else b)).symm.trans ?_
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    congr 2
    have hj_rev : (Fin.revPerm j : ℕ) = d - (j.val + 1) := by
      simp [Fin.revPerm, Fin.val_rev]
    dsimp only [diagInc]
    rw [hj_rev]
    split_ifs with h1 h2 h3 <;> first | rfl | omega
  have hof : List.ofFn hD.eigenvalues₀ = List.ofFn hDinc.eigenvalues₀ := by
    rw [← hD.sort_roots_charpoly_eq_eigenvalues₀, hchar, hDinc.sort_roots_charpoly_eq_eigenvalues₀]
  have heq_fn : hD.eigenvalues₀ = hDinc.eigenvalues₀ := List.ofFn_inj.mp hof
  rw [Matrix.IsHermitian.eigenvaluesInc_def, heq_fn, ← Matrix.IsHermitian.eigenvaluesInc_def,
    Matrix.IsHermitian.eigenvaluesInc_diagonal hmono hDinc k]
  simp only [diagInc, Fin.val_cast]

end DiagonalSpectrum

end Papers.arxiv_2609_16497
