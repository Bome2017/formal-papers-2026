module
/- Source paper attribution (adapted work):
Authors: Dongxing Li, Songxiao Li, Weiye Pan, Hasi Wulan, and Mengmeng Zhou.
Title: Norm of the generalized Hilbert operator on weighted Bergman spaces.
Source: arXiv:2609.04833v1, https://arxiv.org/abs/2609.04833v1.
Copyright (c) 2026 Dongxing Li, Songxiao Li, Weiye Pan, Hasi Wulan, and Mengmeng Zhou.
License: Creative Commons Attribution 4.0 International (CC BY 4.0),
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode).
Distributed WITHOUT WARRANTY OF ANY KIND (CC BY 4.0 Section 5).
Modifications: Adapted and formalized in Lean 4 by Formal Papers; no endorsement by the original
authors is implied. -/

public import PaperLib.Analysis.Complex.DiskSpace.WeightedBergman
public import PaperLib.Analysis.Complex.DiskSpace.WeightedBergmanDensity
public import Mathlib.Probability.Distributions.Beta

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Generalized Hilbert Operator on Weighted Bergman Spaces $A_\alpha^p(\mathbb{D})$

Formalizes the normalized weighted Bergman norm, operator-norm invariance, the generalized Hilbert
matrix and integral operator $\mathcal{H}_b$ with its slice maps $\varphi_s$ and weights $w_s$,
holomorphicity and Taylor coefficient series on $\mathbb{D}$, the exact slice representation
$\mathcal{H}_b f = \int_0^1 T_s f$, and the explicit circle integral bound.

## Main declarations

* `Papers.«arxiv-2609.04833».weightedBergmanNorm`, `weightedBergmanNorm_def`,
  `weightedBergmanNorm_nonneg`, `weightedBergmanNorm_eq_zero_iff`,
  `weightedBergmanNorm_rpow_eq_integral`, `weightedBergmanNorm_map_le`,
  `opNorm_le_iff_weightedBergmanNorm`, `opNorm_eq_sSup_weightedBergmanNorm`:
  normalized weighted Bergman norm $(\alpha + 1)^{1/p} \|f\|_{A_\alpha^p}$ and operator-norm
  invariance for bounded linear endomorphisms.
* `Papers.«arxiv-2609.04833».genHilbertCoeff`, `genHilbertIntegral`, `genHilbertSliceMap`,
  `genHilbertSliceWeight`, `genHilbertSliceOp`, `norm_sliceDen_gt`, `sliceDen_ne_zero`,
  `mapsTo_ball_genHilbertSliceMap`, `hasDerivAt_genHilbertSliceMap`,
  `differentiableOn_genHilbertSliceMap`, `differentiableOn_genHilbertSliceWeight`,
  `genHilbertSliceMap_inv`, `genHilbertSliceMap_comp_inv`, `injOn_genHilbertSliceMap`,
  `genHilbertSliceWeight_comp_inv`, `norm_deriv_genHilbertSliceMap_sq`,
  `genHilbertIntegral_eq_integral_genHilbertSliceOp`:
  generalized Hilbert matrix coefficients, integral operator $\mathcal{H}_b$, slice maps
  $\varphi_s$ and weights $w_s$, and the exact representation $\mathcal{H}_b f = \int_0^1 T_s f$.
* `Papers.«arxiv-2609.04833».integrableOn_one_sub_rpow_Ioo`,
  `intervalIntegrable_genHilbertIntegral_fun`, `differentiableOn_genHilbertIntegral`,
  `taylorCoeff_genHilbertIntegral`, `taylorCoeff_genHilbertIntegral_radDil`,
  `integral_radDil_weighted_mul_pow`, `tendsto_taylorCoeff_genHilbertIntegral_radDil`,
  `taylorCoeff_genHilbertIntegral_eq_tsum`:
  holomorphicity on $\mathbb{D}$, unconditional radial-dilation Abel limits, and Taylor series
  identities.
* `Papers.«arxiv-2609.04833».continuous_norm_one_sub_mul_exp_rpow`,
  `norm_one_sub_mul_exp_rpow_le_explicit`, `intervalIntegral_norm_one_sub_mul_exp_rpow_le`:
  explicit $L^s(\mathbb{T})$ circle integral bound for $(1 - t e^{i\theta})^{-s}$ ($s > 1$).

## Source correspondence

Formalizes Section 2.1 (lines 261–270), Section 2.3 (lines 335–366 and 405–409), and the
algebraic slice identities at the start of Section 3 (lines 781–810: `\label{eq-690}`,
`\label{eq316}`, `\label{eqp}`) of
`GeneralizedhilbertOperators+20260802.tex`.

## Formalization notes

In Section 2.3 (lines 345–366), the source expresses the $n$-th Taylor coefficient of
$\mathcal{H}_b f$ as the limit of finite partial-sum expressions as $N \to \infty$. We prove
both the unconditional radial-dilation Abel limit
(`tendsto_taylorCoeff_genHilbertIntegral_radDil`) and the exact integral formula
(`taylorCoeff_genHilbertIntegral`), and deduce the unconditional `tsum` identity under
`Summable` (`taylorCoeff_genHilbertIntegral_eq_tsum`).
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal Real ComplexConjugate

namespace Papers.arxiv_2609_04833

/-! ### 1. Normalized Weighted Bergman Norm and Operator-Norm Invariance -/

section NormalizedNorm

variable (p α : ℝ) [Fact (1 ≤ p)]

/-- The $(\alpha + 1)$-normalized weighted Bergman norm
$\|f\|_{A_\alpha^p}^{\mathrm{norm}} = (\alpha + 1)^{1/p} \|f\|$ matching the probability-measure
normalization $\mathrm{d}A_\alpha(z) = (\alpha + 1)(1 - |z|^2)^\alpha\,\mathrm{d}A(z)$. -/
def weightedBergmanNorm (f : DiskWeightedBergmanSpace p α) : ℝ := (α + 1) ^ (1 / p) * ‖f‖

/-- Definitional expansion of `Complex.weightedBergmanNorm`. -/
theorem weightedBergmanNorm_def (f : DiskWeightedBergmanSpace p α) :
    weightedBergmanNorm p α f = (α + 1) ^ (1 / p) * ‖f‖ := rfl

/-- At `0`, `Complex.weightedBergmanNorm` vanishes. -/
@[simp]
theorem weightedBergmanNorm_zero : weightedBergmanNorm p α 0 = 0 := by
  rw [weightedBergmanNorm_def, norm_zero, mul_zero]

/-- Scalar homogeneity of `Complex.weightedBergmanNorm`. -/
@[simp]
theorem weightedBergmanNorm_smul (c : ℂ) (f : DiskWeightedBergmanSpace p α) :
    weightedBergmanNorm p α (c • f) = ‖c‖ * weightedBergmanNorm p α f := by
  rw [weightedBergmanNorm_def, weightedBergmanNorm_def, norm_smul]; ring

variable {p α} [Fact (-1 < α)]

private lemma p_pos_op : 0 < p := lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ p)

private lemma alpha_add_one_pos_op : 0 < α + 1 := by linarith [(Fact.out : -1 < α)]

omit [Fact (1 ≤ p)] in
private lemma norm_factor_pos : 0 < (α + 1) ^ (1 / p) :=
  Real.rpow_pos_of_pos (alpha_add_one_pos_op (α := α)) _

/-- Nonnegativity of `Complex.weightedBergmanNorm` for `-1 < α`. -/
theorem weightedBergmanNorm_nonneg (f : DiskWeightedBergmanSpace p α) :
    0 ≤ weightedBergmanNorm p α f :=
  mul_nonneg (norm_factor_pos (p := p) (α := α)).le (norm_nonneg f)

/-- `weightedBergmanNorm p α f = 0 ↔ f = 0` for `-1 < α`. -/
theorem weightedBergmanNorm_eq_zero_iff (f : DiskWeightedBergmanSpace p α) :
    weightedBergmanNorm p α f = 0 ↔ f = 0 := by
  rw [weightedBergmanNorm_def, mul_eq_zero,
    or_iff_right (norm_factor_pos (p := p) (α := α)).ne', norm_eq_zero]

/-- Integral representation of `(weightedBergmanNorm p α f) ^ p`. -/
theorem weightedBergmanNorm_rpow_eq_integral (f : DiskWeightedBergmanSpace p α) :
    weightedBergmanNorm p α f ^ p =
      (α + 1) * ∫ z, ‖f z‖ ^ p ∂weightedDiskAreaMeasure α := by
  have hα1 : 0 < α + 1 := alpha_add_one_pos_op (α := α)
  have hp0 : 0 < p := p_pos_op (p := p)
  rw [weightedBergmanNorm_def, Real.mul_rpow (Real.rpow_nonneg hα1.le _) (norm_nonneg f),
    ← Real.rpow_mul hα1.le, one_div_mul_cancel hp0.ne', Real.rpow_one,
    DiskWeightedBergmanSpace.norm_rpow_eq_integral]

/-- Boundedness of a `ContinuousLinearMap` with respect to `Complex.weightedBergmanNorm`. -/
theorem weightedBergmanNorm_map_le
    (T : DiskWeightedBergmanSpace p α →L[ℂ] DiskWeightedBergmanSpace p α)
    (f : DiskWeightedBergmanSpace p α) :
    weightedBergmanNorm p α (T f) ≤ ‖T‖ * weightedBergmanNorm p α f := by
  rw [weightedBergmanNorm_def, weightedBergmanNorm_def, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (T.le_opNorm f)
    (norm_factor_pos (p := p) (α := α)).le

/-- Operator-norm invariance: `‖T‖ ≤ M` iff `T` has bound `M` for `weightedBergmanNorm`. -/
theorem opNorm_le_iff_weightedBergmanNorm
    (T : DiskWeightedBergmanSpace p α →L[ℂ] DiskWeightedBergmanSpace p α)
    {M : ℝ} (hM : 0 ≤ M) :
    ‖T‖ ≤ M ↔ ∀ f : DiskWeightedBergmanSpace p α,
      weightedBergmanNorm p α (T f) ≤ M * weightedBergmanNorm p α f := by
  have hc : 0 < (α + 1) ^ (1 / p) := norm_factor_pos (p := p) (α := α)
  refine ⟨fun hT f ↦ (weightedBergmanNorm_map_le T f).trans
    (mul_le_mul_of_nonneg_right hT (weightedBergmanNorm_nonneg f)), fun h ↦
    T.opNorm_le_bound hM fun f ↦ ?_⟩
  have hf := h f; rw [weightedBergmanNorm_def, weightedBergmanNorm_def, mul_left_comm] at hf
  exact le_of_mul_le_mul_left hf hc

/-- Operator-norm invariance in `sSup` form for `Complex.weightedBergmanNorm p α`. -/
theorem opNorm_eq_sSup_weightedBergmanNorm
    (T : DiskWeightedBergmanSpace p α →L[ℂ] DiskWeightedBergmanSpace p α) :
    ‖T‖ = sSup {r : ℝ | ∃ f : DiskWeightedBergmanSpace p α,
      weightedBergmanNorm p α f ≤ 1 ∧ r = weightedBergmanNorm p α (T f)} := by
  let S : Set ℝ := {r : ℝ | ∃ f : DiskWeightedBergmanSpace p α,
    weightedBergmanNorm p α f ≤ 1 ∧ r = weightedBergmanNorm p α (T f)}
  have hS_ne : S.Nonempty := ⟨0, 0, by simp, by simp⟩
  have hS_bd : BddAbove S := ⟨‖T‖, fun _ ⟨f, hf, hr⟩ ↦ hr ▸
    (weightedBergmanNorm_map_le T f).trans (mul_le_of_le_one_right (norm_nonneg T) hf)⟩
  refine le_antisymm ((opNorm_le_iff_weightedBergmanNorm T
      (le_csSup hS_bd ⟨0, by simp, by simp⟩)).mpr fun f ↦ ?_)
    (csSup_le hS_ne fun _ ⟨f, hf, hr⟩ ↦ hr ▸
      (weightedBergmanNorm_map_le T f).trans (mul_le_of_le_one_right (norm_nonneg T) hf))
  by_cases hf0 : weightedBergmanNorm p α f = 0
  · rw [weightedBergmanNorm_eq_zero_iff] at hf0; simp [hf0]
  · have hf_pos : 0 < weightedBergmanNorm p α f :=
      lt_of_le_of_ne (weightedBergmanNorm_nonneg f) (Ne.symm hf0)
    let g : DiskWeightedBergmanSpace p α := (((weightedBergmanNorm p α f)⁻¹ : ℝ) : ℂ) • f
    have hgS : weightedBergmanNorm p α (T g) ≤ sSup S := le_csSup hS_bd ⟨g, by
      dsimp only [g]; rw [weightedBergmanNorm_smul, Complex.norm_of_nonneg
        (inv_nonneg.mpr hf_pos.le), inv_mul_cancel₀ hf_pos.ne'], rfl⟩
    have hTg : weightedBergmanNorm p α (T g) =
        (weightedBergmanNorm p α f)⁻¹ * weightedBergmanNorm p α (T f) := by
      dsimp only [g]; rw [map_smul, weightedBergmanNorm_smul, Complex.norm_of_nonneg
        (inv_nonneg.mpr hf_pos.le)]
    rw [hTg, inv_mul_le_iff₀ hf_pos, mul_comm] at hgS; exact hgS

end NormalizedNorm

/-! ### 2. Generalized Hilbert Matrix, Integral Operator, and Slice Maps -/

section Definitions

/-- Matrix entries of the generalized Hilbert operator:
$a_{n,k}(b) = \frac{\Gamma(n + b + 1)\,\Gamma(n + k + 1)}{\Gamma(n + 1)\,\Gamma(n + k + b + 2)}$. -/
def genHilbertCoeff (b : ℝ) (n k : ℕ) : ℝ :=
  Real.Gamma ((n : ℝ) + b + 1) * Real.Gamma ((n : ℝ) + k + 1) /
    (Real.Gamma ((n : ℝ) + 1) * Real.Gamma ((n : ℝ) + k + b + 2))

/-- Definitional expansion of `Complex.genHilbertCoeff`. -/
theorem genHilbertCoeff_def (b : ℝ) (n k : ℕ) :
    genHilbertCoeff b n k =
      Real.Gamma ((n : ℝ) + b + 1) * Real.Gamma ((n : ℝ) + k + 1) /
        (Real.Gamma ((n : ℝ) + 1) * Real.Gamma ((n : ℝ) + k + b + 2)) := rfl

/-- Beta-function factorization of `Complex.genHilbertCoeff` for `-1 < b`. -/
theorem genHilbertCoeff_eq_gamma_mul_beta {b : ℝ} (hb : -1 < b) (n k : ℕ) :
    genHilbertCoeff b n k =
      Real.Gamma ((n : ℝ) + b + 1) / (Real.Gamma ((n : ℝ) + 1) * Real.Gamma (b + 1)) *
        ProbabilityTheory.beta ((n : ℝ) + k + 1) (b + 1) := by
  have hGb : Real.Gamma (b + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  rw [genHilbertCoeff_def, ProbabilityTheory.beta,
    show (n : ℝ) + k + 1 + (b + 1) = (n : ℝ) + k + b + 2 by ring]
  field_simp [hGb]

/-- Beta-integral representation of `Complex.genHilbertCoeff` for `-1 < b`. -/
theorem genHilbertCoeff_eq_gamma_mul_integral {b : ℝ} (hb : -1 < b) (n k : ℕ) :
    genHilbertCoeff b n k =
      Real.Gamma ((n : ℝ) + b + 1) / (Real.Gamma ((n : ℝ) + 1) * Real.Gamma (b + 1)) *
        ∫ t in (0 : ℝ)..1, (1 - t) ^ b * t ^ (n + k) := by
  rw [genHilbertCoeff_eq_gamma_mul_beta hb n k,
    ← TauCeti.integral_rpow_mul_one_sub_rpow (by positivity) (by linarith)]
  congr 1; refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [show (n : ℝ) + k + 1 - 1 = ((n + k : ℕ) : ℝ) by push_cast; ring,
    show b + 1 - 1 = b by ring, Real.rpow_natCast, mul_comm]

/-- Integral representation of the generalized Hilbert operator:
$\mathcal{H}_b(f)(z) = \int_0^1 \frac{f(t)(1 - t)^b}{(1 - t z)^{b + 1}}\,\mathrm{d}t$. -/
def genHilbertIntegral (b : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..1,
    f (t : ℂ) * (((1 - t) ^ b : ℝ) : ℂ) / (1 - (t : ℂ) * z) ^ ((b + 1 : ℝ) : ℂ)

/-- Definitional expansion of `Complex.genHilbertIntegral`. -/
theorem genHilbertIntegral_def (b : ℝ) (f : ℂ → ℂ) (z : ℂ) :
    genHilbertIntegral b f z =
      ∫ t in (0 : ℝ)..1,
        f (t : ℂ) * (((1 - t) ^ b : ℝ) : ℂ) / (1 - (t : ℂ) * z) ^ ((b + 1 : ℝ) : ℂ) := rfl

/-- Slice self-map $\varphi_s(z) = \frac{s}{(s - 1) z + 1}$ on $\mathbb{D}$ for $s \in (0, 1)$. -/
def genHilbertSliceMap (s : ℝ) (z : ℂ) : ℂ := (s : ℂ) / (((s : ℂ) - 1) * z + 1)

/-- Definitional expansion of `Complex.genHilbertSliceMap`. -/
theorem genHilbertSliceMap_def (s : ℝ) (z : ℂ) :
    genHilbertSliceMap s z = (s : ℂ) / (((s : ℂ) - 1) * z + 1) := rfl

/-- Slice weight $w_s(z) = \frac{(1 - s)^b}{(s - 1) z + 1}$ for $s \in (0, 1)$. -/
def genHilbertSliceWeight (b s : ℝ) (z : ℂ) : ℂ :=
  (((1 - s) ^ b : ℝ) : ℂ) / (((s : ℂ) - 1) * z + 1)

/-- Definitional expansion of `Complex.genHilbertSliceWeight`. -/
theorem genHilbertSliceWeight_def (b s : ℝ) (z : ℂ) :
    genHilbertSliceWeight b s z = (((1 - s) ^ b : ℝ) : ℂ) / (((s : ℂ) - 1) * z + 1) := rfl

/-- Slice operator $T_s(f)(z) = w_s(z) f(\varphi_s(z))$. -/
def genHilbertSliceOp (b s : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  genHilbertSliceWeight b s z * f (genHilbertSliceMap s z)

/-- Definitional expansion of `Complex.genHilbertSliceOp`. -/
theorem genHilbertSliceOp_def (b s : ℝ) (f : ℂ → ℂ) (z : ℂ) :
    genHilbertSliceOp b s f z = genHilbertSliceWeight b s z * f (genHilbertSliceMap s z) := rfl

end Definitions

section SliceGeometry

/-- For `s ∈ (0, 1)` and `z ∈ ball (0 : ℂ) 1`, the slice denominator `((s : ℂ) - 1) * z + 1` has
norm strictly greater than `s`. -/
theorem norm_sliceDen_gt {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    s < ‖((s : ℂ) - 1) * z + 1‖ := by
  have hmul : ‖(1 - (s : ℂ)) * z‖ < 1 - s := by
    rw [norm_mul, show (1 : ℂ) - (s : ℂ) = ((1 - s : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_of_nonneg (sub_pos.mpr hs.2).le]
    nlinarith [mem_ball_zero_iff.mp hz, sub_pos.mpr hs.2]
  have htri := norm_sub_norm_le (1 : ℂ) ((1 - (s : ℂ)) * z)
  rw [norm_one, show (1 : ℂ) - (1 - (s : ℂ)) * z = ((s : ℂ) - 1) * z + 1 by ring] at htri
  linarith

private lemma norm_sliceDen_ge_one_sub {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (z : ℂ) :
    1 - ‖z‖ ≤ ‖((s : ℂ) - 1) * z + 1‖ := by
  have hmul : ‖(1 - (s : ℂ)) * z‖ ≤ ‖z‖ := by
    rw [norm_mul, show (1 : ℂ) - (s : ℂ) = ((1 - s : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_of_nonneg (sub_pos.mpr hs.2).le]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [hs.1])
  have htri := norm_sub_norm_le (1 : ℂ) ((1 - (s : ℂ)) * z)
  rw [norm_one, show (1 : ℂ) - (1 - (s : ℂ)) * z = ((s : ℂ) - 1) * z + 1 by ring] at htri
  linarith

/-- For `s ∈ (0, 1)` and `z ∈ ball (0 : ℂ) 1`, the slice denominator `((s : ℂ) - 1) * z + 1` is
nonzero. -/
theorem sliceDen_ne_zero {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ((s : ℂ) - 1) * z + 1 ≠ 0 :=
  norm_pos_iff.mp (hs.1.trans (norm_sliceDen_gt hs hz))

/-- For `s ∈ (0, 1)`, `genHilbertSliceMap s` maps `ball (0 : ℂ) 1` into `ball (0 : ℂ) 1`. -/
theorem mapsTo_ball_genHilbertSliceMap {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    MapsTo (genHilbertSliceMap s) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun z hz ↦ by
  rw [mem_ball_zero_iff, genHilbertSliceMap_def, norm_div, Complex.norm_of_nonneg hs.1.le]
  exact (div_lt_one (hs.1.trans (norm_sliceDen_gt hs hz))).mpr (norm_sliceDen_gt hs hz)

/-- At `z = 0`, `genHilbertSliceMap s 0 = s`. -/
@[simp]
theorem genHilbertSliceMap_zero (s : ℝ) : genHilbertSliceMap s 0 = (s : ℂ) := by
  simp [genHilbertSliceMap_def]

/-- Complex derivative of `genHilbertSliceMap s` at `z ∈ ball (0 : ℂ) 1` for `s ∈ (0, 1)`. -/
theorem hasDerivAt_genHilbertSliceMap {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    HasDerivAt (genHilbertSliceMap s)
      ((s : ℂ) * (1 - (s : ℂ)) / (((s : ℂ) - 1) * z + 1) ^ 2) z := by
  have hden : HasDerivAt (fun w : ℂ ↦ ((s : ℂ) - 1) * w + 1) ((s : ℂ) - 1) z := by
    simpa using (((hasDerivAt_id z).const_mul ((s : ℂ) - 1)).add_const 1)
  refine ((hasDerivAt_const z (s : ℂ)).div hden (sliceDen_ne_zero hs hz) |>.congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ (genHilbertSliceMap_def s _).symm)).congr_deriv ?_
  ring

/-- Holomorphicity of `genHilbertSliceMap s` on `ball (0 : ℂ) 1` for `s ∈ (0, 1)`. -/
theorem differentiableOn_genHilbertSliceMap {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    DifferentiableOn ℂ (genHilbertSliceMap s) (ball (0 : ℂ) 1) := fun _ hz ↦
  (hasDerivAt_genHilbertSliceMap hs hz).differentiableAt.differentiableWithinAt

/-- Holomorphicity of `genHilbertSliceWeight b s` on `ball (0 : ℂ) 1` for `s ∈ (0, 1)`. -/
theorem differentiableOn_genHilbertSliceWeight (b : ℝ) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    DifferentiableOn ℂ (genHilbertSliceWeight b s) (ball (0 : ℂ) 1) :=
  (differentiableOn_const _).div
    (((differentiableOn_const _).mul differentiableOn_id).add (differentiableOn_const _))
    (fun _ hz ↦ sliceDen_ne_zero hs hz)

/-- Left-inverse formula $\varphi_s^{-1}(\varphi_s(z)) = z$ for `s ∈ (0, 1)` and `z ∈ ball 0 1`. -/
theorem genHilbertSliceMap_inv {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    (genHilbertSliceMap s z - (s : ℂ)) / ((1 - (s : ℂ)) * genHilbertSliceMap s z) = z := by
  have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.1.ne'
  have h1s : 1 - (s : ℂ) ≠ 0 := sub_ne_zero.mpr (Complex.ofReal_injective.ne hs.2.ne')
  have hden := sliceDen_ne_zero hs hz
  rw [genHilbertSliceMap_def]; field_simp [hs0, h1s, hden]; ring

/-- Right-inverse formula $\varphi_s((w - s) / ((1 - s) w)) = w$ for `s ∈ (0, 1)` and `w ≠ 0`. -/
theorem genHilbertSliceMap_comp_inv {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) {w : ℂ} (hw : w ≠ 0) :
    genHilbertSliceMap s ((w - (s : ℂ)) / ((1 - (s : ℂ)) * w)) = w := by
  have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.1.ne'
  have h1s : 1 - (s : ℂ) ≠ 0 := sub_ne_zero.mpr (Complex.ofReal_injective.ne hs.2.ne')
  have hden : ((s : ℂ) - 1) * ((w - (s : ℂ)) / ((1 - (s : ℂ)) * w)) + 1 = (s : ℂ) / w := by
    field_simp [h1s, hw]; ring
  rw [genHilbertSliceMap_def, hden]; field_simp [hs0, hw]

/-- Injectivity of `genHilbertSliceMap s` on `ball (0 : ℂ) 1` for `s ∈ (0, 1)`. -/
theorem injOn_genHilbertSliceMap {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    InjOn (genHilbertSliceMap s) (ball (0 : ℂ) 1) := fun z₁ hz₁ z₂ hz₂ h ↦ by
  have h1 := genHilbertSliceMap_inv hs hz₁
  have h2 := genHilbertSliceMap_inv hs hz₂
  rw [h] at h1; exact h1.symm.trans h2

/-- Weight composition identity $w_s(\varphi_s^{-1}(z)) = \frac{z}{s} (1 - s)^b$. -/
theorem genHilbertSliceWeight_comp_inv (b : ℝ) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    {z : ℂ} (hz : z ≠ 0) :
    genHilbertSliceWeight b s ((z - (s : ℂ)) / ((1 - (s : ℂ)) * z)) =
      z / (s : ℂ) * (((1 - s) ^ b : ℝ) : ℂ) := by
  have h1s : 1 - (s : ℂ) ≠ 0 := sub_ne_zero.mpr (Complex.ofReal_injective.ne hs.2.ne')
  have hden : ((s : ℂ) - 1) * ((z - (s : ℂ)) / ((1 - (s : ℂ)) * z)) + 1 = (s : ℂ) / z := by
    field_simp [h1s, hz]; ring
  rw [genHilbertSliceWeight_def, hden, div_div_eq_mul_div]; ring

/-- Jacobian modulus identity $|\varphi_s'(z)|^2 = \frac{s^2}{(1 - s)^{4b - 2}} |w_s(z)|^4$. -/
theorem norm_deriv_genHilbertSliceMap_sq (b : ℝ) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖deriv (genHilbertSliceMap s) z‖ ^ 2 =
      s ^ 2 / (1 - s) ^ (4 * b - 2) * ‖genHilbertSliceWeight b s z‖ ^ 4 := by
  have h1s : 0 < 1 - s := sub_pos.mpr hs.2
  rw [(hasDerivAt_genHilbertSliceMap hs hz).deriv, genHilbertSliceWeight_def, norm_div, norm_mul,
    norm_pow, norm_div, Complex.norm_of_nonneg hs.1.le,
    show 1 - (s : ℂ) = ((1 - s : ℝ) : ℂ) by push_cast; rfl, Complex.norm_of_nonneg h1s.le,
    Complex.norm_of_nonneg (Real.rpow_nonneg h1s.le b), div_pow, div_pow, mul_pow]
  have h4b : ((1 - s) ^ b) ^ 4 = (1 - s) ^ (4 * b) := by
    rw [← Real.rpow_natCast ((1 - s) ^ b) 4, ← Real.rpow_mul h1s.le]; ring_nf
  have hsub : (1 - s) ^ (4 * b) / (1 - s) ^ (4 * b - 2) = (1 - s) ^ 2 := by
    rw [← Real.rpow_sub h1s]; norm_num
  rw [h4b, show (‖((s : ℂ) - 1) * z + 1‖ ^ 2) ^ 2 = ‖((s : ℂ) - 1) * z + 1‖ ^ 4 by ring]
  calc s ^ 2 * (1 - s) ^ 2 / ‖((s : ℂ) - 1) * z + 1‖ ^ 4
      = s ^ 2 * ((1 - s) ^ (4 * b) / (1 - s) ^ (4 * b - 2)) /
          ‖((s : ℂ) - 1) * z + 1‖ ^ 4 := by rw [hsub]
    _ = s ^ 2 / (1 - s) ^ (4 * b - 2) *
          ((1 - s) ^ (4 * b) / ‖((s : ℂ) - 1) * z + 1‖ ^ 4) := by ring

end SliceGeometry

/-! ### 3. Analyticity, Taylor Series, and Slice Representation -/

section SeriesAndAnalyticity

private lemma neg_one_pow_mul_ringChoose_neg_op (a : ℂ) (n : ℕ) :
    (-1 : ℂ) ^ n * Ring.choose (-a) n = (ascPochhammer ℂ n).eval a / (Nat.factorial n : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hprev := (eq_div_iff (Nat.cast_ne_zero.mpr n.factorial_ne_zero)).mp ih
    have hchoose : ((n + 1 : ℕ) : ℂ) * Ring.choose (-a) (n + 1) =
        Ring.choose (-a) n * (-a - n) := by
      simpa only [Nat.choose_succ_self_right, Nat.add_sub_cancel_left, Ring.choose_one_right,
        nsmul_eq_mul] using Ring.choose_smul_choose (-a) (Nat.le_add_right n 1)
    rw [eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), pow_succ,
      ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul]
    linear_combination (-1 : ℂ) ^ n * (Nat.factorial n : ℂ) * (-hchoose) + (a + (n : ℂ)) * hprev

private lemma hasSum_one_sub_cpow_neg_op (a : ℂ) {w : ℂ} (hw : ‖w‖ < 1) :
    HasSum (fun n : ℕ ↦ (ascPochhammer ℂ n).eval a / (Nat.factorial n : ℂ) * w ^ n)
      ((1 - w) ^ (-a)) := by
  have h := (one_add_cpow_hasFPowerSeriesOnBall_zero (a := -a)).hasSum (by
    rw [Metric.mem_eball, edist_dist, dist_zero_right, norm_neg]
    exact ENNReal.ofReal_lt_one.mpr hw)
  rw [zero_add, ← sub_eq_add_neg] at h
  refine h.congr_fun fun n ↦ ?_
  simp only [binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul]
  rw [neg_eq_neg_one_mul w, mul_pow, ← mul_assoc, mul_comm (Ring.choose (-a) n),
    neg_one_pow_mul_ringChoose_neg_op]

private lemma ascPochhammer_eval_ofReal_op (n : ℕ) (a : ℝ) :
    (ascPochhammer ℂ n).eval (a : ℂ) = (((ascPochhammer ℝ n).eval a : ℝ) : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih => rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ih]; push_cast; ring

private lemma hasSum_one_sub_cpow_neg_gamma {b : ℝ} (hb : -1 < b) {w : ℂ} (hw : ‖w‖ < 1) :
    HasSum (fun n : ℕ ↦
        ((Real.Gamma ((n : ℝ) + b + 1) /
          (Real.Gamma ((n : ℝ) + 1) * Real.Gamma (b + 1)) : ℝ) : ℂ) * w ^ n)
      (1 / (1 - w) ^ ((b + 1 : ℝ) : ℂ)) := by
  have h := hasSum_one_sub_cpow_neg_op ((b + 1 : ℝ) : ℂ) hw
  rw [show (1 - w) ^ (-((b + 1 : ℝ) : ℂ)) = 1 / (1 - w) ^ ((b + 1 : ℝ) : ℂ) by
    rw [Complex.cpow_neg, one_div]] at h
  refine h.congr_fun fun n ↦ ?_
  have hpoch := Real.Gamma_add_nat_div_Gamma_eq (n := n) (b + 1)
    fun k _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]
  rw [ascPochhammer_eval_ofReal_op, ← Complex.ofReal_natCast, ← Complex.ofReal_div, ← hpoch,
    Real.Gamma_nat_eq_factorial n, show b + 1 + (n : ℝ) = (n : ℝ) + b + 1 by ring, div_div,
    mul_comm (Real.Gamma (b + 1))]

/-- For `-1 < r`, `t ↦ (1 - t) ^ r` is integrable on `(0, 1)`. -/
theorem integrableOn_one_sub_rpow_Ioo {r : ℝ} (hr : -1 < r) :
    IntegrableOn (fun t : ℝ ↦ (1 - t) ^ r) (Ioo (0 : ℝ) 1) volume := by
  rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  have h := (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1) hr).comp_sub_left 1
  simp only [sub_zero, sub_self] at h; exact h.symm

private lemma integrableOn_one_sub_rpow_mul_pow {r : ℝ} (hr : -1 < r) (m : ℕ) :
    IntegrableOn (fun t : ℝ ↦ (1 - t) ^ r * t ^ m) (Ioo (0 : ℝ) 1) volume := by
  have hcont : ContinuousOn (fun t : ℝ ↦ (1 - t) ^ r * t ^ m) (Ioo (0 : ℝ) 1) :=
    ((continuousOn_const.sub continuousOn_id).rpow_const fun t (ht : t ∈ Ioo (0 : ℝ) 1) ↦
      Or.inl (sub_pos.mpr ht.2).ne').mul (continuousOn_id.pow m)
  refine (integrableOn_one_sub_rpow_Ioo hr).mono' (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (sub_pos.mpr ht.2).le _)
    (pow_nonneg ht.1.le _))]
  exact mul_le_of_le_one_right (Real.rpow_nonneg (sub_pos.mpr ht.2).le _)
    (pow_le_one₀ ht.1.le ht.2.le)

private lemma hasSum_integral_Ioo_of_bound {F : ℕ → ℝ → ℂ} {c : ℕ → ℝ} {M : ℝ → ℝ}
    {g : ℝ → ℂ} (hF : ∀ n : ℕ, IntegrableOn (F n) (Ioo (0 : ℝ) 1) volume)
    (hM : IntegrableOn M (Ioo (0 : ℝ) 1) volume) (hc : Summable c)
    (hbd : ∀ n : ℕ, ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), ‖F n t‖ ≤ c n * M t)
    (hpt : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), HasSum (fun n : ℕ ↦ F n t) (g t)) :
    HasSum (fun n : ℕ ↦ ∫ t in (0 : ℝ)..1, F n t) (∫ t in (0 : ℝ)..1, g t) := by
  have hF_bd : ∀ n : ℕ, ∫ t in Ioo (0 : ℝ) 1, ‖F n t‖ ≤ c n * ∫ t in Ioo (0 : ℝ) 1, M t :=
    fun n ↦ (integral_mono_ae (hF n).norm (hM.const_mul _) (hbd n)).trans_eq
      (integral_const_mul _ _)
  have hs := hasSum_integral_of_summable_integral_norm hF
    (Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hF_bd
      (hc.mul_right _))
  rw [integral_congr_ae (hpt.mono fun t ht ↦ ht.tsum_eq)] at hs
  simpa only [intervalIntegral.integral_of_le zero_le_one,
    MeasureTheory.integral_Ioc_eq_integral_Ioo] using hs

private lemma norm_eval_real_le {p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)]
    (f : DiskWeightedBergmanSpace p α) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    ‖f (t : ℂ)‖ ≤ (α + 1) ^ (1 / p) * (1 - t) ^ (-((α + 2) / p)) * ‖f‖ := by
  have hp0 : 0 < p := p_pos_op (p := p); have hα1 : 0 < α + 1 := alpha_add_one_pos_op (α := α)
  have hα2 : 0 < α + 2 := by linarith
  have htB : (t : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_of_nonneg ht0]; exact ht1
  have h1tsq : 1 - t ≤ 1 - ‖(t : ℂ)‖ ^ 2 := by rw [Complex.norm_of_nonneg ht0]; nlinarith
  exact (f.norm_eval_le htB).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (sub_pos.mpr ht1) h1tsq
      (neg_nonpos.mpr (div_nonneg hα2.le hp0.le))) (Real.rpow_nonneg hα1.le _)) (norm_nonneg f))

private lemma norm_eval_mul_one_sub_rpow_le {b p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)]
    (f : DiskWeightedBergmanSpace p α) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    ‖f (t : ℂ)‖ * (1 - t) ^ b ≤ (α + 1) ^ (1 / p) * ‖f‖ * (1 - t) ^ (b - (α + 2) / p) := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  calc ‖f (t : ℂ)‖ * (1 - t) ^ b
      ≤ ((α + 1) ^ (1 / p) * (1 - t) ^ (-((α + 2) / p)) * ‖f‖) * (1 - t) ^ b :=
        mul_le_mul_of_nonneg_right (norm_eval_real_le f ht0 ht1) (Real.rpow_nonneg h1t.le _)
    _ = (α + 1) ^ (1 / p) * ‖f‖ * (1 - t) ^ (b - (α + 2) / p) := by
        rw [mul_assoc _ ((1 - t) ^ (-((α + 2) / p))), mul_comm ((1 - t) ^ (-((α + 2) / p))) ‖f‖,
          ← mul_assoc, mul_assoc ((α + 1) ^ (1 / p) * ‖f‖), ← Real.rpow_add h1t]; ring_nf

private lemma integrable_weighted_eval_Ioo {b p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)]
    (hbp : α + 2 < p * (b + 1)) (f : DiskWeightedBergmanSpace p α) :
    IntegrableOn (fun t : ℝ ↦ ‖f (t : ℂ)‖ * (1 - t) ^ b) (Ioo (0 : ℝ) 1) volume := by
  have hp0 : 0 < p := p_pos_op (p := p)
  have hexp : -1 < b - (α + 2) / p := by
    have : (α + 2) / p < b + 1 := (div_lt_iff₀ hp0).mpr (by linarith); linarith
  have hf_cont : ContinuousOn (fun t : ℝ ↦ f (t : ℂ)) (Ioo (0 : ℝ) 1) :=
    f.continuousOn.comp Complex.continuous_ofReal.continuousOn fun t ht ↦ by
      rw [mem_ball_zero_iff, Complex.norm_of_nonneg ht.1.le]; exact ht.2
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ ‖f (t : ℂ)‖ * (1 - t) ^ b)
      (volume.restrict (Ioo (0 : ℝ) 1)) :=
    (hf_cont.norm.mul ((continuousOn_const.sub continuousOn_id).rpow_const fun t
      (ht : t ∈ Ioo (0 : ℝ) 1) ↦ Or.inl (sub_pos.mpr ht.2).ne')).aestronglyMeasurable
      measurableSet_Ioo
  refine ((integrableOn_one_sub_rpow_Ioo hexp).const_mul ((α + 1) ^ (1 / p) * ‖f‖)).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (sub_pos.mpr ht.2).le _))]
  exact norm_eval_mul_one_sub_rpow_le f ht.1.le ht.2

private lemma intervalIntegrable_weighted_mul_pow {b p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)]
    (hbp : α + 2 < p * (b + 1)) (f : DiskWeightedBergmanSpace p α) (n : ℕ) :
    IntervalIntegrable (fun t : ℝ ↦ f (t : ℂ) * (((1 - t) ^ b * t ^ n : ℝ) : ℂ)) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  have hf_cont : ContinuousOn (fun t : ℝ ↦ f (t : ℂ)) (Ioo (0 : ℝ) 1) :=
    f.continuousOn.comp Complex.continuous_ofReal.continuousOn fun t ht ↦ by
      rw [mem_ball_zero_iff, Complex.norm_of_nonneg ht.1.le]; exact ht.2
  have hreal_cont : ContinuousOn (fun t : ℝ ↦ ((1 - t) ^ b * t ^ n : ℝ)) (Ioo (0 : ℝ) 1) :=
    ((continuousOn_const.sub continuousOn_id).rpow_const fun t (ht : t ∈ Ioo (0 : ℝ) 1) ↦
      Or.inl (sub_pos.mpr ht.2).ne').mul (continuousOn_id.pow n)
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ f (t : ℂ) * (((1 - t) ^ b * t ^ n : ℝ) : ℂ))
      (volume.restrict (Ioo (0 : ℝ) 1)) :=
    (hf_cont.mul (Complex.continuous_ofReal.continuousOn.comp hreal_cont
      (fun _ _ ↦ mem_univ _))).aestronglyMeasurable measurableSet_Ioo
  refine (integrable_weighted_eval_Ioo hbp f).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [norm_mul, Complex.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (sub_pos.mpr ht.2).le _)
    (pow_nonneg ht.1.le _)), ← mul_assoc]
  exact mul_le_of_le_one_right (mul_nonneg (norm_nonneg _)
    (Real.rpow_nonneg (sub_pos.mpr ht.2).le _)) (pow_le_one₀ ht.1.le ht.2.le)

private lemma norm_genHilbertIntegral_integrand_le {b : ℝ} (hb1 : 0 < b + 1) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (g : ℂ → ℂ) :
    ‖g (t : ℂ) * (((1 - t) ^ b : ℝ) : ℂ) / (1 - (t : ℂ) * z) ^ ((b + 1 : ℝ) : ℂ)‖ ≤
      (1 - ‖z‖) ^ (-(b + 1)) * (‖g (t : ℂ)‖ * (1 - t) ^ b) := by
  have h1z : 0 < 1 - ‖z‖ := sub_pos.mpr (mem_ball_zero_iff.mp hz)
  have hmul : ‖(t : ℂ) * z‖ ≤ ‖z‖ := by
    rw [norm_mul, Complex.norm_of_nonneg ht.1.le]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2.le
  have hlo : 1 - ‖z‖ ≤ ‖1 - (t : ℂ) * z‖ := by
    have h := norm_sub_norm_le (1 : ℂ) ((t : ℂ) * z); rw [norm_one] at h; linarith
  have h1tz : 1 - (t : ℂ) * z ≠ 0 := norm_pos_iff.mp (h1z.trans_le hlo)
  rw [norm_div, norm_mul, Complex.norm_of_nonneg (Real.rpow_nonneg (sub_pos.mpr ht.2).le _),
    Complex.norm_cpow_of_ne_zero h1tz, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    Real.exp_zero, div_one, div_eq_mul_inv, ← Real.rpow_neg (norm_nonneg _), mul_comm]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos h1z hlo (neg_nonpos.mpr hb1.le))
    (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (sub_pos.mpr ht.2).le _))

/-- Interval integrability of the `genHilbertIntegral` integrand on `[0, 1]` for
`f : DiskWeightedBergmanSpace p α` and `z ∈ ball (0 : ℂ) 1` when `α + 2 < p * (b + 1)`. -/
theorem intervalIntegrable_genHilbertIntegral_fun {b p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)]
    (hbp : α + 2 < p * (b + 1)) (f : DiskWeightedBergmanSpace p α)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    IntervalIntegrable (fun t : ℝ ↦
      f (t : ℂ) * (((1 - t) ^ b : ℝ) : ℂ) / (1 - (t : ℂ) * z) ^ ((b + 1 : ℝ) : ℂ))
      volume 0 1 := by
  have hp0 : 0 < p := p_pos_op (p := p); have hα2 : 0 < α + 2 := by linarith [(Fact.out : -1 < α)]
  have hb1 : 0 < b + 1 := by nlinarith
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  have hf_cont : ContinuousOn (fun t : ℝ ↦ f (t : ℂ)) (Ioo (0 : ℝ) 1) :=
    f.continuousOn.comp Complex.continuous_ofReal.continuousOn fun t ht ↦ by
      rw [mem_ball_zero_iff, Complex.norm_of_nonneg ht.1.le]; exact ht.2
  have hden_cont : ContinuousOn
      (fun t : ℝ ↦ (1 - (t : ℂ) * z) ^ ((b + 1 : ℝ) : ℂ)) (Ioo (0 : ℝ) 1) :=
    ContinuousOn.cpow_const
      (continuousOn_const.sub (Complex.continuous_ofReal.continuousOn.mul continuousOn_const))
      fun t (ht : t ∈ Ioo (0 : ℝ) 1) ↦ Or.inl <| by
        have hmul : ‖(t : ℂ) * z‖ ≤ ‖z‖ := by
          rw [norm_mul, Complex.norm_of_nonneg ht.1.le]
          exact mul_le_of_le_one_left (norm_nonneg _) ht.2.le
        have hre := Complex.re_le_norm ((t : ℂ) * z)
        simp only [Complex.sub_re, Complex.one_re]; linarith
  have hden_ne : ∀ t ∈ Ioo (0 : ℝ) 1,
      (1 - (t : ℂ) * z) ^ ((b + 1 : ℝ) : ℂ) ≠ 0 := fun t ht ↦ by
    have hmul : ‖(t : ℂ) * z‖ < 1 := by
      rw [norm_mul, Complex.norm_of_nonneg ht.1.le]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2.le).trans_lt hz1
    have h1tz : 1 - (t : ℂ) * z ≠ 0 := fun h0 ↦ by
      have : ‖1 - (t : ℂ) * z‖ = 0 := by rw [h0, norm_zero]
      have := norm_sub_norm_le (1 : ℂ) ((t : ℂ) * z); rw [norm_one] at this; linarith
    exact Complex.cpow_ne_zero_iff.mpr (Or.inl h1tz)
  have hb_cont : ContinuousOn (fun t : ℝ ↦ (((1 - t) ^ b : ℝ) : ℂ)) (Ioo (0 : ℝ) 1) :=
    Complex.continuous_ofReal.continuousOn.comp ((continuousOn_const.sub continuousOn_id).rpow_const
      fun t (ht : t ∈ Ioo (0 : ℝ) 1) ↦ Or.inl (sub_pos.mpr ht.2).ne') (fun _ _ ↦ mem_univ _)
  refine ((integrable_weighted_eval_Ioo hbp f).const_mul ((1 - ‖z‖) ^ (-(b + 1)))).mono'
    (((hf_cont.mul hb_cont).div hden_cont hden_ne).aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact norm_genHilbertIntegral_integrand_le hb1 hz ht f

private lemma hasSum_genHilbertIntegral {b p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)]
    (hbp : α + 2 < p * (b + 1)) (f : DiskWeightedBergmanSpace p α)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦
      (((Real.Gamma ((n : ℝ) + b + 1) / (Real.Gamma ((n : ℝ) + 1) * Real.Gamma (b + 1)) : ℝ) : ℂ) *
        ∫ t in (0 : ℝ)..1, f (t : ℂ) * (((1 - t) ^ b * t ^ n : ℝ) : ℂ)) * z ^ n)
      (genHilbertIntegral b f z) := by
  have hp0 : 0 < p := p_pos_op (p := p); have hα2 : 0 < α + 2 := by linarith [(Fact.out : -1 < α)]
  have hb : -1 < b := by nlinarith
  let c : ℕ → ℝ := fun n ↦
    Real.Gamma ((n : ℝ) + b + 1) / (Real.Gamma ((n : ℝ) + 1) * Real.Gamma (b + 1))
  have hc_nn : ∀ n : ℕ, 0 ≤ c n := fun n ↦ by
    dsimp [c]
    have h1 : 0 < Real.Gamma ((n : ℝ) + b + 1) :=
      Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have h2 : 0 < Real.Gamma ((n : ℝ) + 1) := Real.Gamma_pos_of_pos (by positivity)
    have h3 : 0 < Real.Gamma (b + 1) := Real.Gamma_pos_of_pos (by linarith)
    positivity
  have hsum_c : Summable (fun n : ℕ ↦ c n * ‖z‖ ^ n) := by
    have hz_norm : ‖((‖z‖ : ℝ) : ℂ)‖ < 1 := by
      rw [Complex.norm_of_nonneg (norm_nonneg z)]; exact mem_ball_zero_iff.mp hz
    exact Complex.summable_ofReal.mp
      ((hasSum_one_sub_cpow_neg_gamma hb hz_norm).summable.congr fun n ↦ by simp [c])
  have hs := hasSum_integral_Ioo_of_bound (F := fun n t ↦
      (c n : ℂ) * (f (t : ℂ) * (((1 - t) ^ b * t ^ n : ℝ) : ℂ)) * z ^ n)
    (c := fun n ↦ c n * ‖z‖ ^ n) (M := fun t ↦ ‖f (t : ℂ)‖ * (1 - t) ^ b)
    (g := fun t ↦ f (t : ℂ) * (((1 - t) ^ b : ℝ) : ℂ) / (1 - (t : ℂ) * z) ^ ((b + 1 : ℝ) : ℂ))
    (fun n ↦ (((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      (intervalIntegrable_weighted_mul_pow hbp f n)).const_mul (c n : ℂ)).mul_const (z ^ n))
    (integrable_weighted_eval_Ioo hbp f) hsum_c
    (fun n ↦ (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ by
      rw [norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_of_nonneg (hc_nn n),
        Complex.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (sub_pos.mpr ht.2).le _)
          (pow_nonneg ht.1.le _))]
      calc c n * (‖f (t : ℂ)‖ * ((1 - t) ^ b * t ^ n)) * ‖z‖ ^ n
          ≤ c n * (‖f (t : ℂ)‖ * ((1 - t) ^ b * 1)) * ‖z‖ ^ n :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (pow_le_one₀ ht.1.le ht.2.le)
                (Real.rpow_nonneg (sub_pos.mpr ht.2).le _)) (norm_nonneg _)) (hc_nn n))
              (pow_nonneg (norm_nonneg _) _)
        _ = c n * ‖z‖ ^ n * (‖f (t : ℂ)‖ * (1 - t) ^ b) := by ring)
    ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ by
      have htz_norm : ‖(t : ℂ) * z‖ < 1 := by
        rw [norm_mul, Complex.norm_of_nonneg ht.1.le]
        exact (mul_le_of_le_one_left (norm_nonneg _) ht.2.le).trans_lt (mem_ball_zero_iff.mp hz)
      have htz := (hasSum_one_sub_cpow_neg_gamma hb htz_norm).mul_left
        (f (t : ℂ) * (((1 - t) ^ b : ℝ) : ℂ))
      rw [mul_one_div] at htz
      exact htz.congr_fun fun n ↦ by
        simp only [c, mul_pow, Complex.ofReal_mul, Complex.ofReal_pow]; ring)
  rw [← genHilbertIntegral_def] at hs
  refine hs.congr_fun fun n ↦ ?_
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]

private lemma hasFPowerSeriesOnBall_of_hasSum_ball {g : ℂ → ℂ} {a : ℕ → ℂ}
    (h : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ a n * z ^ n) (g z)) :
    HasFPowerSeriesOnBall g (FormalMultilinearSeries.ofScalars ℂ a) 0 1 := by
  let p := FormalMultilinearSeries.ofScalars ℂ a
  have hrad : (1 : ℝ≥0∞) ≤ p.radius := by
    by_contra hlt; push Not at hlt
    obtain ⟨r, hr_lo, hr_hi⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hlt
    have hrz : ((r : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_of_nonneg r.coe_nonneg]; exact_mod_cast hr_hi
    have hsumm : Summable (fun n : ℕ ↦ ‖p n‖ * (r : ℝ) ^ n) :=
      ((h _ hrz).summable.norm).congr fun n ↦ by
        rw [norm_mul, norm_pow, Complex.norm_of_nonneg r.coe_nonneg,
          FormalMultilinearSeries.ofScalars_norm]
    exact not_le_of_gt hr_lo (p.le_radius_of_summable_norm hsumm)
  refine ⟨hrad, zero_lt_one, fun {y} hy ↦ ?_⟩
  rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ENNReal.ofReal_lt_one] at hy
  rw [zero_add]
  exact (h y (mem_ball_zero_iff.mpr hy)).congr_fun fun n ↦ by
    simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]

/-- Holomorphicity of `genHilbertIntegral b f` on `ball (0 : ℂ) 1`. -/
theorem differentiableOn_genHilbertIntegral {b p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)]
    (hbp : α + 2 < p * (b + 1)) (f : DiskWeightedBergmanSpace p α) :
    DifferentiableOn ℂ (genHilbertIntegral b f) (ball (0 : ℂ) 1) := by
  have hfp := hasFPowerSeriesOnBall_of_hasSum_ball fun z hz ↦ hasSum_genHilbertIntegral hbp f hz
  intro z hz
  exact (hfp.analyticAt_of_mem (by
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ENNReal.ofReal_lt_one]
    exact mem_ball_zero_iff.mp hz)).differentiableAt.differentiableWithinAt

/-- Exact integral formula for the `n`-th Taylor coefficient of `genHilbertIntegral b f` at `0`. -/
theorem taylorCoeff_genHilbertIntegral {b p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)]
    (hbp : α + 2 < p * (b + 1)) (f : DiskWeightedBergmanSpace p α) (n : ℕ) :
    (n.factorial : ℂ)⁻¹ * iteratedDeriv n (genHilbertIntegral b f) 0 =
      (((Real.Gamma ((n : ℝ) + b + 1) /
        (Real.Gamma ((n : ℝ) + 1) * Real.Gamma (b + 1)) : ℝ) : ℂ) *
        ∫ t in (0 : ℝ)..1, f (t : ℂ) * (((1 - t) ^ b * t ^ n : ℝ) : ℂ)) := by
  have hfp := hasFPowerSeriesOnBall_of_hasSum_ball fun z hz ↦ hasSum_genHilbertIntegral hbp f hz
  have h := hfp.factorial_smul 1 (n := n)
  simp only [FormalMultilinearSeries.apply_eq_prod_smul_coeff, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, nsmul_eq_mul, one_pow, one_mul,
    FormalMultilinearSeries.coeff_ofScalars, ← iteratedDeriv_eq_iteratedFDeriv] at h
  rw [← h, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

/-- Taylor-integral representation of radial dilations `radDil` in terms of `genHilbertCoeff`. -/
theorem integral_radDil_weighted_mul_pow {b p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)]
    (hb : -1 < b) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (f : DiskWeightedBergmanSpace p α) (n : ℕ) :
    (((Real.Gamma ((n : ℝ) + b + 1) /
        (Real.Gamma ((n : ℝ) + 1) * Real.Gamma (b + 1)) : ℝ) : ℂ) *
        ∫ t in (0 : ℝ)..1,
          DiskWeightedBergmanSpace.radDil p α r hr0 hr1.le f (t : ℂ) *
            (((1 - t) ^ b * t ^ n : ℝ) : ℂ)) =
      ∑' k : ℕ, (genHilbertCoeff b n k : ℂ) *
        ((r : ℂ) ^ k * DiskWeightedBergmanSpace.taylorCoeffCLM p α k f) := by
  let a : ℕ → ℂ := fun k ↦ (r : ℂ) ^ k * DiskWeightedBergmanSpace.taylorCoeffCLM p α k f
  have hr_ball : (r : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_of_nonneg hr0]; exact hr1
  have ha_summ : Summable (fun k : ℕ ↦ ‖a k‖) :=
    ((f.hasSum_taylorCoeffCLM_mul_pow hr_ball).summable.norm).congr fun k ↦ by
      dsimp only [a]; rw [mul_comm]
  have hs := hasSum_integral_Ioo_of_bound
    (F := fun k t ↦ a k * (((1 - t) ^ b * t ^ (n + k) : ℝ) : ℂ))
    (c := fun k ↦ ‖a k‖) (M := fun t ↦ (1 - t) ^ b)
    (g := fun t ↦ DiskWeightedBergmanSpace.radDil p α r hr0 hr1.le f (t : ℂ) *
      (((1 - t) ^ b * t ^ n : ℝ) : ℂ))
    (fun k ↦ (Complex.ofRealCLM.integrable_comp
      (integrableOn_one_sub_rpow_mul_pow hb (n + k))).const_mul (a k))
    (integrableOn_one_sub_rpow_Ioo hb) ha_summ
    (fun k ↦ (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ by
      rw [norm_mul, Complex.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (sub_pos.mpr ht.2).le _)
        (pow_nonneg ht.1.le _))]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right
        (Real.rpow_nonneg (sub_pos.mpr ht.2).le _) (pow_le_one₀ ht.1.le ht.2.le)) (norm_nonneg _))
    ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ by
      have htB : (t : ℂ) ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, Complex.norm_of_nonneg ht.1.le]; exact ht.2
      have hrtB : (r : ℂ) * (t : ℂ) ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr0, Complex.norm_of_nonneg ht.1.le]
        exact (mul_le_of_le_one_right hr0 ht.2.le).trans_lt hr1
      rw [DiskWeightedBergmanSpace.radDil_apply_of_mem r hr0 hr1.le f htB]
      exact ((f.hasSum_taylorCoeffCLM_mul_pow hrtB).mul_right
        (((1 - t) ^ b * t ^ n : ℝ) : ℂ)).congr_fun fun k ↦ by
          simp only [a, pow_add, mul_pow, Complex.ofReal_mul, Complex.ofReal_pow]; ring)
  rw [← hs.tsum_eq, ← hs.summable.tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [intervalIntegral.integral_const_mul]
  have hcomm := Complex.ofRealCLM.integral_comp_comm (integrableOn_one_sub_rpow_mul_pow hb (n + k))
  simp only [Complex.ofRealCLM_apply] at hcomm
  rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo,
    hcomm, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one]
  have hcoeff := congrArg ((↑) : ℝ → ℂ) (genHilbertCoeff_eq_gamma_mul_integral hb n k)
  rw [Complex.ofReal_mul] at hcoeff
  rw [hcoeff]; ring

/-- For every radial dilation `radDil p α r hr0 hr1.le f` (`0 ≤ r < 1`), the `n`-th Taylor
coefficient of `genHilbertIntegral b (radDil ... f)` equals
`∑' k, (genHilbertCoeff b n k : ℂ) * ((r : ℂ) ^ k * taylorCoeffCLM p α k f)`. -/
theorem taylorCoeff_genHilbertIntegral_radDil {b p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)]
    (hbp : α + 2 < p * (b + 1)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (f : DiskWeightedBergmanSpace p α) (n : ℕ) :
    (n.factorial : ℂ)⁻¹ * iteratedDeriv n
        (genHilbertIntegral b (DiskWeightedBergmanSpace.radDil p α r hr0 hr1.le f)) 0 =
      ∑' k : ℕ, (genHilbertCoeff b n k : ℂ) *
        ((r : ℂ) ^ k * DiskWeightedBergmanSpace.taylorCoeffCLM p α k f) := by
  have hp0 : 0 < p := p_pos_op (p := p); have hα2 : 0 < α + 2 := by linarith [(Fact.out : -1 < α)]
  rw [taylorCoeff_genHilbertIntegral hbp _ n,
    integral_radDil_weighted_mul_pow (by nlinarith) hr0 hr1 f n]

/-- Unconditional `radDil` Abel-summation limit for the Taylor coefficients of
`genHilbertIntegral b f` under `-1 < α`, `1 ≤ p`, `α + 2 < p * (b + 1)`. -/
theorem tendsto_taylorCoeff_genHilbertIntegral_radDil {b p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)]
    (hbp : α + 2 < p * (b + 1)) (f : DiskWeightedBergmanSpace p α) (n : ℕ) :
    Tendsto (fun r : ℝ ↦ ∑' k : ℕ, (genHilbertCoeff b n k : ℂ) *
        ((r : ℂ) ^ k * DiskWeightedBergmanSpace.taylorCoeffCLM p α k f))
      (𝓝[<] (1 : ℝ)) (𝓝 ((n.factorial : ℂ)⁻¹ * iteratedDeriv n (genHilbertIntegral b f) 0)) := by
  have hp0 : 0 < p := p_pos_op (p := p); have hα1 : 0 < α + 1 := alpha_add_one_pos_op (α := α)
  have hα2 : 0 < α + 2 := by linarith
  have hb : -1 < b := by nlinarith
  have hexp : -1 < b - (α + 2) / p := by
    have : (α + 2) / p < b + 1 := (div_lt_iff₀ hp0).mpr (by linarith); linarith
  let c : ℂ := ((Real.Gamma ((n : ℝ) + b + 1) /
    (Real.Gamma ((n : ℝ) + 1) * Real.Gamma (b + 1)) : ℝ) : ℂ)
  let I_pow : ℝ := ∫ t in (0 : ℝ)..1, (1 - t) ^ (b - (α + 2) / p)
  let L : DiskWeightedBergmanSpace p α →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun g ↦ c * ∫ t in (0 : ℝ)..1, g (t : ℂ) * (((1 - t) ^ b * t ^ n : ℝ) : ℂ)
        map_add' := fun g₁ g₂ ↦ by
          simp_rw [DiskWeightedBergmanSpace.add_apply, add_mul]
          rw [intervalIntegral.integral_add (intervalIntegrable_weighted_mul_pow hbp g₁ n)
            (intervalIntegrable_weighted_mul_pow hbp g₂ n), mul_add]
        map_smul' := fun k g ↦ by
          simp_rw [DiskWeightedBergmanSpace.smul_apply, mul_assoc,
            intervalIntegral.integral_const_mul, RingHom.id_apply, smul_eq_mul]; ring }
      (‖c‖ * ((α + 1) ^ (1 / p) * I_pow)) fun g ↦ by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [norm_mul, intervalIntegral.integral_of_le zero_le_one,
          MeasureTheory.integral_Ioc_eq_integral_Ioo]
        have hbd : ‖∫ t in Ioo (0 : ℝ) 1, g (t : ℂ) * (((1 - t) ^ b * t ^ n : ℝ) : ℂ)‖ ≤
            (α + 1) ^ (1 / p) * I_pow * ‖g‖ := by
          refine (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on
            ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
              (intervalIntegrable_weighted_mul_pow hbp g n)).norm
            ((integrableOn_one_sub_rpow_Ioo hexp).const_mul ((α + 1) ^ (1 / p) * ‖g‖))
            measurableSet_Ioo fun t ht ↦ ?_).trans_eq ?_)
          · rw [norm_mul, Complex.norm_of_nonneg (mul_nonneg
              (Real.rpow_nonneg (sub_pos.mpr ht.2).le _) (pow_nonneg ht.1.le _)), ← mul_assoc]
            exact (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _)
              (Real.rpow_nonneg (sub_pos.mpr ht.2).le b)) (pow_le_one₀ ht.1.le ht.2.le)).trans
              (norm_eval_mul_one_sub_rpow_le g ht.1.le ht.2)
          · rw [integral_const_mul, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
              ← intervalIntegral.integral_of_le zero_le_one]; dsimp [I_pow]; ring
        exact (mul_le_mul_of_nonneg_left hbd (norm_nonneg _)).trans_eq (by ring)
  have hlim := L.continuous.continuousAt.tendsto.comp (DiskWeightedBergmanSpace.tendsto_radDil f)
  rw [show L f = (n.factorial : ℂ)⁻¹ * iteratedDeriv n (genHilbertIntegral b f) 0 from
    (taylorCoeff_genHilbertIntegral hbp f n).symm] at hlim
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
  dsimp only [Function.comp_apply]
  split_ifs with hcond
  · exact integral_radDil_weighted_mul_pow hb hr0.le hr1 f n
  · exact absurd ⟨hr0.le, hr1.le⟩ hcond

/-- Under `Summable`, the `n`-th Taylor coefficient of `genHilbertIntegral b f` equals
`∑' k, (genHilbertCoeff b n k : ℂ) * taylorCoeffCLM p α k f`. -/
theorem taylorCoeff_genHilbertIntegral_eq_tsum {b p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)]
    (hbp : α + 2 < p * (b + 1)) (f : DiskWeightedBergmanSpace p α) (n : ℕ)
    (hsumm : Summable (fun k : ℕ ↦
      (genHilbertCoeff b n k : ℂ) * DiskWeightedBergmanSpace.taylorCoeffCLM p α k f)) :
    (n.factorial : ℂ)⁻¹ * iteratedDeriv n (genHilbertIntegral b f) 0 =
      ∑' k : ℕ, (genHilbertCoeff b n k : ℂ) * DiskWeightedBergmanSpace.taylorCoeffCLM p α k f := by
  refine tendsto_nhds_unique (tendsto_taylorCoeff_genHilbertIntegral_radDil hbp f n) ?_
  refine tendsto_tsum_of_dominated_convergence hsumm.norm (fun k ↦ ?_) ?_
  · have hc : Continuous (fun r : ℝ ↦ (genHilbertCoeff b n k : ℂ) *
        ((r : ℂ) ^ k * DiskWeightedBergmanSpace.taylorCoeffCLM p α k f)) := by fun_prop
    simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩ k
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_of_nonneg hr0.le, mul_left_comm _ (r ^ k)]
    calc r ^ k * (‖(genHilbertCoeff b n k : ℂ)‖ *
            ‖DiskWeightedBergmanSpace.taylorCoeffCLM p α k f‖)
        ≤ 1 * (‖(genHilbertCoeff b n k : ℂ)‖ *
            ‖DiskWeightedBergmanSpace.taylorCoeffCLM p α k f‖) :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ hr0.le hr1.le) (by positivity)
      _ = ‖(genHilbertCoeff b n k : ℂ) * DiskWeightedBergmanSpace.taylorCoeffCLM p α k f‖ := by
          rw [one_mul, norm_mul]

private lemma hasSum_integral_genHilbertSliceOp_monomial {b p α : ℝ} [Fact (-1 < α)]
    (hb : -1 < b) (k : ℕ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ (genHilbertCoeff b n k : ℂ) * z ^ n)
      (∫ s in (0 : ℝ)..1, genHilbertSliceOp b s (DiskWeightedBergmanSpace.monomial p α k) z) := by
  let c : ℕ → ℝ := fun n ↦ (ascPochhammer ℝ n).eval ((k : ℝ) + 1) / (Nat.factorial n : ℝ)
  have hc_nn : ∀ n : ℕ, 0 ≤ c n := fun n ↦ by
    have hp : 0 ≤ (ascPochhammer ℝ n).eval ((k : ℝ) + 1) := by
      induction n with
      | zero => simp
      | succ n ih => rw [ascPochhammer_succ_eval]; positivity
    exact div_nonneg hp (Nat.cast_nonneg _)
  have hint_prod : ∀ n : ℕ,
      IntegrableOn (fun s : ℝ ↦ (1 - s) ^ b * s ^ k * (1 - s) ^ n) (Ioo (0 : ℝ) 1) volume :=
    fun n ↦ (integrableOn_one_sub_rpow_mul_pow hb k).mono'
      ((((((continuousOn_const.sub continuousOn_id).rpow_const fun s (hs : s ∈ Ioo (0 : ℝ) 1) ↦
        Or.inl (sub_pos.mpr hs.2).ne').mul (continuousOn_id.pow k)).mul
        ((continuousOn_const.sub continuousOn_id).pow n))).aestronglyMeasurable measurableSet_Ioo)
      ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ by
        have h1s : 0 ≤ 1 - s := (sub_pos.mpr hs.2).le
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg h1s _)
          (pow_nonneg hs.1.le _)) (pow_nonneg h1s _))]
        exact mul_le_of_le_one_right (mul_nonneg (Real.rpow_nonneg h1s _) (pow_nonneg hs.1.le _))
          (pow_le_one₀ h1s (by linarith [hs.1])))
  have hsum_c : Summable (fun n : ℕ ↦ c n * ‖z‖ ^ n) := by
    have hz_norm : ‖((‖z‖ : ℝ) : ℂ)‖ < 1 := by
      rw [Complex.norm_of_nonneg (norm_nonneg z)]; exact mem_ball_zero_iff.mp hz
    exact Complex.summable_ofReal.mp <|
      ((hasSum_one_sub_cpow_neg_op ((k + 1 : ℕ) : ℂ) hz_norm).summable).congr fun n ↦ by
        rw [show ((k + 1 : ℕ) : ℂ) = (((k : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
          ascPochhammer_eval_ofReal_op]
        simp only [c, Complex.ofReal_natCast, Complex.ofReal_div, Complex.ofReal_mul,
          Complex.ofReal_pow]
  have hs := hasSum_integral_Ioo_of_bound
    (F := fun n s ↦ (c n : ℂ) * (((1 - s) ^ b * s ^ k * (1 - s) ^ n : ℝ) : ℂ) * z ^ n)
    (c := fun n ↦ c n * ‖z‖ ^ n) (M := fun s ↦ (1 - s) ^ b)
    (g := fun s ↦ genHilbertSliceOp b s (DiskWeightedBergmanSpace.monomial p α k) z)
    (fun n ↦ ((Complex.ofRealCLM.integrable_comp (hint_prod n)).const_mul (c n : ℂ)).mul_const _)
    (integrableOn_one_sub_rpow_Ioo hb) hsum_c
    (fun n ↦ (ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ by
      have h1s : 0 ≤ 1 - s := (sub_pos.mpr hs.2).le
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_of_nonneg (hc_nn n),
        Complex.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg h1s _)
          (pow_nonneg hs.1.le _)) (pow_nonneg h1s _))]
      have hbd1 : (1 - s) ^ b * s ^ k * (1 - s) ^ n ≤ (1 - s) ^ b :=
        (mul_le_of_le_one_right (mul_nonneg (Real.rpow_nonneg h1s b) (pow_nonneg hs.1.le k))
          (pow_le_one₀ h1s (by linarith [hs.1]))).trans (mul_le_of_le_one_right
            (Real.rpow_nonneg h1s b) (pow_le_one₀ hs.1.le hs.2.le))
      calc c n * ((1 - s) ^ b * s ^ k * (1 - s) ^ n) * ‖z‖ ^ n
          ≤ c n * (1 - s) ^ b * ‖z‖ ^ n :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbd1 (hc_nn n))
              (pow_nonneg (norm_nonneg _) n)
        _ = c n * ‖z‖ ^ n * (1 - s) ^ b := by ring)
    ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ by
      have h1s : 0 < 1 - s := sub_pos.mpr hs.2
      have hw_norm : ‖(1 - (s : ℂ)) * z‖ < 1 := by
        rw [norm_mul, show (1 : ℂ) - (s : ℂ) = ((1 - s : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_of_nonneg h1s.le]
        exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [hs.1])).trans_lt
          (mem_ball_zero_iff.mp hz)
      have hsum_w := (hasSum_one_sub_cpow_neg_op ((k + 1 : ℕ) : ℂ) hw_norm).mul_left
        (((1 - s) ^ b * s ^ k : ℝ) : ℂ)
      rw [show (1 - (1 - (s : ℂ)) * z) ^ (-((k + 1 : ℕ) : ℂ)) =
          1 / (((s : ℂ) - 1) * z + 1) ^ (k + 1) by
        rw [show 1 - (1 - (s : ℂ)) * z = ((s : ℂ) - 1) * z + 1 by ring, Complex.cpow_neg,
          Complex.cpow_natCast, one_div]] at hsum_w
      rw [genHilbertSliceOp_def,
        DiskWeightedBergmanSpace.monomial_apply_of_mem p α k (mapsTo_ball_genHilbertSliceMap hs hz),
        genHilbertSliceWeight_def, genHilbertSliceMap_def, div_pow, div_mul_div_comm, ← pow_succ',
        ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← mul_one_div (((1 - s) ^ b * s ^ k : ℝ) : ℂ)]
      exact hsum_w.congr_fun fun n ↦ by
        rw [show ((k + 1 : ℕ) : ℂ) = (((k : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
          ascPochhammer_eval_ofReal_op]
        simp only [c, mul_pow, show (1 - (s : ℂ)) ^ n = (((1 - s) ^ n : ℝ) : ℂ) by push_cast; rfl,
          Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_mul]; ring)
  refine hs.congr_fun fun n ↦ ?_
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]
  have hcomm := Complex.ofRealCLM.integral_comp_comm (hint_prod n)
  simp only [Complex.ofRealCLM_apply] at hcomm
  rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo,
    hcomm, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one,
    show ∫ s in (0 : ℝ)..1, (1 - s) ^ b * s ^ k * (1 - s) ^ n =
        ProbabilityTheory.beta ((k : ℝ) + 1) ((n : ℝ) + b + 1) from by
      rw [← TauCeti.integral_rpow_mul_one_sub_rpow (by positivity)
          (by linarith : 0 < (n : ℝ) + b + 1),
        intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
        MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      rw [show (k : ℝ) + 1 - 1 = (k : ℝ) by ring, show (n : ℝ) + b + 1 - 1 = b + n by ring,
        Real.rpow_natCast, Real.rpow_add (sub_pos.mpr hs.2), Real.rpow_natCast]; ring,
    ← Complex.ofReal_mul]
  congr 2
  have hpoch := Real.Gamma_add_nat_div_Gamma_eq (n := n) ((k : ℝ) + 1)
    fun m _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) k]
  have hGk : Real.Gamma ((k : ℝ) + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  dsimp only [c]
  rw [← hpoch, ← Real.Gamma_nat_eq_factorial n, ProbabilityTheory.beta,
    show (k : ℝ) + 1 + ((n : ℝ) + b + 1) = (n : ℝ) + k + b + 2 by ring,
    show (k : ℝ) + 1 + (n : ℝ) = (n : ℝ) + k + 1 by ring, genHilbertCoeff_def]
  field_simp [hGk]

private lemma norm_genHilbertSliceOp_le {b p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)]
    (f : DiskWeightedBergmanSpace p α) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖genHilbertSliceOp b s f z‖ ≤
      (1 - ‖z‖)⁻¹ * (α + 1) ^ (1 / p) * ((1 - ‖z‖) / 2) ^ (-((α + 2) / p)) *
        ‖f‖ * (1 - s) ^ (b - (α + 2) / p) := by
  have hp0 : 0 < p := p_pos_op (p := p)
  have hα1 : 0 < α + 1 := alpha_add_one_pos_op (α := α)
  have hα2 : 0 < α + 2 := by linarith
  have h1s : 0 < 1 - s := sub_pos.mpr hs.2
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1z : 0 < 1 - ‖z‖ := sub_pos.mpr hz1
  have hden_ge := norm_sliceDen_ge_one_sub hs z
  have hden_le : ‖((s : ℂ) - 1) * z + 1‖ ≤ 2 := by
    calc ‖((s : ℂ) - 1) * z + 1‖ = ‖1 - (1 - (s : ℂ)) * z‖ := by ring_nf
      _ ≤ ‖(1 : ℂ)‖ + ‖(1 - (s : ℂ)) * z‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := by
        rw [norm_one, norm_mul, show (1 : ℂ) - (s : ℂ) = ((1 - s : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_of_nonneg h1s.le]
        nlinarith [norm_nonneg z, hz1, hs.1]
      _ = 2 := by norm_num
  have hden_s : (1 - s) * (1 - ‖z‖) ≤ ‖((s : ℂ) - 1) * z + 1‖ - s := by
    have htri := norm_sub_norm_le (1 : ℂ) ((1 - (s : ℂ)) * z)
    rw [norm_one, show (1 : ℂ) - (1 - (s : ℂ)) * z = ((s : ℂ) - 1) * z + 1 by ring, norm_mul,
      show (1 : ℂ) - (s : ℂ) = ((1 - s : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_of_nonneg h1s.le] at htri
    linarith
  have h1φ : (1 - s) * ((1 - ‖z‖) / 2) ≤ 1 - ‖genHilbertSliceMap s z‖ ^ 2 := by
    have hφ1 : ‖genHilbertSliceMap s z‖ < 1 :=
      mem_ball_zero_iff.mp (mapsTo_ball_genHilbertSliceMap hs hz)
    have hden_pos : 0 < ‖((s : ℂ) - 1) * z + 1‖ := h1z.trans_le hden_ge
    calc (1 - s) * ((1 - ‖z‖) / 2) = ((1 - s) * (1 - ‖z‖)) / 2 := by ring
      _ ≤ (‖((s : ℂ) - 1) * z + 1‖ - s) / ‖((s : ℂ) - 1) * z + 1‖ :=
        div_le_div₀ ((mul_nonneg h1s.le h1z.le).trans hden_s) hden_s hden_pos hden_le
      _ = 1 - ‖genHilbertSliceMap s z‖ := by
        rw [genHilbertSliceMap_def, norm_div, Complex.norm_of_nonneg hs.1.le,
          one_sub_div hden_pos.ne']
      _ ≤ (1 - ‖genHilbertSliceMap s z‖) * (1 + ‖genHilbertSliceMap s z‖) :=
        le_mul_of_one_le_right (sub_nonneg.mpr hφ1.le)
          (by linarith [norm_nonneg (genHilbertSliceMap s z)])
      _ = 1 - ‖genHilbertSliceMap s z‖ ^ 2 := by ring
  have hw_bd : ‖genHilbertSliceWeight b s z‖ ≤ (1 - ‖z‖)⁻¹ * (1 - s) ^ b := by
    rw [genHilbertSliceWeight_def, norm_div, Complex.norm_of_nonneg (Real.rpow_nonneg h1s.le b),
      div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ h1z hden_ge) (Real.rpow_nonneg h1s.le b)
  have hf_bd : ‖f (genHilbertSliceMap s z)‖ ≤
      (α + 1) ^ (1 / p) * ((1 - ‖z‖) / 2) ^ (-((α + 2) / p)) *
        (1 - s) ^ (-((α + 2) / p)) * ‖f‖ := by
    have hpow := Real.rpow_le_rpow_of_nonpos (mul_pos h1s (half_pos h1z)) h1φ
      (neg_nonpos.mpr (div_nonneg hα2.le hp0.le))
    rw [Real.mul_rpow h1s.le (half_pos h1z).le] at hpow
    calc ‖f (genHilbertSliceMap s z)‖
        ≤ (α + 1) ^ (1 / p) * (1 - ‖genHilbertSliceMap s z‖ ^ 2) ^ (-((α + 2) / p)) * ‖f‖ :=
          f.norm_eval_le (mapsTo_ball_genHilbertSliceMap hs hz)
      _ ≤ (α + 1) ^ (1 / p) * ((1 - s) ^ (-((α + 2) / p)) *
            ((1 - ‖z‖) / 2) ^ (-((α + 2) / p))) * ‖f‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hα1.le _))
            (norm_nonneg f)
      _ = _ := by ring
  rw [genHilbertSliceOp_def, norm_mul]
  calc ‖genHilbertSliceWeight b s z‖ * ‖f (genHilbertSliceMap s z)‖
      ≤ ((1 - ‖z‖)⁻¹ * (1 - s) ^ b) *
          ((α + 1) ^ (1 / p) * ((1 - ‖z‖) / 2) ^ (-((α + 2) / p)) *
            (1 - s) ^ (-((α + 2) / p)) * ‖f‖) :=
        mul_le_mul hw_bd hf_bd (norm_nonneg _) (mul_nonneg (inv_nonneg.mpr h1z.le)
          (Real.rpow_nonneg h1s.le b))
    _ = (1 - ‖z‖)⁻¹ * (α + 1) ^ (1 / p) * ((1 - ‖z‖) / 2) ^ (-((α + 2) / p)) *
          ‖f‖ * ((1 - s) ^ b * (1 - s) ^ (-((α + 2) / p))) := by ring
    _ = _ := by rw [← Real.rpow_add h1s, ← sub_eq_add_neg]

private lemma intervalIntegrable_genHilbertSliceOp {b p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)]
    (hbp : α + 2 < p * (b + 1)) (f : DiskWeightedBergmanSpace p α)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    IntervalIntegrable (fun s : ℝ ↦ genHilbertSliceOp b s f z) volume 0 1 := by
  have hp0 : 0 < p := p_pos_op (p := p)
  have hexp : -1 < b - (α + 2) / p := by
    have : (α + 2) / p < b + 1 := (div_lt_iff₀ hp0).mpr (by linarith); linarith
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  have hw_cont : ContinuousOn (fun s : ℝ ↦ genHilbertSliceWeight b s z) (Ioo (0 : ℝ) 1) :=
    (Complex.continuous_ofReal.continuousOn.comp ((continuousOn_const.sub
      continuousOn_id).rpow_const fun s (hs : s ∈ Ioo (0 : ℝ) 1) ↦
        Or.inl (sub_pos.mpr hs.2).ne') (mapsTo_univ _ _)).div
      (((Complex.continuous_ofReal.continuousOn.sub continuousOn_const).mul
        continuousOn_const).add continuousOn_const) fun s hs ↦ sliceDen_ne_zero hs hz
  have hφ_cont : ContinuousOn (fun s : ℝ ↦ genHilbertSliceMap s z) (Ioo (0 : ℝ) 1) :=
    Complex.continuous_ofReal.continuousOn.div (((Complex.continuous_ofReal.continuousOn.sub
      continuousOn_const).mul continuousOn_const).add continuousOn_const)
      fun s hs ↦ sliceDen_ne_zero hs hz
  refine ((integrableOn_one_sub_rpow_Ioo hexp).const_mul ((1 - ‖z‖)⁻¹ * (α + 1) ^ (1 / p) *
    ((1 - ‖z‖) / 2) ^ (-((α + 2) / p)) * ‖f‖)).mono'
    ((hw_cont.mul (f.continuousOn.comp hφ_cont fun s hs ↦
      mapsTo_ball_genHilbertSliceMap hs hz)).aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  exact norm_genHilbertSliceOp_le f hs hz

/-- Exact slice representation $\mathcal{H}_b(f)(z) = \int_0^1 T_s(f)(z)\,\mathrm{d}s$ for all
`f : DiskWeightedBergmanSpace p α` and `z ∈ ball (0 : ℂ) 1` when `-1 < α`, `1 ≤ p`, and
`α + 2 < p * (b + 1)`. -/
theorem genHilbertIntegral_eq_integral_genHilbertSliceOp {b p α : ℝ} [Fact (1 ≤ p)]
    [Fact (-1 < α)] (hbp : α + 2 < p * (b + 1)) (f : DiskWeightedBergmanSpace p α)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    genHilbertIntegral b f z = ∫ s in (0 : ℝ)..1, genHilbertSliceOp b s f z := by
  have hp0 : 0 < p := p_pos_op (p := p); have hα1 : 0 < α + 1 := alpha_add_one_pos_op (α := α)
  have hα2 : 0 < α + 2 := by linarith
  have hb : -1 < b := by nlinarith
  have hb1 : 0 < b + 1 := by linarith
  have hexp : -1 < b - (α + 2) / p := by
    have : (α + 2) / p < b + 1 := (div_lt_iff₀ hp0).mpr (by linarith); linarith
  let I₁ : ℝ := ∫ t in (0 : ℝ)..1, (1 - t) ^ (b - (α + 2) / p)
  let L₁ : DiskWeightedBergmanSpace p α →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun g ↦ genHilbertIntegral b g z
        map_add' := fun g₁ g₂ ↦ by
          simp_rw [genHilbertIntegral_def, DiskWeightedBergmanSpace.add_apply, add_mul, add_div]
          exact intervalIntegral.integral_add (intervalIntegrable_genHilbertIntegral_fun hbp g₁ hz)
            (intervalIntegrable_genHilbertIntegral_fun hbp g₂ hz)
        map_smul' := fun c g ↦ by
          simp_rw [genHilbertIntegral_def, DiskWeightedBergmanSpace.smul_apply, mul_assoc,
            mul_div_assoc, intervalIntegral.integral_const_mul, RingHom.id_apply, smul_eq_mul] }
      ((1 - ‖z‖) ^ (-(b + 1)) * (α + 1) ^ (1 / p) * I₁) fun g ↦ by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [genHilbertIntegral_def, intervalIntegral.integral_of_le zero_le_one,
          MeasureTheory.integral_Ioc_eq_integral_Ioo]
        refine (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on
          ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
            (intervalIntegrable_genHilbertIntegral_fun hbp g hz)).norm
          ((integrableOn_one_sub_rpow_Ioo hexp).const_mul
            ((1 - ‖z‖) ^ (-(b + 1)) * (α + 1) ^ (1 / p) * ‖g‖)) measurableSet_Ioo
          fun t ht ↦ (norm_genHilbertIntegral_integrand_le hb1 hz ht g).trans
            (mul_le_mul_of_nonneg_left (norm_eval_mul_one_sub_rpow_le g ht.1.le ht.2)
              (Real.rpow_nonneg (sub_pos.mpr (mem_ball_zero_iff.mp hz)).le _)) |>.trans_eq
            (by ring)).trans_eq ?_)
        rw [integral_const_mul, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le zero_le_one]; dsimp [I₁]; ring
  let L₂ : DiskWeightedBergmanSpace p α →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun g ↦ ∫ s in (0 : ℝ)..1, genHilbertSliceOp b s g z
        map_add' := fun g₁ g₂ ↦ by
          simp_rw [genHilbertSliceOp_def, DiskWeightedBergmanSpace.add_apply, mul_add]
          exact intervalIntegral.integral_add (intervalIntegrable_genHilbertSliceOp hbp g₁ hz)
            (intervalIntegrable_genHilbertSliceOp hbp g₂ hz)
        map_smul' := fun c g ↦ by
          simp_rw [genHilbertSliceOp_def, DiskWeightedBergmanSpace.smul_apply, mul_left_comm _ c,
            intervalIntegral.integral_const_mul, RingHom.id_apply, smul_eq_mul] }
      ((1 - ‖z‖)⁻¹ * (α + 1) ^ (1 / p) * ((1 - ‖z‖) / 2) ^ (-((α + 2) / p)) * I₁) fun g ↦ by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]
        refine (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on
          ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
            (intervalIntegrable_genHilbertSliceOp hbp g hz)).norm
          ((integrableOn_one_sub_rpow_Ioo hexp).const_mul ((1 - ‖z‖)⁻¹ * (α + 1) ^ (1 / p) *
            ((1 - ‖z‖) / 2) ^ (-((α + 2) / p)) * ‖g‖)) measurableSet_Ioo
          fun s hs ↦ norm_genHilbertSliceOp_le g hs hz).trans_eq ?_)
        rw [integral_const_mul, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le zero_le_one]; dsimp [I₁]; ring
  have heq : L₁ = L₂ := ContinuousLinearMap.ext_on DiskWeightedBergmanSpace.dense_span_monomial
      <| by
    rintro _ ⟨k, rfl⟩
    dsimp only [L₁, L₂, LinearMap.coe_mk, AddHom.coe_mk, ContinuousLinearMap.coe_mk']
    have hs1 := hasSum_genHilbertIntegral hbp (DiskWeightedBergmanSpace.monomial p α k) hz
    have hs2 := hasSum_integral_genHilbertSliceOp_monomial (p := p) (α := α) hb k hz
    refine hs1.unique (hs2.congr_fun fun n ↦ ?_)
    have heq_t : ∫ t in (0 : ℝ)..1,
          DiskWeightedBergmanSpace.monomial p α k (t : ℂ) * (((1 - t) ^ b * t ^ n : ℝ) : ℂ) =
        ((∫ t in (0 : ℝ)..1, (1 - t) ^ b * t ^ (n + k) : ℝ) : ℂ) := by
      have hcomm := Complex.ofRealCLM.integral_comp_comm
        (integrableOn_one_sub_rpow_mul_pow hb (n + k))
      simp only [Complex.ofRealCLM_apply] at hcomm
      rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
        MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← hcomm]
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      have htB : (t : ℂ) ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, Complex.norm_of_nonneg ht.1.le]; exact ht.2
      rw [DiskWeightedBergmanSpace.monomial_apply_of_mem p α k htB, pow_add]; push_cast; ring
    have hcoeff : (((Real.Gamma ((n : ℝ) + b + 1) /
        (Real.Gamma ((n : ℝ) + 1) * Real.Gamma (b + 1)) : ℝ) : ℂ) *
          ((∫ t in (0 : ℝ)..1, (1 - t) ^ b * t ^ (n + k) : ℝ) : ℂ)) =
        (genHilbertCoeff b n k : ℂ) := by
      rw [← Complex.ofReal_mul, ← genHilbertCoeff_eq_gamma_mul_integral hb n k]
    rw [heq_t, hcoeff]
  exact congrArg (fun T : DiskWeightedBergmanSpace p α →L[ℂ] ℂ ↦ T f) heq

end SeriesAndAnalyticity

/-! ### 4. Circle Bound, Weighted Schur Boundedness, and `genHilbertCLM` -/

section CircleBound

private lemma norm_one_sub_mul_exp_sq_op (t θ : ℝ) :
    ‖(1 : ℂ) - (t : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ^ 2 =
      (1 - t) ^ 2 + 4 * t * Real.sin (θ / 2) ^ 2 := by
  have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have h := Real.cos_two_mul (θ / 2)
    have hsc := Real.sin_sq_add_cos_sq (θ / 2)
    rw [mul_div_cancel₀ _ two_ne_zero] at h; linarith
  rw [mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.one_re,
    Complex.mul_re, Complex.ofReal_re, Complex.add_re, Complex.cos_ofReal_re, Complex.mul_im,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im,
    Complex.sub_im, Complex.one_im, Complex.add_im, Complex.cos_ofReal_im, mul_zero, sub_zero,
    add_zero, zero_mul, mul_one, zero_add, zero_sub]
  have hsc := Real.sin_sq_add_cos_sq θ
  calc (1 - t * Real.cos θ) * (1 - t * Real.cos θ) + (-(t * Real.sin θ)) * (-(t * Real.sin θ))
      = 1 - 2 * t * Real.cos θ + t ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
    _ = 1 - 2 * t * (1 - 2 * Real.sin (θ / 2) ^ 2) + t ^ 2 * 1 := by rw [hsc, hcos]
    _ = (1 - t) ^ 2 + 4 * t * Real.sin (θ / 2) ^ 2 := by ring

/-- Continuity of `θ ↦ ‖1 - t * exp (I * θ)‖ ^ (-s)` for `0 ≤ t < 1`. -/
theorem continuous_norm_one_sub_mul_exp_rpow {s t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    Continuous (fun θ : ℝ ↦
      ‖(1 : ℂ) - (t : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ^ (-s)) := by
  refine Continuous.rpow_const (by fun_prop) fun θ ↦ Or.inl ?_
  have hmul : ‖(t : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ = t := by
    rw [norm_mul, Complex.norm_of_nonneg ht0, mul_comm Complex.I,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have htri := norm_sub_norm_le (1 : ℂ) ((t : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))
  rw [norm_one, hmul] at htri
  linarith

/-- Explicit circle integral bound for `‖1 - t * exp (I * θ)‖ ^ (-s)` when `1 < s` and
`0 ≤ t < 1`. -/
theorem norm_one_sub_mul_exp_rpow_le_explicit {s t : ℝ} (hs : 1 < s) (ht0 : 0 ≤ t)
    (ht1 : t < 1) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖(1 : ℂ) - (t : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ^ (-s) ≤
      max (4 * Real.pi) (2 ^ (s / 2 + 1) * Real.pi / (s - 1)) / (1 - t) ^ (s - 1) := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have hs0 : 0 < s := zero_lt_one.trans hs
  have hs1 : 0 < s - 1 := sub_pos.mpr hs
  let g : ℝ → ℝ := fun θ ↦ ‖(1 : ℂ) - (t : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ^ (-s)
  have hg_cont : Continuous g := continuous_norm_one_sub_mul_exp_rpow ht0 ht1
  change ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ ≤ _
  rcases lt_or_ge t (1 / 2) with ht_lo | ht_hi
  · have hpt : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), g θ ≤ 2 / (1 - t) ^ (s - 1) := fun θ _ ↦ by
      have hmul : ‖(t : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ = t := by
        rw [norm_mul, Complex.norm_of_nonneg ht0, mul_comm Complex.I,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      have hlo : 1 - t ≤ ‖(1 : ℂ) - (t : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ := by
        have h := norm_sub_norm_le (1 : ℂ) ((t : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))
        rw [norm_one, hmul] at h; linarith
      have hpow : g θ ≤ (1 - t) ^ (-s) :=
        Real.rpow_le_rpow_of_nonpos h1t hlo (neg_nonpos.mpr hs0.le)
      have hsplit : (1 - t) ^ (-s) = (1 - t)⁻¹ / (1 - t) ^ (s - 1) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_neg h1t.le,
          ← Real.rpow_add h1t]; congr 1; ring
      have h2 : (1 - t)⁻¹ ≤ 2 := by rw [← one_div, div_le_iff₀ h1t]; linarith
      exact hpow.trans (hsplit ▸ div_le_div_of_nonneg_right h2 (Real.rpow_nonneg h1t.le _))
    have hint := intervalIntegral.integral_mono_on Real.two_pi_pos.le
      (hg_cont.intervalIntegrable _ _) (intervalIntegrable_const (μ := volume)) hpt
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint
    calc ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ
        ≤ (2 * Real.pi) * (2 / (1 - t) ^ (s - 1)) := hint
      _ = (4 * Real.pi) / (1 - t) ^ (s - 1) := by ring
      _ ≤ max (4 * Real.pi) (2 ^ (s / 2 + 1) * Real.pi / (s - 1)) / (1 - t) ^ (s - 1) :=
        div_le_div_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg h1t.le _)
  · have hper : Function.Periodic g (2 * Real.pi) := fun θ ↦ by
      dsimp only [g]
      rw [show Complex.I * ((θ + 2 * Real.pi : ℝ) : ℂ) =
          Complex.I * (θ : ℂ) + 2 * Real.pi * Complex.I by push_cast; ring,
        Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    have hshift : ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ = ∫ θ in (-Real.pi)..Real.pi, g θ := by
      have h := hper.intervalIntegral_add_eq 0 (-Real.pi)
      rwa [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] at h
    have heven : ∀ θ : ℝ, g (-θ) = g θ := fun θ ↦ by
      dsimp only [g]
      have hconj : (1 : ℂ) - (t : ℂ) * Complex.exp (Complex.I * ((-θ : ℝ) : ℂ)) =
          starRingEnd ℂ ((1 : ℂ) - (t : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) := by
        rw [map_sub, map_one, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
        simp [mul_comm]
      rw [hconj, Complex.norm_conj]
    have hneg_pos : ∫ θ in (-Real.pi)..(0 : ℝ), g θ = ∫ θ in (0 : ℝ)..Real.pi, g θ := by
      have h := intervalIntegral.integral_comp_neg g (a := (0 : ℝ)) (b := Real.pi)
      simpa [heven] using h.symm
    have hsplit : ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ = 2 * ∫ θ in (0 : ℝ)..Real.pi, g θ := by
      rw [hshift, ← intervalIntegral.integral_add_adjacent_intervals (b := (0 : ℝ))
        (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _), hneg_pos]; ring
    have hpt : ∀ θ ∈ Icc (0 : ℝ) Real.pi,
        g θ ≤ 2 ^ (s / 2) * (1 - t + θ / Real.pi) ^ (-s) := fun θ hθ ↦ by
      have hsin := Real.mul_le_sin (x := θ / 2) (by linarith [hθ.1]) (by linarith [hθ.2])
      have hsin_sq : (θ / Real.pi) ^ 2 ≤ Real.sin (θ / 2) ^ 2 := by
        have h1 : θ / Real.pi ≤ Real.sin (θ / 2) := by
          rw [show 2 / Real.pi * (θ / 2) = θ / Real.pi by ring] at hsin; exact hsin
        exact pow_le_pow_left₀ (div_nonneg hθ.1 Real.pi_pos.le) h1 2
      have hsq_lb : ((1 - t + θ / Real.pi) ^ 2) / 2 ≤
          ‖(1 : ℂ) - (t : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ^ 2 := by
        rw [norm_one_sub_mul_exp_sq_op]
        have h4t : 2 * (θ / Real.pi) ^ 2 ≤ 4 * t * Real.sin (θ / 2) ^ 2 := by
          calc 2 * (θ / Real.pi) ^ 2 ≤ 4 * (1 / 2) * Real.sin (θ / 2) ^ 2 := by linarith
            _ ≤ 4 * t * Real.sin (θ / 2) ^ 2 :=
              mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
        nlinarith [sq_nonneg (1 - t - θ / Real.pi), sq_nonneg (θ / Real.pi)]
      have hpos_lin : 0 < (1 - t + θ / Real.pi) / Real.sqrt 2 :=
        div_pos (by linarith [h1t, div_nonneg hθ.1 Real.pi_pos.le]) (Real.sqrt_pos.mpr two_pos)
      have hlb : (1 - t + θ / Real.pi) / Real.sqrt 2 ≤
          ‖(1 : ℂ) - (t : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ := by
        nlinarith [norm_nonneg ((1 : ℂ) - (t : ℂ) * Complex.exp (Complex.I * (θ : ℂ))),
          show ((1 - t + θ / Real.pi) / Real.sqrt 2) ^ 2 = (1 - t + θ / Real.pi) ^ 2 / 2 by
            rw [div_pow, Real.sq_sqrt zero_le_two]]
      calc g θ ≤ ((1 - t + θ / Real.pi) / Real.sqrt 2) ^ (-s) :=
            Real.rpow_le_rpow_of_nonpos hpos_lin hlb (neg_nonpos.mpr hs0.le)
        _ = (Real.sqrt 2) ^ s * (1 - t + θ / Real.pi) ^ (-s) := by
            have hnn : 0 ≤ 1 - t + θ / Real.pi := by linarith [h1t, div_nonneg hθ.1 Real.pi_pos.le]
            rw [Real.div_rpow hnn (Real.sqrt_nonneg 2), Real.rpow_neg hnn,
              Real.rpow_neg (Real.sqrt_nonneg 2), div_eq_mul_inv, inv_inv, mul_comm,
              ← Real.rpow_neg hnn]
        _ = 2 ^ (s / 2) * (1 - t + θ / Real.pi) ^ (-s) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_mul zero_le_two, one_div_mul_eq_div]
    have hrhs_cont : ContinuousOn (fun θ : ℝ ↦ 2 ^ (s / 2) * (1 - t + θ / Real.pi) ^ (-s))
        (uIcc 0 Real.pi) := by
      rw [uIcc_of_le Real.pi_pos.le]
      exact continuousOn_const.mul ((continuousOn_const.add
        (continuousOn_id.div_const _)).rpow_const fun θ hθ ↦
          Or.inl (by linarith [h1t, div_nonneg hθ.1 Real.pi_pos.le] :
            1 - t + θ / Real.pi ≠ 0))
    have hint := intervalIntegral.integral_mono_on Real.pi_pos.le
      (hg_cont.intervalIntegrable _ _) (hrhs_cont.intervalIntegrable (μ := volume)) hpt
    have heval : ∫ θ in (0 : ℝ)..Real.pi, (1 - t + θ / Real.pi) ^ (-s) ≤
        Real.pi / (s - 1) / (1 - t) ^ (s - 1) := by
      have h1 := intervalIntegral.integral_comp_mul_right (fun x : ℝ ↦ (1 - t + x) ^ (-s))
        (inv_ne_zero Real.pi_ne_zero) (a := (0 : ℝ)) (b := Real.pi)
      simp only [zero_mul, mul_inv_cancel₀ Real.pi_ne_zero, inv_inv, smul_eq_mul] at h1
      have h2 := intervalIntegral.integral_comp_add_left (fun v : ℝ ↦ v ^ (-s)) (1 - t)
        (a := (0 : ℝ)) (b := 1)
      simp only [add_zero] at h2
      have h0mem : (0 : ℝ) ∉ uIcc (1 - t) (1 - t + 1) := fun h0 ↦ by
        rw [uIcc_of_le (by linarith)] at h0; linarith [h0.1]
      rw [show (∫ θ in (0 : ℝ)..Real.pi, (1 - t + θ / Real.pi) ^ (-s)) =
          ∫ θ in (0 : ℝ)..Real.pi, (1 - t + θ * Real.pi⁻¹) ^ (-s) by
          simp_rw [div_eq_mul_inv],
        h1, h2, integral_rpow (Or.inr ⟨by linarith, h0mem⟩), show (-s + 1 : ℝ) = -(s - 1) by ring]
      have h2t_pos : 0 < (1 - t + 1) ^ (-(s - 1)) := Real.rpow_pos_of_pos (by linarith) _
      rw [div_neg, ← neg_div, neg_sub ((1 - t + 1) ^ (-(s - 1))), Real.rpow_neg h1t.le]
      calc Real.pi * ((((1 - t) ^ (s - 1))⁻¹ - (1 - t + 1) ^ (-(s - 1))) / (s - 1))
          ≤ Real.pi * (((1 - t) ^ (s - 1))⁻¹ / (s - 1)) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right (sub_le_self _ h2t_pos.le) hs1.le) Real.pi_pos.le
        _ = Real.pi / (s - 1) / (1 - t) ^ (s - 1) := by ring
    rw [intervalIntegral.integral_const_mul] at hint
    calc ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ = 2 * ∫ θ in (0 : ℝ)..Real.pi, g θ := hsplit
      _ ≤ 2 * (2 ^ (s / 2) * ∫ θ in (0 : ℝ)..Real.pi, (1 - t + θ / Real.pi) ^ (-s)) :=
        mul_le_mul_of_nonneg_left hint zero_le_two
      _ ≤ 2 * (2 ^ (s / 2) * (Real.pi / (s - 1) / (1 - t) ^ (s - 1))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left heval (by positivity)) zero_le_two
      _ = (2 ^ (s / 2 + 1) * Real.pi / (s - 1)) / (1 - t) ^ (s - 1) := by
        rw [Real.rpow_add two_pos, Real.rpow_one]; ring
      _ ≤ max (4 * Real.pi) (2 ^ (s / 2 + 1) * Real.pi / (s - 1)) / (1 - t) ^ (s - 1) :=
        div_le_div_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg h1t.le _)

/-- Circle integral bound for `(1 - t * exp (I * θ))`: for `1 < s`, there exists `C > 0`
such that `∫ θ in 0..2π, ‖1 - t * exp (I * θ)‖ ^ (-s) ≤ C / (1 - t) ^ (s - 1)` for all
`t ∈ [0, 1)`. -/
theorem intervalIntegral_norm_one_sub_mul_exp_rpow_le {s : ℝ} (hs : 1 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ {t : ℝ}, t ∈ Ico (0 : ℝ) 1 →
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ‖(1 : ℂ) - (t : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ^ (-s) ≤
        C / (1 - t) ^ (s - 1) :=
  ⟨max (4 * Real.pi) (2 ^ (s / 2 + 1) * Real.pi / (s - 1)),
    lt_of_lt_of_le (by positivity [Real.pi_pos]) (le_max_left _ _),
    fun ht ↦ norm_one_sub_mul_exp_rpow_le_explicit hs ht.1 ht.2⟩

end CircleBound

end Papers.arxiv_2609_04833

end
