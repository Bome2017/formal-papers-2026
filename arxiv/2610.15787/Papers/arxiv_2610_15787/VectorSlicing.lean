/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bartosz Bieganowski, Jarosław Mederski,
   "Explicit counterexamples to Frank-Loss optimizer conjectures for critical Dirac and vector
   Sobolev inequalities", arXiv:2610.15787, https://arxiv.org/abs/2610.15787. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_15787.Defs

import PaperLib.Analysis.Sobolev.SharpEuclidean.Profile
import PaperLib.Combinatorics.Enumerative.CentralBinomial
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.LinearAlgebra.Determinant.Prod

/-!
# Higher-Dimensional Azimuthal Trial Fields and Euclidean Slicing (Section 5)

This module formalizes the arbitrary-dimension (`d ≥ 3`) azimuthal trial field `A_{T,d}` and its
analytic evaluation from Section 5 of `arXiv:2610.15787`:
1. Definition of `trialAzimD`, its exterior derivative `trialAzimExtDeriv`, pointwise norm
   identities, and `HasWeakExtDeriv (trialAzimD d) (trialAzimExtDeriv d)`.
2. The nonlinear divergence-free gauge `HasWeakDivZero d (trialAzimD d)` for all `d ≥ 3`,
   proved via planar `SO(2)` rotation invariance and Fubini/FTC on `[0, 2π]`.
3. The universal Euclidean stereographic slicing lemma `integral_stereographic_slice_d` (`d ≥ 3`)
   via `E d ≃ₗᵢ WithLp 2 (E 2 × E (d - 2))`, spherical radial coordinates, and the 2D change
   of variables `(t, φ) ↦ (√t / D, √(1 - t) cos φ / D)`.
4. Exact `L^d` and `L^{d/2}` integrals (`G_d`, `b_d`, `G_d = 2^d / Nat.choose (2*d) d`) and the
   strict comparison `Theta_d d < 1` via Wallis's inequality.

## Source correspondence

* `Frank_Loss_conjectures17.tex` (Section 5, lines 1151--1383):
  `eq:vector-trial-d`, `thm:FL-vector-all-d`, `eq:Gd-bd`, `eq:vector-trial-Ld-d`,
  `eq:vector-trial-energy-d`, `eq:Theta-d`, `eq:spherical-slicing-d`.

-/

public section

noncomputable section

namespace Papers.arxiv_2610_15787

open Filter MeasureTheory Module Set TauCeti TopologicalSpace
open scoped ENNReal Gradient InnerProductSpace Real

/-! ### 1. Azimuthal trial field `A_{T,d}` and exterior derivative `∇ ∧ A_{T,d}` -/

section TrialField

private lemma single_apply {n : ℕ} (i j : Fin n) (a : ℝ) :
    (EuclideanSpace.single i a : EuclideanSpace ℝ (Fin n)) j = if j = i then a else 0 := by
  simp only [EuclideanSpace.single, PiLp.single_apply]

/-- Planar radial squared norm `ρ^2 = x_0^2 + x_1^2` on `ℝ^d` (`0` when `d < 2`). -/
def rhoSq (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if h : 1 < d then x ⟨0, by omega⟩ ^ 2 + x ⟨1, h⟩ ^ 2 else 0

/-- Unfolding of `rhoSq` when `2 ≤ d`. -/
@[simp] theorem rhoSq_of_two_le {d : ℕ} (hd : 2 ≤ d) (x : EuclideanSpace ℝ (Fin d)) :
    rhoSq d x = x ⟨0, by omega⟩ ^ 2 + x ⟨1, by omega⟩ ^ 2 := by
  have h1 : 1 < d := by omega
  simp [rhoSq, h1]

/-- `rhoSq d x ≥ 0`. -/
theorem rhoSq_nonneg (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ rhoSq d x := by
  simp only [rhoSq]; split_ifs <;> positivity

private lemma rhoSq_le_norm_sq {d : ℕ} (hd : 2 ≤ d) (x : EuclideanSpace ℝ (Fin d)) :
    rhoSq d x ≤ ‖x‖ ^ 2 := by
  rw [rhoSq_of_two_le hd, EuclideanSpace.norm_sq_eq]
  have hdisj : (⟨0, by omega⟩ : Fin d) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  calc
    x ⟨0, by omega⟩ ^ 2 + x ⟨1, by omega⟩ ^ 2
      = ∑ i ∈ ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin d)), ‖x i‖ ^ 2 := by
        rw [Finset.sum_pair hdisj]; simp [Real.norm_eq_abs]
    _ ≤ ∑ i : Fin d, ‖x i‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (by simp) fun _ _ _ ↦ sq_nonneg _

/-- The planar azimuthal basis vector `(-x_1, x_0, 0, ..., 0)` on `ℝ^d`. -/
def azimBasisVec (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i : Fin d ↦
    if (i : ℕ) = 0 then (if h : 1 < d then -x ⟨1, h⟩ else 0)
    else if (i : ℕ) = 1 then (if h : 0 < d then x ⟨0, h⟩ else 0)
    else 0

/-- Component evaluation of `azimBasisVec`. -/
@[simp] theorem azimBasisVec_apply (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    azimBasisVec d x i =
      if (i : ℕ) = 0 then (if h : 1 < d then -x ⟨1, h⟩ else 0)
      else if (i : ℕ) = 1 then (if h : 0 < d then x ⟨0, h⟩ else 0)
      else 0 := by
  rw [azimBasisVec, PiLp.toLp_apply]

private def azimLin (d : ℕ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.toContinuousLinearMap
    { toFun := azimBasisVec d
      map_add' := fun x y ↦ by
        ext i; simp only [azimBasisVec_apply, PiLp.add_apply]; split_ifs <;> ring
      map_smul' := fun c x ↦ by
        ext i
        simp only [azimBasisVec_apply, RingHom.id_apply, PiLp.smul_apply, smul_eq_mul]
        split_ifs <;> ring }

private lemma hasFDerivAt_azimBasisVec (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (azimBasisVec d) (azimLin d) x := (azimLin d).hasFDerivAt (x := x)

private lemma continuous_azimBasisVec (d : ℕ) : Continuous (azimBasisVec d) :=
  (azimLin d).continuous

/-- Norm-squared identity `‖(-x_1, x_0, 0, ...)‖^2 = x_0^2 + x_1^2`. -/
theorem norm_sq_azimBasisVec {d : ℕ} (hd : 2 ≤ d) (x : EuclideanSpace ℝ (Fin d)) :
    ‖azimBasisVec d x‖ ^ 2 = rhoSq d x := by
  rw [EuclideanSpace.norm_sq_eq, rhoSq_of_two_le hd]
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  have hne : i1 ≠ i0 := by simp [i0, i1, Fin.ext_iff]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i1⟩)]
  have hzero : ∑ i ∈ (Finset.univ.erase i0).erase i1, ‖azimBasisVec d x i‖ ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi1 : (i : ℕ) ≠ 1 := fun h ↦ (Finset.mem_erase.1 hi).1 (Fin.ext h)
    have hi0 : (i : ℕ) ≠ 0 :=
      fun h ↦ (Finset.mem_erase.1 (Finset.mem_erase.1 hi).2).1 (Fin.ext h)
    simp [hi0, hi1]
  rw [hzero, add_zero]
  simp only [azimBasisVec_apply, i0, i1, show 1 < d by omega, show 0 < d by omega,
    Real.norm_eq_abs, sq_abs]
  norm_num; ring

/-- The $d$-dimensional azimuthal trial potential
`A_{T,d}(x) = d (1 + |x|^2)^{-2} (-x_1, x_0, 0, ..., 0)`. -/
def trialAzimD (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ((d : ℝ) / (1 + ‖x‖ ^ 2) ^ 2) • azimBasisVec d x

/-- Definitional unfolding of `trialAzimD`. -/
theorem trialAzimD_def (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    trialAzimD d x = ((d : ℝ) / (1 + ‖x‖ ^ 2) ^ 2) • azimBasisVec d x := by
  rw [trialAzimD]

/-- Pointwise Euclidean norm `‖A_{T,d}(x)‖ = d √(x_0^2 + x_1^2) / (1 + |x|^2)^2`. -/
theorem norm_trialAzimD {d : ℕ} (hd : 2 ≤ d) (x : EuclideanSpace ℝ (Fin d)) :
    ‖trialAzimD d x‖ = (d : ℝ) * Real.sqrt (rhoSq d x) / (1 + ‖x‖ ^ 2) ^ 2 := by
  rw [trialAzimD_def, norm_smul, Real.norm_of_nonneg (by positivity),
    show ‖azimBasisVec d x‖ = Real.sqrt (rhoSq d x) from
      ((Real.sqrt_eq_iff_eq_sq (rhoSq_nonneg d x) (norm_nonneg _)).mpr
        (norm_sq_azimBasisVec hd x).symm).symm]
  ring

/-- The pointwise exterior derivative `∇ ∧ A_{T,d}` with components `∂_i A_j - ∂_j A_i`. -/
def trialAzimExtDeriv (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (AntisymPair d) :=
  WithLp.toLp 2 fun p : AntisymPair d ↦
    let s := 1 + ‖x‖ ^ 2
    if (p.1.1 : ℕ) = 0 ∧ (p.1.2 : ℕ) = 1 then
      2 * (d : ℝ) * s ^ (-3 : ℝ) * (s - 2 * rhoSq d x)
    else if (p.1.1 : ℕ) = 0 then
      -4 * (d : ℝ) * x ⟨1, by have := p.2; omega⟩ * x p.1.2 * s ^ (-3 : ℝ)
    else if (p.1.1 : ℕ) = 1 then
      4 * (d : ℝ) * x ⟨0, by have := p.2; omega⟩ * x p.1.2 * s ^ (-3 : ℝ)
    else 0

/-- Component evaluation of `trialAzimExtDeriv`. -/
@[simp] theorem trialAzimExtDeriv_apply (d : ℕ) (x : EuclideanSpace ℝ (Fin d))
    (p : AntisymPair d) :
    trialAzimExtDeriv d x p =
      let s := 1 + ‖x‖ ^ 2
      if (p.1.1 : ℕ) = 0 ∧ (p.1.2 : ℕ) = 1 then
        2 * (d : ℝ) * s ^ (-3 : ℝ) * (s - 2 * rhoSq d x)
      else if (p.1.1 : ℕ) = 0 then
        -4 * (d : ℝ) * x ⟨1, by have := p.2; omega⟩ * x p.1.2 * s ^ (-3 : ℝ)
      else if (p.1.1 : ℕ) = 1 then
        4 * (d : ℝ) * x ⟨0, by have := p.2; omega⟩ * x p.1.2 * s ^ (-3 : ℝ)
      else 0 := by
  rw [trialAzimExtDeriv, PiLp.toLp_apply]

private lemma continuous_trialAzimExtDeriv (d : ℕ) : Continuous (trialAzimExtDeriv d) := by
  have hcont_s : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ 1 + ‖x‖ ^ 2 :=
    continuous_const.add (continuous_norm.pow 2)
  have hpow : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ (1 + ‖x‖ ^ 2) ^ (-3 : ℝ) :=
    hcont_s.rpow_const fun x ↦ Or.inl (by positivity : 0 < 1 + ‖x‖ ^ 2).ne'
  have hrho : Continuous (rhoSq d) := by
    by_cases h1 : 1 < d
    · rw [show rhoSq d = fun x ↦ x ⟨0, by omega⟩ ^ 2 + x ⟨1, h1⟩ ^ 2 from
        funext fun x ↦ rhoSq_of_two_le h1 x]
      exact ((EuclideanSpace.proj (⟨0, by omega⟩ : Fin d)).continuous.pow 2).add
        ((EuclideanSpace.proj (⟨1, h1⟩ : Fin d)).continuous.pow 2)
    · rw [show rhoSq d = fun _ ↦ (0 : ℝ) from
        funext fun x ↦ by dsimp [rhoSq]; split_ifs; rfl]
      exact continuous_const
  refine (PiLp.continuous_toLp 2 (fun _ : AntisymPair d ↦ ℝ)).comp (continuous_pi fun p ↦ ?_)
  dsimp only [trialAzimExtDeriv]
  split_ifs
  · exact (continuous_const.mul hpow).mul (hcont_s.sub (continuous_const.mul hrho))
  · exact ((continuous_const.mul (EuclideanSpace.proj ⟨1, by have := p.2; omega⟩).continuous).mul
      (EuclideanSpace.proj p.1.2).continuous).mul hpow
  · exact ((continuous_const.mul (EuclideanSpace.proj ⟨0, by have := p.2; omega⟩).continuous).mul
      (EuclideanSpace.proj p.1.2).continuous).mul hpow
  · exact continuous_const

/-- Pointwise Frobenius norm squared `‖∇ ∧ A_{T,d}(x)‖^2 = (2d)^2 s^{-6} (s^2 - 4 ρ^2)`. -/
theorem norm_sq_trialAzimExtDeriv {d : ℕ} (hd : 2 ≤ d) (x : EuclideanSpace ℝ (Fin d)) :
    ‖trialAzimExtDeriv d x‖ ^ 2 =
      (2 * (d : ℝ)) ^ 2 * (1 + ‖x‖ ^ 2) ^ (-6 : ℝ) *
        ((1 + ‖x‖ ^ 2) ^ 2 - 4 * rhoSq d x) := by
  let s : ℝ := 1 + ‖x‖ ^ 2
  have hs : 0 < s := by positivity
  have hpow : (s ^ (-3 : ℝ)) ^ 2 = s ^ (-6 : ℝ) := by
    rw [← Real.rpow_natCast (s ^ (-3 : ℝ)) 2, ← Real.rpow_mul hs.le]; norm_num
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  let rest : Finset (Fin d) := (Finset.univ.erase i0).erase i1
  have hne : i1 ≠ i0 := by simp [i0, i1, Fin.ext_iff]
  have hi01 : i0 < i1 := by simp [i0, i1, Fin.lt_def]
  have hrest_ge : ∀ j ∈ rest, 2 ≤ (j : ℕ) := fun j hj ↦ by
    have hj1 : (j : ℕ) ≠ 1 := fun h ↦ (Finset.mem_erase.1 hj).1 (Fin.ext h)
    have hj0 : (j : ℕ) ≠ 0 :=
      fun h ↦ (Finset.mem_erase.1 (Finset.mem_erase.1 hj).2).1 (Fin.ext h)
    omega
  have split_fin : ∀ g : Fin d → ℝ,
      ∑ i : Fin d, g i = g i0 + (g i1 + ∑ i ∈ rest, g i) := fun g ↦ by
    rw [← Finset.add_sum_erase _ g (Finset.mem_univ i0),
      ← Finset.add_sum_erase _ g (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i1⟩)]
  let g : Fin d → Fin d → ℝ := fun i j ↦
    if h : i < j then trialAzimExtDeriv d x ⟨(i, j), h⟩ ^ 2 else 0
  have hprod :
      ∑ p : AntisymPair d, trialAzimExtDeriv d x p ^ 2 = ∑ i : Fin d, ∑ j : Fin d, g i j := by
    have hf : ∑ q : Fin d × Fin d, g q.1 q.2 =
        ∑ q ∈ Finset.univ.filter (fun q : Fin d × Fin d ↦ q.1 < q.2), g q.1 q.2 :=
      (Finset.sum_filter_of_ne fun q _ hne ↦ by
        by_contra hn; exact hne (by dsimp only [g]; split_ifs; rfl)).symm
    rw [← Fintype.sum_prod_type' g, hf]
    refine Finset.sum_bij (fun p _ ↦ p.1)
      (fun p _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, p.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun q hq ↦ ⟨⟨q, (Finset.mem_filter.1 hq).2⟩, Finset.mem_univ _, rfl⟩)
      (fun p _ ↦ by
        dsimp only [g]
        split_ifs with h
        · rfl
        · exact absurd p.2 h)
  have hrest_i : ∑ i ∈ rest, ∑ j : Fin d, g i j = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    have hi2 := hrest_ge i hi
    dsimp only [g]; split_ifs with h
    · rw [trialAzimExtDeriv_apply]; simp [show (i : ℕ) ≠ 0 by omega, show (i : ℕ) ≠ 1 by omega]
    · rfl
  have h0_sum : ∑ j : Fin d, g i0 j =
      (2 * (d : ℝ)) ^ 2 * s ^ (-6 : ℝ) * (s - 2 * rhoSq d x) ^ 2 +
        (2 * (d : ℝ)) ^ 2 * s ^ (-6 : ℝ) * (4 * x i1 ^ 2 * ∑ j ∈ rest, x j ^ 2) := by
    rw [split_fin (g i0)]
    have hg00 : g i0 i0 = 0 := by
      dsimp only [g]; exact dite_eq_right fun h ↦ absurd h (lt_irrefl _)
    have hg01 : g i0 i1 = (2 * (d : ℝ)) ^ 2 * s ^ (-6 : ℝ) * (s - 2 * rhoSq d x) ^ 2 := by
      dsimp only [g]; split_ifs
      rw [trialAzimExtDeriv_apply]
      simp only [i0, i1, and_self, ↓reduceIte]
      change (2 * (d : ℝ) * s ^ (-3 : ℝ) * (s - 2 * rhoSq d x)) ^ 2 = _
      rw [← hpow]; ring
    have hg0r : ∑ j ∈ rest, g i0 j =
        (2 * (d : ℝ)) ^ 2 * s ^ (-6 : ℝ) * (4 * x i1 ^ 2 * ∑ j ∈ rest, x j ^ 2) := by
      have hterm : ∀ j ∈ rest, g i0 j =
          ((2 * (d : ℝ)) ^ 2 * s ^ (-6 : ℝ) * (4 * x i1 ^ 2)) * x j ^ 2 := fun j hj ↦ by
        have hj2 := hrest_ge j hj
        have hlt : i0 < j := by simp [Fin.lt_def, i0]; omega
        dsimp only [g]; split_ifs
        rw [trialAzimExtDeriv_apply]
        simp only [i0, show (j : ℕ) ≠ 1 by omega, and_false, ↓reduceIte]
        change (-4 * (d : ℝ) * x i1 * x j * s ^ (-3 : ℝ)) ^ 2 = _
        rw [← hpow]; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, mul_assoc]
    rw [hg00, hg01, hg0r, zero_add]
  have h1_sum : ∑ j : Fin d, g i1 j =
      (2 * (d : ℝ)) ^ 2 * s ^ (-6 : ℝ) * (4 * x i0 ^ 2 * ∑ j ∈ rest, x j ^ 2) := by
    rw [split_fin (g i1)]
    have hg10 : g i1 i0 = 0 := by
      dsimp only [g]; exact dite_eq_right fun h ↦ absurd h (not_lt_of_gt hi01)
    have hg11 : g i1 i1 = 0 := by
      dsimp only [g]; exact dite_eq_right fun h ↦ absurd h (lt_irrefl _)
    have hg1r : ∑ j ∈ rest, g i1 j =
        (2 * (d : ℝ)) ^ 2 * s ^ (-6 : ℝ) * (4 * x i0 ^ 2 * ∑ j ∈ rest, x j ^ 2) := by
      have hterm : ∀ j ∈ rest, g i1 j =
          ((2 * (d : ℝ)) ^ 2 * s ^ (-6 : ℝ) * (4 * x i0 ^ 2)) * x j ^ 2 := fun j hj ↦ by
        have hj2 := hrest_ge j hj
        have hlt : i1 < j := by simp [Fin.lt_def, i1]; omega
        dsimp only [g]; split_ifs
        rw [trialAzimExtDeriv_apply]
        simp only [i1, one_ne_zero, false_and, ↓reduceIte]
        change (4 * (d : ℝ) * x i0 * x j * s ^ (-3 : ℝ)) ^ 2 = _
        rw [← hpow]; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, mul_assoc]
    rw [hg10, hg11, hg1r, zero_add, zero_add]
  have hsum_rest : ∑ j ∈ rest, x j ^ 2 = s - 1 - rhoSq d x := by
    have hnorm := EuclideanSpace.norm_sq_eq x
    rw [split_fin fun j ↦ ‖x j‖ ^ 2] at hnorm
    simp only [Real.norm_eq_abs, sq_abs] at hnorm
    rw [rhoSq_of_two_le hd]; dsimp [s, i0, i1] at hnorm ⊢; linarith
  have hnorm_eq :
      ‖trialAzimExtDeriv d x‖ ^ 2 = ∑ p : AntisymPair d, trialAzimExtDeriv d x p ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
  rw [hnorm_eq, hprod, split_fin, hrest_i, add_zero, h0_sum, h1_sum, hsum_rest, rhoSq_of_two_le hd]
  dsimp [s, i0, i1]; ring

private lemma hasWeakExtDeriv_of_differentiable {d : ℕ}
    {A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {DA : EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (AntisymPair d)}
    (hA : ∀ x, HasFDerivAt A (DA x) x) (hDA_cont : Continuous DA) (hB_cont : Continuous B)
    (hB_eq : ∀ x (p : AntisymPair d),
      B x p = DA x (EuclideanSpace.single p.1.1 1) p.1.2 -
        DA x (EuclideanSpace.single p.1.2 1) p.1.1) :
    HasWeakExtDeriv A B := by
  have hA_cont : Continuous A := continuous_iff_continuousAt.mpr fun x ↦ (hA x).continuousAt
  have hDA_loc : LocallyIntegrableOn (fderiv ℝ A)
      (⊤ : Opens (EuclideanSpace ℝ (Fin d))) volume := by
    rw [show fderiv ℝ A = DA from funext fun x ↦ (hA x).fderiv]
    exact hDA_cont.locallyIntegrable.locallyIntegrableOn _
  have hw' := TauCeti.hasWeakFDerivOn_iff.1 <| TauCeti.hasWeakFDerivOn_of_differentiableOn
    (Ω := (⊤ : Opens (EuclideanSpace ℝ (Fin d)))) hDA_loc fun x _ ↦ (hA x).differentiableAt
  refine hasWeakExtDeriv_iff.2 ⟨hA_cont.locallyIntegrable, hB_cont.locallyIntegrable,
    fun p φ ↦ ?_⟩
  have hcoord : ∀ a b : Fin d,
      Integrable (fun x ↦ A x b *
        lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single a 1)) volume ∧
      Integrable (fun x ↦ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x *
        DA x (EuclideanSpace.single a 1) b) volume ∧
      ∫ x, A x b *
          lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single a 1) =
        -∫ x, (φ : EuclideanSpace ℝ (Fin d) → ℝ) x * DA x (EuclideanSpace.single a 1) b := by
    intro a b
    have hl := TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn
      ((hA_cont.locallyIntegrable (μ := volume)).locallyIntegrableOn Set.univ)
      φ (EuclideanSpace.single a 1)
    have hr := φ.integrable_smul ((hw' (EuclideanSpace.single a 1)).locallyIntegrableOn_deriv)
    let P : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj b
    refine ⟨(P.integrable_comp hl).congr
        (.of_forall fun x ↦ by simp [P, PiLp.proj_apply, mul_comm]),
      (P.integrable_comp hr).congr (.of_forall fun x ↦ by simp [P, PiLp.proj_apply, (hA x).fderiv]),
      ?_⟩
    have he1 : (fun x ↦ A x b * lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x
        (EuclideanSpace.single a 1)) = fun x ↦ P (lineDeriv ℝ (φ : _ → ℝ) x
          (EuclideanSpace.single a 1) • A x) := by funext x; simp [P, PiLp.proj_apply, mul_comm]
    have he2 : (fun x ↦ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x * DA x (EuclideanSpace.single a 1) b) =
        fun x ↦ P ((φ : _ → ℝ) x • fderiv ℝ A x (EuclideanSpace.single a 1)) := by
      funext x; simp [P, PiLp.proj_apply, (hA x).fderiv]
    rw [he1, he2, P.integral_comp_comm hl, P.integral_comp_comm hr,
      (hw' (EuclideanSpace.single a 1)).integral_lineDeriv_smul_eq_neg_integral_smul φ, map_neg]
  rcases hcoord p.1.1 p.1.2 with ⟨hli, hri, h1⟩
  rcases hcoord p.1.2 p.1.1 with ⟨hlj, hrj, h2⟩
  rw [integral_sub hli hlj, h1, h2, neg_sub_neg, ← integral_sub hrj hri, ← integral_neg]
  exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [hB_eq x p]; ring)

/-- Distributional exterior derivative `HasWeakExtDeriv (trialAzimD d) (trialAzimExtDeriv d)`. -/
theorem hasWeakExtDeriv_trialAzimD {d : ℕ} (hd : 2 ≤ d) :
    HasWeakExtDeriv (trialAzimD d) (trialAzimExtDeriv d) := by
  let w : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (d : ℝ) / (1 + ‖x‖ ^ 2) ^ 2
  let dw : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    fun x ↦ (-4 * (d : ℝ) / (1 + ‖x‖ ^ 2) ^ 3) • innerSL ℝ x
  have hw_fd : ∀ x, HasFDerivAt w (dw x) x := fun x ↦ by
    have hs : 0 < 1 + ‖x‖ ^ 2 := by positivity
    have hpow := (((hasFDerivAt_id x).norm_sq.const_add (1 : ℝ)).rpow_const (p := (-2 : ℝ))
      (Or.inl hs.ne')).const_mul (d : ℝ)
    have hcongr : (fun y : EuclideanSpace ℝ (Fin d) ↦ (d : ℝ) * (1 + ‖y‖ ^ 2) ^ (-2 : ℝ)) = w := by
      funext y; have hy : 0 < 1 + ‖y‖ ^ 2 := by positivity
      simp [w, Real.rpow_neg hy.le, div_eq_mul_inv]
    dsimp only [id_eq] at hpow
    rw [hcongr] at hpow
    refine hpow.congr_fderiv ?_
    ext v
    have hrp : (1 + ‖x‖ ^ 2) ^ (-2 - 1 : ℝ) = ((1 + ‖x‖ ^ 2) ^ 3)⁻¹ := by
      rw [show (-2 - 1 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hs.le, Real.rpow_natCast]
    simp [dw, hrp]; ring
  let DA : EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    fun x ↦ w x • azimLin d + (dw x).smulRight (azimBasisVec d x)
  have hA_fd : ∀ x, HasFDerivAt (trialAzimD d) (DA x) x := fun x ↦
    ((hw_fd x).smul (hasFDerivAt_azimBasisVec d x)).congr_of_eventuallyEq
      (.of_forall fun y ↦ by rw [trialAzimD_def]; rfl)
  have hcont_s : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ 1 + ‖x‖ ^ 2 :=
    continuous_const.add (continuous_norm.pow 2)
  have hDA_cont : Continuous DA := by
    have hw_cont : Continuous w :=
      continuous_const.div (hcont_s.pow 2) fun x ↦ pow_ne_zero 2 (by positivity)
    have hdw_cont : Continuous dw :=
      (continuous_const.div (hcont_s.pow 3) fun x ↦ pow_ne_zero 3 (by positivity)).smul
        (ContinuousLinearMap.continuous _)
    exact (hw_cont.smul continuous_const).add
      (((ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin d))
        (EuclideanSpace ℝ (Fin d))).continuous.comp hdw_cont).clm_apply
        (continuous_azimBasisVec d))
  refine hasWeakExtDeriv_of_differentiable hA_fd hDA_cont (continuous_trialAzimExtDeriv d)
    fun x p ↦ ?_
  rcases p with ⟨⟨i, j⟩, hlt⟩
  change (i : ℕ) < (j : ℕ) at hlt
  have h1 : 1 < d := by omega
  have h0 : 0 < d := by omega
  have hs0 : 0 < 1 + ‖x‖ ^ 2 := by positivity
  have hs0' : 1 + ‖x‖ ^ 2 ≠ 0 := hs0.ne'
  have hrp : (1 + ‖x‖ ^ 2) ^ (-3 : ℝ) = ((1 + ‖x‖ ^ 2) ^ 3)⁻¹ := by
    rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hs0.le, Real.rpow_natCast]
  have hDA : ∀ a b : Fin d, DA x (EuclideanSpace.single a 1) b =
      w x * azimBasisVec d (EuclideanSpace.single a 1) b +
        (-4 * (d : ℝ) / (1 + ‖x‖ ^ 2) ^ 3) * x a * azimBasisVec d x b := fun a b ↦ by
    have hin : ⟪x, EuclideanSpace.single a (1 : ℝ)⟫_ℝ = x a := by
      rw [EuclideanSpace.inner_single_right]; simp
    simp only [DA, dw, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      coe_innerSL_apply, smul_eq_mul, hin, PiLp.add_apply, PiLp.smul_apply]
    change w x * azimBasisVec d (EuclideanSpace.single a 1) b + _ = _
    ring
  rw [trialAzimExtDeriv_apply, hDA i j, hDA j i]
  by_cases hi0 : (i : ℕ) = 0
  · by_cases hj1 : (j : ℕ) = 1
    · obtain rfl : i = ⟨0, h0⟩ := Fin.ext hi0
      obtain rfl : j = ⟨1, h1⟩ := Fin.ext hj1
      simp only [azimBasisVec_apply, single_apply, h1, h0, ↓reduceIte, ↓reduceDIte, and_self,
        one_ne_zero, rhoSq_of_two_le hd, hrp, w]
      field_simp [hs0']; ring
    · have hj0 : (j : ℕ) ≠ 0 := by omega
      obtain rfl : i = ⟨0, h0⟩ := Fin.ext hi0
      have hne2 : (⟨1, h1⟩ : Fin d) ≠ j := by simp [Fin.ext_iff, ne_comm.mpr hj1]
      simp only [azimBasisVec_apply, single_apply, hj0, hj1, h1, hne2,
        ↓reduceIte, ↓reduceDIte, and_false, hrp, w]
      field_simp [hs0']; ring
  · by_cases hi1 : (i : ℕ) = 1
    · have hj0 : (j : ℕ) ≠ 0 := by omega
      have hj1 : (j : ℕ) ≠ 1 := by omega
      obtain rfl : i = ⟨1, h1⟩ := Fin.ext hi1
      have hne0' : (⟨0, h0⟩ : Fin d) ≠ j := by simp [Fin.ext_iff, ne_comm.mpr hj0]
      simp only [azimBasisVec_apply, single_apply, hj0, hj1, one_ne_zero, h0,
        hne0', and_self, ↓reduceIte, ↓reduceDIte, hrp, w]
      field_simp [hs0']; ring
    · have hj0 : (j : ℕ) ≠ 0 := by omega
      have hj1 : (j : ℕ) ≠ 1 := by omega
      simp [azimBasisVec_apply, hi0, hi1, hj0, hj1]

end TrialField

/-! ### 2. Nonlinear divergence-free gauge via planar rotation invariance -/

section NonlinearDivergence

private def rot2DFun (d : ℕ) (hd : 2 ≤ d) (θ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Fin d → ℝ := fun i ↦
  if (i : ℕ) = 0 then Real.cos θ * x ⟨0, by omega⟩ - Real.sin θ * x ⟨1, by omega⟩
  else if (i : ℕ) = 1 then Real.sin θ * x ⟨0, by omega⟩ + Real.cos θ * x ⟨1, by omega⟩
  else x i

private lemma rot2DFun_zero (d : ℕ) (hd : 2 ≤ d) (θ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    rot2DFun d hd θ x ⟨0, by omega⟩ =
      Real.cos θ * x ⟨0, by omega⟩ - Real.sin θ * x ⟨1, by omega⟩ := by
  simp [rot2DFun]

private lemma rot2DFun_one (d : ℕ) (hd : 2 ≤ d) (θ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    rot2DFun d hd θ x ⟨1, by omega⟩ =
      Real.sin θ * x ⟨0, by omega⟩ + Real.cos θ * x ⟨1, by omega⟩ := by
  simp [rot2DFun]

private lemma rot2DFun_of_ne (d : ℕ) (hd : 2 ≤ d) (θ : ℝ) (x : EuclideanSpace ℝ (Fin d))
    {i : Fin d} (h0 : (i : ℕ) ≠ 0) (h1 : (i : ℕ) ≠ 1) :
    rot2DFun d hd θ x i = x i := by
  simp [rot2DFun, h0, h1]

private lemma rot2DFun_comp (d : ℕ) (hd : 2 ≤ d) (α β : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    rot2DFun d hd α (WithLp.toLp 2 (rot2DFun d hd β x)) = rot2DFun d hd (α + β) x := by
  ext i
  change (if (i : ℕ) = 0 then Real.cos α * rot2DFun d hd β x ⟨0, by omega⟩ -
      Real.sin α * rot2DFun d hd β x ⟨1, by omega⟩
    else if (i : ℕ) = 1 then Real.sin α * rot2DFun d hd β x ⟨0, by omega⟩ +
      Real.cos α * rot2DFun d hd β x ⟨1, by omega⟩
    else rot2DFun d hd β x i) = rot2DFun d hd (α + β) x i
  by_cases h0 : (i : ℕ) = 0
  · simp [rot2DFun, h0, Real.cos_add, Real.sin_add]; ring
  · by_cases h1 : (i : ℕ) = 1
    · simp [rot2DFun, h1, Real.cos_add, Real.sin_add]; ring
    · simp [rot2DFun, h0, h1]

private lemma rot2DFun_of_cos_sin {d : ℕ} (hd : 2 ≤ d) {θ : ℝ}
    (hc : Real.cos θ = 1) (hs : Real.sin θ = 0) (x : EuclideanSpace ℝ (Fin d)) :
    WithLp.toLp 2 (rot2DFun d hd θ x) = x := by
  ext i; change rot2DFun d hd θ x i = x i
  by_cases h0 : (i : ℕ) = 0
  · have h0' : i = ⟨0, by omega⟩ := Fin.ext h0; rw [h0', rot2DFun_zero, hc, hs]; ring
  · by_cases h1 : (i : ℕ) = 1
    · have h1' : i = ⟨1, by omega⟩ := Fin.ext h1; rw [h1', rot2DFun_one, hc, hs]; ring
    · exact rot2DFun_of_ne d hd θ x h0 h1

private def rot2D (d : ℕ) (hd : 2 ≤ d) (θ : ℝ) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun x := WithLp.toLp 2 (rot2DFun d hd θ x)
  invFun x := WithLp.toLp 2 (rot2DFun d hd (-θ) x)
  left_inv x := by
    change WithLp.toLp 2 (rot2DFun d hd (-θ) (WithLp.toLp 2 (rot2DFun d hd θ x))) = x
    rw [rot2DFun_comp, neg_add_cancel]
    exact rot2DFun_of_cos_sin hd Real.cos_zero Real.sin_zero x
  right_inv x := by
    change WithLp.toLp 2 (rot2DFun d hd θ (WithLp.toLp 2 (rot2DFun d hd (-θ) x))) = x
    rw [rot2DFun_comp, add_neg_cancel]
    exact rot2DFun_of_cos_sin hd Real.cos_zero Real.sin_zero x
  map_add' x y := by ext i; simp only [rot2DFun, PiLp.add_apply]; split_ifs <;> ring
  map_smul' c x := by
    ext i; simp only [rot2DFun, RingHom.id_apply, PiLp.smul_apply, smul_eq_mul]; split_ifs <;> ring
  norm_map' x := by
    change ‖WithLp.toLp 2 (rot2DFun d hd θ x)‖ = ‖x‖
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    let i0 : Fin d := ⟨0, by omega⟩
    let i1 : Fin d := ⟨1, by omega⟩
    have hne : i1 ≠ i0 := by simp [i0, i1, Fin.ext_iff]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i1⟩)]
    symm
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i1⟩)]
    have hrest : ∑ i ∈ (Finset.univ.erase i0).erase i1,
        ‖WithLp.toLp 2 (rot2DFun d hd θ x) i‖ ^ 2 =
        ∑ i ∈ (Finset.univ.erase i0).erase i1, ‖x i‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi1 : (i : ℕ) ≠ 1 := fun h ↦ (Finset.mem_erase.1 hi).1 (Fin.ext h)
      have hi0 : (i : ℕ) ≠ 0 :=
        fun h ↦ (Finset.mem_erase.1 (Finset.mem_erase.1 hi).2).1 (Fin.ext h)
      simp [rot2DFun_of_ne d hd θ x hi0 hi1]
    have h0' : ‖WithLp.toLp 2 (rot2DFun d hd θ x) i0‖ ^ 2 =
        (Real.cos θ * x i0 - Real.sin θ * x i1) ^ 2 := by
      rw [PiLp.toLp_apply, rot2DFun_zero, Real.norm_eq_abs, sq_abs]
    have h1' : ‖WithLp.toLp 2 (rot2DFun d hd θ x) i1‖ ^ 2 =
        (Real.sin θ * x i0 + Real.cos θ * x i1) ^ 2 := by
      rw [PiLp.toLp_apply, rot2DFun_one, Real.norm_eq_abs, sq_abs]
    rw [hrest, h0', h1']
    simp only [Real.norm_eq_abs, sq_abs]
    have hsq : (Real.cos θ * x i0 - Real.sin θ * x i1) ^ 2 +
        (Real.sin θ * x i0 + Real.cos θ * x i1) ^ 2 = x i0 ^ 2 + x i1 ^ 2 := by
      calc _ = (Real.cos θ ^ 2 + Real.sin θ ^ 2) * (x i0 ^ 2 + x i1 ^ 2) := by ring
        _ = _ := by rw [Real.cos_sq_add_sin_sq, one_mul]
    linarith

private lemma rhoSq_rot2D (d : ℕ) (hd : 2 ≤ d) (θ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    rhoSq d (rot2D d hd θ x) = rhoSq d x := by
  rw [rhoSq_of_two_le hd, rhoSq_of_two_le hd]
  change rot2DFun d hd θ x ⟨0, by omega⟩ ^ 2 + rot2DFun d hd θ x ⟨1, by omega⟩ ^ 2 = _
  rw [rot2DFun_zero, rot2DFun_one]
  calc _ = (Real.cos θ ^ 2 + Real.sin θ ^ 2) *
        (x ⟨0, by omega⟩ ^ 2 + x ⟨1, by omega⟩ ^ 2) := by ring
    _ = _ := by rw [Real.cos_sq_add_sin_sq, one_mul]

private lemma hasDerivAt_rot2D (d : ℕ) (hd : 2 ≤ d) (x : EuclideanSpace ℝ (Fin d)) (θ : ℝ) :
    HasDerivAt (fun t ↦ rot2D d hd t x) (azimBasisVec d (rot2D d hd θ x)) θ := by
  have hcomp : ∀ i : Fin d, HasDerivAt (fun t ↦ (rot2D d hd t x).ofLp i)
      ((azimBasisVec d (rot2D d hd θ x)).ofLp i) θ := fun i ↦ by
    have h1 : 1 < d := by omega
    have h0 : 0 < d := by omega
    by_cases hi0 : (i : ℕ) = 0
    · obtain rfl : i = ⟨0, h0⟩ := Fin.ext hi0
      have hc := ((Real.hasDerivAt_cos θ).mul_const (x ⟨0, h0⟩)).sub
        ((Real.hasDerivAt_sin θ).mul_const (x ⟨1, h1⟩))
      refine (hc.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun t ↦ rot2DFun_zero d hd t x)
      change -Real.sin θ * x ⟨0, h0⟩ - Real.cos θ * x ⟨1, h1⟩ =
        azimBasisVec d (rot2D d hd θ x) ⟨0, h0⟩
      rw [azimBasisVec_apply]; simp only [↓reduceIte, h1, ↓reduceDIte]
      change _ = -rot2DFun d hd θ x ⟨1, h1⟩
      rw [rot2DFun_one]; ring
    · by_cases hi1 : (i : ℕ) = 1
      · obtain rfl : i = ⟨1, h1⟩ := Fin.ext hi1
        have hs := ((Real.hasDerivAt_sin θ).mul_const (x ⟨0, h0⟩)).add
          ((Real.hasDerivAt_cos θ).mul_const (x ⟨1, h1⟩))
        refine (hs.congr_deriv ?_).congr_of_eventuallyEq
          (.of_forall fun t ↦ rot2DFun_one d hd t x)
        change Real.cos θ * x ⟨0, h0⟩ + -Real.sin θ * x ⟨1, h1⟩ =
          azimBasisVec d (rot2D d hd θ x) ⟨1, h1⟩
        rw [azimBasisVec_apply]; simp only [one_ne_zero, ↓reduceIte, h0, ↓reduceDIte]
        change _ = rot2DFun d hd θ x ⟨0, h0⟩
        rw [rot2DFun_zero]; ring
      · have hconst := (hasDerivAt_const θ (x i)).congr_of_eventuallyEq
          (.of_forall fun t ↦ rot2DFun_of_ne d hd t x hi0 hi1)
        refine hconst.congr_deriv ?_
        rw [azimBasisVec_apply]; simp [hi0, hi1]
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.hasFDerivAt.comp_hasDerivAt θ
    (hasDerivAt_pi.2 hcomp)

private lemma continuous_rot2D (d : ℕ) (hd : 2 ≤ d) :
    Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ rot2D d hd p.1 p.2) := by
  change Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ WithLp.toLp 2 (rot2DFun d hd p.1 p.2))
  refine (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  dsimp [rot2DFun]
  split_ifs
  · exact ((Real.continuous_cos.comp continuous_fst).mul
      ((EuclideanSpace.proj (⟨0, by omega⟩ : Fin d)).continuous.comp continuous_snd)).sub
      ((Real.continuous_sin.comp continuous_fst).mul
      ((EuclideanSpace.proj (⟨1, by omega⟩ : Fin d)).continuous.comp continuous_snd))
  · exact ((Real.continuous_sin.comp continuous_fst).mul
      ((EuclideanSpace.proj (⟨0, by omega⟩ : Fin d)).continuous.comp continuous_snd)).add
      ((Real.continuous_cos.comp continuous_fst).mul
      ((EuclideanSpace.proj (⟨1, by omega⟩ : Fin d)).continuous.comp continuous_snd))
  · exact (EuclideanSpace.proj i).continuous.comp continuous_snd

/-- Nonlinear divergence-free condition `∇ · (|A_{T,d}|^{d-2} A_{T,d}) = 0` for all `d ≥ 3`. -/
theorem hasWeakDivZero_trialAzimD {d : ℕ} (hd : 3 ≤ d) :
    HasWeakDivZero (d : ℝ) (trialAzimD d) := by
  have hd2 : 2 ≤ d := by omega
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  let c : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
    (d : ℝ) ^ ((d : ℝ) - 1) * rhoSq d x ^ (((d : ℝ) - 2) / 2) *
      (1 + ‖x‖ ^ 2) ^ (-2 * ((d : ℝ) - 1))
  let F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun x ↦ ‖trialAzimD d x‖ ^ ((d : ℝ) - 2) • trialAzimD d x
  have hF_eq : ∀ x, F x = c x • azimBasisVec d x := fun x ↦ by
    have hd_pos : (0 : ℝ) < d := by positivity
    have hs_pos : 0 < 1 + ‖x‖ ^ 2 := by positivity
    have hrho_nn : 0 ≤ rhoSq d x := rhoSq_nonneg d x
    rw [show F x = (‖trialAzimD d x‖ ^ ((d : ℝ) - 2) * ((d : ℝ) / (1 + ‖x‖ ^ 2) ^ 2)) •
        azimBasisVec d x by simp [F, trialAzimD_def, smul_smul]]
    congr 1
    rw [norm_trialAzimD hd2, Real.div_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity), Real.sqrt_eq_rpow,
      ← Real.rpow_mul hrho_nn]
    have h1 : (d : ℝ) ^ ((d : ℝ) - 2) * (d : ℝ) = (d : ℝ) ^ ((d : ℝ) - 1) := by
      rw [← Real.rpow_add_one hd_pos.ne']; congr 1; ring
    have h2 : (((1 + ‖x‖ ^ 2) ^ 2) ^ ((d : ℝ) - 2))⁻¹ * ((1 + ‖x‖ ^ 2) ^ 2)⁻¹ =
        (1 + ‖x‖ ^ 2) ^ (-2 * ((d : ℝ) - 1)) := by
      rw [← Real.rpow_natCast (1 + ‖x‖ ^ 2) 2, ← Real.rpow_mul hs_pos.le,
        ← Real.rpow_neg hs_pos.le, ← Real.rpow_neg hs_pos.le, ← Real.rpow_add hs_pos]
      congr 1; norm_num; ring
    calc
      (d : ℝ) ^ ((d : ℝ) - 2) * rhoSq d x ^ (1 / 2 * ((d : ℝ) - 2)) /
          ((1 + ‖x‖ ^ 2) ^ 2) ^ ((d : ℝ) - 2) * ((d : ℝ) / (1 + ‖x‖ ^ 2) ^ 2)
        = ((d : ℝ) ^ ((d : ℝ) - 2) * (d : ℝ)) * rhoSq d x ^ (((d : ℝ) - 2) / 2) *
            ((((1 + ‖x‖ ^ 2) ^ 2) ^ ((d : ℝ) - 2))⁻¹ * ((1 + ‖x‖ ^ 2) ^ 2)⁻¹) := by
          rw [div_eq_mul_inv, div_eq_mul_inv]; norm_num; ring
      _ = _ := by rw [h1, h2]
  have hc_cont : Continuous c := by
    have hcont_s : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ 1 + ‖x‖ ^ 2 :=
      continuous_const.add (continuous_norm.pow 2)
    have hrho_cont : Continuous (rhoSq d) := by
      rw [show rhoSq d = fun x ↦ x ⟨0, by omega⟩ ^ 2 + x ⟨1, by omega⟩ ^ 2 from
        funext fun x ↦ rhoSq_of_two_le hd2 x]
      exact ((EuclideanSpace.proj (⟨0, by omega⟩ : Fin d)).continuous.pow 2).add
        ((EuclideanSpace.proj (⟨1, by omega⟩ : Fin d)).continuous.pow 2)
    exact (continuous_const.mul (hrho_cont.rpow_const fun _ ↦ Or.inr (by linarith))).mul
      (hcont_s.rpow_const fun x ↦ Or.inl (by positivity : 0 < 1 + ‖x‖ ^ 2).ne')
  have hF_cont : Continuous F := by
    rw [show F = fun x ↦ c x • azimBasisVec d x from funext hF_eq]
    exact hc_cont.smul (continuous_azimBasisVec d)
  refine hasWeakDivZero_iff.2 ⟨hF_cont.locallyIntegrable, fun φ ↦ ?_⟩
  have hc_rot : ∀ θ x, c (rot2D d hd2 θ x) = c x := fun θ x ↦ by
    simp [c, rhoSq_rot2D d hd2 θ x, (rot2D d hd2 θ).norm_map x]
  have hgrad_cont : Continuous (∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ)) := by
    change Continuous fun x ↦ (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ (φ : _ → ℝ) x)
    exact (InnerProductSpace.toDual ℝ _).symm.continuous.comp
      (φ.contDiff.continuous_fderiv (by simp))
  obtain ⟨R, hRsub⟩ := (φ.hasCompactSupport.isBounded).subset_closedBall 0
  have hgrad_out : ∀ y, R < ‖y‖ → ∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) y = 0 := fun y hy ↦ by
    have hny : y ∉ tsupport (∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ)) := fun hmem ↦ by
      have hnot : Function.support (∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ)) ⊆
          Function.support (fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ)) := fun z hs hfd ↦
        hs (by change (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ (φ : _ → ℝ) z) = 0; simp [hfd])
      have hle : dist y 0 ≤ R :=
        hRsub (tsupport_fderiv_subset (𝕜 := ℝ) (closure_mono hnot hmem))
      rw [dist_zero_right] at hle; linarith
    exact image_eq_zero_of_notMem_tsupport hny
  let g : ℝ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun θ x ↦ ⟪∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) (rot2D d hd2 θ x),
      F (rot2D d hd2 θ x)⟫_ℝ
  have hg_cont : Continuous (Function.uncurry g) :=
    (continuous_inner (𝕜 := ℝ)).comp
      ((hgrad_cont.comp (continuous_rot2D d hd2)).prodMk (hF_cont.comp (continuous_rot2D d hd2)))
  have hg_out : ∀ θ x, x ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R → g θ x = 0 :=
    fun θ x hx ↦ by
      have hrx : R < ‖x‖ := by simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hx
      have hr : R < ‖rot2D d hd2 θ x‖ := by rwa [(rot2D d hd2 θ).norm_map]
      dsimp only [g]; rw [hgrad_out _ hr, inner_zero_left]
  have hball_eq : ∀ θ : ℝ, ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R, g θ x =
      ∫ y, ⟪∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) y, F y⟫_ℝ := fun θ ↦ by
    have he := (rot2D d hd2 θ).toHomeomorph.toMeasurableEquiv
    have hmp : MeasurePreserving ((rot2D d hd2 θ).toHomeomorph.toMeasurableEquiv) volume volume :=
      (rot2D d hd2 θ).measurePreserving
    rw [← hmp.integral_comp' (fun y ↦ ⟪∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) y, F y⟫_ℝ)]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ hg_out θ x hx
  have hint_prod : IntegrableOn (Function.uncurry g)
      (Icc 0 (2 * π) ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) volume :=
    hg_cont.continuousOn.integrableOn_compact (isCompact_Icc.prod (isCompact_closedBall 0 R))
  have hfub : ∫ θ in Icc (0 : ℝ) (2 * π),
      ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R, g θ x =
      ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
        ∫ θ in Icc (0 : ℝ) (2 * π), g θ x := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hint_prod
    exact MeasureTheory.integral_integral_swap hint_prod
  have hlhs : ∫ θ in Icc (0 : ℝ) (2 * π),
      ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R, g θ x =
      (2 * π) * ∫ y, ⟪∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) y, F y⟫_ℝ := by
    have h1 : ∫ θ in Icc (0 : ℝ) (2 * π),
        ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R, g θ x =
        ∫ _ in Icc (0 : ℝ) (2 * π), ∫ y, ⟪∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) y, F y⟫_ℝ :=
      setIntegral_congr_fun measurableSet_Icc fun θ _ ↦ hball_eq θ
    rw [h1, setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc, sub_zero,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * π)]
  have hrhs : ∀ x, ∫ θ in Icc (0 : ℝ) (2 * π), g θ x = 0 := fun x ↦ by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by positivity : 0 ≤ 2 * π)]
    have hderiv : ∀ θ ∈ uIcc (0 : ℝ) (2 * π),
        HasDerivAt (fun t ↦ c x * (φ : EuclideanSpace ℝ (Fin d) → ℝ) (rot2D d hd2 t x))
          (g θ x) θ := fun θ _ ↦ by
      have hφ : HasFDerivAt (φ : EuclideanSpace ℝ (Fin d) → ℝ)
          (innerSL ℝ (∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) (rot2D d hd2 θ x)))
          (rot2D d hd2 θ x) :=
        ((φ.contDiff.differentiable (by simp)) _).hasGradientAt.hasFDerivAt
      refine ((hφ.comp_hasDerivAt θ (hasDerivAt_rot2D d hd2 x θ)).const_mul (c x)).congr_deriv ?_
      dsimp only [g]; rw [hF_eq, hc_rot θ x, coe_innerSL_apply, real_inner_smul_right]
    have hint_θ : IntervalIntegrable (fun θ ↦ g θ x) volume 0 (2 * π) :=
      (hg_cont.comp (continuous_id.prodMk continuous_const)).continuousOn.intervalIntegrable
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_θ,
      show rot2D d hd2 (2 * π) x = x from rot2DFun_of_cos_sin hd2 Real.cos_two_pi Real.sin_two_pi x,
      show rot2D d hd2 0 x = x from rot2DFun_of_cos_sin hd2 Real.cos_zero Real.sin_zero x,
      sub_self]
  have hzero : (2 * π) * ∫ y, ⟪∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) y, F y⟫_ℝ = 0 := by
    calc (2 * π) * ∫ y, ⟪∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) y, F y⟫_ℝ
        = ∫ θ in Icc (0 : ℝ) (2 * π),
            ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R, g θ x := hlhs.symm
      _ = ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
            ∫ θ in Icc (0 : ℝ) (2 * π), g θ x := hfub
      _ = 0 := by simp_rw [hrhs, integral_zero]
  exact (mul_eq_zero.mp hzero).resolve_left (by positivity)

end NonlinearDivergence

/-! ### 3. Universal Euclidean stereographic slicing (`d ≥ 3`) -/

section StereographicSlicing

private def split2Equiv (d : ℕ) (hd : 2 ≤ d) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin (d - 2))) where
  toFun x := WithLp.toLp 2
    (WithLp.toLp 2 (fun i : Fin 2 ↦ x ⟨i.1, by omega⟩),
     WithLp.toLp 2 (fun j : Fin (d - 2) ↦ x ⟨2 + j.1, by omega⟩))
  invFun p := WithLp.toLp 2 fun i : Fin d ↦
    if h : (i : ℕ) < 2 then p.ofLp.1 ⟨i.1, h⟩ else p.ofLp.2 ⟨i.1 - 2, by omega⟩
  left_inv x := by
    ext i
    change (if h : (i : ℕ) < 2 then x ⟨i.1, by omega⟩ else x ⟨2 + (i.1 - 2), by omega⟩) = x i
    split_ifs with h
    · rfl
    · exact congrArg x (Fin.ext (by dsimp; omega))
  right_inv p := by
    apply (WithLp.equiv 2 _).injective
    refine Prod.ext ?_ ?_ <;> ext i
    · have hi : (⟨i.1, by omega⟩ : Fin d).val < 2 := i.isLt
      change (if h : (⟨i.1, by omega⟩ : Fin d).val < 2 then p.ofLp.1 ⟨i.1, h⟩ else _) = p.ofLp.1 i
      split_ifs
      rfl
    · have hge : ¬((⟨2 + i.1, by omega⟩ : Fin d).val < 2) := by dsimp; omega
      change (if h : (⟨2 + i.1, by omega⟩ : Fin d).val < 2 then _
        else p.ofLp.2 ⟨(2 + i.1) - 2, by omega⟩) = p.ofLp.2 i
      split_ifs
      exact congrArg p.ofLp.2 (Fin.ext (by dsimp; omega))
  map_add' x y := by
    apply (WithLp.equiv 2 _).injective; refine Prod.ext ?_ ?_ <;> ext i <;> simp
  map_smul' c x := by
    apply (WithLp.equiv 2 _).injective; refine Prod.ext ?_ ?_ <;> ext i <;> simp
  norm_map' x := by
    have hcast : ∑ i : Fin d, ‖x i‖ ^ 2 =
        (∑ i : Fin 2, ‖x ⟨i.1, by omega⟩‖ ^ 2) +
        (∑ j : Fin (d - 2), ‖x ⟨2 + j.1, by omega⟩‖ ^ 2) := by
      have h := (Equiv.sum_comp (finCongr (show 2 + (d - 2) = d by omega))
        fun i ↦ ‖x i‖ ^ 2).symm
      rw [h, Fin.sum_univ_add]
      congr 1
    have hsq : ‖WithLp.toLp 2
        (WithLp.toLp 2 (fun i : Fin 2 ↦ x ⟨i.1, by omega⟩),
         WithLp.toLp 2 (fun j : Fin (d - 2) ↦ x ⟨2 + j.1, by omega⟩))‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      change ‖WithLp.toLp 2 (fun i : Fin 2 ↦ x ⟨i.1, by omega⟩)‖ ^ 2 +
          ‖WithLp.toLp 2 (fun j : Fin (d - 2) ↦ x ⟨2 + j.1, by omega⟩)‖ ^ 2 = ‖x‖ ^ 2
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, hcast]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private def stereoPsi (p : ℝ × ℝ) : ℝ × ℝ :=
  let D := 1 + Real.sqrt (1 - p.1) * Real.sin p.2
  (Real.sqrt p.1 / D, Real.sqrt (1 - p.1) * Real.cos p.2 / D)

private def stereoPhi (q : ℝ × ℝ) : ℝ × ℝ :=
  let s := 1 + q.1 ^ 2 + q.2 ^ 2
  (4 * q.1 ^ 2 / s ^ 2, Real.arctan ((1 - q.1 ^ 2 - q.2 ^ 2) / (2 * q.2)))

private lemma stereoD_pos {t φ : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    0 < 1 + Real.sqrt (1 - t) * Real.sin φ := by
  have h1 : Real.sqrt (1 - t) < 1 := Real.sqrt_lt' one_pos |>.2 (by linarith [ht.1, ht.2])
  have h3 : -1 ≤ Real.sin φ := (abs_le.1 (Real.abs_sin_le_one φ)).1
  nlinarith [Real.sqrt_nonneg (1 - t)]

private lemma stereoPsi_mapsTo :
    MapsTo stereoPsi (Ioo (0 : ℝ) 1 ×ˢ Ioo (-(π / 2)) (π / 2)) (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := by
  rintro ⟨t, φ⟩ ⟨ht, hφ⟩
  have hD : 0 < 1 + Real.sqrt (1 - t) * Real.sin φ := stereoD_pos ht
  exact ⟨div_pos (Real.sqrt_pos.2 ht.1) hD,
    div_pos (mul_pos (Real.sqrt_pos.2 (by linarith [ht.2])) (Real.cos_pos_of_mem_Ioo hφ)) hD⟩

private lemma stereoPhi_mapsTo :
    MapsTo stereoPhi (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))
      (Ioo (0 : ℝ) 1 ×ˢ Ioo (-(π / 2)) (π / 2)) := by
  rintro ⟨ρ, w⟩ ⟨hρ, hw⟩
  have hρ' : 0 < ρ := hρ
  have hw' : 0 < w := hw
  let s : ℝ := 1 + ρ ^ 2 + w ^ 2
  have hs : 0 < s := by positivity
  refine ⟨⟨div_pos (by positivity) (pow_pos hs 2), ?_⟩,
    Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
  change 4 * ρ ^ 2 / s ^ 2 < 1
  rw [div_lt_one (pow_pos hs 2)]
  have hexp : s ^ 2 - 4 * ρ ^ 2 = (1 - ρ ^ 2 - w ^ 2) ^ 2 + 4 * w ^ 2 := by dsimp [s]; ring
  rw [← sub_pos, hexp]
  positivity

private lemma stereoPhi_leftInv {p : ℝ × ℝ}
    (hp : p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-(π / 2)) (π / 2)) :
    stereoPhi (stereoPsi p) = p := by
  rcases hp with ⟨ht, hφ⟩
  let t := p.1
  let φ := p.2
  let a := Real.sqrt (1 - t)
  let D := 1 + a * Real.sin φ
  have hD : 0 < D := stereoD_pos ht
  have hD' : D ≠ 0 := hD.ne'
  have hcos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo hφ
  have ha0 : a ≠ 0 := (Real.sqrt_pos.2 (by linarith [ht.2])).ne'
  have ha2 : a ^ 2 = 1 - t := Real.sq_sqrt (by linarith [ht.2])
  have hst : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.1.le
  have hsum : D ^ 2 + Real.sqrt t ^ 2 + (a * Real.cos φ) ^ 2 = 2 * D := by
    calc
      D ^ 2 + Real.sqrt t ^ 2 + (a * Real.cos φ) ^ 2
        = 1 + 2 * a * Real.sin φ + a ^ 2 * (Real.sin φ ^ 2 + Real.cos φ ^ 2) + t := by
          dsimp [D]; rw [hst]; ring
      _ = 1 + 2 * a * Real.sin φ + (1 - t) * 1 + t := by
          rw [Real.sin_sq_add_cos_sq, ha2]
      _ = 2 * D := by dsimp [D]; ring
  have hs : 1 + (Real.sqrt t / D) ^ 2 + (a * Real.cos φ / D) ^ 2 = 2 / D := by
    field_simp [hD']; linarith
  have ht_eq : 4 * (Real.sqrt t / D) ^ 2 / (2 / D) ^ 2 = t := by
    field_simp [hD']; rw [hst]; ring
  have hnum : 1 - (Real.sqrt t / D) ^ 2 - (a * Real.cos φ / D) ^ 2 = 2 - 2 / D := by linarith
  have hratio : (1 - (Real.sqrt t / D) ^ 2 - (a * Real.cos φ / D) ^ 2) /
      (2 * (a * Real.cos φ / D)) = Real.tan φ := by
    rw [hnum, Real.tan_eq_sin_div_cos]
    have hnum' : (2 - 2 / D) = 2 * a * Real.sin φ / D := by
      dsimp [D]; field_simp [show 1 + a * Real.sin φ ≠ 0 from hD']; ring
    rw [hnum']
    field_simp [hD', ha0, hcos.ne']
  simp only [stereoPhi, stereoPsi]
  refine Prod.ext ?_ ?_
  · change 4 * (Real.sqrt t / D) ^ 2 /
        (1 + (Real.sqrt t / D) ^ 2 + (a * Real.cos φ / D) ^ 2) ^ 2 = t
    rw [hs, ht_eq]
  · change Real.arctan ((1 - (Real.sqrt t / D) ^ 2 - (a * Real.cos φ / D) ^ 2) /
        (2 * (a * Real.cos φ / D))) = φ
    rw [hratio, Real.arctan_tan hφ.1 hφ.2]

private lemma stereoPsi_rightInv {q : ℝ × ℝ} (hq : q ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) :
    stereoPsi (stereoPhi q) = q := by
  rcases hq with ⟨hρ, hw⟩
  let ρ := q.1
  let w := q.2
  have hρ' : 0 < ρ := hρ
  have hw' : 0 < w := hw
  let s := 1 + ρ ^ 2 + w ^ 2
  have hs : 0 < s := by positivity
  let u := (1 - ρ ^ 2 - w ^ 2) / (2 * w)
  have hu : 1 + u ^ 2 = (s ^ 2 - 4 * ρ ^ 2) / (2 * w) ^ 2 := by
    dsimp [u, s]; field_simp [hw'.ne']; ring
  have h1mt : 1 - 4 * ρ ^ 2 / s ^ 2 = (s ^ 2 - 4 * ρ ^ 2) / s ^ 2 := by field_simp [hs.ne']
  have hrad : s ^ 2 - 4 * ρ ^ 2 = (1 - ρ ^ 2 - w ^ 2) ^ 2 + 4 * w ^ 2 := by dsimp [s]; ring
  have hpos : 0 < s ^ 2 - 4 * ρ ^ 2 := by rw [hrad]; positivity
  have hsq0 : Real.sqrt (s ^ 2 - 4 * ρ ^ 2) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  have hsqrt_1mt : Real.sqrt (1 - 4 * ρ ^ 2 / s ^ 2) = Real.sqrt (s ^ 2 - 4 * ρ ^ 2) / s := by
    rw [h1mt, Real.sqrt_div hpos.le, Real.sqrt_sq hs.le]
  have hsqrt_u : Real.sqrt (1 + u ^ 2) = Real.sqrt (s ^ 2 - 4 * ρ ^ 2) / (2 * w) := by
    rw [hu, Real.sqrt_div hpos.le, Real.sqrt_sq (by positivity)]
  have hsin : Real.sqrt (1 - 4 * ρ ^ 2 / s ^ 2) * Real.sin (Real.arctan u) =
      (1 - ρ ^ 2 - w ^ 2) / s := by
    rw [hsqrt_1mt, Real.sin_arctan, hsqrt_u]
    dsimp [u]; field_simp [hs.ne', hw'.ne', hsq0]
  have hcos : Real.sqrt (1 - 4 * ρ ^ 2 / s ^ 2) * Real.cos (Real.arctan u) = 2 * w / s := by
    rw [hsqrt_1mt, Real.cos_arctan, hsqrt_u]
    field_simp [hs.ne', hw'.ne', hsq0]
  have hD : 1 + Real.sqrt (1 - 4 * ρ ^ 2 / s ^ 2) * Real.sin (Real.arctan u) = 2 / s := by
    rw [hsin]; dsimp [s]; field_simp [hs.ne']; ring
  have hsqrt_t : Real.sqrt (4 * ρ ^ 2 / s ^ 2) = 2 * ρ / s := by
    rw [show 4 * ρ ^ 2 / s ^ 2 = (2 * ρ / s) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  simp only [stereoPsi, stereoPhi]
  ext
  · change Real.sqrt (4 * ρ ^ 2 / s ^ 2) /
        (1 + Real.sqrt (1 - 4 * ρ ^ 2 / s ^ 2) * Real.sin (Real.arctan u)) = ρ
    rw [hsqrt_t, hD]; field_simp [hs.ne']
  · change Real.sqrt (1 - 4 * ρ ^ 2 / s ^ 2) * Real.cos (Real.arctan u) /
        (1 + Real.sqrt (1 - 4 * ρ ^ 2 / s ^ 2) * Real.sin (Real.arctan u)) = w
    rw [hcos, hD]; field_simp [hs.ne']

private lemma stereoPsi_image :
    stereoPsi '' (Ioo (0 : ℝ) 1 ×ˢ Ioo (-(π / 2)) (π / 2)) = Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) :=
  Subset.antisymm stereoPsi_mapsTo.image_subset fun q hq ↦
    ⟨stereoPhi q, stereoPhi_mapsTo hq, stereoPsi_rightInv hq⟩

private lemma stereoPsi_injOn :
    InjOn stereoPsi (Ioo (0 : ℝ) 1 ×ˢ Ioo (-(π / 2)) (π / 2)) :=
  fun _ hx _ hy hxy ↦ by rw [← stereoPhi_leftInv hx, ← stereoPhi_leftInv hy, hxy]

private def stereoPsiDeriv (t φ : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  let a := Real.sqrt (1 - t)
  let D := 1 + a * Real.sin φ
  let ut := (a + Real.sin φ) / (2 * Real.sqrt t * a * D ^ 2)
  let uφ := -(Real.sqrt t * a * Real.cos φ) / D ^ 2
  let vt := -Real.cos φ / (2 * a * D ^ 2)
  let vφ := -(a * (Real.sin φ + a)) / D ^ 2
  (ut • ContinuousLinearMap.fst ℝ ℝ ℝ + uφ • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (vt • ContinuousLinearMap.fst ℝ ℝ ℝ + vφ • ContinuousLinearMap.snd ℝ ℝ ℝ)

private lemma hasFDerivAt_div_real {u D : ℝ × ℝ → ℝ} {du dD : (ℝ × ℝ) →L[ℝ] ℝ} {p : ℝ × ℝ}
    (hu : HasFDerivAt u du p) (hD : HasFDerivAt D dD p) (hD0 : D p ≠ 0) :
    HasFDerivAt (fun q ↦ u q / D q) (((D p)⁻¹ • du - (u p / D p ^ 2) • dD)) p := by
  have hmul := hu.mul ((hasDerivAt_inv hD0).comp_hasFDerivAt p hD)
  refine (hmul.congr_of_eventuallyEq (.of_forall fun q ↦ div_eq_mul_inv _ _)).congr_fderiv ?_
  ext <;> simp [div_eq_mul_inv] <;> ring

private lemma hasFDerivAt_stereoPsi {p : ℝ × ℝ}
    (hp : p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-(π / 2)) (π / 2)) :
    HasFDerivAt stereoPsi (stereoPsiDeriv p.1 p.2) p := by
  rcases p with ⟨t, φ⟩
  rcases hp with ⟨ht, hφ⟩
  have ht0 : t ≠ 0 := ht.1.ne'
  have h1mt : 1 - t ≠ 0 := by linarith [ht.2]
  have ha0 : Real.sqrt (1 - t) ≠ 0 := (Real.sqrt_pos.2 (by linarith [ht.2])).ne'
  have hsqrt_t0 : Real.sqrt t ≠ 0 := (Real.sqrt_pos.2 ht.1).ne'
  have hD0 : 1 + Real.sqrt (1 - t) * Real.sin φ ≠ 0 := (stereoD_pos ht).ne'
  have ha2 : Real.sqrt (1 - t) ^ 2 = 1 - t := Real.sq_sqrt (by linarith [ht.2])
  have hst2 : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.1.le
  have hft := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := (t, φ))
  have hfφ := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := (t, φ))
  have hsqrt_t : HasFDerivAt (fun q : ℝ × ℝ ↦ Real.sqrt q.1)
      ((1 / (2 * Real.sqrt t)) • ContinuousLinearMap.fst ℝ ℝ ℝ) (t, φ) :=
    ((Real.hasDerivAt_sqrt ht0).comp_hasFDerivAt (t, φ) hft).congr_fderiv (by ext <;> simp)
  have hsqrt_1mt : HasFDerivAt (fun q : ℝ × ℝ ↦ Real.sqrt (1 - q.1))
      ((-1 / (2 * Real.sqrt (1 - t))) • ContinuousLinearMap.fst ℝ ℝ ℝ) (t, φ) := by
    have hsub : HasFDerivAt (fun q : ℝ × ℝ ↦ 1 - q.1) (-ContinuousLinearMap.fst ℝ ℝ ℝ) (t, φ) :=
      ((hasFDerivAt_const 1 (t, φ)).sub hft).congr_fderiv (by ext <;> simp)
    refine ((Real.hasDerivAt_sqrt h1mt).comp_hasFDerivAt (t, φ) hsub).congr_fderiv ?_
    ext <;> simp; ring
  have hsin : HasFDerivAt (fun q : ℝ × ℝ ↦ Real.sin q.2)
      (Real.cos φ • ContinuousLinearMap.snd ℝ ℝ ℝ) (t, φ) := by
    change HasFDerivAt (Real.sin ∘ ContinuousLinearMap.snd ℝ ℝ ℝ) _ _
    exact (Real.hasDerivAt_sin φ).comp_hasFDerivAt (t, φ) hfφ
  have hcos : HasFDerivAt (fun q : ℝ × ℝ ↦ Real.cos q.2)
      ((-Real.sin φ) • ContinuousLinearMap.snd ℝ ℝ ℝ) (t, φ) := by
    change HasFDerivAt (Real.cos ∘ ContinuousLinearMap.snd ℝ ℝ ℝ) _ _
    exact (Real.hasDerivAt_cos φ).comp_hasFDerivAt (t, φ) hfφ
  have hD : HasFDerivAt (fun q : ℝ × ℝ ↦ 1 + Real.sqrt (1 - q.1) * Real.sin q.2)
      ((-Real.sin φ / (2 * Real.sqrt (1 - t))) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (Real.sqrt (1 - t) * Real.cos φ) • ContinuousLinearMap.snd ℝ ℝ ℝ) (t, φ) := by
    refine ((hasFDerivAt_const 1 (t, φ)).add (hsqrt_1mt.mul hsin)).congr_fderiv ?_
    ext <;> simp; ring
  let a := Real.sqrt (1 - t)
  let D := 1 + a * Real.sin φ
  have hu : HasFDerivAt (fun q : ℝ × ℝ ↦ Real.sqrt q.1 /
      (1 + Real.sqrt (1 - q.1) * Real.sin q.2))
      (((a + Real.sin φ) / (2 * Real.sqrt t * a * D ^ 2)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-(Real.sqrt t * a * Real.cos φ) / D ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ) (t, φ) := by
    refine (hasFDerivAt_div_real hsqrt_t hD hD0).congr_fderiv ?_
    ext <;> dsimp [a, D] <;> simp <;> field_simp [hD0, ha0, hsqrt_t0]
    linear_combination Real.sin φ * ha2 + Real.sin φ * hst2
  have hv : HasFDerivAt (fun q : ℝ × ℝ ↦ Real.sqrt (1 - q.1) * Real.cos q.2 /
      (1 + Real.sqrt (1 - q.1) * Real.sin q.2))
      ((-Real.cos φ / (2 * a * D ^ 2)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-(a * (Real.sin φ + a)) / D ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ) (t, φ) := by
    refine (hasFDerivAt_div_real (hsqrt_1mt.mul hcos) hD hD0).congr_fderiv ?_
    ext <;> dsimp [a, D] <;> simp <;> field_simp [hD0, ha0, hsqrt_t0]
    · ring
    · linear_combination -Real.sqrt (1 - t) * Real.sin_sq_add_cos_sq φ
  exact hu.prodMk hv

private lemma abs_det_stereoPsiDeriv {t φ : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) (_hφ : φ ∈ Ioo (-(π / 2)) (π / 2)) :
    |(stereoPsiDeriv t φ).det| =
      1 / (2 * Real.sqrt t * (1 + Real.sqrt (1 - t) * Real.sin φ) ^ 2) := by
  have ha2 : Real.sqrt (1 - t) ^ 2 = 1 - t := Real.sq_sqrt (by linarith [ht.2])
  have hst2 : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.1.le
  have ha0 : Real.sqrt (1 - t) ≠ 0 := (Real.sqrt_pos.2 (by linarith [ht.2])).ne'
  have ht0 : Real.sqrt t ≠ 0 := (Real.sqrt_pos.2 ht.1).ne'
  have hD : 0 < 1 + Real.sqrt (1 - t) * Real.sin φ := stereoD_pos ht
  have hdet : (stereoPsiDeriv t φ).det =
      -1 / (2 * Real.sqrt t * (1 + Real.sqrt (1 - t) * Real.sin φ) ^ 2) := by
    change LinearMap.det ((stereoPsiDeriv t φ : (ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ)) = _
    rw [LinearMap.det_finTwoProd]
    simp [stereoPsiDeriv]
    field_simp [ha0, ht0, hD.ne']
    nlinarith [ha2, hst2, Real.sin_sq_add_cos_sq φ]
  rw [hdet, abs_div, abs_neg, abs_one, abs_of_pos (by positivity)]

private lemma integral_cos_rpow_Ioo {d : ℕ} (hd : 3 ≤ d) :
    IntegrableOn (fun φ : ℝ ↦ Real.cos φ ^ ((d : ℝ) - 3)) (Ioo (-(π / 2)) (π / 2)) volume ∧
      ∫ φ in Ioo (-(π / 2)) (π / 2), Real.cos φ ^ ((d : ℝ) - 3) =
        ProbabilityTheory.beta (1 / 2) (((d : ℝ) - 2) / 2) := by
  let Sφ : Set ℝ := Ioo (-(π / 2)) (π / 2)
  have hSφ : MeasurableSet Sφ := measurableSet_Ioo
  have hderiv : ∀ φ ∈ Sφ, HasFDerivWithinAt Real.sin
      (Real.cos φ • ContinuousLinearMap.id ℝ ℝ) Sφ φ := fun φ _ ↦
    ((Real.hasDerivAt_sin φ).hasFDerivAt.congr_fderiv
      (by ext; simp [mul_comm])).hasFDerivWithinAt
  have hinj : InjOn Real.sin Sφ := Real.strictMonoOn_sin.injOn.mono Ioo_subset_Icc_self
  have him : Real.sin '' Sφ = Ioo (-1 : ℝ) 1 := by
    ext u; simp only [mem_image, Sφ, mem_Ioo]
    constructor
    · rintro ⟨φ, ⟨h1, h2⟩, rfl⟩
      have hs1 : Real.sin (-(π / 2)) = -1 := by rw [Real.sin_neg, Real.sin_pi_div_two]
      exact ⟨hs1 ▸ Real.strictMonoOn_sin ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨h1.le, h2.le⟩ h1,
        Real.sin_pi_div_two ▸ Real.strictMonoOn_sin
          ⟨h1.le, h2.le⟩ ⟨by linarith [Real.pi_pos], le_rfl⟩ h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨Real.arcsin u, ⟨?_, ?_⟩, Real.sin_arcsin h1.le h2.le⟩
      · rw [← Real.arcsin_neg_one]
        exact Real.strictMonoOn_arcsin ⟨le_rfl, by norm_num⟩ ⟨h1.le, h2.le⟩ h1
      · rw [← Real.arcsin_one]
        exact Real.strictMonoOn_arcsin ⟨h1.le, h2.le⟩ ⟨by norm_num, le_rfl⟩ h2
  have ha : 0 < ((d : ℝ) - 2) / 2 := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have htrans := (MeasureTheory.integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
    volume hSφ hderiv hinj (fun u : ℝ ↦ (1 - u ^ 2) ^ (((d : ℝ) - 2) / 2 - 1))).mp
    (him ▸ TauCeti.integrableOn_Ioo_one_sub_sq_rpow ha)
  have hdet : ∀ φ, |(Real.cos φ • ContinuousLinearMap.id ℝ ℝ).det| = |Real.cos φ| := fun φ ↦ by
    change |LinearMap.det ((Real.cos φ • ContinuousLinearMap.id ℝ ℝ : ℝ →ₗ[ℝ] ℝ))| = _
    rw [show (Real.cos φ • ContinuousLinearMap.id ℝ ℝ : ℝ →ₗ[ℝ] ℝ) =
        Real.cos φ • LinearMap.id from rfl, LinearMap.det_smul, Module.finrank_self,
      LinearMap.det_id, pow_one, mul_one]
  have hcongr : EqOn (fun φ ↦ |(Real.cos φ • ContinuousLinearMap.id ℝ ℝ).det| •
      (1 - Real.sin φ ^ 2) ^ (((d : ℝ) - 2) / 2 - 1))
      (fun φ ↦ Real.cos φ ^ ((d : ℝ) - 3)) Sφ := fun φ hφ ↦ by
    dsimp only
    have hcos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo hφ
    rw [hdet, smul_eq_mul, abs_of_pos hcos, ← Real.cos_sq' φ,
      ← Real.rpow_natCast (Real.cos φ) 2, ← Real.rpow_mul hcos.le]
    conv_lhs => lhs; rw [← Real.rpow_one (Real.cos φ)]
    rw [← Real.rpow_add hcos]
    congr 1; push_cast; ring
  refine ⟨htrans.congr_fun hcongr hSφ, ?_⟩
  have heq := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
    volume hSφ hderiv hinj (fun u : ℝ ↦ (1 - u ^ 2) ^ (((d : ℝ) - 2) / 2 - 1))
  rw [him, TauCeti.integral_Ioo_one_sub_sq_rpow ha] at heq
  exact (setIntegral_congr_fun hSφ hcongr).symm.trans heq.symm

/-- Integrability of any bounded measurable stereographic slice `s^{-d} h(4 ρ^2 / s^2)` on `ℝ^d`. -/
theorem integrable_stereographic_slice_d {d : ℕ} (hd : 3 ≤ d) {h : ℝ → ℝ}
    (hm : Measurable h) (hb : ∃ C, ∀ t ∈ Icc (0 : ℝ) 1, |h t| ≤ C) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      (1 + ‖x‖ ^ 2) ^ (-(d : ℝ)) *
        h (4 * (x ⟨0, by omega⟩ ^ 2 + x ⟨1, by omega⟩ ^ 2) / (1 + ‖x‖ ^ 2) ^ 2)) volume := by
  have hd2 : 2 ≤ d := by omega
  rcases hb with ⟨C, hC⟩
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hdom : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      C * (1 + ‖x‖ ^ 2) ^ (-(d : ℝ))) volume := by
    rw [show (fun x : EuclideanSpace ℝ (Fin d) ↦ C * (1 + ‖x‖ ^ 2) ^ (-(d : ℝ))) =
        fun x ↦ C * (‖x‖ ^ (0 : ℝ) * (1 + ‖x‖ ^ (2 : ℝ)) ^ (-(d : ℝ))) from
      funext fun x ↦ by simp]
    exact (TauCeti.integrable_norm_rpow_mul_one_add_rpow_neg (by omega : 1 ≤ d) two_pos
      (by linarith) (by linarith)).const_mul C
  have hmeas : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin d) ↦
      (1 + ‖x‖ ^ 2) ^ (-(d : ℝ)) *
        h (4 * (x ⟨0, by omega⟩ ^ 2 + x ⟨1, by omega⟩ ^ 2) / (1 + ‖x‖ ^ 2) ^ 2)) volume := by
    have hm1 : Measurable fun x : EuclideanSpace ℝ (Fin d) ↦ (1 + ‖x‖ ^ 2) ^ (-(d : ℝ)) :=
      ((continuous_const.add (continuous_norm.pow 2)).rpow_const
        fun x ↦ Or.inl (by positivity : 0 < 1 + ‖x‖ ^ 2).ne').measurable
    have hm2 : Measurable fun x : EuclideanSpace ℝ (Fin d) ↦
        4 * (x ⟨0, by omega⟩ ^ 2 + x ⟨1, by omega⟩ ^ 2) / (1 + ‖x‖ ^ 2) ^ 2 := by
      refine Continuous.measurable ?_
      exact (continuous_const.mul (((EuclideanSpace.proj (⟨0, by omega⟩ : Fin d)).continuous.pow
        2).add ((EuclideanSpace.proj (⟨1, by omega⟩ : Fin d)).continuous.pow 2))).div
        ((continuous_const.add (continuous_norm.pow 2)).pow 2)
        fun x ↦ pow_ne_zero 2 (by positivity)
    exact (hm1.mul (hm.comp hm2)).aestronglyMeasurable
  refine hdom.mono' hmeas (.of_forall fun x ↦ ?_)
  have hs : 0 < 1 + ‖x‖ ^ 2 := by positivity
  have hrho : x ⟨0, by omega⟩ ^ 2 + x ⟨1, by omega⟩ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [← rhoSq_of_two_le hd2]; exact rhoSq_le_norm_sq hd2 x
  have hT_le_one : 4 * (x ⟨0, by omega⟩ ^ 2 + x ⟨1, by omega⟩ ^ 2) / (1 + ‖x‖ ^ 2) ^ 2 ≤ 1 := by
    rw [div_le_one (pow_pos hs 2)]
    have hsq : 4 * ‖x‖ ^ 2 ≤ (1 + ‖x‖ ^ 2) ^ 2 := by nlinarith [sq_nonneg (1 - ‖x‖ ^ 2)]
    linarith
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hs.le _)]
  calc
    (1 + ‖x‖ ^ 2) ^ (-(d : ℝ)) *
        |h (4 * (x ⟨0, by omega⟩ ^ 2 + x ⟨1, by omega⟩ ^ 2) / (1 + ‖x‖ ^ 2) ^ 2)|
      ≤ (1 + ‖x‖ ^ 2) ^ (-(d : ℝ)) * C :=
        mul_le_mul_of_nonneg_left (hC _ ⟨by positivity, hT_le_one⟩) (Real.rpow_nonneg hs.le _)
    _ = C * (1 + ‖x‖ ^ 2) ^ (-(d : ℝ)) := mul_comm _ _

/-- Universal Euclidean stereographic slicing formula (`d ≥ 3`):
`∫ s^{-d} h(4 ρ^2 / s^2) dx = ((d - 1) / 2) 2^{-d} |S^d| ∫_0^1 h(t) (1 - t)^{(d-3)/2} dt`. -/
theorem integral_stereographic_slice_d {d : ℕ} (hd : 3 ≤ d) {h : ℝ → ℝ}
    (hm : Measurable h) (hb : ∃ C, ∀ t ∈ Icc (0 : ℝ) 1, |h t| ≤ C) :
    ∫ x : EuclideanSpace ℝ (Fin d),
        (1 + ‖x‖ ^ 2) ^ (-(d : ℝ)) *
          h (4 * (x ⟨0, by omega⟩ ^ 2 + x ⟨1, by omega⟩ ^ 2) / (1 + ‖x‖ ^ 2) ^ 2) =
      (((d : ℝ) - 1) / 2) * (2 : ℝ) ^ (-(d : ℝ)) * TauCeti.roundSphereVolume d *
        ∫ t in Ioo (0 : ℝ) 1, h t * (1 - t) ^ (((d : ℝ) - 3) / 2) := by
  have hd2 : 2 ≤ d := by omega
  let k := d - 2
  have hk : 1 ≤ k := by omega
  have hk_sub : k - 1 = d - 3 := by omega
  have hint_x := integrable_stereographic_slice_d hd hm hb
  rcases hb with ⟨C, hC⟩
  let F : ℝ → ℝ → ℝ := fun ρ w ↦
    (1 + ρ ^ 2 + w ^ 2) ^ (-(d : ℝ)) * h (4 * ρ ^ 2 / (1 + ρ ^ 2 + w ^ 2) ^ 2)
  let e : EuclideanSpace ℝ (Fin d) ≃ᵐ
      EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin k) :=
    (split2Equiv d hd2).toMeasurableEquiv.trans
      (MeasurableEquiv.toLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin k))).symm
  have he : MeasurePreserving e volume volume :=
    (WithLp.volume_preserving_symm_measurableEquiv_toLp_prod _ _).comp
      (split2Equiv d hd2).measurePreserving
  have hF_norm : ∀ x : EuclideanSpace ℝ (Fin d),
      (1 + ‖x‖ ^ 2) ^ (-(d : ℝ)) *
        h (4 * (x ⟨0, by omega⟩ ^ 2 + x ⟨1, by omega⟩ ^ 2) / (1 + ‖x‖ ^ 2) ^ 2) =
      F ‖(e x).1‖ ‖(e x).2‖ := fun x ↦ by
    have he1 : (e x).1 = WithLp.toLp 2 (fun i : Fin 2 ↦ x ⟨i.1, by omega⟩) := rfl
    have h1 : ‖(e x).1‖ ^ 2 = x ⟨0, by omega⟩ ^ 2 + x ⟨1, by omega⟩ ^ 2 := by
      rw [he1, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    have h2 : ‖x‖ ^ 2 = ‖(e x).1‖ ^ 2 + ‖(e x).2‖ ^ 2 := by
      have hnm := (split2Equiv d hd2).norm_map x
      have hp := WithLp.prod_norm_sq_eq_of_L2 (split2Equiv d hd2 x)
      change ‖split2Equiv d hd2 x‖ ^ 2 = ‖(e x).1‖ ^ 2 + ‖(e x).2‖ ^ 2 at hp
      linarith [sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mpr hnm]
    simp [F, h1, h2, add_assoc]
  simp_rw [hF_norm] at hint_x ⊢
  have hint_prod : Integrable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin k) ↦
      F ‖p.1‖ ‖p.2‖) volume :=
    (he.integrable_comp_emb e.measurableEmbedding).mp hint_x
  rw [Measure.volume_eq_prod] at hint_prod
  rw [he.integral_comp' (fun p ↦ F ‖p.1‖ ‖p.2‖), Measure.volume_eq_prod,
    MeasureTheory.integral_prod (μ := volume) (ν := volume) _ hint_prod]
  have hr2 : ∀ p₁ : EuclideanSpace ℝ (Fin 2),
      ∫ p₂ : EuclideanSpace ℝ (Fin k), F ‖p₁‖ ‖p₂‖ =
        TauCeti.roundSphereVolume (d - 3) *
          ∫ w in Ioi (0 : ℝ), F ‖p₁‖ w * w ^ (d - 3) := fun p₁ ↦ by
    rw [TauCeti.integral_norm_comp hk (fun w ↦ F ‖p₁‖ w), hk_sub]
  have houter : ∫ p₁ : EuclideanSpace ℝ (Fin 2),
      ∫ w in Ioi (0 : ℝ), F ‖p₁‖ w * w ^ (d - 3) =
      TauCeti.roundSphereVolume 1 *
        ∫ ρ in Ioi (0 : ℝ), (∫ w in Ioi (0 : ℝ), F ρ w * w ^ (d - 3)) * ρ := by
    have h := TauCeti.integral_norm_comp (by omega : 1 ≤ 2)
      (fun ρ : ℝ ↦ ∫ w in Ioi (0 : ℝ), F ρ w * w ^ (d - 3))
    simpa [Nat.sub_self] using h
  simp_rw [hr2, integral_const_mul, houter]
  let G : ℝ × ℝ → ℝ := fun q ↦ F q.1 q.2 * q.2 ^ (d - 3) * q.1
  let S : Set (ℝ × ℝ) := Ioo (0 : ℝ) 1 ×ˢ Ioo (-(π / 2)) (π / 2)
  have hS : MeasurableSet S := measurableSet_Ioo.prod measurableSet_Ioo
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_sub1_half : 0 < ((d : ℝ) - 1) / 2 := by linarith
  have hint_t : IntegrableOn (fun t : ℝ ↦ h t * (1 - t) ^ (((d : ℝ) - 3) / 2))
      (Ioo (0 : ℝ) 1) volume := by
    have hdom_t : IntegrableOn (fun t : ℝ ↦ C * (1 - t) ^ (((d : ℝ) - 3) / 2))
        (Ioo (0 : ℝ) 1) volume := by
      have h0 := (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff (a := (1 : ℝ))
        (b := ((d : ℝ) - 1) / 2)).2 ⟨one_pos, hd_sub1_half⟩
      refine IntegrableOn.congr_fun (h0.const_mul C) (fun t _ ↦ ?_) measurableSet_Ioo
      simp only [sub_self, Real.rpow_zero, one_mul]; congr 2; ring
    have hrpow_cont : Continuous (fun t : ℝ ↦ (1 - t) ^ (((d : ℝ) - 3) / 2)) :=
      (continuous_const.sub continuous_id).rpow_const fun _ ↦ Or.inr (by linarith)
    refine hdom_t.mono' ((hm.mul hrpow_cont.measurable).aestronglyMeasurable) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ ?_
    have ht1 : 0 ≤ 1 - t := by linarith [ht.2]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg ht1 _)]
    exact mul_le_mul_of_nonneg_right (hC t ⟨ht.1.le, ht.2.le⟩) (Real.rpow_nonneg ht1 _)
  have hint_S : IntegrableOn (fun p : ℝ × ℝ ↦
      ((2 : ℝ) ^ (-((d : ℝ) + 1)) * (h p.1 * (1 - p.1) ^ (((d : ℝ) - 3) / 2))) *
        Real.cos p.2 ^ ((d : ℝ) - 3)) S volume := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact (hint_t.const_mul _).mul_prod (integral_cos_rpow_Ioo hd).1
  have hcongr_S : EqOn (fun p ↦ |(stereoPsiDeriv p.1 p.2).det| • G (stereoPsi p))
      (fun p ↦ ((2 : ℝ) ^ (-((d : ℝ) + 1)) * (h p.1 * (1 - p.1) ^ (((d : ℝ) - 3) / 2))) *
        Real.cos p.2 ^ ((d : ℝ) - 3)) S := by
    rintro ⟨t, φ⟩ ⟨ht, hφ⟩
    dsimp only
    let a := Real.sqrt (1 - t)
    let D := 1 + a * Real.sin φ
    have hD : 0 < D := stereoD_pos ht
    have hcos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo hφ
    have hst_pos : 0 < Real.sqrt t := Real.sqrt_pos.2 ht.1
    have h1mt_pos : 0 < 1 - t := by linarith [ht.2]
    have ha_pos : 0 < a := Real.sqrt_pos.2 h1mt_pos
    have ha2 : a ^ 2 = 1 - t := Real.sq_sqrt h1mt_pos.le
    have hst2 : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.1.le
    have hs_eq : 1 + (Real.sqrt t / D) ^ 2 + (a * Real.cos φ / D) ^ 2 = 2 / D := by
      have hsum : D ^ 2 + Real.sqrt t ^ 2 + (a * Real.cos φ) ^ 2 = 2 * D := by
        calc
          D ^ 2 + Real.sqrt t ^ 2 + (a * Real.cos φ) ^ 2
            = 1 + 2 * a * Real.sin φ + a ^ 2 * (Real.sin φ ^ 2 + Real.cos φ ^ 2) + t := by
              dsimp [D]; rw [hst2]; ring
          _ = 1 + 2 * a * Real.sin φ + (1 - t) * 1 + t := by
              rw [Real.sin_sq_add_cos_sq, ha2]
          _ = 2 * D := by dsimp [D]; ring
      field_simp [hD.ne']; linarith
    have harg : 4 * (Real.sqrt t / D) ^ 2 / (2 / D) ^ 2 = t := by
      field_simp [hD.ne']; rw [hst2]; ring
    have hd_sub3 : ((d - 3 : ℕ) : ℝ) = (d : ℝ) - 3 := by rw [Nat.cast_sub hd]; norm_num
    have hpow_w : (a * Real.cos φ / D) ^ (d - 3) =
        (1 - t) ^ (((d : ℝ) - 3) / 2) * Real.cos φ ^ ((d : ℝ) - 3) *
          D ^ (-((d : ℝ) - 3)) := by
      rw [← Real.rpow_natCast (a * Real.cos φ / D) (d - 3), hd_sub3,
        Real.div_rpow (by positivity) hD.le, Real.mul_rpow ha_pos.le hcos.le,
        div_eq_mul_inv, ← Real.rpow_neg hD.le]
      have ha_pow : a ^ ((d : ℝ) - 3) = (1 - t) ^ (((d : ℝ) - 3) / 2) := by
        dsimp [a]; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul h1mt_pos.le]; congr 1; ring
      rw [ha_pow]
    have hpow_2D : (2 / D) ^ (-(d : ℝ)) = (2 : ℝ) ^ (-(d : ℝ)) * D ^ (d : ℝ) := by
      rw [Real.div_rpow zero_le_two hD.le, div_eq_mul_inv, ← Real.rpow_neg hD.le, neg_neg]
    have hD_pow : D ^ (d : ℝ) * D ^ (-((d : ℝ) - 3)) * D⁻¹ * (D ^ 2)⁻¹ = 1 := by
      rw [← Real.rpow_neg_one D, ← Real.rpow_natCast D 2, ← Real.rpow_neg hD.le,
        ← Real.rpow_add hD, ← Real.rpow_add hD, ← Real.rpow_add hD]
      convert Real.rpow_zero D using 2
      push_cast; ring
    have h2_pow : (2 : ℝ)⁻¹ * (2 : ℝ) ^ (-(d : ℝ)) = (2 : ℝ) ^ (-((d : ℝ) + 1)) := by
      rw [← Real.rpow_neg_one 2, ← Real.rpow_add two_pos]; congr 1; ring
    rw [abs_det_stereoPsiDeriv ht hφ, smul_eq_mul]
    change (1 / (2 * Real.sqrt t * D ^ 2)) *
        (F (Real.sqrt t / D) (a * Real.cos φ / D) * (a * Real.cos φ / D) ^ (d - 3) *
          (Real.sqrt t / D)) = _
    dsimp only [F]
    rw [hs_eq, harg, hpow_2D, hpow_w]
    calc
      1 / (2 * Real.sqrt t * D ^ 2) *
          ((2 : ℝ) ^ (-(d : ℝ)) * D ^ (d : ℝ) * h t *
            ((1 - t) ^ (((d : ℝ) - 3) / 2) * Real.cos φ ^ ((d : ℝ) - 3) *
              D ^ (-((d : ℝ) - 3))) * (Real.sqrt t / D))
        = ((2 : ℝ)⁻¹ * (2 : ℝ) ^ (-(d : ℝ))) *
            (h t * (1 - t) ^ (((d : ℝ) - 3) / 2)) * Real.cos φ ^ ((d : ℝ) - 3) *
            (Real.sqrt t * (Real.sqrt t)⁻¹) *
            (D ^ (d : ℝ) * D ^ (-((d : ℝ) - 3)) * D⁻¹ * (D ^ 2)⁻¹) := by ring
      _ = _ := by rw [h2_pow, mul_inv_cancel₀ hst_pos.ne', hD_pow, mul_one, mul_one]
  have hderiv_S : ∀ p ∈ S, HasFDerivWithinAt stereoPsi (stereoPsiDeriv p.1 p.2) S p :=
    fun p hp ↦ (hasFDerivAt_stereoPsi hp).hasFDerivWithinAt
  have : (volume : Measure (ℝ × ℝ)).IsAddLeftInvariant := ⟨fun x ↦ by
    rw [Measure.volume_eq_prod,
      show (x + · : ℝ × ℝ → ℝ × ℝ) = Prod.map (x.1 + ·) (x.2 + ·) from rfl,
      ← Measure.map_prod_map volume volume (measurable_const_add x.1) (measurable_const_add x.2),
      map_add_left_eq_self volume x.1, map_add_left_eq_self volume x.2]⟩
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := ⟨⟩
  have hint_G : IntegrableOn G (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) volume := by
    rw [← stereoPsi_image]
    exact (MeasureTheory.integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
      hS hderiv_S stereoPsi_injOn G).mpr (hint_S.congr_fun hcongr_S.symm hS)
  have hI_G : ∫ ρ in Ioi (0 : ℝ), (∫ w in Ioi (0 : ℝ), F ρ w * w ^ (d - 3)) * ρ =
      ∫ p in S, ((2 : ℝ) ^ (-((d : ℝ) + 1)) * (h p.1 * (1 - p.1) ^ (((d : ℝ) - 3) / 2))) *
        Real.cos p.2 ^ ((d : ℝ) - 3) := by
    simp_rw [← integral_mul_const]
    have hset : ∫ ρ in Ioi (0 : ℝ), ∫ w in Ioi (0 : ℝ), G (ρ, w) =
        ∫ q in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), G q := by
      rw [Measure.volume_eq_prod] at hint_G ⊢
      exact (MeasureTheory.setIntegral_prod (μ := volume) (ν := volume) G hint_G).symm
    rw [hset, ← stereoPsi_image, MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
      volume hS hderiv_S stereoPsi_injOn G]
    exact setIntegral_congr_fun hS hcongr_S
  rw [hI_G]
  have hprod_mul : ∫ p in S, ((2 : ℝ) ^ (-((d : ℝ) + 1)) *
        (h p.1 * (1 - p.1) ^ (((d : ℝ) - 3) / 2))) * Real.cos p.2 ^ ((d : ℝ) - 3) =
      ((2 : ℝ) ^ (-((d : ℝ) + 1)) *
        ∫ t in Ioo (0 : ℝ) 1, h t * (1 - t) ^ (((d : ℝ) - 3) / 2)) *
        ProbabilityTheory.beta (1 / 2) (((d : ℝ) - 2) / 2) := by
    dsimp only [S]
    rw [Measure.volume_eq_prod, MeasureTheory.setIntegral_prod_mul
        (fun t : ℝ ↦ (2 : ℝ) ^ (-((d : ℝ) + 1)) * (h t * (1 - t) ^ (((d : ℝ) - 3) / 2)))
        (fun φ : ℝ ↦ Real.cos φ ^ ((d : ℝ) - 3)),
      integral_const_mul, (integral_cos_rpow_Ioo hd).2]
  have hS1 : TauCeti.roundSphereVolume 1 = 2 * π := by
    rw [TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma]; norm_num
  have hSk : TauCeti.roundSphereVolume (d - 3) * (2 * π) *
      ProbabilityTheory.beta (1 / 2) (((d : ℝ) - 2) / 2) =
      ((d : ℝ) - 1) * TauCeti.roundSphereVolume d := by
    have hd3' : ((d - 3 : ℕ) : ℝ) = (d : ℝ) - 3 := by rw [Nat.cast_sub hd]; norm_num
    have hdm2 : (0 : ℝ) < ((d : ℝ) - 2) / 2 := by linarith
    have hG_add : Real.Gamma (((d : ℝ) + 1) / 2) =
        (((d : ℝ) - 1) / 2) * Real.Gamma (((d : ℝ) - 1) / 2) := by
      rw [show ((d : ℝ) + 1) / 2 = (((d : ℝ) - 1) / 2) + 1 by ring,
        Real.Gamma_add_one hd_sub1_half.ne']
    have hG_m2 : Real.Gamma (((d : ℝ) - 2) / 2) ≠ 0 := (Real.Gamma_pos_of_pos hdm2).ne'
    have hG_m1 : Real.Gamma (((d : ℝ) - 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos hd_sub1_half).ne'
    have hG_p1 : Real.Gamma (((d : ℝ) + 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hpi : π ^ (((d : ℝ) - 2) / 2) * π * √π = π ^ (((d : ℝ) + 1) / 2) := by
      rw [Real.sqrt_eq_rpow]
      conv_lhs => lhs; rhs; rw [← Real.rpow_one π]
      rw [← Real.rpow_add Real.pi_pos, ← Real.rpow_add Real.pi_pos]; congr 1; ring
    rw [TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma,
      TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma, ProbabilityTheory.beta,
      Real.Gamma_one_half_eq, hd3', show ((d : ℝ) - 3 + 1) / 2 = ((d : ℝ) - 2) / 2 by ring,
      show 1 / 2 + ((d : ℝ) - 2) / 2 = ((d : ℝ) - 1) / 2 by ring]
    calc
      2 * π ^ (((d : ℝ) - 2) / 2) / Real.Gamma (((d : ℝ) - 2) / 2) * (2 * π) *
          (√π * Real.Gamma (((d : ℝ) - 2) / 2) / Real.Gamma (((d : ℝ) - 1) / 2))
        = 4 * (π ^ (((d : ℝ) - 2) / 2) * π * √π) *
            (Real.Gamma (((d : ℝ) - 2) / 2) / Real.Gamma (((d : ℝ) - 2) / 2)) /
            Real.Gamma (((d : ℝ) - 1) / 2) := by ring
      _ = 4 * π ^ (((d : ℝ) + 1) / 2) / Real.Gamma (((d : ℝ) - 1) / 2) := by
          rw [hpi, div_self hG_m2, mul_one]
      _ = ((d : ℝ) - 1) * (2 * π ^ (((d : ℝ) + 1) / 2) / Real.Gamma (((d : ℝ) + 1) / 2)) := by
          rw [hG_add]; field_simp [show (d : ℝ) - 1 ≠ 0 by linarith]; ring
  have h2d : (2 : ℝ) ^ (-((d : ℝ) + 1)) = (2 : ℝ)⁻¹ * (2 : ℝ) ^ (-(d : ℝ)) := by
    rw [← Real.rpow_neg_one 2, ← Real.rpow_add two_pos]; congr 1; ring
  rw [hprod_mul, hS1, h2d]
  calc
    TauCeti.roundSphereVolume (d - 3) *
        (2 * π * ((2 : ℝ)⁻¹ * (2 : ℝ) ^ (-(d : ℝ)) *
          (∫ t in Ioo (0 : ℝ) 1, h t * (1 - t) ^ (((d : ℝ) - 3) / 2)) *
          ProbabilityTheory.beta (1 / 2) (((d : ℝ) - 2) / 2)))
      = (TauCeti.roundSphereVolume (d - 3) * (2 * π) *
          ProbabilityTheory.beta (1 / 2) (((d : ℝ) - 2) / 2)) *
          ((2 : ℝ)⁻¹ * (2 : ℝ) ^ (-(d : ℝ))) *
          ∫ t in Ioo (0 : ℝ) 1, h t * (1 - t) ^ (((d : ℝ) - 3) / 2) := by ring
    _ = _ := by rw [hSk]; ring

end StereographicSlicing

end Papers.arxiv_2610_15787
