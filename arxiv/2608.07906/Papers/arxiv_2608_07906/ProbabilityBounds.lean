module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Korsky, "Long Lattice Paths with No
   Three Collinear Vertices", arXiv:2608.07906, https://arxiv.org/abs/2608.07906. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Int.GCD
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Moments.SubGaussian

/-!
# Point-Probability Bounds for Random Sums

This module formalizes Section 3 of Samuel Korsky's
"Long Lattice Paths with No Three Collinear Vertices" (`arXiv:2608.07906`) in Lean with standard
axioms.

## Main declarations

* `Papers.arxiv_2608_07906.uniformSymmFinset`: the symmetric integer interval `{-h, ..., h}`.
* `Papers.arxiv_2608_07906.uniformSymmMeasure`: the discrete uniform probability measure on
  `{-h, ..., h}` built via `MeasureTheory.Measure.uniformOfFinset`.
* `Papers.arxiv_2608_07906.localGaussian_bound_pi` and
  `Papers.arxiv_2608_07906.localGaussian_bound`: local Gaussian point-probability upper bound
  for sums of independent uniform variables on `{-h, ..., h}`.
* `Papers.arxiv_2608_07906.weightedUniformSums_bound`: point-probability upper bound for a
  weighted difference `b S_q - a T_r` of two independent sums of uniform variables on
  `{-h, ..., h}`.

## Source correspondence

* `\label{lem:local-gaussian}` (`Lattice.tex`, lines 208–338):
  `Papers.arxiv_2608_07906.localGaussian_bound_pi` and
  `Papers.arxiv_2608_07906.localGaussian_bound`.
* `\label{lem:weighted-uniform-sums}` (`Lattice.tex`, lines 342–401):
  `Papers.arxiv_2608_07906.weightedUniformSums_bound`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2608_07906

/-! ### 1. Symmetric discrete uniform distribution on `{-h, ..., h}` -/

section UniformSymm

/-- The symmetric integer interval `{-h, ..., h}`. -/
def uniformSymmFinset (h : ℕ) : Finset ℤ := Finset.Icc (-(h : ℤ)) (h : ℤ)

/-- Definitional expansion of `uniformSymmFinset`. -/
theorem uniformSymmFinset_def (h : ℕ) :
    uniformSymmFinset h = Finset.Icc (-(h : ℤ)) (h : ℤ) := rfl

@[simp, grind =]
theorem mem_uniformSymmFinset {h : ℕ} {x : ℤ} :
    x ∈ uniformSymmFinset h ↔ -(h : ℤ) ≤ x ∧ x ≤ (h : ℤ) := by
  simp [uniformSymmFinset]

/-- Zero belongs to `{-h, ..., h}` for every `h : ℕ`. -/
theorem zero_mem_uniformSymmFinset (h : ℕ) : (0 : ℤ) ∈ uniformSymmFinset h := by
  simp

/-- The finite interval `{-h, ..., h}` is always nonempty. -/
theorem nonempty_uniformSymmFinset (h : ℕ) : (uniformSymmFinset h).Nonempty :=
  ⟨0, zero_mem_uniformSymmFinset h⟩

@[simp]
theorem card_uniformSymmFinset (h : ℕ) : (uniformSymmFinset h).card = 2 * h + 1 := by
  rw [uniformSymmFinset, Int.card_Icc]
  omega

/-- The discrete uniform probability measure on `{-h, ..., h}`. -/
def uniformSymmMeasure (h : ℕ) : Measure ℤ :=
  Measure.uniformOfFinset (uniformSymmFinset h)

/-- Definitional expansion of `uniformSymmMeasure`. -/
theorem uniformSymmMeasure_def (h : ℕ) :
    uniformSymmMeasure h = Measure.uniformOfFinset (uniformSymmFinset h) := rfl

/-- The discrete uniform measure on `{-h, ..., h}` is a probability measure. -/
instance instIsProbabilityMeasure_uniformSymmMeasure (h : ℕ) :
    IsProbabilityMeasure (uniformSymmMeasure h) := by
  refine ⟨?_⟩
  rw [uniformSymmMeasure, Measure.uniformOfFinset_apply]
  simp only [Set.mem_univ, Finset.filter_true]
  rw [ENNReal.div_self]
  · exact Nat.cast_ne_zero.mpr (by rw [card_uniformSymmFinset]; omega)
  · exact ENNReal.natCast_ne_top _

@[simp]
theorem uniformSymmMeasure_real_singleton (h : ℕ) (x : ℤ) :
    (uniformSymmMeasure h).real {x} =
      if x ∈ uniformSymmFinset h then ((2 * (h : ℝ) + 1)⁻¹) else 0 := by
  rw [measureReal_def, uniformSymmMeasure, Measure.uniformOfFinset_apply_singleton]
  split_ifs with hx
  · rw [card_uniformSymmFinset, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    push_cast; rfl
  · simp

private lemma uniformSymmMeasure_ae_mem (h : ℕ) :
    ∀ᵐ x ∂(uniformSymmMeasure h), x ∈ uniformSymmFinset h := by
  rw [ae_iff, uniformSymmMeasure, Measure.uniformOfFinset_apply]
  simp

private lemma integral_cast_uniformSymmMeasure (h : ℕ) :
    ∫ x : ℤ, (x : ℝ) ∂(uniformSymmMeasure h) = 0 := by
  rw [uniformSymmMeasure, Measure.uniformOfFinset, integral_finsetSum_measure]
  · have hsum : ∑ x ∈ uniformSymmFinset h, (x : ℝ) = 0 := by
      refine Finset.sum_involution (fun x _ ↦ -x) (fun _ _ ↦ by simp) ?_ ?_ (fun _ _ ↦ by simp)
      · intro x _ hx0; simp at hx0; omega
      · intro x hx; rw [mem_uniformSymmFinset] at hx ⊢; omega
    have hsmul :
        (∑ x ∈ uniformSymmFinset h,
            ∫ y, (y : ℝ) ∂(((uniformSymmFinset h).card : ℝ≥0∞)⁻¹ • Measure.dirac x)) =
          ((uniformSymmFinset h).card : ℝ)⁻¹ * ∑ x ∈ uniformSymmFinset h, (x : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [integral_smul_measure, integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        smul_eq_mul]
    rw [hsmul, hsum, mul_zero]
  · intro x _; exact (integrable_dirac (by simp)).smul_measure (by simp)

end UniformSymm

/-! ### 2. Symmetry, unimodality, and Fourier bounds on the canonical product space -/

section LocalGaussian

/-- Canonical product probability measure for `q` i.i.d. uniform variables on `{-h, ..., h}`. -/
private abbrev piUniformMeasure (h q : ℕ) : Measure (Fin q → ℤ) :=
  Measure.pi fun _ : Fin q ↦ uniformSymmMeasure h

/-- Point mass `P(∑ j, U_j = x)` on the canonical product space. -/
private def sumProb (h q : ℕ) (x : ℤ) : ℝ :=
  (piUniformMeasure h q).real {f : Fin q → ℤ | ∑ j, f j = x}

private lemma sumProb_nonneg (h q : ℕ) (x : ℤ) : 0 ≤ sumProb h q x := measureReal_nonneg

private lemma sumProb_zero (h : ℕ) (x : ℤ) : sumProb h 0 x = if x = 0 then 1 else 0 := by
  rw [sumProb]
  have hset : {f : Fin 0 → ℤ | ∑ j, f j = x} = if x = 0 then Set.univ else ∅ := by
    ext f; simp [eq_comm]
  rw [hset]; split_ifs with hx <;> simp

private lemma sumProb_succ (h q : ℕ) (x : ℤ) :
    sumProb h (q + 1) x =
      ((2 * (h : ℝ) + 1)⁻¹) * ∑ u ∈ uniformSymmFinset h, sumProb h q (x - u) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (q + 1) ↦ ℤ) 0
  have hmp : MeasurePreserving e (piUniformMeasure h (q + 1))
      ((uniformSymmMeasure h).prod (piUniformMeasure h q)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (q + 1) ↦ uniformSymmMeasure h) 0
  let S : Set (ℤ × (Fin q → ℤ)) := {p | p.1 + ∑ j, p.2 j = x}
  have hS : MeasurableSet S := (measurableSet_singleton x).preimage (by fun_prop)
  have hpre : {f : Fin (q + 1) → ℤ | ∑ j, f j = x} = e ⁻¹' S := by
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, S, e, MeasurableEquiv.piFinSuccAbove_apply]
    rw [Fin.sum_univ_succ]; rfl
  have hmeas_eq : (piUniformMeasure h (q + 1)) {f : Fin (q + 1) → ℤ | ∑ j, f j = x} =
      ((uniformSymmMeasure h).prod (piUniformMeasure h q)) S := by
    rw [hpre, ← hmp.map_eq, Measure.map_apply e.measurable hS]
  have hprod : ((uniformSymmMeasure h).prod (piUniformMeasure h q)) S =
      ∑ u ∈ uniformSymmFinset h,
        (((uniformSymmFinset h).card : ℝ≥0∞)⁻¹) *
          (piUniformMeasure h q) {g : Fin q → ℤ | ∑ j, g j = x - u} := by
    rw [Measure.prod_apply hS, uniformSymmMeasure, Measure.uniformOfFinset,
      lintegral_finsetSum_measure]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [lintegral_smul_measure, lintegral_dirac' _ measurable_from_top]
    congr 2; ext g; simp only [Set.mem_preimage, Set.mem_ofPred_eq, S]
    rw [add_comm, eq_sub_iff_add_eq]
  have hreal : sumProb h (q + 1) x =
      (∑ u ∈ uniformSymmFinset h,
        (((uniformSymmFinset h).card : ℝ≥0∞)⁻¹) *
          (piUniformMeasure h q) {g : Fin q → ℤ | ∑ j, g j = x - u}).toReal := by
    rw [sumProb, measureReal_def, hmeas_eq, hprod]
  rw [hreal, ENNReal.toReal_sum (fun _ _ ↦ ENNReal.mul_ne_top (by simp) (measure_ne_top _ _)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, card_uniformSymmFinset, ENNReal.toReal_natCast]
  push_cast
  rfl

private lemma sumProb_one_le (h : ℕ) (x : ℤ) : sumProb h 1 x ≤ ((2 * (h : ℝ) + 1)⁻¹) := by
  rw [sumProb_succ]; simp only [sumProb_zero]
  have hsum : (∑ u ∈ uniformSymmFinset h, if x - u = 0 then (1 : ℝ) else 0) ≤ 1 := by
    have hcongr : (∑ u ∈ uniformSymmFinset h, if x - u = 0 then (1 : ℝ) else 0) =
        ∑ u ∈ uniformSymmFinset h, if u = x then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun u _ ↦ by simp [sub_eq_zero, eq_comm]
    rw [hcongr, Finset.sum_ite_eq']; split_ifs <;> norm_num
  simpa using mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ (2 * (h : ℝ) + 1)⁻¹)

private lemma sumProb_neg (h q : ℕ) (x : ℤ) : sumProb h q (-x) = sumProb h q x := by
  induction q generalizing x with
  | zero => simp [sumProb_zero]
  | succ q ih =>
    rw [sumProb_succ, sumProb_succ]
    congr 1
    refine Finset.sum_bij (fun u _ ↦ -u)
      (fun u hu ↦ by rw [mem_uniformSymmFinset] at hu ⊢; omega)
      (fun u₁ _ u₂ _ hu ↦ by omega)
      (fun v hv ↦ ⟨-v, by rw [mem_uniformSymmFinset] at hv ⊢; omega, by simp⟩)
      (fun u _ ↦ by rw [show -x - u = -(x - -u) by ring, ih])

private lemma sumProb_abs (h q : ℕ) (x : ℤ) : sumProb h q |x| = sumProb h q x := by
  rcases abs_choice x with hpos | hneg
  · rw [hpos]
  · rw [hneg, sumProb_neg]

private lemma sumProb_antitone_nonneg_aux (h q : ℕ) :
    ∀ {x : ℤ}, 0 ≤ x → sumProb h q (x + 1) ≤ sumProb h q x := by
  induction q with
  | zero =>
    intro x hx; simp only [sumProb_zero, show x + 1 ≠ 0 by omega, ↓reduceIte]
    split_ifs <;> norm_num
  | succ q ih =>
    have ih_le : ∀ {a b : ℤ}, 0 ≤ a → a ≤ b → sumProb h q b ≤ sumProb h q a := by
      intro a b ha hab
      obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hab)
      have hb : b = a + k := by omega
      rw [hb]; clear hab hk hb
      induction k with
      | zero => simp
      | succ k ihk =>
        calc sumProb h q (a + ↑(k + 1)) = sumProb h q ((a + k) + 1) := by push_cast; ring_nf
          _ ≤ sumProb h q (a + k) := ih (by omega)
          _ ≤ sumProb h q a := ihk
    intro x hx
    rw [sumProb_succ, sumProb_succ]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hs1 : uniformSymmFinset h = insert (h : ℤ) (Finset.Icc (-(h : ℤ)) ((h : ℤ) - 1)) := by
      ext u; simp only [mem_uniformSymmFinset, Finset.mem_insert, Finset.mem_Icc]; omega
    have hs2 : uniformSymmFinset h = insert (-(h : ℤ)) (Finset.Icc (-(h : ℤ) + 1) (h : ℤ)) := by
      ext u; simp only [mem_uniformSymmFinset, Finset.mem_insert, Finset.mem_Icc]; omega
    conv_lhs => rw [hs2, Finset.sum_insert (by simp)]
    conv_rhs => rw [hs1, Finset.sum_insert (by simp)]
    have htail : ∑ u ∈ Finset.Icc (-(h : ℤ) + 1) (h : ℤ), sumProb h q (x + 1 - u) =
        ∑ u ∈ Finset.Icc (-(h : ℤ)) ((h : ℤ) - 1), sumProb h q (x - u) := by
      refine Finset.sum_bij (fun u _ ↦ u - 1)
        (fun u hu ↦ by rw [Finset.mem_Icc] at hu ⊢; omega)
        (fun u₁ _ u₂ _ hu ↦ by omega)
        (fun v hv ↦ ⟨v + 1, by rw [Finset.mem_Icc] at hv ⊢; omega, by ring⟩)
        (fun u _ ↦ by congr 1; ring)
    rw [htail]
    have hcomp : sumProb h q (x + 1 - -(h : ℤ)) ≤ sumProb h q (x - (h : ℤ)) := by
      rw [← sumProb_abs h q (x - (h : ℤ))]
      exact ih_le (abs_nonneg _) (abs_le.mpr ⟨by omega, by omega⟩)
    linarith

private lemma sumProb_antitone_nonneg (h q : ℕ) {x y : ℤ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    sumProb h q y ≤ sumProb h q x := by
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hxy)
  have hy : y = x + k := by omega
  rw [hy]; clear hxy hk hy
  induction k with
  | zero => simp
  | succ k ih =>
    calc sumProb h q (x + ↑(k + 1)) = sumProb h q ((x + k) + 1) := by push_cast; ring_nf
      _ ≤ sumProb h q (x + k) := sumProb_antitone_nonneg_aux h q (by omega)
      _ ≤ sumProb h q x := ih

private noncomputable def uniformCharFun (h : ℕ) (θ : ℝ) : ℂ :=
  charFun ((uniformSymmMeasure h).map (Int.cast : ℤ → ℝ)) θ

private lemma uniformCharFun_eq_sum (h : ℕ) (θ : ℝ) :
    uniformCharFun h θ =
      ((2 * (h : ℝ) + 1 : ℂ)⁻¹) *
        ∑ u ∈ uniformSymmFinset h, Complex.exp (θ * (u : ℂ) * Complex.I) := by
  rw [uniformCharFun, charFun_apply_real, integral_map measurable_from_top.aemeasurable
    (by fun_prop)]
  rw [uniformSymmMeasure, Measure.uniformOfFinset, integral_finsetSum_measure]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_inv, card_uniformSymmFinset,
      Complex.real_smul, ENNReal.toReal_natCast]
    push_cast; ring
  · intro u _; exact (integrable_dirac (by simp)).smul_measure (by simp)

private lemma uniformCharFun_eq_ofReal_cos (h : ℕ) (θ : ℝ) :
    uniformCharFun h θ =
      (((1 + 2 * ∑ u ∈ Finset.Icc 1 h, Real.cos ((u : ℝ) * θ)) /
        (2 * (h : ℝ) + 1) : ℝ) : ℂ) := by
  rw [uniformCharFun_eq_sum]
  have hsum : ∑ u ∈ uniformSymmFinset h, Complex.exp (θ * (u : ℂ) * Complex.I) =
      ((1 + 2 * ∑ u ∈ Finset.Icc 1 h, Real.cos ((u : ℝ) * θ) : ℝ) : ℂ) := by
    have hsplit : uniformSymmFinset h =
        insert 0 (Finset.image (fun u : ℕ ↦ (u : ℤ)) (Finset.Icc 1 h) ∪
          Finset.image (fun u : ℕ ↦ -(u : ℤ)) (Finset.Icc 1 h)) := by
      ext u
      simp only [mem_uniformSymmFinset, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
        Finset.mem_Icc]
      constructor
      · intro ⟨hlo, hhi⟩
        rcases lt_trichotomy u 0 with hlt | rfl | hgt
        · exact Or.inr (Or.inr ⟨u.natAbs, ⟨by omega, by omega⟩, by omega⟩)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨u.natAbs, ⟨by omega, by omega⟩, by omega⟩)
      · rintro (rfl | ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) <;> omega
    have hdisj : Disjoint
        (Finset.image (fun u : ℕ ↦ (u : ℤ)) (Finset.Icc 1 h))
        (Finset.image (fun u : ℕ ↦ -(u : ℤ)) (Finset.Icc 1 h)) := by
      rw [Finset.disjoint_left]; intro a ha1 ha2
      simp only [Finset.mem_image, Finset.mem_Icc] at ha1 ha2
      obtain ⟨k₁, _, rfl⟩ := ha1; obtain ⟨k₂, _, hk2⟩ := ha2; omega
    have h0_not : (0 : ℤ) ∉
        Finset.image (fun u : ℕ ↦ (u : ℤ)) (Finset.Icc 1 h) ∪
          Finset.image (fun u : ℕ ↦ -(u : ℤ)) (Finset.Icc 1 h) := by
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc]
      rintro (⟨k, hk, hk0⟩ | ⟨k, hk, hk0⟩) <;> omega
    rw [hsplit, Finset.sum_insert h0_not, Finset.sum_union hdisj,
      Finset.sum_image (fun a _ b _ hab ↦ Nat.cast_injective hab),
      Finset.sum_image (fun a _ b _ hab ↦ Nat.cast_injective (neg_inj.mp hab))]
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, Int.cast_natCast,
      Int.cast_neg]
    rw [← Finset.sum_add_distrib]
    push_cast; congr 1; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [show θ * (u : ℂ) * Complex.I = (((u : ℝ) * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      show θ * -(u : ℂ) * Complex.I = ((-((u : ℝ) * θ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  rw [hsum]; push_cast; ring

private lemma uniformCharFun_im (h : ℕ) (θ : ℝ) : (uniformCharFun h θ).im = 0 := by
  rw [uniformCharFun_eq_ofReal_cos, Complex.ofReal_im]

private lemma uniformCharFun_re (h : ℕ) (θ : ℝ) :
    (uniformCharFun h θ).re =
      (1 + 2 * ∑ u ∈ Finset.Icc 1 h, Real.cos ((u : ℝ) * θ)) / (2 * (h : ℝ) + 1) := by
  rw [uniformCharFun_eq_ofReal_cos, Complex.ofReal_re]

private lemma uniformCharFun_neg (h : ℕ) (θ : ℝ) :
    uniformCharFun h (-θ) = uniformCharFun h θ := by
  simp [uniformCharFun_eq_ofReal_cos]

private lemma one_sub_uniformCharFun_re (h : ℕ) (θ : ℝ) :
    1 - (uniformCharFun h θ).re =
      (4 / (2 * (h : ℝ) + 1)) * ∑ u ∈ Finset.Icc 1 h, Real.sin ((u : ℝ) * θ / 2) ^ 2 := by
  rw [uniformCharFun_re]
  have hcos : ∀ u : ℕ, Real.cos ((u : ℝ) * θ) = 1 - 2 * Real.sin ((u : ℝ) * θ / 2) ^ 2 := fun u ↦ by
    conv_lhs => rw [show (u : ℝ) * θ = 2 * ((u : ℝ) * θ / 2) by ring, Real.cos_two_mul']
    linarith [Real.cos_sq_add_sin_sq ((u : ℝ) * θ / 2)]
  simp_rw [hcos, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
    nsmul_eq_mul, mul_one, ← Finset.mul_sum]
  have hpos : (2 * (h : ℝ) + 1) ≠ 0 := by positivity
  have hcomm : ∑ u ∈ Finset.Icc 1 h, Real.sin ((u : ℝ) * θ / 2) ^ 2 =
      ∑ u ∈ Finset.Icc 1 h, Real.sin (θ * (u : ℝ) / 2) ^ 2 :=
    Finset.sum_congr rfl fun u _ ↦ by ring_nf
  field_simp; rw [hcomm]; ring

private lemma uniformCharFun_re_mul_sin (h : ℕ) (θ : ℝ) :
    (2 * (h : ℝ) + 1) * (uniformCharFun h θ).re * Real.sin (θ / 2) =
      Real.sin ((2 * (h : ℝ) + 1) * θ / 2) := by
  rw [uniformCharFun_re, mul_div_cancel₀ _ (by positivity)]
  have htel :
      2 * Real.sin (θ / 2) * ∑ u ∈ Finset.Icc 1 h, Real.cos ((u : ℝ) * θ) =
        Real.sin ((2 * (h : ℝ) + 1) * θ / 2) - Real.sin (θ / 2) := by
    rw [Finset.mul_sum]
    have hdiff : ∀ u : ℕ, 2 * Real.sin (θ / 2) * Real.cos ((u : ℝ) * θ) =
        Real.sin (((u : ℝ) + 1 / 2) * θ) - Real.sin (((u : ℝ) - 1 / 2) * θ) := fun u ↦ by
      rw [show ((u : ℝ) + 1 / 2) * θ = (u : ℝ) * θ + θ / 2 by ring,
        show ((u : ℝ) - 1 / 2) * θ = (u : ℝ) * θ - θ / 2 by ring, Real.sin_add, Real.sin_sub]
      ring
    simp_rw [hdiff]
    have hIcc : Finset.Icc 1 h = (Finset.range h).image (· + 1) := by
      ext u; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      exact ⟨fun ⟨h1, hh⟩ ↦ ⟨u - 1, by omega, by omega⟩, fun ⟨k, hk, h⟩ ↦ by omega⟩
    rw [hIcc, Finset.sum_image (fun a _ b _ hab ↦ by omega)]
    have hshift :
        (∑ k ∈ Finset.range h,
          (Real.sin (((↑(k + 1) : ℝ) + 1 / 2) * θ) -
            Real.sin (((↑(k + 1) : ℝ) - 1 / 2) * θ))) =
          ∑ k ∈ Finset.range h,
            (Real.sin (((↑(k + 1) : ℝ) + 1 / 2) * θ) -
              Real.sin (((k : ℝ) + 1 / 2) * θ)) :=
      Finset.sum_congr rfl fun k _ ↦ by push_cast; ring_nf
    rw [hshift, Finset.sum_range_sub (fun k : ℕ ↦ Real.sin (((k : ℝ) + 1 / 2) * θ))]
    push_cast; ring_nf
  linarith

private lemma norm_uniformCharFun (h : ℕ) (θ : ℝ) :
    ‖uniformCharFun h θ‖ = |(uniformCharFun h θ).re| := by
  rw [Complex.norm_def, Complex.normSq_apply, uniformCharFun_im, mul_zero, add_zero,
    Real.sqrt_mul_self_eq_abs]

private lemma sum_sq_Icc_one (h : ℕ) :
    6 * ∑ u ∈ Finset.Icc 1 h, (u : ℝ) ^ 2 = (h : ℝ) * ((h : ℝ) + 1) * (2 * (h : ℝ) + 1) := by
  induction h with
  | zero => simp
  | succ h ih =>
    have hsplit : Finset.Icc 1 (h + 1) = insert (h + 1) (Finset.Icc 1 h) := by
      ext u; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp), mul_add, ih]
    push_cast; ring

private lemma uniformCharFun_re_nonneg_of_le {h : ℕ} (hh : 1 ≤ h) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 2 * Real.pi / (2 * (h : ℝ) + 1)) :
    0 ≤ (uniformCharFun h θ).re := by
  rcases eq_or_lt_of_le hθ0 with rfl | hθpos
  · rw [uniformCharFun_re]
    simp only [mul_zero, Real.cos_zero, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
      nsmul_eq_mul, mul_one]
    rw [show 1 + 2 * (h : ℝ) = 2 * (h : ℝ) + 1 by ring, div_self (by positivity)]
    exact zero_le_one
  · have hsin_num : 0 ≤ Real.sin ((2 * (h : ℝ) + 1) * θ / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
        (by have hpos : (0 : ℝ) < 2 * (h : ℝ) + 1 := by positivity
            nlinarith [(le_div_iff₀' hpos).mp hθ1])
    have hsin_den : 0 < Real.sin (θ / 2) := by
      apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
      have h3 : (3 : ℝ) ≤ 2 * (h : ℝ) + 1 := by
        have : (1 : ℝ) ≤ h := by exact_mod_cast hh
        linarith
      have hle : θ ≤ 2 * Real.pi / 3 :=
        hθ1.trans (div_le_div_of_nonneg_left (by positivity) (by norm_num) h3)
      nlinarith [Real.pi_pos]
    have hprod_nonneg : 0 ≤ (2 * (h : ℝ) + 1) * (uniformCharFun h θ).re * Real.sin (θ / 2) :=
      (uniformCharFun_re_mul_sin h θ) ▸ hsin_num
    exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_left hprod_nonneg hsin_den)
      (by positivity)

private lemma norm_uniformCharFun_le_exp_near {h : ℕ} (hh : 1 ≤ h) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 2 * Real.pi / (2 * (h : ℝ) + 1)) :
    ‖uniformCharFun h θ‖ ≤ Real.exp (-(2 / (3 * Real.pi ^ 2)) * (h : ℝ) ^ 2 * θ ^ 2) := by
  rw [norm_uniformCharFun, abs_of_nonneg (uniformCharFun_re_nonneg_of_le hh hθ0 hθ1)]
  have h1sub :
      (2 / (3 * Real.pi ^ 2)) * (h : ℝ) ^ 2 * θ ^ 2 ≤ 1 - (uniformCharFun h θ).re := by
    rw [one_sub_uniformCharFun_re]
    have hsin_sq : ∀ u ∈ Finset.Icc 1 h,
        (u : ℝ) ^ 2 * θ ^ 2 / Real.pi ^ 2 ≤ Real.sin ((u : ℝ) * θ / 2) ^ 2 := by
      intro u hu; rw [Finset.mem_Icc] at hu
      have hu_le : (u : ℝ) ≤ h := by exact_mod_cast hu.2
      have harg_pi : (u : ℝ) * θ / 2 ≤ Real.pi / 2 := by
        have h2h : (0 : ℝ) < 2 * (h : ℝ) + 1 := by positivity
        have hmul : (2 * (h : ℝ) + 1) * θ ≤ 2 * Real.pi := (le_div_iff₀' h2h).mp hθ1
        nlinarith [Real.pi_pos]
      have hj' : (u : ℝ) * θ / Real.pi ≤ Real.sin ((u : ℝ) * θ / 2) := by
        calc (u : ℝ) * θ / Real.pi = 2 / Real.pi * ((u : ℝ) * θ / 2) := by field_simp
          _ ≤ Real.sin ((u : ℝ) * θ / 2) := Real.mul_le_sin (by positivity) harg_pi
      simpa [mul_pow, div_pow] using pow_le_pow_left₀ (by positivity) hj' 2
    have hsum_le :
        (θ ^ 2 / Real.pi ^ 2) * ∑ u ∈ Finset.Icc 1 h, (u : ℝ) ^ 2 ≤
          ∑ u ∈ Finset.Icc 1 h, Real.sin ((u : ℝ) * θ / 2) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun u hu ↦ by
        calc (θ ^ 2 / Real.pi ^ 2) * (u : ℝ) ^ 2 = (u : ℝ) ^ 2 * θ ^ 2 / Real.pi ^ 2 := by ring
          _ ≤ Real.sin ((u : ℝ) * θ / 2) ^ 2 := hsin_sq u hu
    have hsum_val : ∑ u ∈ Finset.Icc 1 h, (u : ℝ) ^ 2 =
        (h : ℝ) * ((h : ℝ) + 1) * (2 * (h : ℝ) + 1) / 6 := by linarith [sum_sq_Icc_one h]
    have hhh : (h : ℝ) ^ 2 ≤ (h : ℝ) * ((h : ℝ) + 1) := by
      have : (0 : ℝ) ≤ h := by positivity
      nlinarith
    calc (2 / (3 * Real.pi ^ 2)) * (h : ℝ) ^ 2 * θ ^ 2
        ≤ (2 / (3 * Real.pi ^ 2)) * ((h : ℝ) * ((h : ℝ) + 1)) * θ ^ 2 := by gcongr
      _ = (4 / (2 * (h : ℝ) + 1)) *
            ((θ ^ 2 / Real.pi ^ 2) * ((h : ℝ) * ((h : ℝ) + 1) * (2 * (h : ℝ) + 1) / 6)) := by
          have hne : (2 * (h : ℝ) + 1) ≠ 0 := by positivity
          field_simp; ring
      _ = (4 / (2 * (h : ℝ) + 1)) *
            ((θ ^ 2 / Real.pi ^ 2) * ∑ u ∈ Finset.Icc 1 h, (u : ℝ) ^ 2) := by rw [hsum_val]
      _ ≤ (4 / (2 * (h : ℝ) + 1)) * ∑ u ∈ Finset.Icc 1 h, Real.sin ((u : ℝ) * θ / 2) ^ 2 := by
          gcongr
  linarith [Real.add_one_le_exp (-(2 / (3 * Real.pi ^ 2)) * (h : ℝ) ^ 2 * θ ^ 2)]

private lemma norm_uniformCharFun_le_tail {h : ℕ} (hh : 1 ≤ h) {θ : ℝ}
    (hθ0 : 2 * Real.pi / (2 * (h : ℝ) + 1) ≤ θ) (hθ1 : θ ≤ Real.pi) :
    ‖uniformCharFun h θ‖ ≤ 1 / 2 ∧ ‖uniformCharFun h θ‖ ≤ Real.pi / (2 * (h : ℝ) * θ) := by
  have h2h_pos : (0 : ℝ) < 2 * (h : ℝ) + 1 := by positivity
  have hθ_pos : 0 < θ := lt_of_lt_of_le (div_pos (by positivity) h2h_pos) hθ0
  have hsin_lb : θ / Real.pi ≤ Real.sin (θ / 2) := by
    have hj := Real.mul_le_sin (show 0 ≤ θ / 2 by positivity) (show θ / 2 ≤ Real.pi / 2 by linarith)
    have hcalc : 2 / Real.pi * (θ / 2) = θ / Real.pi := by field_simp
    linarith
  have hsin_pos : 0 < Real.sin (θ / 2) := lt_of_lt_of_le (div_pos hθ_pos Real.pi_pos) hsin_lb
  have hmul_abs : |(2 * (h : ℝ) + 1) * (uniformCharFun h θ).re * Real.sin (θ / 2)| ≤ 1 := by
    rw [uniformCharFun_re_mul_sin]; exact Real.abs_sin_le_one _
  rw [abs_mul, abs_mul, abs_of_pos h2h_pos, abs_of_pos hsin_pos] at hmul_abs
  have hden_pos : 0 < (2 * (h : ℝ) + 1) * Real.sin (θ / 2) := mul_pos h2h_pos hsin_pos
  have hnorm_le : ‖uniformCharFun h θ‖ ≤ 1 / ((2 * (h : ℝ) + 1) * Real.sin (θ / 2)) := by
    rw [norm_uniformCharFun, le_div_iff₀ hden_pos]; nlinarith
  have hstep : 1 / ((2 * (h : ℝ) + 1) * Real.sin (θ / 2)) ≤
      Real.pi / ((2 * (h : ℝ) + 1) * θ) := by
    rw [div_le_div_iff₀ hden_pos (mul_pos h2h_pos hθ_pos)]
    have hpi_le : θ ≤ Real.pi * Real.sin (θ / 2) := by
      have := mul_le_mul_of_nonneg_left hsin_lb Real.pi_pos.le
      rwa [mul_div_cancel₀ _ Real.pi_ne_zero] at this
    nlinarith
  have hhalf : Real.pi / ((2 * (h : ℝ) + 1) * θ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (mul_pos h2h_pos hθ_pos) two_pos]
    have hmul : 2 * Real.pi ≤ (2 * (h : ℝ) + 1) * θ := (div_le_iff₀' h2h_pos).mp hθ0
    linarith
  have hinv : Real.pi / ((2 * (h : ℝ) + 1) * θ) ≤ Real.pi / (2 * (h : ℝ) * θ) := by
    have hh_pos : (0 : ℝ) < h := by exact_mod_cast Nat.succ_le_iff.mp hh
    gcongr; linarith
  exact ⟨hnorm_le.trans (hstep.trans hhalf), hnorm_le.trans (hstep.trans hinv)⟩

private lemma integral_cexp_neg_pi_pi (m x : ℤ) :
    ∫ θ in (-Real.pi)..Real.pi, Complex.exp (θ * ((m - x : ℤ) : ℂ) * Complex.I) =
      if m = x then (2 * (Real.pi : ℂ)) else 0 := by
  rcases eq_or_ne m x with rfl | hmx
  · simp [sub_self, two_mul]
  · split_ifs with h
    · exact absurd h hmx
    · let c : ℂ := ((m - x : ℤ) : ℂ) * Complex.I
      have hc : c ≠ 0 :=
        mul_ne_zero (Int.cast_ne_zero.mpr (sub_ne_zero.mpr hmx)) Complex.I_ne_zero
      have hcongr :
          (fun θ : ℝ ↦ Complex.exp (θ * ((m - x : ℤ) : ℂ) * Complex.I)) =
            fun θ : ℝ ↦ Complex.exp (c * θ) := funext fun θ ↦ by dsimp [c]; ring_nf
      rw [hcongr, integral_exp_mul_complex hc]
      have hper : Complex.exp (c * (Real.pi : ℂ)) = Complex.exp (c * ((-Real.pi : ℝ) : ℂ)) := by
        have harg : c * (Real.pi : ℂ) =
            c * ((-Real.pi : ℝ) : ℂ) + ((m - x : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          dsimp [c]; push_cast; ring
        rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      rw [hper, sub_self, zero_div]

private lemma sumProb_eq_fourier_integral (h q : ℕ) (x : ℤ) :
    (sumProb h q x : ℂ) =
      ((2 * (Real.pi : ℂ))⁻¹) *
        ∫ θ in (-Real.pi)..Real.pi,
          Complex.exp (-θ * (x : ℂ) * Complex.I) * (uniformCharFun h θ) ^ q := by
  let I : Finset ℤ := Finset.Icc (-(q * h : ℤ)) (q * h : ℤ)
  have hae_mem : ∀ᵐ f ∂(piUniformMeasure h q), ∑ j, f j ∈ I := by
    have hcoord : ∀ j : Fin q, ∀ᵐ f ∂(piUniformMeasure h q), f j ∈ uniformSymmFinset h := fun j ↦
      (measurePreserving_eval (fun _ : Fin q ↦ uniformSymmMeasure h) j).quasiMeasurePreserving.ae
        (uniformSymmMeasure_ae_mem h)
    filter_upwards [ae_all_iff.mpr hcoord] with f hf
    simp only [I, Finset.mem_Icc]
    have hlo : ∑ j : Fin q, -(h : ℤ) ≤ ∑ j : Fin q, f j :=
      Finset.sum_le_sum fun j _ ↦ (mem_uniformSymmFinset.mp (hf j)).1
    have hhi : ∑ j : Fin q, f j ≤ ∑ j : Fin q, (h : ℤ) :=
      Finset.sum_le_sum fun j _ ↦ (mem_uniformSymmFinset.mp (hf j)).2
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hlo hhi
    exact ⟨by linarith, by linarith⟩
  have hchar_pow (θ : ℝ) :
      (uniformCharFun h θ) ^ q =
        ∑ m ∈ I, (sumProb h q m : ℂ) * Complex.exp (θ * (m : ℂ) * Complex.I) := by
    let X : Fin q → (Fin q → ℤ) → ℝ := fun j f ↦ (f j : ℝ)
    have hX_meas : ∀ j : Fin q, AEMeasurable (X j) (piUniformMeasure h q) :=
      fun j ↦ (measurable_from_top.comp (measurable_pi_apply j)).aemeasurable
    have hind : iIndepFun X (piUniformMeasure h q) :=
      iIndepFun_pi (μ := fun _ : Fin q ↦ uniformSymmMeasure h)
        (X := fun _ : Fin q ↦ (Int.cast : ℤ → ℝ)) (fun _ ↦ measurable_from_top.aemeasurable)
    have hchar_prod :
        charFun ((piUniformMeasure h q).map (fun f ↦ ∑ j, X j f)) θ = (uniformCharFun h θ) ^ q := by
      have h2 := congrFun (hind.charFun_map_fun_sum_eq_prod hX_meas) θ
      rw [Finset.prod_apply] at h2; rw [h2]
      have hmap : ∀ j : Fin q,
          (piUniformMeasure h q).map (X j) = (uniformSymmMeasure h).map (Int.cast : ℤ → ℝ) := by
        intro j
        have hmp := measurePreserving_eval (fun _ : Fin q ↦ uniformSymmMeasure h) j
        rw [show X j = (Int.cast : ℤ → ℝ) ∘ (fun f : Fin q → ℤ ↦ f j) from rfl,
          ← AEMeasurable.map_map_of_aemeasurable measurable_from_top.aemeasurable
            (measurable_pi_apply j).aemeasurable, hmp.map_eq]
      simp_rw [hmap, uniformCharFun, Finset.prod_const, Finset.card_fin]
    have hsum_meas : AEMeasurable (fun f : Fin q → ℤ ↦ ∑ j, X j f) (piUniformMeasure h q) :=
      (Finset.measurable_sum Finset.univ fun j _ ↦
        measurable_from_top.comp (measurable_pi_apply j)).aemeasurable
    rw [← hchar_prod, charFun_apply_real, integral_map hsum_meas (by fun_prop)]
    have hsum_cast : ∀ f : Fin q → ℤ,
        Complex.exp ((θ : ℂ) * ((∑ j, X j f : ℝ) : ℂ) * Complex.I) =
          Complex.exp ((θ : ℂ) * ((∑ j, f j : ℤ) : ℂ) * Complex.I) := fun f ↦ by
      congr 2; simp [X]
    simp_rw [hsum_cast]
    let g : (Fin q → ℤ) → ℂ := fun f ↦ Complex.exp ((θ : ℂ) * ((∑ j, f j : ℤ) : ℂ) * Complex.I)
    have hg_norm : ∀ f, ‖g f‖ ≤ (1 : ℝ) := fun f ↦ by
      dsimp [g]
      rw [show (θ : ℂ) * ((∑ j, f j : ℤ) : ℂ) * Complex.I =
          ((θ * ((∑ j, f j : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    have hg_meas : Measurable g :=
      Complex.continuous_exp.measurable.comp
        ((measurable_const.mul (measurable_from_top.comp
          (Finset.measurable_sum Finset.univ fun j _ ↦ measurable_pi_apply j))).mul
          measurable_const)
    have hg_int : Integrable g (piUniformMeasure h q) :=
      Integrable.of_bound hg_meas.aestronglyMeasurable 1 (ae_of_all _ hg_norm)
    have hfib_meas : ∀ m : ℤ, MeasurableSet {f : Fin q → ℤ | ∑ j, f j = m} := fun m ↦
      (measurableSet_singleton m).preimage
        (Finset.measurable_sum Finset.univ fun j _ ↦ measurable_pi_apply j)
    let S_I : Set (Fin q → ℤ) := {f | ∑ j, f j ∈ I}
    have hS_I : MeasurableSet S_I := (Finset.finite_toSet I).measurableSet.preimage
      (Finset.measurable_sum Finset.univ fun j _ ↦ measurable_pi_apply j)
    have hsplit_int :
        ∫ f, g f ∂(piUniformMeasure h q) = ∫ f in S_I, g f ∂(piUniformMeasure h q) := by
      have hadd := integral_add_compl hS_I hg_int
      have hzero : ∫ f in S_Iᶜ, g f ∂(piUniformMeasure h q) = 0 :=
        setIntegral_measure_zero g (ae_iff.mp hae_mem)
      rw [hzero, add_zero] at hadd; exact hadd.symm
    have hdecomp : S_I = ⋃ m ∈ I, {f : Fin q → ℤ | ∑ j, f j = m} := by ext f; simp [S_I]
    have hdisj : (I : Set ℤ).PairwiseDisjoint (fun m ↦ {f : Fin q → ℤ | ∑ j, f j = m}) :=
      fun m₁ _ m₂ _ hne ↦ Set.disjoint_left.mpr fun f hf1 hf2 ↦ hne (Eq.trans hf1.symm hf2)
    rw [hsplit_int, hdecomp, integral_biUnion_finset I (fun m _ ↦ hfib_meas m) hdisj
      (fun m _ ↦ hg_int.integrableOn)]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hcongr : Set.EqOn g (fun _ ↦ Complex.exp (θ * (m : ℂ) * Complex.I))
        {f : Fin q → ℤ | ∑ j, f j = m} := fun f hf ↦ by
      simp only [Set.mem_ofPred_eq] at hf; simp only [g, hf]
    rw [setIntegral_congr_fun (hfib_meas m) hcongr, setIntegral_const, Complex.real_smul]
    rfl
  have hprod_int :
      (∫ θ in (-Real.pi)..Real.pi,
          Complex.exp (-θ * (x : ℂ) * Complex.I) * (uniformCharFun h θ) ^ q) =
        ∑ m ∈ I, (sumProb h q m : ℂ) *
          ∫ θ in (-Real.pi)..Real.pi, Complex.exp (θ * ((m - x : ℤ) : ℂ) * Complex.I) := by
    have hcongr : ∀ θ : ℝ,
        Complex.exp (-θ * (x : ℂ) * Complex.I) * (uniformCharFun h θ) ^ q =
          ∑ m ∈ I, (sumProb h q m : ℂ) * Complex.exp (θ * ((m - x : ℤ) : ℂ) * Complex.I) := by
      intro θ
      rw [hchar_pow θ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [mul_left_comm, ← Complex.exp_add]
      congr 2; push_cast; ring
    simp_rw [hcongr]
    rw [intervalIntegral.integral_finsetSum
      (fun _ _ ↦ Continuous.intervalIntegrable (by fun_prop) _ _)]
    exact Finset.sum_congr rfl fun _ _ ↦ intervalIntegral.integral_const_mul _ _
  rw [hprod_int]; simp_rw [integral_cexp_neg_pi_pi]
  by_cases hxI : x ∈ I
  · rw [Finset.sum_eq_single x]
    · simp only [↓reduceIte]
      have hpi_ne : (2 * (Real.pi : ℂ)) ≠ 0 := by simp [Real.pi_ne_zero]
      rw [mul_left_comm, inv_mul_cancel₀ hpi_ne, mul_one]
    · intro m _ hmx; simp [hmx]
    · intro hx_abs; exact absurd hxI hx_abs
  · have hsum_zero :
        (∑ m ∈ I, (sumProb h q m : ℂ) * if m = x then 2 * (Real.pi : ℂ) else 0) = 0 :=
      Finset.sum_eq_zero fun m hm ↦ by simp [show m ≠ x from fun h ↦ hxI (h ▸ hm)]
    have hx_prob : sumProb h q x = 0 := by
      rw [sumProb, measureReal_eq_zero_iff (measure_ne_top _ _)]
      refine measure_mono_null (fun f hf ↦ ?_) (ae_iff.mp hae_mem)
      simp only [Set.mem_ofPred_eq] at hf; simp [hf, hxI]
    rw [hsum_zero, mul_zero, hx_prob, Complex.ofReal_zero]

private lemma uniformCharFun_continuous (h : ℕ) : Continuous (uniformCharFun h) := by
  have hfn : uniformCharFun h = fun θ : ℝ ↦
      (((1 + 2 * ∑ u ∈ Finset.Icc 1 h, Real.cos ((u : ℝ) * θ)) /
        (2 * (h : ℝ) + 1) : ℝ) : ℂ) := funext (uniformCharFun_eq_ofReal_cos h)
  rw [hfn]; fun_prop

private lemma pow_half_mul_sqrt_le (q : ℕ) (hq : 2 ≤ q) :
    Real.sqrt (q : ℝ) * (1 / 2 : ℝ) ^ (q - 2) ≤ 2 := by
  have hle : (q : ℝ) * (1 / 2 : ℝ) ^ (q - 2) ≤ 2 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hq
    induction k with
    | zero => norm_num
    | succ k ih =>
      have hk : ((k + 1 + 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (k + 1) =
          (((k + 1 + 2 : ℕ) : ℝ) / (2 * ((k + 2 : ℕ) : ℝ))) *
            (((k + 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k) := by
        rw [pow_succ']
        have hne : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp
      have hfac : ((k + 1 + 2 : ℕ) : ℝ) / (2 * ((k + 2 : ℕ) : ℝ)) ≤ 1 := by
        rw [div_le_one (by positivity)]; push_cast; linarith
      calc ((k + 1 + 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (k + 1 + 2 - 2)
          = ((k + 1 + 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (k + 1) := by congr 2
        _ = (((k + 1 + 2 : ℕ) : ℝ) / (2 * ((k + 2 : ℕ) : ℝ))) *
              (((k + 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k) := hk
        _ ≤ 1 * 2 := mul_le_mul hfac (by simpa using ih (by omega)) (by positivity) zero_le_one
        _ = 2 := one_mul 2
  have hsqrt_le : Real.sqrt (q : ℝ) ≤ (q : ℝ) := by
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
    calc Real.sqrt (q : ℝ) ≤ Real.sqrt ((q : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = q := Real.sqrt_sq (by positivity)
  exact (mul_le_mul_of_nonneg_right hsqrt_le (by positivity)).trans hle

private lemma sumProb_unif_bound :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ {h q : ℕ}, 1 ≤ h → 1 ≤ q → ∀ x : ℤ,
      sumProb h q x ≤ C₁ / ((h : ℝ) * Real.sqrt (q : ℝ)) := by
  let c₁ : ℝ := 2 / (3 * Real.pi ^ 2)
  let C₁ : ℝ := max 1 ((Real.sqrt (Real.pi / c₁) / 2 + 3 * Real.pi / 4) / Real.pi)
  have hc₁ : 0 < c₁ := by dsimp [c₁]; positivity
  refine ⟨C₁, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro h q hh hq x
  rcases eq_or_lt_of_le hq with rfl | hq2
  · calc sumProb h 1 x ≤ (2 * (h : ℝ) + 1)⁻¹ := sumProb_one_le h x
      _ ≤ (h : ℝ)⁻¹ := by
          have hh_pos : (0 : ℝ) < h := by exact_mod_cast hh
          rw [inv_le_inv₀ (by positivity) hh_pos]; linarith
      _ = 1 / ((h : ℝ) * Real.sqrt (1 : ℕ)) := by simp [one_div]
      _ ≤ C₁ / ((h : ℝ) * Real.sqrt (1 : ℕ)) :=
          div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
  · have hq_ge2 : 2 ≤ q := hq2
    have hfourier : sumProb h q x ≤
        (2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, ‖uniformCharFun h θ‖ ^ q := by
      have hnorm : ‖(sumProb h q x : ℂ)‖ = sumProb h q x := by
        rw [Complex.norm_real, Real.norm_of_nonneg (sumProb_nonneg h q x)]
      rw [← hnorm, sumProb_eq_fourier_integral, norm_mul]
      have hinv : ‖((2 * (Real.pi : ℂ))⁻¹)‖ = (2 * Real.pi)⁻¹ := by
        rw [norm_inv, show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [hinv]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hle_int := intervalIntegral.norm_integral_le_integral_norm
        (μ := volume) (a := -Real.pi) (b := Real.pi)
        (f := fun θ : ℝ ↦ Complex.exp (-θ * (x : ℂ) * Complex.I) * (uniformCharFun h θ) ^ q)
        (by linarith [Real.pi_pos])
      refine hle_int.trans_eq (intervalIntegral.integral_congr fun θ _ ↦ ?_)
      have hexp : ‖Complex.exp (-θ * (x : ℂ) * Complex.I)‖ = 1 := by
        rw [show -θ * (x : ℂ) * Complex.I = ((-θ * (x : ℝ) : ℝ) : ℂ) * Complex.I by
          push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      rw [norm_mul, hexp, one_mul, norm_pow]
    have hsymm :
        ∫ θ in (-Real.pi)..Real.pi, ‖uniformCharFun h θ‖ ^ q =
          2 * ∫ θ in (0 : ℝ)..Real.pi, ‖uniformCharFun h θ‖ ^ q := by
      have hcont : Continuous (fun θ : ℝ ↦ ‖uniformCharFun h θ‖ ^ q) :=
        ((uniformCharFun_continuous h).norm).pow q
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable (μ := volume) (-Real.pi) 0)
        (hcont.intervalIntegrable (μ := volume) 0 Real.pi)
      have hleft :
          ∫ θ in (-Real.pi)..0, ‖uniformCharFun h θ‖ ^ q =
            ∫ θ in (0 : ℝ)..Real.pi, ‖uniformCharFun h θ‖ ^ q := by
        have hcomp := intervalIntegral.integral_comp_neg
          (fun θ : ℝ ↦ ‖uniformCharFun h θ‖ ^ q) (a := 0) (b := Real.pi)
        simp only [neg_zero] at hcomp
        rw [← hcomp]
        exact intervalIntegral.integral_congr fun θ _ ↦ by rw [uniformCharFun_neg]
      rw [← hsplit, hleft, two_mul]
    let θ₀ : ℝ := 2 * Real.pi / (2 * (h : ℝ) + 1)
    have hθ₀_pos : 0 < θ₀ := by dsimp [θ₀]; positivity
    have hθ₀_le : θ₀ ≤ Real.pi := by
      dsimp [θ₀]
      have h2 : (2 : ℝ) ≤ 2 * (h : ℝ) + 1 := by
        have : (1 : ℝ) ≤ h := by exact_mod_cast hh
        linarith
      calc 2 * Real.pi / (2 * (h : ℝ) + 1) ≤ 2 * Real.pi / 2 := by gcongr
        _ = Real.pi := by ring
    have hcont_pow : Continuous (fun θ : ℝ ↦ ‖uniformCharFun h θ‖ ^ q) :=
      ((uniformCharFun_continuous h).norm).pow q
    have hsplit0 :
        ∫ θ in (0 : ℝ)..Real.pi, ‖uniformCharFun h θ‖ ^ q =
          (∫ θ in (0 : ℝ)..θ₀, ‖uniformCharFun h θ‖ ^ q) +
            ∫ θ in θ₀..Real.pi, ‖uniformCharFun h θ‖ ^ q :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hcont_pow.intervalIntegrable 0 θ₀) (hcont_pow.intervalIntegrable θ₀ Real.pi)).symm
    have hnear :
        ∫ θ in (0 : ℝ)..θ₀, ‖uniformCharFun h θ‖ ^ q ≤
          (Real.sqrt (Real.pi / c₁) / 2) / ((h : ℝ) * Real.sqrt (q : ℝ)) := by
      let b : ℝ := c₁ * (q : ℝ) * (h : ℝ) ^ 2
      have hb : 0 < b := by positivity
      have hpt : ∀ θ ∈ Set.Icc (0 : ℝ) θ₀,
          ‖uniformCharFun h θ‖ ^ q ≤ Real.exp (-b * θ ^ 2) := by
        intro θ hθ
        have hpow := pow_le_pow_left₀ (norm_nonneg _)
          (norm_uniformCharFun_le_exp_near hh hθ.1 hθ.2) q
        rw [← Real.exp_nat_mul] at hpow
        exact hpow.trans_eq (by congr 1; dsimp [b, c₁]; ring)
      have hmono := intervalIntegral.integral_mono_on (μ := volume) hθ₀_pos.le
        (hcont_pow.intervalIntegrable 0 θ₀) (Continuous.intervalIntegrable (by fun_prop) 0 θ₀) hpt
      have hIoi :
          ∫ θ in (0 : ℝ)..θ₀, Real.exp (-b * θ ^ 2) ≤
            ∫ θ in Set.Ioi (0 : ℝ), Real.exp (-b * θ ^ 2) := by
        rw [intervalIntegral.integral_of_le hθ₀_pos.le]
        exact setIntegral_mono_set (integrable_exp_neg_mul_sq hb).integrableOn
          (ae_of_all _ fun _ ↦ Real.exp_nonneg _)
          (Filter.Eventually.of_forall Set.Ioc_subset_Ioi_self)
      have hgauss : ∫ θ in Set.Ioi (0 : ℝ), Real.exp (-b * θ ^ 2) =
          (Real.sqrt (Real.pi / c₁) / 2) / ((h : ℝ) * Real.sqrt (q : ℝ)) := by
        rw [integral_gaussian_Ioi]
        have hb_eq : Real.pi / b = (Real.pi / c₁) / ((h : ℝ) ^ 2 * (q : ℝ)) := by
          dsimp [b]; ring
        rw [hb_eq, Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
          Real.sqrt_sq (by positivity)]
        ring
      exact (hmono.trans hIoi).trans_eq hgauss
    have htail :
        ∫ θ in θ₀..Real.pi, ‖uniformCharFun h θ‖ ^ q ≤
          (3 * Real.pi / 4) / ((h : ℝ) * Real.sqrt (q : ℝ)) := by
      have hpt : ∀ θ ∈ Set.Icc θ₀ Real.pi,
          ‖uniformCharFun h θ‖ ^ q ≤
            (1 / 2 : ℝ) ^ (q - 2) * (Real.pi / (2 * (h : ℝ))) ^ 2 * (θ ^ (-2 : ℤ)) := by
        intro θ hθ
        have hbnd := norm_uniformCharFun_le_tail hh hθ.1 hθ.2
        have hq_split : q = (q - 2) + 2 := by omega
        have hθ_pos : 0 < θ := lt_of_lt_of_le hθ₀_pos hθ.1
        calc ‖uniformCharFun h θ‖ ^ q
            = ‖uniformCharFun h θ‖ ^ (q - 2) * ‖uniformCharFun h θ‖ ^ 2 := by
              conv_lhs => rw [hq_split, pow_add]
          _ ≤ (1 / 2 : ℝ) ^ (q - 2) * (Real.pi / (2 * (h : ℝ) * θ)) ^ 2 :=
              mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hbnd.1 _)
                (pow_le_pow_left₀ (norm_nonneg _) hbnd.2 2) (by positivity) (by positivity)
          _ = (1 / 2 : ℝ) ^ (q - 2) * (Real.pi / (2 * (h : ℝ))) ^ 2 * (θ ^ (-2 : ℤ)) := by
              rw [zpow_neg, zpow_two]
              have hh_ne : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
              field_simp
      have hcont_rhs : ContinuousOn (fun θ : ℝ ↦
          (1 / 2 : ℝ) ^ (q - 2) * (Real.pi / (2 * (h : ℝ))) ^ 2 * (θ ^ (-2 : ℤ)))
          (Set.uIcc θ₀ Real.pi) := by
        refine ContinuousOn.mul continuousOn_const (ContinuousOn.zpow₀ continuousOn_id (-2) ?_)
        intro θ hθ; rw [Set.uIcc_of_le hθ₀_le] at hθ
        exact Or.inl (lt_of_lt_of_le hθ₀_pos hθ.1).ne'
      have hint_zpow : ∫ θ in θ₀..Real.pi, θ ^ (-2 : ℤ) = θ₀⁻¹ - Real.pi⁻¹ := by
        have hne : (0 : ℝ) ∉ Set.uIcc θ₀ Real.pi := by
          rw [Set.uIcc_of_le hθ₀_le]; intro hmem; linarith [hmem.1]
        rw [integral_zpow (n := (-2 : ℤ)) (Or.inr ⟨by decide, hne⟩)]; norm_num; ring
      have hmono :
          ∫ θ in θ₀..Real.pi, ‖uniformCharFun h θ‖ ^ q ≤
            (1 / 2 : ℝ) ^ (q - 2) * (Real.pi / (2 * (h : ℝ))) ^ 2 * (θ₀⁻¹ - Real.pi⁻¹) := by
        have h1 := intervalIntegral.integral_mono_on (μ := volume) hθ₀_le
          (hcont_pow.intervalIntegrable θ₀ Real.pi) hcont_rhs.intervalIntegrable hpt
        rwa [intervalIntegral.integral_const_mul, hint_zpow] at h1
      have hdiff_le : θ₀⁻¹ - Real.pi⁻¹ ≤ 3 * (h : ℝ) / (2 * Real.pi) := by
        have hle_2h : (2 * (h : ℝ) + 1) ≤ 3 * (h : ℝ) := by
          have : (1 : ℝ) ≤ h := by exact_mod_cast hh
          linarith
        calc θ₀⁻¹ - Real.pi⁻¹ ≤ θ₀⁻¹ := by linarith [inv_pos.mpr Real.pi_pos]
          _ = (2 * (h : ℝ) + 1) / (2 * Real.pi) := by dsimp [θ₀]; rw [inv_div]
          _ ≤ 3 * (h : ℝ) / (2 * Real.pi) := by gcongr
      have hprod_le :
          (Real.pi / (2 * (h : ℝ))) ^ 2 * (θ₀⁻¹ - Real.pi⁻¹) ≤ 3 * Real.pi / (8 * (h : ℝ)) := by
        calc (Real.pi / (2 * (h : ℝ))) ^ 2 * (θ₀⁻¹ - Real.pi⁻¹)
            ≤ (Real.pi / (2 * (h : ℝ))) ^ 2 * (3 * (h : ℝ) / (2 * Real.pi)) := by gcongr
          _ = 3 * Real.pi / (8 * (h : ℝ)) := by
              have hh_ne : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
              have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
              field_simp; ring
      have hq_half : (1 / 2 : ℝ) ^ (q - 2) ≤ 2 / Real.sqrt (q : ℝ) := by
        rw [le_div_iff₀ (Real.sqrt_pos.mpr (by positivity)), mul_comm]
        exact pow_half_mul_sqrt_le q hq_ge2
      calc ∫ θ in θ₀..Real.pi, ‖uniformCharFun h θ‖ ^ q
          ≤ (1 / 2 : ℝ) ^ (q - 2) * ((Real.pi / (2 * (h : ℝ))) ^ 2 * (θ₀⁻¹ - Real.pi⁻¹)) := by
            simpa [mul_assoc] using hmono
        _ ≤ (2 / Real.sqrt (q : ℝ)) * (3 * Real.pi / (8 * (h : ℝ))) := by
            gcongr
            exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (inv_anti₀ hθ₀_pos hθ₀_le))
        _ = (3 * Real.pi / 4) / ((h : ℝ) * Real.sqrt (q : ℝ)) := by
            have hh_ne : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            have hq_ne : Real.sqrt (q : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
            field_simp; norm_num
    calc sumProb h q x
        ≤ (2 * Real.pi)⁻¹ * (2 * ((Real.sqrt (Real.pi / c₁) / 2) / ((h : ℝ) * Real.sqrt (q : ℝ)) +
            (3 * Real.pi / 4) / ((h : ℝ) * Real.sqrt (q : ℝ)))) := by
          refine hfourier.trans ?_; rw [hsymm, hsplit0]; gcongr
      _ = ((Real.sqrt (Real.pi / c₁) / 2 + 3 * Real.pi / 4) / Real.pi) /
            ((h : ℝ) * Real.sqrt (q : ℝ)) := by
          have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
          field_simp
      _ ≤ C₁ / ((h : ℝ) * Real.sqrt (q : ℝ)) :=
          div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)

/-- Local Gaussian point-probability bound on the canonical product probability space
`Fin q → ℤ` equipped with `Measure.pi (fun _ => uniformSymmMeasure h)`. -/
theorem localGaussian_bound_pi :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ {h q : ℕ}, 1 ≤ h → 1 ≤ q → ∀ x : ℤ,
        (Measure.pi fun _ : Fin q ↦ uniformSymmMeasure h).real {f | ∑ j, f j = x} ≤
          (C / ((h : ℝ) * Real.sqrt (q : ℝ))) *
            Real.exp (-c * (x : ℝ) ^ 2 / ((h : ℝ) ^ 2 * (q : ℝ))) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := sumProb_unif_bound
  let c : ℝ := 1 / 8
  let C : ℝ := max 1 (C₁ * Real.exp (1 / 2))
  refine ⟨c, C, by norm_num, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro h q hh hq x
  change sumProb h q x ≤ _
  suffices hnonneg : ∀ y : ℤ, 0 ≤ y →
      sumProb h q y ≤
        (C / ((h : ℝ) * Real.sqrt (q : ℝ))) *
          Real.exp (-c * (y : ℝ) ^ 2 / ((h : ℝ) ^ 2 * (q : ℝ))) by
    rcases le_total 0 x with hx | hx
    · exact hnonneg x hx
    · have h1 := hnonneg (-x) (neg_nonneg.mpr hx)
      rw [sumProb_neg] at h1; simpa [Int.cast_neg, neg_sq] using h1
  intro y hy
  have hh_pos : (0 : ℝ) < h := by exact_mod_cast hh
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq
  have hden_pos : 0 < (h : ℝ) * Real.sqrt (q : ℝ) := by positivity
  by_cases hsmall : (y : ℝ) ≤ 2 * (h : ℝ) * Real.sqrt (q : ℝ)
  · have hy_sq : (y : ℝ) ^ 2 ≤ 4 * ((h : ℝ) ^ 2 * (q : ℝ)) := by
      have h1 := pow_le_pow_left₀ (by positivity) hsmall 2
      have hsq_q : Real.sqrt (q : ℝ) ^ 2 = (q : ℝ) := Real.sq_sqrt hq_pos.le
      nlinarith
    have hexp_lb : Real.exp (-(1 / 2 : ℝ)) ≤
        Real.exp (-c * (y : ℝ) ^ 2 / ((h : ℝ) ^ 2 * (q : ℝ))) := by
      apply Real.exp_le_exp.mpr; rw [le_div_iff₀ (by positivity)]; dsimp [c]; nlinarith
    have hC1_le : C₁ ≤ C * Real.exp (-(1 / 2 : ℝ)) := by
      calc C₁ = (C₁ * Real.exp (1 / 2)) * Real.exp (-(1 / 2 : ℝ)) := by
            rw [mul_assoc, ← Real.exp_add]; norm_num
        _ ≤ C * Real.exp (-(1 / 2 : ℝ)) := by gcongr; exact le_max_right _ _
    calc sumProb h q y
        ≤ C₁ / ((h : ℝ) * Real.sqrt (q : ℝ)) := hC₁ hh hq y
      _ ≤ (C * Real.exp (-(1 / 2 : ℝ))) / ((h : ℝ) * Real.sqrt (q : ℝ)) := by gcongr
      _ = (C / ((h : ℝ) * Real.sqrt (q : ℝ))) * Real.exp (-(1 / 2 : ℝ)) := by ring
      _ ≤ (C / ((h : ℝ) * Real.sqrt (q : ℝ))) *
            Real.exp (-c * (y : ℝ) ^ 2 / ((h : ℝ) ^ 2 * (q : ℝ))) := by gcongr
  · push Not at hsmall
    have hsqrt1 : (1 : ℝ) ≤ Real.sqrt (q : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hq)
    have hy_ge3 : 3 ≤ y := by
      have hh1 : (1 : ℝ) ≤ h := by exact_mod_cast hh
      have hy2 : ((2 : ℤ) : ℝ) < (y : ℝ) := by norm_num; nlinarith
      have hy2z : (2 : ℤ) < y := Int.cast_lt.mp hy2
      omega
    let m : ℤ := y - y / 2
    let I : Finset ℤ := Finset.Icc m y
    have hcard_I : ((I.card : ℕ) : ℝ) ≥ (y : ℝ) / 2 := by
      have hcard : I.card = (y / 2 + 1).toNat := by
        dsimp [I, m]; rw [Int.card_Icc]; congr 1; omega
      rw [hcard]
      have hmod : (y : ℝ) ≤ 2 * ((y / 2 : ℤ) : ℝ) + 1 := by
        exact_mod_cast (by omega : y ≤ 2 * (y / 2) + 1)
      have hcast : (((y / 2 + 1).toNat : ℕ) : ℝ) = ((y / 2 : ℤ) : ℝ) + 1 := by
        exact_mod_cast (by omega : ((y / 2 + 1).toNat : ℤ) = y / 2 + 1)
      linarith
    have hI_mem : ∀ z ∈ I, (y : ℝ) / 2 ≤ (z : ℝ) ∧ sumProb h q y ≤ sumProb h q z := by
      intro z hz; rw [Finset.mem_Icc] at hz
      have h1 : (y : ℝ) ≤ 2 * (z : ℝ) := by
        exact_mod_cast (show y ≤ 2 * z by dsimp [m] at hz; omega)
      exact ⟨by linarith, sumProb_antitone_nonneg h q (by dsimp [m] at hz; omega) hz.2⟩
    have hsum_lb : ((y : ℝ) / 2) * sumProb h q y ≤ ∑ z ∈ I, sumProb h q z := by
      calc ((y : ℝ) / 2) * sumProb h q y
          ≤ (I.card : ℝ) * sumProb h q y :=
            mul_le_mul_of_nonneg_right hcard_I (sumProb_nonneg h q y)
        _ = ∑ _z ∈ I, sumProb h q y := by simp [nsmul_eq_mul]
        _ ≤ ∑ z ∈ I, sumProb h q z := Finset.sum_le_sum fun z hz ↦ (hI_mem z hz).2
    have hsum_eq_prob :
        ∑ z ∈ I, sumProb h q z ≤
          (piUniformMeasure h q).real {f : Fin q → ℤ | (y : ℝ) / 2 ≤ ∑ j, (f j : ℝ)} := by
      have hfib_meas : ∀ z : ℤ, MeasurableSet {f : Fin q → ℤ | ∑ j, f j = z} := fun z ↦
        (measurableSet_singleton z).preimage
          (Finset.measurable_sum Finset.univ fun j _ ↦ measurable_pi_apply j)
      have hdisj : (I : Set ℤ).PairwiseDisjoint (fun z ↦ {f : Fin q → ℤ | ∑ j, f j = z}) := by
        intro z₁ _ z₂ _ hne
        rw [Function.onFun, Set.disjoint_left]
        intro f hf1 hf2
        exact hne (Eq.trans hf1.symm hf2)
      have hunion :
          (piUniformMeasure h q).real (⋃ z ∈ I, {f : Fin q → ℤ | ∑ j, f j = z}) =
            ∑ z ∈ I, sumProb h q z :=
        measureReal_biUnion_finset hdisj (fun z _ ↦ hfib_meas z)
      rw [← hunion]
      refine measureReal_mono (fun f hf ↦ ?_)
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] at hf ⊢
      obtain ⟨z, hz, hfz⟩ := hf
      have hsum_cast : (∑ j : Fin q, (f j : ℝ)) = ((∑ j : Fin q, f j : ℤ) : ℝ) := by simp
      rw [hsum_cast, hfz]
      exact (hI_mem z hz).1
    let X : Fin q → (Fin q → ℤ) → ℝ := fun j f ↦ (f j : ℝ)
    have hX_indep : iIndepFun X (piUniformMeasure h q) :=
      iIndepFun_pi (μ := fun _ : Fin q ↦ uniformSymmMeasure h)
        (X := fun _ : Fin q ↦ (Int.cast : ℤ → ℝ)) (fun _ ↦ measurable_from_top.aemeasurable)
    have hX_subG :
        ∀ j ∈ Finset.univ, HasSubgaussianMGF (X j) ((h : ℝ≥0) ^ 2) (piUniformMeasure h q) := by
      intro j _
      have hmp := measurePreserving_eval (fun _ : Fin q ↦ uniformSymmMeasure h) j
      have hae : ∀ᵐ f ∂(piUniformMeasure h q), X j f ∈ Set.Icc (-(h : ℝ)) (h : ℝ) := by
        filter_upwards [hmp.quasiMeasurePreserving.ae (uniformSymmMeasure_ae_mem h)] with f hf
        rw [mem_uniformSymmFinset] at hf
        dsimp [X]
        exact ⟨by exact_mod_cast hf.1, by exact_mod_cast hf.2⟩
      have hint0 : ∫ f, X j f ∂(piUniformMeasure h q) = 0 := by
        have hmap : (piUniformMeasure h q).map (fun f : Fin q → ℤ ↦ f j) = uniformSymmMeasure h :=
          hmp.map_eq
        change ∫ f, (Int.cast : ℤ → ℝ) ((fun g : Fin q → ℤ ↦ g j) f) ∂(piUniformMeasure h q) = 0
        rw [← integral_map (measurable_pi_apply j).aemeasurable
          measurable_from_top.aestronglyMeasurable, hmap]
        exact integral_cast_uniformSymmMeasure h
      have hsg := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
        (measurable_from_top.comp (measurable_pi_apply j)).aemeasurable hae hint0
      have hparam : (‖(h : ℝ) - -(h : ℝ)‖₊ / 2) ^ 2 = (h : ℝ≥0) ^ 2 := by
        ext
        simp only [NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, coe_nnNorm,
          NNReal.coe_natCast]
        rw [sub_neg_eq_add, ← two_mul, Real.norm_of_nonneg (by positivity)]
        ring
      rwa [hparam] at hsg
    have hhoeff := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hX_indep hX_subG
      (ε := (y : ℝ) / 2) (by positivity)
    have hhoeff' :
        (piUniformMeasure h q).real {f : Fin q → ℤ | (y : ℝ) / 2 ≤ ∑ j, (f j : ℝ)} ≤
          Real.exp (-c * (y : ℝ) ^ 2 / ((h : ℝ) ^ 2 * (q : ℝ))) := by
      refine hhoeff.trans_eq (congrArg Real.exp ?_)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_pow]
      dsimp [c]
      have hq_ne : (q : ℝ) ≠ 0 := hq_pos.ne'
      have hh_ne : (h : ℝ) ≠ 0 := hh_pos.ne'
      field_simp; ring
    have hy_pos : 0 < (y : ℝ) / 2 := by linarith
    have hprob_le : sumProb h q y ≤
        (2 / (y : ℝ)) * Real.exp (-c * (y : ℝ) ^ 2 / ((h : ℝ) ^ 2 * (q : ℝ))) := by
      have hchain := (hsum_lb.trans hsum_eq_prob).trans hhoeff'
      rw [← le_div_iff₀' hy_pos] at hchain
      exact hchain.trans_eq (by ring)
    have hcoef_le : 2 / (y : ℝ) ≤ C / ((h : ℝ) * Real.sqrt (q : ℝ)) := by
      have h1 : 2 / (y : ℝ) ≤ 1 / ((h : ℝ) * Real.sqrt (q : ℝ)) := by
        rw [div_le_div_iff₀ (by positivity) hden_pos]; linarith
      exact h1.trans (div_le_div_of_nonneg_right (le_max_left _ _) hden_pos.le)
    exact hprob_le.trans (mul_le_mul_of_nonneg_right hcoef_le (Real.exp_pos _).le)

/-- **Local Gaussian bound**: for `h, q ≥ 1` and independent variables
`U_1, ..., U_q` uniformly distributed on `{-h, ..., h}`, the point mass `P(∑ j, U_j = x)` is at most
`(C / (h √q)) exp(-c x² / (h² q))` for absolute constants `c, C > 0`. -/
theorem localGaussian_bound :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        {h q : ℕ}, 1 ≤ h → 1 ≤ q → ∀ {U : Fin q → Ω → ℤ},
        (∀ j, Measurable (U j)) →
        ProbabilityTheory.iIndepFun U μ →
        (∀ j, μ.map (U j) = uniformSymmMeasure h) →
        ∀ x : ℤ,
        μ.real {ω | ∑ j, U j ω = x} ≤
          (C / ((h : ℝ) * Real.sqrt (q : ℝ))) *
            Real.exp (-c * (x : ℝ) ^ 2 / ((h : ℝ) ^ 2 * (q : ℝ))) := by
  obtain ⟨c, C, hc, hC, hpi⟩ := localGaussian_bound_pi
  refine ⟨c, C, hc, hC, ?_⟩
  intro Ω _ μ _ h q hh hq U hU_meas hU_indep hU_law x
  have hmap : μ.map (fun ω j ↦ U j ω) = Measure.pi fun _ : Fin q ↦ uniformSymmMeasure h := by
    rw [hU_indep.map_fun_eq_pi_map (fun j ↦ (hU_meas j).aemeasurable)]
    congr 1; funext j; exact hU_law j
  have hmeas_fun : Measurable (fun ω (j : Fin q) ↦ U j ω) := Measurable.of_eval hU_meas
  have hfib : MeasurableSet {f : Fin q → ℤ | ∑ j, f j = x} :=
    (measurableSet_singleton x).preimage
      (Finset.measurable_sum Finset.univ fun j _ ↦ measurable_pi_apply j)
  have hpre : {ω | ∑ j, U j ω = x} = (fun ω j ↦ U j ω) ⁻¹' {f : Fin q → ℤ | ∑ j, f j = x} := by
    ext ω; rfl
  have hreal_eq : μ.real {ω | ∑ j, U j ω = x} =
      (Measure.pi fun _ : Fin q ↦ uniformSymmMeasure h).real {f : Fin q → ℤ | ∑ j, f j = x} := by
    rw [← hmap, hpre]; simp [measureReal_def, Measure.map_apply hmeas_fun hfib]
  rw [hreal_eq]; exact hpi hh hq x

end LocalGaussian

/-! ### 3. Weighted difference of two independent uniform sums -/

section WeightedSums

private lemma summable_exp_neg_mul_sub_sq {B : ℝ} (hB : 0 < B) (θ : ℝ) :
    Summable fun k : ℤ ↦ Real.exp (-B * ((k : ℝ) - θ) ^ 2) := by
  let g : ℤ → ℝ := fun k ↦
    (if (k : ℝ) = θ then (1 : ℝ) else 0) + B⁻¹ * (1 / |((k : ℝ) + (-θ))| ^ (2 : ℝ))
  have hg1 : Summable fun k : ℤ ↦ if (k : ℝ) = θ then (1 : ℝ) else 0 := by
    refine summable_of_ne_finset_zero (s := {Int.floor θ}) fun k hk ↦ ?_
    simp only [Finset.mem_singleton] at hk
    split_ifs with heq
    · exfalso; apply hk; rw [← heq, Int.floor_intCast]
    · rfl
  have hg2 : Summable fun k : ℤ ↦ B⁻¹ * (1 / |((k : ℝ) + (-θ))| ^ (2 : ℝ)) :=
    ((Real.summable_one_div_int_add_rpow (-θ) 2).2 (by norm_num)).mul_left B⁻¹
  refine Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (fun k ↦ ?_) (hg1.add hg2)
  by_cases heq : (k : ℝ) = θ
  · simp [heq]
  · have hpos : 0 < B * ((k : ℝ) - θ) ^ 2 := mul_pos hB (sq_pos_of_ne_zero (sub_ne_zero.mpr heq))
    have hexp_ge : B * ((k : ℝ) - θ) ^ 2 ≤ Real.exp (B * ((k : ℝ) - θ) ^ 2) := by
      linarith [Real.add_one_le_exp (B * ((k : ℝ) - θ) ^ 2)]
    have hexp_le : Real.exp (-B * ((k : ℝ) - θ) ^ 2) ≤ (B * ((k : ℝ) - θ) ^ 2)⁻¹ := by
      rw [show -B * ((k : ℝ) - θ) ^ 2 = -(B * ((k : ℝ) - θ) ^ 2) by ring, Real.exp_neg]
      exact inv_anti₀ hpos hexp_ge
    have hg_eq : g k = (B * ((k : ℝ) - θ) ^ 2)⁻¹ := by
      dsimp [g]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h heq), zero_add,
        show (k : ℝ) + -θ = (k : ℝ) - θ by ring, Real.rpow_two, sq_abs, one_div, mul_inv]
    exact hexp_le.trans_eq hg_eq.symm

private lemma tsum_exp_neg_mul_sub_sq_le {B : ℝ} (hB : 0 < B) (θ : ℝ) :
    ∑' k : ℤ, Real.exp (-B * ((k : ℝ) - θ) ^ 2) ≤ 2 + Real.sqrt (Real.pi / B) := by
  let m₀ : ℤ := Int.floor θ
  let θ' : ℝ := θ - m₀
  have hθ'0 : 0 ≤ θ' := sub_nonneg.mpr (Int.floor_le θ)
  have hθ'1 : θ' < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one θ)
  have hshift :
      ∑' k : ℤ, Real.exp (-B * ((k : ℝ) - θ) ^ 2) =
        ∑' n : ℤ, Real.exp (-B * ((n : ℝ) - θ') ^ 2) := by
    rw [← (Equiv.addRight m₀).tsum_eq]
    refine tsum_congr fun n ↦ ?_
    congr 2; simp only [Equiv.coe_addRight, Int.cast_add, θ']; ring
  rw [hshift]
  let f : ℤ → ℝ := fun n ↦ Real.exp (-B * ((n : ℝ) - θ') ^ 2)
  have hf_summ : Summable f := summable_exp_neg_mul_sub_sq hB θ'
  have hpos_summ0 : Summable fun m : ℕ ↦ f (m : ℤ) :=
    hf_summ.comp_injective Nat.cast_injective
  have hpos_summ1 : Summable fun m : ℕ ↦ f ((m + 1 : ℕ) : ℤ) :=
    hpos_summ0.comp_injective (add_left_injective 1)
  have hneg_summ : Summable fun m : ℕ ↦ f (-((m : ℤ) + 1)) :=
    hf_summ.comp_injective (fun a b hab ↦ by omega)
  have hsplit_int :
      ∑' n : ℤ, f n =
        f 0 + f 1 + (∑' m : ℕ, f ((m + 2 : ℕ) : ℤ)) +
          ∑' m : ℕ, f (-((m + 1 : ℕ) : ℤ)) := by
    have h01 := tsum_of_nat_of_neg_add_one hpos_summ0 hneg_summ
    have h0 : ∑' m : ℕ, f (m : ℤ) = f 0 + ∑' m : ℕ, f ((m + 1 : ℕ) : ℤ) := by
      simpa using hpos_summ0.tsum_eq_zero_add
    have h1 : ∑' m : ℕ, f ((m + 1 : ℕ) : ℤ) = f 1 + ∑' m : ℕ, f ((m + 2 : ℕ) : ℤ) := by
      simpa [add_assoc] using hpos_summ1.tsum_eq_zero_add
    have hneg_eq : ∑' m : ℕ, f (-((m : ℤ) + 1)) = ∑' m : ℕ, f (-((m + 1 : ℕ) : ℤ)) :=
      tsum_congr fun m ↦ by congr 1
    rw [h01, h0, h1, hneg_eq]; ring
  have hf0 : f 0 ≤ 1 := by dsimp [f]; rw [Real.exp_le_one_iff]; nlinarith
  have hf1 : f 1 ≤ 1 := by dsimp [f]; rw [Real.exp_le_one_iff]; nlinarith
  have htail_pos : ∑' m : ℕ, f ((m + 2 : ℕ) : ℤ) ≤ Real.sqrt (Real.pi / B) / 2 := by
    have hpartial : ∀ N : ℕ,
        ∑ m ∈ Finset.range N, f ((m + 2 : ℕ) : ℤ) ≤ Real.sqrt (Real.pi / B) / 2 := by
      intro N
      have hterm : ∀ m : ℕ,
          f ((m + 2 : ℕ) : ℤ) ≤
            ∫ x in ((m + 1 : ℕ) : ℝ)..((m + 2 : ℕ) : ℝ), Real.exp (-B * (x - 1) ^ 2) := by
        intro m
        have hle_interval : ∀ x ∈ Set.Icc ((m + 1 : ℕ) : ℝ) ((m + 2 : ℕ) : ℝ),
            f ((m + 2 : ℕ) : ℤ) ≤ Real.exp (-B * (x - 1) ^ 2) := by
          intro x hx; dsimp [f]; apply Real.exp_le_exp.mpr
          have hx1 : 0 ≤ x - 1 := by
            have : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + 1)
            linarith [hx.1]
          have hx2 : x - 1 ≤ (((m + 2 : ℕ) : ℤ) : ℝ) - θ' := by
            have hx_le : x ≤ ((m + 2 : ℕ) : ℝ) := hx.2; push_cast at hx_le ⊢; linarith
          have hsq := pow_le_pow_left₀ hx1 hx2 2
          push_cast at hsq ⊢; nlinarith
        have hconst :
            ∫ _ in ((m + 1 : ℕ) : ℝ)..((m + 2 : ℕ) : ℝ), f ((m + 2 : ℕ) : ℤ) =
              f ((m + 2 : ℕ) : ℤ) := by
          simp only [intervalIntegral.integral_const, smul_eq_mul]; push_cast; ring
        rw [← hconst]
        exact intervalIntegral.integral_mono_on (by push_cast; linarith) intervalIntegrable_const
          (Continuous.intervalIntegrable (by fun_prop) _ _) hle_interval
      have hsum_adj :
          ∑ m ∈ Finset.range N,
            ∫ x in ((m + 1 : ℕ) : ℝ)..((m + 2 : ℕ) : ℝ), Real.exp (-B * (x - 1) ^ 2) =
            ∫ y in (0 : ℝ)..(N : ℝ), Real.exp (-B * y ^ 2) := by
        have hadj := intervalIntegral.sum_integral_adjacent_intervals (n := N)
          (a := fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ)) (f := fun x : ℝ ↦ Real.exp (-B * (x - 1) ^ 2))
          (fun m _ ↦ Continuous.intervalIntegrable (μ := volume) (by fun_prop) _ _)
        rw [hadj, intervalIntegral.integral_comp_sub_right (fun y : ℝ ↦ Real.exp (-B * y ^ 2)) 1]
        simp
      have hIoi : ∫ y in (0 : ℝ)..(N : ℝ), Real.exp (-B * y ^ 2) ≤
          ∫ y in Set.Ioi (0 : ℝ), Real.exp (-B * y ^ 2) := by
        rw [intervalIntegral.integral_of_le (by positivity)]
        exact setIntegral_mono_set (integrable_exp_neg_mul_sq hB).integrableOn
          (ae_of_all _ fun _ ↦ Real.exp_nonneg _)
          (Filter.Eventually.of_forall Set.Ioc_subset_Ioi_self)
      calc ∑ m ∈ Finset.range N, f ((m + 2 : ℕ) : ℤ)
          ≤ ∑ m ∈ Finset.range N,
              ∫ x in ((m + 1 : ℕ) : ℝ)..((m + 2 : ℕ) : ℝ), Real.exp (-B * (x - 1) ^ 2) :=
            Finset.sum_le_sum fun m _ ↦ hterm m
        _ = ∫ y in (0 : ℝ)..(N : ℝ), Real.exp (-B * y ^ 2) := hsum_adj
        _ ≤ ∫ y in Set.Ioi (0 : ℝ), Real.exp (-B * y ^ 2) := hIoi
        _ = Real.sqrt (Real.pi / B) / 2 := integral_gaussian_Ioi B
    exact Real.tsum_le_of_sum_range_le (fun m ↦ (Real.exp_pos _).le) hpartial
  have htail_neg : ∑' m : ℕ, f (-((m + 1 : ℕ) : ℤ)) ≤ Real.sqrt (Real.pi / B) / 2 := by
    have hpartial : ∀ N : ℕ,
        ∑ m ∈ Finset.range N, f (-((m + 1 : ℕ) : ℤ)) ≤ Real.sqrt (Real.pi / B) / 2 := by
      intro N
      have hterm : ∀ m : ℕ,
          f (-((m + 1 : ℕ) : ℤ)) ≤
            ∫ x in (-((m + 1 : ℕ) : ℝ))..(-(m : ℝ)), Real.exp (-B * x ^ 2) := by
        intro m
        have hle_interval : ∀ x ∈ Set.Icc (-((m + 1 : ℕ) : ℝ)) (-(m : ℝ)),
            f (-((m + 1 : ℕ) : ℤ)) ≤ Real.exp (-B * x ^ 2) := by
          intro x hx; dsimp [f]; apply Real.exp_le_exp.mpr
          have hx_nonpos : x ≤ 0 := hx.2.trans (by linarith [show (0 : ℝ) ≤ m from by positivity])
          have hneg_lb : 0 ≤ -x := neg_nonneg.mpr hx_nonpos
          have hneg_ub : -x ≤ -((-((m + 1 : ℕ) : ℤ) : ℝ) - θ') := by
            have hx1 : -((m + 1 : ℕ) : ℝ) ≤ x := hx.1; push_cast at hx1 ⊢; linarith
          have hsq := pow_le_pow_left₀ hneg_lb hneg_ub 2
          push_cast at hsq ⊢
          rw [show x ^ 2 = (-x) ^ 2 by ring,
            show (-((m : ℝ) + 1) - θ') ^ 2 = (-(-((m : ℝ) + 1) - θ')) ^ 2 by ring]
          nlinarith
        have hconst :
            ∫ _ in (-((m + 1 : ℕ) : ℝ))..(-(m : ℝ)), f (-((m + 1 : ℕ) : ℤ)) =
              f (-((m + 1 : ℕ) : ℤ)) := by
          simp only [intervalIntegral.integral_const, smul_eq_mul]; push_cast; ring
        rw [← hconst]
        exact intervalIntegral.integral_mono_on (by push_cast; linarith) intervalIntegrable_const
          (Continuous.intervalIntegrable (by fun_prop) _ _) hle_interval
      have hsum_adj :
          ∑ m ∈ Finset.range N,
            ∫ x in (-((m + 1 : ℕ) : ℝ))..(-(m : ℝ)), Real.exp (-B * x ^ 2) =
            ∫ y in (0 : ℝ)..(N : ℝ), Real.exp (-B * y ^ 2) := by
        have hrev : ∀ m : ℕ,
            ∫ x in (-((m + 1 : ℕ) : ℝ))..(-(m : ℝ)), Real.exp (-B * x ^ 2) =
              ∫ y in (m : ℝ)..((m : ℝ) + 1), Real.exp (-B * y ^ 2) := by
          intro m
          have hcomp := intervalIntegral.integral_comp_neg (fun y : ℝ ↦ Real.exp (-B * y ^ 2))
            (a := (m : ℝ)) (b := (m : ℝ) + 1)
          simpa [Nat.cast_add, Nat.cast_one] using hcomp.symm
        simp_rw [hrev]
        have hadj := intervalIntegral.sum_integral_adjacent_intervals (n := N)
          (a := fun m : ℕ ↦ (m : ℝ)) (f := fun y : ℝ ↦ Real.exp (-B * y ^ 2))
          (fun m _ ↦ Continuous.intervalIntegrable (μ := volume) (by fun_prop) _ _)
        simpa [Nat.cast_add, Nat.cast_one] using hadj
      have hIoi : ∫ y in (0 : ℝ)..(N : ℝ), Real.exp (-B * y ^ 2) ≤
          ∫ y in Set.Ioi (0 : ℝ), Real.exp (-B * y ^ 2) := by
        rw [intervalIntegral.integral_of_le (by positivity)]
        exact setIntegral_mono_set (integrable_exp_neg_mul_sq hB).integrableOn
          (ae_of_all _ fun _ ↦ Real.exp_nonneg _)
          (Filter.Eventually.of_forall Set.Ioc_subset_Ioi_self)
      calc ∑ m ∈ Finset.range N, f (-((m + 1 : ℕ) : ℤ))
          ≤ ∑ m ∈ Finset.range N,
              ∫ x in (-((m + 1 : ℕ) : ℝ))..(-(m : ℝ)), Real.exp (-B * x ^ 2) :=
            Finset.sum_le_sum fun m _ ↦ hterm m
        _ = ∫ y in (0 : ℝ)..(N : ℝ), Real.exp (-B * y ^ 2) := hsum_adj
        _ ≤ ∫ y in Set.Ioi (0 : ℝ), Real.exp (-B * y ^ 2) := hIoi
        _ = Real.sqrt (Real.pi / B) / 2 := integral_gaussian_Ioi B
    exact Real.tsum_le_of_sum_range_le (fun m ↦ (Real.exp_pos _).le) hpartial
  linarith [hsplit_int, hf0, hf1, htail_pos, htail_neg]

private lemma linear_diophantine_param {a₀ b₀ : ℕ} (ha₀ : 1 ≤ a₀) (hgcd : Nat.gcd a₀ b₀ = 1)
    (z₀ : ℤ) :
    ∃ x₀ y₀ : ℤ, ∀ x y : ℤ,
      (b₀ : ℤ) * x - (a₀ : ℤ) * y = z₀ ↔
        ∃ k : ℤ, x = x₀ + (a₀ : ℤ) * k ∧ y = y₀ + (b₀ : ℤ) * k := by
  have hbez := Int.gcd_eq_gcd_ab (b₀ : ℤ) (a₀ : ℤ)
  have hgcd_int : (Int.gcd (b₀ : ℤ) (a₀ : ℤ) : ℤ) = 1 := by
    simp [Int.gcd_natCast_natCast, Nat.gcd_comm, hgcd]
  rw [hgcd_int] at hbez
  let x₀ : ℤ := Int.gcdA (b₀ : ℤ) (a₀ : ℤ) * z₀
  let y₀ : ℤ := -(Int.gcdB (b₀ : ℤ) (a₀ : ℤ) * z₀)
  refine ⟨x₀, y₀, fun x y ↦ ?_⟩
  have hsol : (b₀ : ℤ) * x₀ - (a₀ : ℤ) * y₀ = z₀ := by
    dsimp [x₀, y₀]; linear_combination z₀ * hbez.symm
  constructor
  · intro hxy
    have hdiff : (b₀ : ℤ) * (x - x₀) = (a₀ : ℤ) * (y - y₀) := by linarith
    have hcop : IsCoprime (a₀ : ℤ) (b₀ : ℤ) := by
      rw [Int.isCoprime_iff_gcd_eq_one]; simpa using hgcd
    have hdvd : (a₀ : ℤ) ∣ x - x₀ := hcop.dvd_of_dvd_mul_left ⟨y - y₀, by linarith⟩
    obtain ⟨k, hk⟩ := hdvd
    refine ⟨k, by linarith, ?_⟩
    have ha_ne : (a₀ : ℤ) ≠ 0 := by omega
    have hmul : (a₀ : ℤ) * (y - y₀) = (a₀ : ℤ) * ((b₀ : ℤ) * k) := by
      calc (a₀ : ℤ) * (y - y₀) = (b₀ : ℤ) * (x - x₀) := hdiff.symm
        _ = (b₀ : ℤ) * ((a₀ : ℤ) * k) := by rw [hk]
        _ = (a₀ : ℤ) * ((b₀ : ℤ) * k) := by ring
    linarith [mul_left_cancel₀ ha_ne hmul]
  · rintro ⟨k, rfl, rfl⟩; linear_combination hsol

/-- **Weighted point-mass bound**: for `h, q, r, a, b ≥ 1` and independent variables
`U_1, ..., U_q, V_1, ..., V_r` uniformly distributed on `{-h, ..., h}`, the point probability
`P(b ∑ j, U_j - a ∑ k, V_k = z)` is bounded by
`C * (1 / (h² √(qr)) + gcd(a, b) / (h √(a² r + b² q)))` for an absolute constant `C > 0`. -/
theorem weightedUniformSums_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        {h q r a b : ℕ}, 1 ≤ h → 1 ≤ q → 1 ≤ r → 1 ≤ a → 1 ≤ b →
        ∀ {U : Fin q → Ω → ℤ} {V : Fin r → Ω → ℤ},
        ((∀ j, Measurable (U j)) ∧ (∀ k, Measurable (V k))) →
        ProbabilityTheory.iIndepFun (Sum.elim U V) μ →
        (∀ j, μ.map (U j) = uniformSymmMeasure h) →
        (∀ k, μ.map (V k) = uniformSymmMeasure h) →
        ∀ z : ℤ,
        μ.real {ω | (b : ℤ) * (∑ j, U j ω) - (a : ℤ) * (∑ k, V k ω) = z} ≤
          C * (1 / ((h : ℝ) ^ 2 * Real.sqrt ((q : ℝ) * (r : ℝ))) +
            ((Nat.gcd a b : ℕ) : ℝ) /
              ((h : ℝ) * Real.sqrt ((a : ℝ) ^ 2 * (r : ℝ) + (b : ℝ) ^ 2 * (q : ℝ)))) := by
  obtain ⟨c, C₀, hc, hC₀, hgauss⟩ := localGaussian_bound
  let C : ℝ := max (2 * C₀ ^ 2) (C₀ ^ 2 * Real.sqrt (Real.pi / c))
  refine ⟨C, lt_of_lt_of_le (by positivity) (le_max_left _ _), ?_⟩
  intro Ω _ μ _ h q r a b hh hq hr ha hb U V hUV_meas hUV_indep hU_law hV_law z
  let D : ℕ := Nat.gcd a b
  have hD_pos : 0 < D := Nat.gcd_pos_of_pos_left b (by omega)
  let a₀ : ℕ := a / D
  let b₀ : ℕ := b / D
  have ha_eq : a = D * a₀ := (Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)).symm
  have hb_eq : b = D * b₀ := (Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)).symm
  have ha₀_pos : 1 ≤ a₀ := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left a b)) hD_pos
  have hb₀_pos : 1 ≤ b₀ := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right a b)) hD_pos
  have hgcd0 : Nat.gcd a₀ b₀ = 1 := Nat.coprime_div_gcd_div_gcd hD_pos
  by_cases hdvd : (D : ℤ) ∣ z
  · obtain ⟨z₀, hz₀⟩ := hdvd
    obtain ⟨x₀, y₀, hparam⟩ := linear_diophantine_param ha₀_pos hgcd0 z₀
    let S : Ω → ℤ := fun ω ↦ ∑ j, U j ω
    let T : Ω → ℤ := fun ω ↦ ∑ k, V k ω
    have hS_meas : Measurable S := Finset.measurable_sum Finset.univ fun j _ ↦ hUV_meas.1 j
    have hT_meas : Measurable T := Finset.measurable_sum Finset.univ fun k _ ↦ hUV_meas.2 k
    let E : ℤ → Set Ω := fun k ↦
      {ω | S ω = x₀ + (a₀ : ℤ) * k} ∩ {ω | T ω = y₀ + (b₀ : ℤ) * k}
    have hev : {ω | (b : ℤ) * S ω - (a : ℤ) * T ω = z} = ⋃ k : ℤ, E k := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, E]
      have hD_ne : (D : ℤ) ≠ 0 := by exact_mod_cast hD_pos.ne'
      have hred : (b : ℤ) * S ω - (a : ℤ) * T ω = z ↔
          (b₀ : ℤ) * S ω - (a₀ : ℤ) * T ω = z₀ := by
        rw [ha_eq, hb_eq, hz₀]; push_cast
        exact ⟨fun hmul ↦ mul_left_cancel₀ hD_ne (by linarith),
          fun hmul ↦ by linear_combination (D : ℤ) * hmul⟩
      exact hred.trans (hparam (S ω) (T ω))
    have hdisj : Pairwise (fun k₁ k₂ ↦ Disjoint (E k₁) (E k₂)) := by
      intro k₁ k₂ hne; rw [Set.disjoint_left]; intro ω h1 h2
      have hx1 : S ω = x₀ + (a₀ : ℤ) * k₁ := h1.1
      have hx2 : S ω = x₀ + (a₀ : ℤ) * k₂ := h2.1
      have ha₀_ne : (a₀ : ℤ) ≠ 0 := by exact_mod_cast (by omega : a₀ ≠ 0)
      exact hne (mul_left_cancel₀ ha₀_ne (by linarith))
    have hE_meas : ∀ k : ℤ, MeasurableSet (E k) := fun k ↦
      ((measurableSet_singleton _).preimage hS_meas).inter
        ((measurableSet_singleton _).preimage hT_meas)
    have htsum_eq : μ.real {ω | (b : ℤ) * S ω - (a : ℤ) * T ω = z} =
        ∑' k : ℤ, μ.real (E k) := by
      rw [hev, measureReal_def, measure_iUnion hdisj hE_meas,
        ENNReal.tsum_toReal_eq (fun k ↦ measure_ne_top μ (E k))]
      rfl
    have hindep_ST : IndepFun S T μ := by
      let S_idx : Finset (Fin q ⊕ Fin r) := Finset.univ.image Sum.inl
      let T_idx : Finset (Fin q ⊕ Fin r) := Finset.univ.image Sum.inr
      have hST_disj : Disjoint S_idx T_idx := by
        rw [Finset.disjoint_left]; intro x hxS hxT
        simp only [S_idx, T_idx, Finset.mem_image, Finset.mem_univ, true_and] at hxS hxT
        obtain ⟨j, rfl⟩ := hxS; obtain ⟨k, hk⟩ := hxT; cases hk
      have hUV_meas' : ∀ i : Fin q ⊕ Fin r, Measurable (Sum.elim U V i) := by
        rintro (j | k); exacts [hUV_meas.1 j, hUV_meas.2 k]
      have hind_fin := hUV_indep.indepFun_finset S_idx T_idx hST_disj hUV_meas'
      let φ : (S_idx → ℤ) → ℤ := fun f ↦ ∑ j : Fin q, f ⟨Sum.inl j, by simp [S_idx]⟩
      let ψ : (T_idx → ℤ) → ℤ := fun g ↦ ∑ k : Fin r, g ⟨Sum.inr k, by simp [T_idx]⟩
      have hφ : Measurable φ := Finset.measurable_sum Finset.univ fun j _ ↦ measurable_pi_apply _
      have hψ : Measurable ψ := Finset.measurable_sum Finset.univ fun k _ ↦ measurable_pi_apply _
      have hind_comp := hind_fin.comp hφ hψ
      have hS_eq : φ ∘ (fun a i ↦ Sum.elim U V (i : Fin q ⊕ Fin r) a) = S := by
        ext ω; simp [φ, S]
      have hT_eq : ψ ∘ (fun a i ↦ Sum.elim U V (i : Fin q ⊕ Fin r) a) = T := by
        ext ω; simp [ψ, T]
      simpa [hS_eq, hT_eq] using hind_comp
    have hU_indep : iIndepFun U μ := hUV_indep.precomp (f := Sum.elim U V) Sum.inl_injective
    have hV_indep : iIndepFun V μ := hUV_indep.precomp (f := Sum.elim U V) Sum.inr_injective
    have hterm_le : ∀ k : ℤ,
        μ.real (E k) ≤
          (C₀ ^ 2 / ((h : ℝ) ^ 2 * Real.sqrt ((q : ℝ) * (r : ℝ)))) *
            Real.exp (-c * (((x₀ + (a₀ : ℤ) * k : ℤ) : ℝ) ^ 2 / ((h : ℝ) ^ 2 * (q : ℝ)) +
              ((y₀ + (b₀ : ℤ) * k : ℤ) : ℝ) ^ 2 / ((h : ℝ) ^ 2 * (r : ℝ)))) := by
      intro k
      have hinter : μ (E k) =
          μ (S ⁻¹' {x₀ + (a₀ : ℤ) * k}) * μ (T ⁻¹' {y₀ + (b₀ : ℤ) * k}) :=
        hindep_ST.measure_inter_preimage_eq_mul _ _
          (measurableSet_singleton _) (measurableSet_singleton _)
      have hinter_real : μ.real (E k) =
          μ.real {ω | S ω = x₀ + (a₀ : ℤ) * k} * μ.real {ω | T ω = y₀ + (b₀ : ℤ) * k} := by
        rw [measureReal_def, hinter, ENNReal.toReal_mul]; rfl
      have hS_bnd := hgauss hh hq hUV_meas.1 hU_indep hU_law (x₀ + (a₀ : ℤ) * k)
      have hT_bnd := hgauss hh hr hUV_meas.2 hV_indep hV_law (y₀ + (b₀ : ℤ) * k)
      rw [hinter_real]
      calc μ.real {ω | S ω = x₀ + (a₀ : ℤ) * k} * μ.real {ω | T ω = y₀ + (b₀ : ℤ) * k}
          ≤ ((C₀ / ((h : ℝ) * Real.sqrt (q : ℝ))) *
              Real.exp (-c * ((x₀ + (a₀ : ℤ) * k : ℤ) : ℝ) ^ 2 / ((h : ℝ) ^ 2 * (q : ℝ)))) *
            ((C₀ / ((h : ℝ) * Real.sqrt (r : ℝ))) *
              Real.exp (-c * ((y₀ + (b₀ : ℤ) * k : ℤ) : ℝ) ^ 2 / ((h : ℝ) ^ 2 * (r : ℝ)))) :=
            mul_le_mul hS_bnd hT_bnd measureReal_nonneg (by positivity)
        _ = (C₀ ^ 2 / ((h : ℝ) ^ 2 * Real.sqrt ((q : ℝ) * (r : ℝ)))) *
              Real.exp (-c * (((x₀ + (a₀ : ℤ) * k : ℤ) : ℝ) ^ 2 / ((h : ℝ) ^ 2 * (q : ℝ)) +
                ((y₀ + (b₀ : ℤ) * k : ℤ) : ℝ) ^ 2 / ((h : ℝ) ^ 2 * (r : ℝ)))) := by
            rw [Real.sqrt_mul (by positivity), mul_mul_mul_comm, ← Real.exp_add]
            congr 1
            · ring
            · congr 1; ring
    let A : ℝ := ((a₀ : ℝ) ^ 2 * (r : ℝ) + (b₀ : ℝ) ^ 2 * (q : ℝ)) /
      ((h : ℝ) ^ 2 * (q : ℝ) * (r : ℝ))
    have hA_pos : 0 < A := by dsimp [A]; positivity
    let θ : ℝ := -(((a₀ : ℝ) * (x₀ : ℝ) * (r : ℝ) + (b₀ : ℝ) * (y₀ : ℝ) * (q : ℝ)) /
      ((a₀ : ℝ) ^ 2 * (r : ℝ) + (b₀ : ℝ) ^ 2 * (q : ℝ)))
    have hquad_le : ∀ k : ℤ,
        A * ((k : ℝ) - θ) ^ 2 ≤
          ((x₀ + (a₀ : ℤ) * k : ℤ) : ℝ) ^ 2 / ((h : ℝ) ^ 2 * (q : ℝ)) +
            ((y₀ + (b₀ : ℤ) * k : ℤ) : ℝ) ^ 2 / ((h : ℝ) ^ 2 * (r : ℝ)) := by
      intro k
      have hden2 : (0 : ℝ) < (a₀ : ℝ) ^ 2 * (r : ℝ) + (b₀ : ℝ) ^ 2 * (q : ℝ) := by positivity
      have hident :
          ((x₀ + (a₀ : ℤ) * k : ℤ) : ℝ) ^ 2 / ((h : ℝ) ^ 2 * (q : ℝ)) +
              ((y₀ + (b₀ : ℤ) * k : ℤ) : ℝ) ^ 2 / ((h : ℝ) ^ 2 * (r : ℝ)) -
            A * ((k : ℝ) - θ) ^ 2 =
          ((q : ℝ) * (r : ℝ) * ((b₀ : ℝ) * (x₀ : ℝ) - (a₀ : ℝ) * (y₀ : ℝ)) ^ 2) /
            (((h : ℝ) ^ 2 * (q : ℝ) * (r : ℝ)) *
              ((a₀ : ℝ) ^ 2 * (r : ℝ) + (b₀ : ℝ) ^ 2 * (q : ℝ))) := by
        dsimp [A, θ]; push_cast
        have hh_ne : (h : ℝ) ≠ 0 := by exact_mod_cast (by omega : h ≠ 0)
        have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
        have hr_ne : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
        have hden2_ne : (a₀ : ℝ) ^ 2 * (r : ℝ) + (b₀ : ℝ) ^ 2 * (q : ℝ) ≠ 0 := hden2.ne'
        field_simp; ring
      have hdiff_nonneg :
          0 ≤ ((x₀ + (a₀ : ℤ) * k : ℤ) : ℝ) ^ 2 / ((h : ℝ) ^ 2 * (q : ℝ)) +
            ((y₀ + (b₀ : ℤ) * k : ℤ) : ℝ) ^ 2 / ((h : ℝ) ^ 2 * (r : ℝ)) -
              A * ((k : ℝ) - θ) ^ 2 := by rw [hident]; positivity
      linarith
    let K : ℝ := C₀ ^ 2 / ((h : ℝ) ^ 2 * Real.sqrt ((q : ℝ) * (r : ℝ)))
    have hK_nonneg : 0 ≤ K := by dsimp [K]; positivity
    have hterm_exp : ∀ k : ℤ, μ.real (E k) ≤ K * Real.exp (-(c * A) * ((k : ℝ) - θ) ^ 2) := by
      intro k
      refine (hterm_le k).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hK_nonneg)
      have hk := mul_le_mul_of_nonneg_left (hquad_le k) hc.le
      linarith
    have hsumm_lhs : Summable fun k : ℤ ↦ μ.real (E k) := by
      have htsum_ne : ∑' k : ℤ, μ (E k) ≠ ∞ := by
        rw [← measure_iUnion hdisj hE_meas]; exact measure_ne_top μ _
      exact ENNReal.summable_toReal htsum_ne
    have hsumm_rhs : Summable fun k : ℤ ↦ K * Real.exp (-(c * A) * ((k : ℝ) - θ) ^ 2) :=
      (summable_exp_neg_mul_sub_sq (mul_pos hc hA_pos) θ).mul_left K
    have hsum_le :
        μ.real {ω | (b : ℤ) * S ω - (a : ℤ) * T ω = z} ≤
          K * (2 + Real.sqrt (Real.pi / (c * A))) := by
      rw [htsum_eq]
      calc ∑' k : ℤ, μ.real (E k)
          ≤ ∑' k : ℤ, K * Real.exp (-(c * A) * ((k : ℝ) - θ) ^ 2) :=
            hsumm_lhs.tsum_le_tsum hterm_exp hsumm_rhs
        _ = K * ∑' k : ℤ, Real.exp (-(c * A) * ((k : ℝ) - θ) ^ 2) := tsum_mul_left
        _ ≤ K * (2 + Real.sqrt (Real.pi / (c * A))) :=
            mul_le_mul_of_nonneg_left (tsum_exp_neg_mul_sub_sq_le (mul_pos hc hA_pos) θ) hK_nonneg
    have hsecond :
        K * Real.sqrt (Real.pi / (c * A)) =
          (C₀ ^ 2 * Real.sqrt (Real.pi / c)) *
            ((D : ℝ) / ((h : ℝ) * Real.sqrt ((a : ℝ) ^ 2 * (r : ℝ) + (b : ℝ) ^ 2 * (q : ℝ)))) := by
      have hden_sqrt :
          (h : ℝ) ^ 2 * Real.sqrt ((q : ℝ) * (r : ℝ)) * Real.sqrt A =
            (h : ℝ) * Real.sqrt ((a₀ : ℝ) ^ 2 * (r : ℝ) + (b₀ : ℝ) ^ 2 * (q : ℝ)) := by
        have hA_eq : Real.sqrt A =
            Real.sqrt ((a₀ : ℝ) ^ 2 * (r : ℝ) + (b₀ : ℝ) ^ 2 * (q : ℝ)) /
              ((h : ℝ) * Real.sqrt ((q : ℝ) * (r : ℝ))) := by
          have hA_rw : A = ((a₀ : ℝ) ^ 2 * (r : ℝ) + (b₀ : ℝ) ^ 2 * (q : ℝ)) /
              ((h : ℝ) ^ 2 * ((q : ℝ) * (r : ℝ))) := by dsimp [A]; ring
          rw [hA_rw, Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
            Real.sqrt_sq (by positivity)]
        rw [hA_eq]
        have hh_ne : (h : ℝ) ≠ 0 := by exact_mod_cast (by omega : h ≠ 0)
        have hqr_ne : Real.sqrt ((q : ℝ) * (r : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        field_simp
      have hD_sqrt :
          Real.sqrt ((a : ℝ) ^ 2 * (r : ℝ) + (b : ℝ) ^ 2 * (q : ℝ)) =
            (D : ℝ) * Real.sqrt ((a₀ : ℝ) ^ 2 * (r : ℝ) + (b₀ : ℝ) ^ 2 * (q : ℝ)) := by
        have hrew : (a : ℝ) ^ 2 * (r : ℝ) + (b : ℝ) ^ 2 * (q : ℝ) =
            (D : ℝ) ^ 2 * ((a₀ : ℝ) ^ 2 * (r : ℝ) + (b₀ : ℝ) ^ 2 * (q : ℝ)) := by
          rw [ha_eq, hb_eq]; push_cast; ring
        rw [hrew, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
      have hcA : Real.sqrt (Real.pi / (c * A)) = Real.sqrt (Real.pi / c) / Real.sqrt A := by
        rw [div_mul_eq_div_div, Real.sqrt_div (by positivity)]
      rw [hcA]; dsimp [K]; rw [hD_sqrt]
      have hD_ne : (D : ℝ) ≠ 0 := by exact_mod_cast hD_pos.ne'
      have hs0_ne : Real.sqrt ((a₀ : ℝ) ^ 2 * (r : ℝ) + (b₀ : ℝ) ^ 2 * (q : ℝ)) ≠ 0 :=
        (Real.sqrt_pos.mpr (by positivity)).ne'
      have hh_ne : (h : ℝ) ≠ 0 := by exact_mod_cast (by omega : h ≠ 0)
      calc (C₀ ^ 2 / ((h : ℝ) ^ 2 * Real.sqrt ((q : ℝ) * (r : ℝ)))) *
              (Real.sqrt (Real.pi / c) / Real.sqrt A)
          = (C₀ ^ 2 * Real.sqrt (Real.pi / c)) /
              ((h : ℝ) ^ 2 * Real.sqrt ((q : ℝ) * (r : ℝ)) * Real.sqrt A) := by ring
        _ = (C₀ ^ 2 * Real.sqrt (Real.pi / c)) /
              ((h : ℝ) * Real.sqrt ((a₀ : ℝ) ^ 2 * (r : ℝ) + (b₀ : ℝ) ^ 2 * (q : ℝ))) := by
            rw [hden_sqrt]
        _ = (C₀ ^ 2 * Real.sqrt (Real.pi / c)) * ((D : ℝ) / ((h : ℝ) *
              ((D : ℝ) * Real.sqrt ((a₀ : ℝ) ^ 2 * (r : ℝ) + (b₀ : ℝ) ^ 2 * (q : ℝ))))) := by
            field_simp
    calc μ.real {ω | (b : ℤ) * S ω - (a : ℤ) * T ω = z}
        ≤ K * 2 + K * Real.sqrt (Real.pi / (c * A)) := by linarith [hsum_le]
      _ = (2 * C₀ ^ 2) * (1 / ((h : ℝ) ^ 2 * Real.sqrt ((q : ℝ) * (r : ℝ)))) +
            (C₀ ^ 2 * Real.sqrt (Real.pi / c)) * ((D : ℝ) /
              ((h : ℝ) * Real.sqrt ((a : ℝ) ^ 2 * (r : ℝ) + (b : ℝ) ^ 2 * (q : ℝ)))) := by
          rw [hsecond]; dsimp [K]; ring
      _ ≤ C * (1 / ((h : ℝ) ^ 2 * Real.sqrt ((q : ℝ) * (r : ℝ)))) +
            C * ((D : ℝ) /
              ((h : ℝ) * Real.sqrt ((a : ℝ) ^ 2 * (r : ℝ) + (b : ℝ) ^ 2 * (q : ℝ)))) := by
          gcongr <;> [exact le_max_left _ _; exact le_max_right _ _]
      _ = C * (1 / ((h : ℝ) ^ 2 * Real.sqrt ((q : ℝ) * (r : ℝ))) +
            ((Nat.gcd a b : ℕ) : ℝ) /
              ((h : ℝ) * Real.sqrt ((a : ℝ) ^ 2 * (r : ℝ) + (b : ℝ) ^ 2 * (q : ℝ)))) := by ring
  · have hempty : {ω | (b : ℤ) * (∑ j, U j ω) - (a : ℤ) * (∑ k, V k ω) = z} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hEq; apply hdvd
      refine ⟨(b₀ : ℤ) * (∑ j, U j ω) - (a₀ : ℤ) * (∑ k, V k ω), ?_⟩
      rw [← hEq, ha_eq, hb_eq]; push_cast; ring
    rw [hempty, measureReal_empty]; positivity

end WeightedSums

end Papers.arxiv_2608_07906
