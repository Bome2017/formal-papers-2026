module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rohan Hore, Rina Foygel Barber,
   "Distribution-free certificate of similarity between distributions with blurred total
   variation distance", arXiv:2602.05862 (v3), https://arxiv.org/abs/2602.05862. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Papers.arxiv_2602_05862.Defs
public import TauCeti.Probability.Process.EmpiricalMeasure

import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Empirical Measures, Sample Splitting, and Coordinate Perturbations

This module defines the i.i.d. product sampling laws (`iidLaw`, `twoSampleLaw`,
`randomizedSampleLaw`), empirical measures (`empMeasure`), half-split empirical measures
(`splitEmpMeasure1`, `splitEmpMeasure2`), single-coordinate perturbation identities for blurred TV,
and measurability of the empirical and half-split blurred TV functionals.

## Main declarations

- `Papers.«arxiv-2602.05862».iidLaw`, `twoSampleLaw`, `randomizedSampleLaw`
- `Papers.«arxiv-2602.05862».empMeasure`, `splitEmpMeasure1`, `splitEmpMeasure2`
- `Papers.«arxiv-2602.05862».blurredTvDist_empMeasure_update`,
  `Papers.«arxiv-2602.05862».blurredTvDist_empMeasure_update_le`
- `Papers.«arxiv-2602.05862».measurable_blurredTvDist_emp`,
  `Papers.«arxiv-2602.05862».measurable_blurredTvDist_emp_measure`,
  `Papers.«arxiv-2602.05862».measurable_blurredTvDist_splitEmp`

## Source correspondence

- `main.tex` (`arXiv:2602.05862v3`):
  - `\label{sec:in_blurred_TV_convergence}`: `empMeasure`, `splitEmpMeasure1`, `splitEmpMeasure2`.
  - `\label{app:proof_of_dfcb_fixed_h}`: `blurredTvDist_empMeasure_update`, split-sample updates.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set unitInterval
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2602_05862

section EmpiricalAndSampling

/-- The `n`-sample i.i.d. product law `P^n`. -/
def iidLaw {E : Type*} [MeasurableSpace E] (n : ℕ) (P : Measure E) : Measure (Fin n → E) :=
  Measure.pi fun _ : Fin n ↦ P

theorem iidLaw_def {E : Type*} [MeasurableSpace E] (n : ℕ) (P : Measure E) :
    iidLaw n P = Measure.pi fun _ : Fin n ↦ P := by
  rfl

instance isProbabilityMeasure_iidLaw {E : Type*} [MeasurableSpace E] (n : ℕ) (P : Measure E)
    [IsProbabilityMeasure P] : IsProbabilityMeasure (iidLaw n P) := by
  rw [iidLaw_def]; infer_instance

/-- The joint two-sample i.i.d. law `P^n × Q^m`. -/
def twoSampleLaw {E : Type*} [MeasurableSpace E] (n m : ℕ) (P Q : Measure E) :
    Measure ((Fin n → E) × (Fin m → E)) :=
  (iidLaw n P).prod (iidLaw m Q)

theorem twoSampleLaw_def {E : Type*} [MeasurableSpace E] (n m : ℕ) (P Q : Measure E) :
    twoSampleLaw n m P Q = (iidLaw n P).prod (iidLaw m Q) := by
  rfl

instance isProbabilityMeasure_twoSampleLaw {E : Type*} [MeasurableSpace E] (n m : ℕ)
    (P Q : Measure E) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    IsProbabilityMeasure (twoSampleLaw n m P Q) := by
  rw [twoSampleLaw_def]; infer_instance

/-- The randomized two-sample law `P^n × Q^m × Unif[0, 1]`. -/
def randomizedSampleLaw {E : Type*} [MeasurableSpace E] (n m : ℕ) (P Q : Measure E) :
    Measure (((Fin n → E) × (Fin m → E)) × I) :=
  (twoSampleLaw n m P Q).prod (volume : Measure I)

theorem randomizedSampleLaw_def {E : Type*} [MeasurableSpace E] (n m : ℕ) (P Q : Measure E) :
    randomizedSampleLaw n m P Q = (twoSampleLaw n m P Q).prod (volume : Measure I) := by
  rfl

instance isProbabilityMeasure_randomizedSampleLaw {E : Type*} [MeasurableSpace E] (n m : ℕ)
    (P Q : Measure E) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    IsProbabilityMeasure (randomizedSampleLaw n m P Q) := by
  rw [randomizedSampleLaw_def]; infer_instance

/-- The empirical measure `\widehat{P}_n = \frac{1}{n} \sum_{i=1}^n \delta_{X_i}` of a sample
`x : Fin n → E`, built directly from `TauCeti.Probability.empiricalFiniteMeasure`. -/
def empMeasure {E : Type*} [MeasurableSpace E] {n : ℕ} (x : Fin n → E) : Measure E :=
  (TauCeti.Probability.empiricalFiniteMeasure x : Measure E)

theorem empMeasure_def {E : Type*} [MeasurableSpace E] {n : ℕ} (x : Fin n → E) :
    empMeasure x = (TauCeti.Probability.empiricalFiniteMeasure x : Measure E) := by
  rfl

theorem isProbabilityMeasure_empMeasure {E : Type*} [MeasurableSpace E] {n : ℕ} (hn : 1 ≤ n)
    (x : Fin n → E) : IsProbabilityMeasure (empMeasure x) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.1 hn
  rw [empMeasure_def]
  infer_instance

theorem integral_empMeasure {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E]
    {n : ℕ} (x : Fin n → E) (f : E → ℝ) :
    ∫ y, f y ∂empMeasure x = (n : ℝ)⁻¹ * ∑ i : Fin n, f (x i) := by
  rw [empMeasure_def]
  simpa [Fintype.card_fin, smul_eq_mul] using
    TauCeti.Probability.integral_empiricalFiniteMeasure_of_measurableSingletonClass (x := x) f

/-- First half-split empirical measure `\widehat{P}_{n/2}^{(1)}` on the first `⌊n/2⌋` entries. -/
def splitEmpMeasure1 {E : Type*} [MeasurableSpace E] {n : ℕ} (x : Fin n → E) : Measure E :=
  empMeasure (fun i : Fin (n / 2) ↦ x ⟨i.1, lt_of_lt_of_le i.2 (Nat.div_le_self n 2)⟩)

theorem splitEmpMeasure1_def {E : Type*} [MeasurableSpace E] {n : ℕ} (x : Fin n → E) :
    splitEmpMeasure1 x =
      empMeasure (fun i : Fin (n / 2) ↦ x ⟨i.1, lt_of_lt_of_le i.2 (Nat.div_le_self n 2)⟩) := by
  rfl

/-- Second half-split empirical measure `\widehat{P}_{n/2}^{(2)}` on the remaining `⌈n/2⌉`
entries. -/
def splitEmpMeasure2 {E : Type*} [MeasurableSpace E] {n : ℕ} (x : Fin n → E) : Measure E :=
  empMeasure (fun i : Fin (n - n / 2) ↦
    x ⟨n / 2 + i.1, by have := i.2; have := Nat.div_le_self n 2; omega⟩)

theorem splitEmpMeasure2_def {E : Type*} [MeasurableSpace E] {n : ℕ} (x : Fin n → E) :
    splitEmpMeasure2 x = empMeasure (fun i : Fin (n - n / 2) ↦
      x ⟨n / 2 + i.1, by have := i.2; have := Nat.div_le_self n 2; omega⟩) := by
  rfl

theorem isProbabilityMeasure_splitEmpMeasure1 {E : Type*} [MeasurableSpace E] {n : ℕ}
    (hn : 2 ≤ n) (x : Fin n → E) : IsProbabilityMeasure (splitEmpMeasure1 x) := by
  rw [splitEmpMeasure1_def]
  exact isProbabilityMeasure_empMeasure (Nat.div_pos hn two_pos) _

theorem isProbabilityMeasure_splitEmpMeasure2 {E : Type*} [MeasurableSpace E] {n : ℕ}
    (hn : 2 ≤ n) (x : Fin n → E) : IsProbabilityMeasure (splitEmpMeasure2 x) := by
  rw [splitEmpMeasure2_def]
  exact isProbabilityMeasure_empMeasure (by omega) _

theorem splitEmpMeasure1_update_of_lt {E : Type*} [MeasurableSpace E] {n : ℕ}
    (x : Fin n → E) {i : Fin n} (hi : i.1 < n / 2) (v : E) :
    splitEmpMeasure1 (Function.update x i v) =
      empMeasure (Function.update
        (fun k : Fin (n / 2) ↦ x ⟨k.1, lt_of_lt_of_le k.2 (Nat.div_le_self n 2)⟩)
        ⟨i.1, hi⟩ v) := by
  classical
  rw [splitEmpMeasure1_def]
  congr 1; ext k
  simp only [Function.update_apply, Fin.ext_iff]

theorem splitEmpMeasure1_update_of_le {E : Type*} [MeasurableSpace E] {n : ℕ}
    (x : Fin n → E) {i : Fin n} (hi : n / 2 ≤ i.1) (v : E) :
    splitEmpMeasure1 (Function.update x i v) = splitEmpMeasure1 x := by
  classical
  rw [splitEmpMeasure1_def, splitEmpMeasure1_def]
  congr 1; ext k
  have hki : (⟨k.1, lt_of_lt_of_le k.2 (Nat.div_le_self n 2)⟩ : Fin n) ≠ i := by
    rw [ne_eq, Fin.ext_iff]
    exact Nat.ne_of_lt (lt_of_lt_of_le k.2 hi)
  simp [Function.update_of_ne hki]

theorem splitEmpMeasure2_update_of_lt {E : Type*} [MeasurableSpace E] {n : ℕ}
    (x : Fin n → E) {i : Fin n} (hi : i.1 < n / 2) (v : E) :
    splitEmpMeasure2 (Function.update x i v) = splitEmpMeasure2 x := by
  classical
  rw [splitEmpMeasure2_def, splitEmpMeasure2_def]
  congr 1; ext k
  have hki : (⟨n / 2 + k.1, by have := k.2; have := Nat.div_le_self n 2; omega⟩ : Fin n) ≠ i := by
    rw [ne_eq, Fin.ext_iff]
    dsimp only
    omega
  simp [Function.update_of_ne hki]

theorem splitEmpMeasure2_update_of_le {E : Type*} [MeasurableSpace E] {n : ℕ}
    (x : Fin n → E) {i : Fin n} (hi : n / 2 ≤ i.1) (v : E) :
    splitEmpMeasure2 (Function.update x i v) =
      empMeasure (Function.update
        (fun k : Fin (n - n / 2) ↦
          x ⟨n / 2 + k.1, by have := k.2; have := Nat.div_le_self n 2; omega⟩)
        ⟨i.1 - n / 2, by have := i.2; omega⟩ v) := by
  classical
  rw [splitEmpMeasure2_def]
  congr 1; ext k
  simp only [Function.update_apply, Fin.ext_iff]
  split_ifs with h1 h2
  · rfl
  · omega
  · omega
  · rfl

theorem blurredDensity_empMeasure {d n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    blurredDensity (empMeasure x) ψ h z =
      (n : ℝ)⁻¹ * ∑ i : Fin n, scaledKernel d ψ h (z - x i) := by
  rw [blurredDensity_def, integral_empMeasure]

/-- Replacing a single observation changes the empirical blurred TV by `n⁻¹` times the single-point
kernel translation distance. -/
theorem blurredTvDist_empMeasure_update {d n : ℕ} (hn : 1 ≤ n)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) (v : EuclideanSpace ℝ (Fin d))
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : IsKernel d ψ) {h : ℝ} (hh : 0 < h) :
    blurredTvDist (empMeasure (Function.update x i v)) (empMeasure x) ψ h =
      (n : ℝ)⁻¹ * blurredTvDist (Measure.dirac v) (Measure.dirac (x i)) ψ h := by
  classical
  have := isProbabilityMeasure_empMeasure hn (Function.update x i v)
  have := isProbabilityMeasure_empMeasure hn x
  have h1 : IsFiniteMeasure (empMeasure (Function.update x i v)) := inferInstance
  have h2 : IsFiniteMeasure (empMeasure x) := inferInstance
  rw [blurredTvDist_eq_half_integral_abs_sub _ _ hψ hh,
    blurredTvDist_eq_half_integral_abs_sub (Measure.dirac v) (Measure.dirac (x i)) hψ hh]
  have hdiff (z : EuclideanSpace ℝ (Fin d)) :
      |blurredDensity (empMeasure (Function.update x i v)) ψ h z -
          blurredDensity (empMeasure x) ψ h z| =
        (n : ℝ)⁻¹ * |blurredDensity (Measure.dirac v) ψ h z -
          blurredDensity (Measure.dirac (x i)) ψ h z| := by
    rw [blurredDensity_empMeasure, blurredDensity_empMeasure, ← mul_sub, ← Finset.sum_sub_distrib,
      Finset.sum_eq_single i (fun j _ hj ↦ by simp [Function.update_of_ne hj])
        (fun hi ↦ (hi (Finset.mem_univ i)).elim),
      Function.update_self, abs_mul, abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg n))]
    simp [blurredDensity_def, integral_dirac]
  simp_rw [hdiff, integral_const_mul]
  ring

theorem blurredTvDist_empMeasure_update_le {d n : ℕ} (hn : 1 ≤ n)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) (v : EuclideanSpace ℝ (Fin d))
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : IsKernel d ψ) {h : ℝ} (hh : 0 < h) :
    blurredTvDist (empMeasure (Function.update x i v)) (empMeasure x) ψ h ≤ (n : ℝ)⁻¹ := by
  rw [blurredTvDist_empMeasure_update hn x i v hψ hh]
  exact mul_le_of_le_one_right (inv_nonneg.2 (Nat.cast_nonneg n))
    (blurredTvDist_le_one _ _ hψ h)

/-- Two-sample empirical blurred TV `(x, y) ↦ \dtv^h(\Ph_n, \Qh_m)` is measurable for `h > 0`. -/
theorem measurable_blurredTvDist_emp {d n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : IsKernel d ψ) {h : ℝ} (hh : 0 < h) :
    Measurable fun p : (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin m → EuclideanSpace ℝ (Fin d)) ↦
      blurredTvDist (empMeasure p.1) (empMeasure p.2) ψ h := by
  have hk := isKernel_scaledKernel hψ hh
  have heq (p : (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin m → EuclideanSpace ℝ (Fin d))) :
      blurredTvDist (empMeasure p.1) (empMeasure p.2) ψ h =
        (1 / 2 : ℝ) * ∫ z, |(n : ℝ)⁻¹ * ∑ i : Fin n, scaledKernel d ψ h (z - p.1 i) -
          (m : ℝ)⁻¹ * ∑ j : Fin m, scaledKernel d ψ h (z - p.2 j)| ∂volume := by
    have := isProbabilityMeasure_empMeasure hn p.1
    have := isProbabilityMeasure_empMeasure hm p.2
    rw [blurredTvDist_eq_half_integral_abs_sub _ _ hψ hh]
    simp_rw [blurredDensity_empMeasure]
  have hjoint : StronglyMeasurable (Function.uncurry fun
      (p : (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin m → EuclideanSpace ℝ (Fin d)))
      (z : EuclideanSpace ℝ (Fin d)) ↦
        |(n : ℝ)⁻¹ * ∑ i : Fin n, scaledKernel d ψ h (z - p.1 i) -
          (m : ℝ)⁻¹ * ∑ j : Fin m, scaledKernel d ψ h (z - p.2 j)|) := by
    refine (continuous_abs.measurable.comp ?_).stronglyMeasurable
    refine Measurable.sub ?_ ?_
    · refine measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦ ?_)
      exact hk.measurable.comp (measurable_snd.sub
        ((measurable_pi_apply i).comp (measurable_fst.comp measurable_fst)))
    · refine measurable_const.mul (Finset.measurable_sum Finset.univ fun j _ ↦ ?_)
      exact hk.measurable.comp (measurable_snd.sub
        ((measurable_pi_apply j).comp (measurable_snd.comp measurable_fst)))
  have hmint :=
    (hjoint.integral_prod_right (ν := (volume : Measure (EuclideanSpace ℝ (Fin d))))).measurable
  have hmul : Measurable fun
      (p : (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin m → EuclideanSpace ℝ (Fin d))) ↦
      (1 / 2 : ℝ) * ∫ z, |(n : ℝ)⁻¹ * ∑ i : Fin n, scaledKernel d ψ h (z - p.1 i) -
        (m : ℝ)⁻¹ * ∑ j : Fin m, scaledKernel d ψ h (z - p.2 j)| ∂volume :=
    measurable_const.mul hmint
  convert hmul using 1
  ext p
  exact heq p

/-- One-sample empirical blurred TV `x ↦ \dtv^h(\Ph_n, P)` is measurable for `h > 0`. -/
theorem measurable_blurredTvDist_emp_measure {d n : ℕ} (hn : 1 ≤ n)
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure P]
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : IsKernel d ψ) {h : ℝ} (hh : 0 < h) :
    Measurable fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      blurredTvDist (empMeasure x) P ψ h := by
  have hk := isKernel_scaledKernel hψ hh
  have hmP := measurable_blurredDensity P hψ hh
  have heq (x : Fin n → EuclideanSpace ℝ (Fin d)) :
      blurredTvDist (empMeasure x) P ψ h =
        (1 / 2 : ℝ) * ∫ z, |(n : ℝ)⁻¹ * ∑ i : Fin n, scaledKernel d ψ h (z - x i) -
          blurredDensity P ψ h z| ∂volume := by
    have := isProbabilityMeasure_empMeasure hn x
    rw [blurredTvDist_eq_half_integral_abs_sub _ _ hψ hh]
    simp_rw [blurredDensity_empMeasure]
  have hjoint : StronglyMeasurable (Function.uncurry fun
      (x : Fin n → EuclideanSpace ℝ (Fin d))
      (z : EuclideanSpace ℝ (Fin d)) ↦
        |(n : ℝ)⁻¹ * ∑ i : Fin n, scaledKernel d ψ h (z - x i) -
          blurredDensity P ψ h z|) := by
    refine (continuous_abs.measurable.comp ?_).stronglyMeasurable
    refine Measurable.sub ?_ (hmP.comp measurable_snd)
    refine measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦ ?_)
    exact hk.measurable.comp (measurable_snd.sub ((measurable_pi_apply i).comp measurable_fst))
  have hmint :=
    (hjoint.integral_prod_right (ν := (volume : Measure (EuclideanSpace ℝ (Fin d))))).measurable
  have hmul : Measurable fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      (1 / 2 : ℝ) * ∫ z, |(n : ℝ)⁻¹ * ∑ i : Fin n, scaledKernel d ψ h (z - x i) -
        blurredDensity P ψ h z| ∂volume :=
    measurable_const.mul hmint
  convert hmul using 1
  ext x
  exact heq x

/-- Half-split empirical blurred TV `x ↦ \dtv^h(\Ph_{n/2}^{(1)}, \Ph_{n/2}^{(2)})` is measurable
for `n ≥ 2` and `h > 0`. -/
theorem measurable_blurredTvDist_splitEmp {d n : ℕ} (hn : 2 ≤ n)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : IsKernel d ψ) {h : ℝ} (hh : 0 < h) :
    Measurable fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      blurredTvDist (splitEmpMeasure1 x) (splitEmpMeasure2 x) ψ h := by
  have hpair := measurable_blurredTvDist_emp (Nat.div_pos hn two_pos)
    (by omega : 1 ≤ n - n / 2) hψ hh
  have hsplit : Measurable fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      ((fun i : Fin (n / 2) ↦ x ⟨i.1, lt_of_lt_of_le i.2 (Nat.div_le_self n 2)⟩),
       (fun i : Fin (n - n / 2) ↦
         x ⟨n / 2 + i.1, by have := i.2; have := Nat.div_le_self n 2; omega⟩)) :=
    (Measurable.of_eval fun _ ↦ measurable_pi_apply _).prodMk
      (Measurable.of_eval fun _ ↦ measurable_pi_apply _)
  exact hpair.comp hsplit

end EmpiricalAndSampling

end Papers.arxiv_2602_05862
