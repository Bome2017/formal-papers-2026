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
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.Calculus.Gradient

/-!
# Gaussian Kernel Rigidity

This module formalizes Theorem 2.2 of Lubukayi and Ntolo (`arXiv:2609.16497v1`, Section 2.1):
if a positive, differentiable, integrable kernel `K` on `EuclideanSpace ℝ (Fin d)` satisfies the
first-order Tweedie–Miyasawa identity `μ_K(λ, x) - x = σ^2 ∇ log L_K(λ, x)` on every finite
atomic measure `λ` (and already on all Dirac masses `δ_y`), then `K(u) = c * exp(-‖u‖^2 / (2 σ^2))`
with `c = K(0) > 0`.

## Main declarations

- `IsFiniteAtomicMeasure`, `isFiniteAtomicMeasure_def`, `dirac_isFiniteAtomicMeasure`: predicate
  characterizing finite non-negative atomic measures on `EuclideanSpace ℝ (Fin d)` and Dirac
  membership.
- `gaussian_rigidity_of_dirac`: Gaussian rigidity deduced from the first-order Tweedie–Miyasawa
  identity on Dirac point masses `Measure.dirac y`.
- `gaussian_rigidity`: Theorem 2.2 deducing `K(u) = c * gaussianKernel σ u` with `0 < c` from
  validity on all finite non-negative atomic measures.

## Source correspondence

- Section 2.1, Theorem 2.2 (`main.tex:125-145`): `IsFiniteAtomicMeasure`,
  `dirac_isFiniteAtomicMeasure`, `gaussian_rigidity_of_dirac`, `gaussian_rigidity`.
-/

public section

noncomputable section

open Finset MeasureTheory Real Set
open scoped BigOperators ENNReal Gradient RealInnerProductSpace

namespace Papers.arxiv_2609_16497

section GaussianRigidity

variable {d : ℕ}

/-- A non-negative measure `lam` on `EuclideanSpace ℝ (Fin d)` is a finite atomic measure if it
is a finite non-negative linear combination
`∑ i : Fin n, ENNReal.ofReal (c i) • Measure.dirac (y i)` of Dirac masses. -/
def IsFiniteAtomicMeasure (lam : Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ (n : ℕ) (c : Fin n → ℝ) (y : Fin n → EuclideanSpace ℝ (Fin d)),
    (∀ i, 0 ≤ c i) ∧ lam = ∑ i, ENNReal.ofReal (c i) • Measure.dirac (y i)

/-- Definitional unfolding of `IsFiniteAtomicMeasure`. -/
lemma isFiniteAtomicMeasure_def (lam : Measure (EuclideanSpace ℝ (Fin d))) :
    IsFiniteAtomicMeasure lam ↔
      ∃ (n : ℕ) (c : Fin n → ℝ) (y : Fin n → EuclideanSpace ℝ (Fin d)),
        (∀ i, 0 ≤ c i) ∧ lam = ∑ i, ENNReal.ofReal (c i) • Measure.dirac (y i) := by
  unfold IsFiniteAtomicMeasure; rfl

/-- Every Dirac mass `Measure.dirac y` is a finite non-negative atomic measure. -/
theorem dirac_isFiniteAtomicMeasure (y : EuclideanSpace ℝ (Fin d)) :
    IsFiniteAtomicMeasure (Measure.dirac y) := by
  refine ⟨1, fun _ ↦ 1, fun _ ↦ y, fun _ ↦ zero_le_one, ?_⟩
  simp

private lemma smoothedIntensity_dirac (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (y x : EuclideanSpace ℝ (Fin d)) :
    smoothedIntensity K (Measure.dirac y) x = K (x - y) := by
  rw [smoothedIntensity_def, integral_dirac]

private lemma localMean_dirac {K : EuclideanSpace ℝ (Fin d) → ℝ} (hK : ∀ u, 0 < K u)
    (y x : EuclideanSpace ℝ (Fin d)) :
    localMean K (Measure.dirac y) x = y := by
  rw [localMean_def, smoothedIntensity_dirac, integral_dirac,
    inv_smul_smul₀ (hK (x - y)).ne']

private lemma gradient_log_eq_of_dirac {σ : ℝ} (hσ : 0 < σ)
    {K : EuclideanSpace ℝ (Fin d) → ℝ} (hK : ∀ u, 0 < K u)
    (htweedie : ∀ x y : EuclideanSpace ℝ (Fin d),
      localMean K (Measure.dirac y) x - x =
        σ ^ 2 • gradient (fun z ↦ Real.log (smoothedIntensity K (Measure.dirac y) z)) x)
    (x : EuclideanSpace ℝ (Fin d)) :
    gradient (fun z ↦ Real.log (K z)) x = -(σ ^ 2)⁻¹ • x := by
  have h0 := htweedie x 0
  rw [localMean_dirac hK 0 x, zero_sub] at h0
  have hfun :
      (fun z ↦ Real.log (smoothedIntensity K (Measure.dirac (0 : EuclideanSpace ℝ (Fin d))) z)) =
      fun z ↦ Real.log (K z) := by
    ext z
    rw [smoothedIntensity_dirac, sub_zero]
  rw [hfun] at h0
  have hmul := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ (σ ^ 2)⁻¹ • v) h0
  rw [smul_smul, inv_mul_cancel₀ (by positivity), one_smul, smul_neg, ← neg_smul] at hmul
  exact hmul.symm

/-- Gaussian kernel rigidity from Dirac measures: if a positive differentiable kernel `K`
satisfies the first-order Tweedie–Miyasawa identity on every Dirac measure `Measure.dirac y`,
then `K u = K 0 * gaussianKernel σ u` for all `u`. -/
theorem gaussian_rigidity_of_dirac {σ : ℝ} (hσ : 0 < σ)
    {K : EuclideanSpace ℝ (Fin d) → ℝ} (hK : ∀ u, 0 < K u) (hKdiff : Differentiable ℝ K)
    (htweedie : ∀ x y : EuclideanSpace ℝ (Fin d),
      localMean K (Measure.dirac y) x - x =
        σ ^ 2 • gradient (fun z ↦ Real.log (smoothedIntensity K (Measure.dirac y) z)) x) :
    ∀ u : EuclideanSpace ℝ (Fin d), K u = K 0 * gaussianKernel σ u := by
  have hgrad : ∀ z : EuclideanSpace ℝ (Fin d),
      HasGradientAt (fun w ↦ Real.log (K w)) (-(σ ^ 2)⁻¹ • z) z := by
    intro z
    have hdiff_log : DifferentiableAt ℝ (fun w ↦ Real.log (K w)) z :=
      (hKdiff z).log (hK z).ne'
    have hg := hdiff_log.hasGradientAt
    rwa [gradient_log_eq_of_dirac hσ hK htweedie z] at hg
  intro u
  let g : ℝ → ℝ := fun t ↦ Real.log (K (t • u)) + t ^ 2 * (‖u‖ ^ 2 / (2 * σ ^ 2))
  have hg_deriv : ∀ t : ℝ, HasDerivAt g 0 t := by
    intro t
    have hline : HasDerivAt (fun s : ℝ ↦ s • u) u t := by
      simpa using (hasDerivAt_id t).smul_const u
    have hcomp : HasDerivAt (fun s : ℝ ↦ Real.log (K (s • u)))
        (inner ℝ (-(σ ^ 2)⁻¹ • (t • u)) u) t := by
      exact (hgrad (t • u)).hasFDerivAt.comp_hasDerivAt t hline
    have hquad : HasDerivAt (fun s : ℝ ↦ s ^ 2 * (‖u‖ ^ 2 / (2 * σ ^ 2)))
        ((2 * t ^ (2 - 1)) * (‖u‖ ^ 2 / (2 * σ ^ 2))) t :=
      (hasDerivAt_pow 2 t).mul_const (‖u‖ ^ 2 / (2 * σ ^ 2))
    have hsum := hcomp.add hquad
    have hzero : inner ℝ (-(σ ^ 2)⁻¹ • (t • u)) u +
        (2 * t ^ (2 - 1)) * (‖u‖ ^ 2 / (2 * σ ^ 2)) = 0 := by
      rw [inner_smul_left, inner_smul_left, real_inner_self_eq_norm_sq]
      simp only [conj_trivial]
      have hσne : σ ≠ 0 := hσ.ne'
      field_simp
      ring
    rwa [hzero] at hsum
  have hg_const : g 1 = g 0 :=
    is_const_of_deriv_eq_zero (fun t ↦ (hg_deriv t).differentiableAt)
      (fun t ↦ (hg_deriv t).deriv) 1 0
  dsimp only [g] at hg_const
  simp only [one_smul, one_pow, one_mul, zero_smul, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_mul, add_zero] at hg_const
  have hlog : Real.log (K u) = Real.log (K 0) + -‖u‖ ^ 2 / (2 * σ ^ 2) := by
    rw [neg_div]
    linarith
  calc K u
      = Real.exp (Real.log (K u)) := (Real.exp_log (hK u)).symm
    _ = Real.exp (Real.log (K 0) + -‖u‖ ^ 2 / (2 * σ ^ 2)) := by rw [hlog]
    _ = Real.exp (Real.log (K 0)) * Real.exp (-‖u‖ ^ 2 / (2 * σ ^ 2)) := Real.exp_add _ _
    _ = K 0 * gaussianKernel σ u := by rw [Real.exp_log (hK 0), gaussianKernel_def]

/-- Gaussian kernel rigidity (Theorem 2.2): if a positive, differentiable kernel `K` satisfies the
first-order Tweedie–Miyasawa identity for every finite atomic measure `lam` and every point `x`
with `0 < smoothedIntensity K lam x`, then `K` is a positive scalar multiple of `gaussianKernel σ`
(which is automatically integrable, so integrability of `K` need not be assumed separately). -/
theorem gaussian_rigidity {σ : ℝ} (hσ : 0 < σ)
    {K : EuclideanSpace ℝ (Fin d) → ℝ} (hK : ∀ u, 0 < K u) (hKdiff : Differentiable ℝ K)
    (htweedie : ∀ (lam : Measure (EuclideanSpace ℝ (Fin d))),
      IsFiniteAtomicMeasure lam →
      ∀ x : EuclideanSpace ℝ (Fin d), 0 < smoothedIntensity K lam x →
        localMean K lam x - x =
          σ ^ 2 • gradient (fun z ↦ Real.log (smoothedIntensity K lam z)) x) :
    ∃ c : ℝ, 0 < c ∧ ∀ u : EuclideanSpace ℝ (Fin d), K u = c * gaussianKernel σ u := by
  refine ⟨K 0, hK 0, gaussian_rigidity_of_dirac hσ hK hKdiff fun x y ↦ ?_⟩
  exact htweedie (Measure.dirac y) (dirac_isFiniteAtomicMeasure y) x
    (by rw [smoothedIntensity_dirac]; exact hK (x - y))

end GaussianRigidity

end Papers.arxiv_2609_16497
