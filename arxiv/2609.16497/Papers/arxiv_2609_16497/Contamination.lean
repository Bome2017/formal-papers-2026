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

public import Papers.arxiv_2609_16497.GaussianMoments

import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Ridge Model, Proposition 6.1, and Exact Contamination Law (Theorem 6.2)

This module formalizes the Gaussian-profile ridge and uniform-background contamination models
of Lubukayi and Ntolo (`arXiv:2609.16497v1`, Section 6), Proposition 6.1 (clean ridge spectral
limits and half-threshold dimension recovery), and Theorem 6.2 (exact closed-form contamination
law at ridge points together with orthogonal-isometry and translation equivariance).

## Main declarations

- `subspaceGaussianDensity`, `subspaceGaussianMeasure`, `affineSubspaceGaussianMeasure`,
  `contaminationMeasure`: ridge measure with Gaussian normal profile of width `w` and surface
  density `η`, its orthogonal-isometry and translation pushforward, and its superposition with a
  homogeneous background of intensity `ρ_b`.
- `contaminationContrast`, `normalNormSpectrum`, `critContrast`, `closingScale`: contrast ratio
  `c(σ)` (Equation 10), normal normalized eigenvalue `s_N(σ)` (Equation 12), critical contrast
  threshold `χ_crit(q)` (Equation 13), and critical closing scale `σ_*`.
- `prop_6_1_subspace_spectrum`, `prop_6_1_dimCount_iff`, `prop_6_1_affine_equivariance`:
  Proposition 6.1 (clean ridge spectral limits, half-threshold dimension recovery iff `w ≤ σ`, and
  affine equivariance on arbitrary affine `m`-subspaces).
- `thm_6_2_contamination_law`, `thm_6_2_affine_equivariance`: Theorem 6.2 (exact closed-form
  contamination law at ridge points and orthogonal/translation equivariance).

## Source correspondence

- Section 6, Proposition 6.1 (`main.tex:339-345`): `prop_6_1_subspace_spectrum`,
  `prop_6_1_dimCount_iff`, `prop_6_1_affine_equivariance`.
- Section 6, Theorem 6.2 (`main.tex:347-390`): `contaminationContrast`, `normalNormSpectrum`,
  `thm_6_2_contamination_law`, `thm_6_2_affine_equivariance`.
- Section 6, Lemma 6.3 (`main.tex:391-415`): `critContrast`, `closingScale`.

## Formalization Notes

- Equation (13) (`main.tex:406`) writes `(2π)^{q/2} / (q + 2) * [2(q + 2)/q]^{q/2}`, omitting a
  factor of `(q + 2)^2 / 2` in the prefactor (and `main.tex:409` omits a factor of `1/2` in
  `3 * sqrt(12 * π)` for `q = 1`). From `h(u^*) = [q / (2(q + 2))]^{q/2} * 2 / (q + 2)` in
  Appendix A (`main.tex:675-678`), the exact threshold is
  `χ_crit(q) = ((2π)^{q/2} * (q + 2) / 2) * [2(q + 2)/q]^{q/2}`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Real Set
open scoped BigOperators ENNReal Matrix Topology

namespace Papers.arxiv_2609_16497

/-! ### 1. Subspace Ridge and Contamination Model Definitions (Section 6) -/

section ModelDefs

/-- Gaussian normal-profile density supported near the coordinate `m`-subspace
`{y | ∀ i, m ≤ i.val → y i = 0}` with surface density `η` and normal width `w`. -/
def subspaceGaussianDensity (d m : ℕ) (η w : ℝ) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  η * (2 * Real.pi * w ^ 2) ^ (-((d - m : ℕ) : ℝ) / 2) *
    Real.exp (-(∑ i : Fin d with m ≤ i.val, y i ^ 2) / (2 * w ^ 2))

/-- Definitional unfolding of `subspaceGaussianDensity`. -/
lemma subspaceGaussianDensity_def (d m : ℕ) (η w : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    subspaceGaussianDensity d m η w y =
      η * (2 * Real.pi * w ^ 2) ^ (-((d - m : ℕ) : ℝ) / 2) *
        Real.exp (-(∑ i : Fin d with m ≤ i.val, y i ^ 2) / (2 * w ^ 2)) := by
  unfold subspaceGaussianDensity; rfl

/-- Idealized measure supported near the coordinate `m`-subspace with Gaussian normal profile
of width `w` and surface density `η`. -/
def subspaceGaussianMeasure (d m : ℕ) (η w : ℝ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  volume.withDensity fun y ↦ ENNReal.ofReal (subspaceGaussianDensity d m η w y)

/-- Definitional unfolding of `subspaceGaussianMeasure`. -/
lemma subspaceGaussianMeasure_def (d m : ℕ) (η w : ℝ) :
    subspaceGaussianMeasure d m η w =
      volume.withDensity fun y ↦ ENNReal.ofReal (subspaceGaussianDensity d m η w y) := by
  unfold subspaceGaussianMeasure; rfl

/-- Pushforward of `subspaceGaussianMeasure` along a linear isometry `U` and translation `x_0`,
modeling an arbitrary affine `m`-subspace `x_0 + U(ℝ^m × {0})`. -/
def affineSubspaceGaussianMeasure (d m : ℕ) (η w : ℝ)
    (U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (x_0 : EuclideanSpace ℝ (Fin d)) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (subspaceGaussianMeasure d m η w).map fun y ↦ U y + x_0

/-- Definitional unfolding of `affineSubspaceGaussianMeasure`. -/
lemma affineSubspaceGaussianMeasure_def (d m : ℕ) (η w : ℝ)
    (U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (x_0 : EuclideanSpace ℝ (Fin d)) :
    affineSubspaceGaussianMeasure d m η w U x_0 =
      (subspaceGaussianMeasure d m η w).map fun y ↦ U y + x_0 := by
  unfold affineSubspaceGaussianMeasure; rfl

/-- Superposition of the Gaussian ridge measure with a homogeneous background of intensity `ρ_b`. -/
def contaminationMeasure (d m : ℕ) (η w ρ_b : ℝ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  subspaceGaussianMeasure d m η w + (ENNReal.ofReal ρ_b) • volume

/-- Definitional unfolding of `contaminationMeasure`. -/
lemma contaminationMeasure_def (d m : ℕ) (η w ρ_b : ℝ) :
    contaminationMeasure d m η w ρ_b =
      subspaceGaussianMeasure d m η w + (ENNReal.ofReal ρ_b) • volume := by
  unfold contaminationMeasure; rfl

/-- Effective ridge-to-background contrast `c(σ)` at smoothing scale `σ` (Equation 10). -/
def contaminationContrast (q : ℕ) (η ρ_b w σ : ℝ) : ℝ :=
  η / (ρ_b * (2 * Real.pi * (w ^ 2 + σ ^ 2)) ^ ((q : ℝ) / 2))

/-- Definitional unfolding of `contaminationContrast`. -/
lemma contaminationContrast_def (q : ℕ) (η ρ_b w σ : ℝ) :
    contaminationContrast q η ρ_b w σ =
      η / (ρ_b * (2 * Real.pi * (w ^ 2 + σ ^ 2)) ^ ((q : ℝ) / 2)) := by
  unfold contaminationContrast; rfl

/-- Closed-form normalized normal eigenvalue `s_N(σ)` under uniform background contamination
(Equation 12). -/
def normalNormSpectrum (q : ℕ) (η ρ_b w σ : ℝ) : ℝ :=
  (w ^ 2 + σ ^ 2 / (1 + contaminationContrast q η ρ_b w σ)) / (w ^ 2 + σ ^ 2)

/-- Definitional unfolding of `normalNormSpectrum`. -/
lemma normalNormSpectrum_def (q : ℕ) (η ρ_b w σ : ℝ) :
    normalNormSpectrum q η ρ_b w σ =
      (w ^ 2 + σ ^ 2 / (1 + contaminationContrast q η ρ_b w σ)) / (w ^ 2 + σ ^ 2) := by
  unfold normalNormSpectrum; rfl

/-- Critical dimensionless contrast threshold `χ_crit(q)` for codimension `q = d - m`
(Equation 13). -/
def critContrast (q : ℕ) : ℝ :=
  ((2 * Real.pi) ^ ((q : ℝ) / 2) * ((q : ℝ) + 2) / 2) *
    (2 * ((q : ℝ) + 2) / (q : ℝ)) ^ ((q : ℝ) / 2)

/-- Definitional unfolding of `critContrast`. -/
lemma critContrast_def (q : ℕ) :
    critContrast q =
      ((2 * Real.pi) ^ ((q : ℝ) / 2) * ((q : ℝ) + 2) / 2) *
        (2 * ((q : ℝ) + 2) / (q : ℝ)) ^ ((q : ℝ) / 2) := by
  unfold critContrast; rfl

/-- Critical closing scale `σ_* = w * √((q + 4) / q)` where the detection window closes at
critical contrast. -/
def closingScale (w : ℝ) (q : ℕ) : ℝ :=
  w * Real.sqrt (((q : ℝ) + 4) / (q : ℝ))

/-- Definitional unfolding of `closingScale`. -/
lemma closingScale_def (w : ℝ) (q : ℕ) :
    closingScale w q = w * Real.sqrt (((q : ℝ) + 4) / (q : ℝ)) := by
  unfold closingScale; rfl

end ModelDefs

/-! ### 2. Kernel–Density Product and Measurability Helpers (Internal) -/

section DensityHelpers

private lemma normGaussianKernel_mul_subspaceDensity_eq {d m : ℕ} (hm : m ≤ d)
    {η w σ : ℝ} (hw : 0 < w) (hσ : 0 < σ) {x : EuclideanSpace ℝ (Fin d)}
    (hx : ∀ i : Fin d, m ≤ i.val → x i = 0) (y : EuclideanSpace ℝ (Fin d)) :
    normGaussianKernel d σ (x - y) * subspaceGaussianDensity d m η w y =
      η * (2 * Real.pi * (w ^ 2 + σ ^ 2)) ^ (-((d - m : ℕ) : ℝ) / 2) *
        (∏ i : Fin d, Real.sqrt
          (2 * Real.pi * (if m ≤ i.val then w ^ 2 * σ ^ 2 / (w ^ 2 + σ ^ 2) else σ ^ 2)))⁻¹ *
            gaussProd (fun i : Fin d ↦
              if m ≤ i.val then w ^ 2 * σ ^ 2 / (w ^ 2 + σ ^ 2) else σ ^ 2) x y := by
  let v : Fin d → ℝ := fun i ↦ if m ≤ i.val then w ^ 2 * σ ^ 2 / (w ^ 2 + σ ^ 2) else σ ^ 2
  have hnorm_sq : ‖x - y‖ ^ 2 = ∑ i : Fin d, (y i - x i) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, PiLp.sub_apply, sub_sq, sub_sq]
    ring
  rw [normGaussianKernel_def, gaussianKernel_def, subspaceGaussianDensity_def, hnorm_sq]
  have hv_sum : (∑ i : Fin d, (-(1 / (2 * v i)) * (y i - x i) ^ 2)) =
      -(∑ i : Fin d, (y i - x i) ^ 2) / (2 * σ ^ 2) -
        (∑ i : Fin d with m ≤ i.val, y i ^ 2) / (2 * w ^ 2) := by
    have hterm : ∀ i : Fin d, -(1 / (2 * v i)) * (y i - x i) ^ 2 =
        -((y i - x i) ^ 2 / (2 * σ ^ 2)) -
          (if m ≤ i.val then y i ^ 2 / (2 * w ^ 2) else 0) := by
      intro i; dsimp only [v]
      split_ifs with hi
      · rw [hx i hi, sub_zero]
        have hw0 : w ≠ 0 := hw.ne'
        have hσ0 : σ ≠ 0 := hσ.ne'
        have hws : w ^ 2 + σ ^ 2 ≠ 0 := by positivity
        field_simp; ring
      · have hσ0 : σ ≠ 0 := hσ.ne'
        field_simp; ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.sum_neg_distrib]
    rw [← Finset.sum_div, ← Finset.sum_div]
    ring
  have hexp_prod : gaussProd v x y =
      Real.exp (-(∑ i : Fin d, (y i - x i) ^ 2) / (2 * σ ^ 2)) *
        Real.exp (-(∑ i : Fin d with m ≤ i.val, y i ^ 2) / (2 * w ^ 2)) := by
    rw [gaussProd_def, ← Real.exp_sum, hv_sum, sub_eq_add_neg, Real.exp_add]
    congr 2; ring
  have hcard_lt : (Finset.univ.filter fun i : Fin d ↦ i.val < m).card = m := by
    let f : Fin m → Fin d := fun j ↦ ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩
    have hset : Finset.univ.filter (fun i : Fin d ↦ i.val < m) = Finset.univ.image f := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun hi ↦ ⟨⟨i.val, hi⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
    have hinj : Function.Injective f := fun a b hab ↦ Fin.ext (Fin.mk.inj hab)
    rw [hset, Finset.card_image_of_injective _ hinj, Finset.card_fin]
  have hcard_ge : (Finset.univ.filter fun i : Fin d ↦ m ≤ i.val).card = d - m := by
    have hbij : (Finset.univ.filter fun i : Fin d ↦ m ≤ i.val) =
        Finset.univ.filter fun i : Fin d ↦ ¬ i.val < m := by
      ext i; simp [not_lt]
    rw [hbij]
    have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin d)))
      (p := fun i : Fin d ↦ i.val < m)
    rw [Finset.card_univ, Fintype.card_fin, hcard_lt] at hsum
    exact Nat.eq_sub_of_add_eq' hsum
  have hcard_not_ge : (Finset.univ.filter fun i : Fin d ↦ ¬ m ≤ i.val).card = m := by
    have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin d)))
      (p := fun i : Fin d ↦ m ≤ i.val)
    rw [hcard_ge, Finset.card_univ, Fintype.card_fin] at hsum
    exact Nat.eq_sub_of_add_eq' hsum |>.trans (Nat.sub_sub_self hm)
  have hprod_sqrt : (∏ i : Fin d, Real.sqrt (2 * Real.pi * v i)) =
      (2 * Real.pi * (w ^ 2 * σ ^ 2 / (w ^ 2 + σ ^ 2))) ^ (((d - m : ℕ) : ℝ) / 2) *
        (2 * Real.pi * σ ^ 2) ^ ((m : ℝ) / 2) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin d ↦ m ≤ i.val)]
    have hp1 : (∏ i : Fin d with m ≤ i.val, Real.sqrt (2 * Real.pi * v i)) =
        (2 * Real.pi * (w ^ 2 * σ ^ 2 / (w ^ 2 + σ ^ 2))) ^ (((d - m : ℕ) : ℝ) / 2) := by
      have hc : ∀ i ∈ Finset.univ.filter (fun i : Fin d ↦ m ≤ i.val),
          Real.sqrt (2 * Real.pi * v i) =
            (2 * Real.pi * (w ^ 2 * σ ^ 2 / (w ^ 2 + σ ^ 2))) ^ (1 / 2 : ℝ) := fun i hi ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        rw [Real.sqrt_eq_rpow]; simp [v, hi]
      rw [Finset.prod_congr rfl hc, Finset.prod_const, hcard_ge,
        ← Real.rpow_natCast _ (d - m), ← Real.rpow_mul (by positivity)]
      congr 1; ring
    have hp2 : (∏ i : Fin d with ¬ m ≤ i.val, Real.sqrt (2 * Real.pi * v i)) =
        (2 * Real.pi * σ ^ 2) ^ ((m : ℝ) / 2) := by
      have hc : ∀ i ∈ Finset.univ.filter (fun i : Fin d ↦ ¬ m ≤ i.val),
          Real.sqrt (2 * Real.pi * v i) = (2 * Real.pi * σ ^ 2) ^ (1 / 2 : ℝ) := fun i hi ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        rw [Real.sqrt_eq_rpow]; simp [v, hi]
      rw [Finset.prod_congr rfl hc, Finset.prod_const, hcard_not_ge,
        ← Real.rpow_natCast _ m, ← Real.rpow_mul (by positivity)]
      congr 1; ring
    rw [hp1, hp2]
  rw [hexp_prod, hprod_sqrt]
  have hpi_w : 0 < 2 * Real.pi * w ^ 2 := by positivity
  have hpi_s : 0 < 2 * Real.pi * σ ^ 2 := by positivity
  have hpi_ws : 0 < 2 * Real.pi * (w ^ 2 + σ ^ 2) := by positivity
  have h1 : (2 * Real.pi * (w ^ 2 * σ ^ 2 / (w ^ 2 + σ ^ 2))) ^ (((d - m : ℕ) : ℝ) / 2) =
      (2 * Real.pi * w ^ 2) ^ (((d - m : ℕ) : ℝ) / 2) *
        (2 * Real.pi * σ ^ 2) ^ (((d - m : ℕ) : ℝ) / 2) /
          (2 * Real.pi * (w ^ 2 + σ ^ 2)) ^ (((d - m : ℕ) : ℝ) / 2) := by
    rw [show 2 * Real.pi * (w ^ 2 * σ ^ 2 / (w ^ 2 + σ ^ 2)) =
        (2 * Real.pi * w ^ 2) * (2 * Real.pi * σ ^ 2) / (2 * Real.pi * (w ^ 2 + σ ^ 2)) by
          field_simp,
      Real.div_rpow (by positivity) hpi_ws.le, Real.mul_rpow hpi_w.le hpi_s.le]
  have h2 : (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) *
      (2 * Real.pi * w ^ 2) ^ (-((d - m : ℕ) : ℝ) / 2) =
      (2 * Real.pi * (w ^ 2 + σ ^ 2)) ^ (-((d - m : ℕ) : ℝ) / 2) *
        ((2 * Real.pi * (w ^ 2 * σ ^ 2 / (w ^ 2 + σ ^ 2))) ^ (((d - m : ℕ) : ℝ) / 2) *
          (2 * Real.pi * σ ^ 2) ^ ((m : ℝ) / 2))⁻¹ := by
    rw [h1, mul_inv]
    have hws_neg : (2 * Real.pi * (w ^ 2 + σ ^ 2)) ^ (-((d - m : ℕ) : ℝ) / 2) =
        ((2 * Real.pi * (w ^ 2 + σ ^ 2)) ^ (((d - m : ℕ) : ℝ) / 2))⁻¹ := by
      rw [neg_div, Real.rpow_neg hpi_ws.le]
    have hw_neg : (2 * Real.pi * w ^ 2) ^ (-((d - m : ℕ) : ℝ) / 2) =
        ((2 * Real.pi * w ^ 2) ^ (((d - m : ℕ) : ℝ) / 2))⁻¹ := by
      rw [neg_div, Real.rpow_neg hpi_w.le]
    have hs_neg : (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) =
        ((2 * Real.pi * σ ^ 2) ^ ((d : ℝ) / 2))⁻¹ := by
      rw [neg_div, Real.rpow_neg hpi_s.le]
    rw [hws_neg, hw_neg, hs_neg]
    have hpow_s : (2 * Real.pi * σ ^ 2) ^ ((d : ℝ) / 2) =
        (2 * Real.pi * σ ^ 2) ^ (((d - m : ℕ) : ℝ) / 2) *
          (2 * Real.pi * σ ^ 2) ^ ((m : ℝ) / 2) := by
      rw [← Real.rpow_add hpi_s, ← add_div, ← Nat.cast_add, Nat.sub_add_cancel hm]
    rw [hpow_s]
    have hws0 : (2 * Real.pi * (w ^ 2 + σ ^ 2)) ^ (((d - m : ℕ) : ℝ) / 2) ≠ 0 :=
      (Real.rpow_pos_of_pos hpi_ws _).ne'
    have hw0 : (2 * Real.pi * w ^ 2) ^ (((d - m : ℕ) : ℝ) / 2) ≠ 0 :=
      (Real.rpow_pos_of_pos hpi_w _).ne'
    have hs1 : (2 * Real.pi * σ ^ 2) ^ (((d - m : ℕ) : ℝ) / 2) ≠ 0 :=
      (Real.rpow_pos_of_pos hpi_s _).ne'
    have hs2 : (2 * Real.pi * σ ^ 2) ^ ((m : ℝ) / 2) ≠ 0 :=
      (Real.rpow_pos_of_pos hpi_s _).ne'
    field_simp
  have h2' : (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) *
      (2 * Real.pi * w ^ 2) ^ (-((d - m : ℕ) : ℝ) / 2) =
      (2 * Real.pi * (w ^ 2 + σ ^ 2)) ^ (-((d - m : ℕ) : ℝ) / 2) *
        ((2 * Real.pi * w ^ 2) ^ (((d - m : ℕ) : ℝ) / 2) *
          (2 * Real.pi * σ ^ 2) ^ (((d - m : ℕ) : ℝ) / 2) /
            (2 * Real.pi * (w ^ 2 + σ ^ 2)) ^ (((d - m : ℕ) : ℝ) / 2) *
            (2 * Real.pi * σ ^ 2) ^ ((m : ℝ) / 2))⁻¹ := by
    simpa [h1] using h2
  have hexp1 : Real.exp (-(∑ i : Fin d, (y i - x i) ^ 2) / (2 * σ ^ 2)) =
      Real.exp ((-∑ i : Fin d, (y i - x i) ^ 2) / (2 * σ ^ 2)) := rfl
  calc (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) *
      Real.exp (-(∑ i : Fin d, (y i - x i) ^ 2) / (2 * σ ^ 2)) *
      (η * (2 * Real.pi * w ^ 2) ^ (-((d - m : ℕ) : ℝ) / 2) *
        Real.exp (-(∑ i : Fin d with m ≤ i.val, y i ^ 2) / (2 * w ^ 2)))
      = η * ((2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) *
          (2 * Real.pi * w ^ 2) ^ (-((d - m : ℕ) : ℝ) / 2)) *
          (Real.exp (-(∑ i : Fin d, (y i - x i) ^ 2) / (2 * σ ^ 2)) *
            Real.exp (-(∑ i : Fin d with m ≤ i.val, y i ^ 2) / (2 * w ^ 2))) := by ring
    _ = η * (2 * Real.pi * (w ^ 2 + σ ^ 2)) ^ (-((d - m : ℕ) : ℝ) / 2) *
          ((2 * Real.pi * w ^ 2) ^ (((d - m : ℕ) : ℝ) / 2) *
            (2 * Real.pi * σ ^ 2) ^ (((d - m : ℕ) : ℝ) / 2) /
              (2 * Real.pi * (w ^ 2 + σ ^ 2)) ^ (((d - m : ℕ) : ℝ) / 2) *
              (2 * Real.pi * σ ^ 2) ^ ((m : ℝ) / 2))⁻¹ *
          (Real.exp ((-∑ i : Fin d, (y i - x i) ^ 2) / (2 * σ ^ 2)) *
            Real.exp (-(∑ i : Fin d with m ≤ i.val, y i ^ 2) / (2 * w ^ 2))) := by
        rw [h2', hexp1]; ring
    _ = η * (2 * Real.pi * (w ^ 2 + σ ^ 2)) ^ (-((d - m : ℕ) : ℝ) / 2) *
          ((2 * Real.pi * (w ^ 2 * σ ^ 2 / (w ^ 2 + σ ^ 2))) ^ (((d - m : ℕ) : ℝ) / 2) *
            (2 * Real.pi * σ ^ 2) ^ ((m : ℝ) / 2))⁻¹ *
          (Real.exp ((-∑ i : Fin d, (y i - x i) ^ 2) / (2 * σ ^ 2)) *
            Real.exp (-(∑ i : Fin d with m ≤ i.val, y i ^ 2) / (2 * w ^ 2))) := by
        rw [h1]

private lemma subspaceGaussianDensity_measurable (d m : ℕ) (η w : ℝ) :
    Measurable (subspaceGaussianDensity d m η w) := by
  have heq : subspaceGaussianDensity d m η w = fun y : EuclideanSpace ℝ (Fin d) ↦
      η * (2 * Real.pi * w ^ 2) ^ (-((d - m : ℕ) : ℝ) / 2) *
        Real.exp (-(∑ i : Fin d with m ≤ i.val, y i ^ 2) / (2 * w ^ 2)) := rfl
  rw [heq]
  refine Measurable.const_mul ?_ _
  refine Real.measurable_exp.comp ?_
  refine Measurable.div_const ?_ _
  refine Measurable.neg ?_
  exact Finset.measurable_sum _ fun i _ ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.pow_const 2

private lemma subspaceGaussianDensity_nonneg {d m : ℕ} {η w : ℝ} (hη : 0 < η)
    (y : EuclideanSpace ℝ (Fin d)) : 0 ≤ subspaceGaussianDensity d m η w y := by
  rw [subspaceGaussianDensity_def]
  exact mul_nonneg (mul_nonneg hη.le (Real.rpow_nonneg (by positivity) _)) (Real.exp_pos _).le

end DensityHelpers

/-! ### 3. Proposition 6.1 (Clean Gaussian Ridge Spectrum) -/

section Proposition61

/-- Proposition 6.1 (Spectral limits; Gaussian profile): for a coordinate `m`-subspace ridge
with Gaussian normal width `w > 0` and surface density `η > 0`, at every ridge point `x` and
smoothing scale `σ > 0`, the smoothed intensity, local mean, local covariance matrix, and
normalized eigenvalues match the exact closed-form Gaussian-profile limits. -/
theorem prop_6_1_subspace_spectrum {d m : ℕ} (hm : m < d) {η w σ : ℝ} (hη : 0 < η)
    (hw : 0 < w) (hσ : 0 < σ) {x : EuclideanSpace ℝ (Fin d)}
    (hx : ∀ i : Fin d, m ≤ i.val → x i = 0) :
    smoothedIntensity (normGaussianKernel d σ) (subspaceGaussianMeasure d m η w) x =
        η * (2 * Real.pi * (w ^ 2 + σ ^ 2)) ^ (-((d - m : ℕ) : ℝ) / 2) ∧
      localMean (normGaussianKernel d σ) (subspaceGaussianMeasure d m η w) x = x ∧
      (let diag : Fin d → ℝ := fun i ↦
          if i.val < m then σ ^ 2 else σ ^ 2 * w ^ 2 / (w ^ 2 + σ ^ 2)
       localCov (normGaussianKernel d σ) (subspaceGaussianMeasure d m η w) x =
          Matrix.diagonal diag ∧
       ∀ (hS : (localCov (normGaussianKernel d σ)
            (subspaceGaussianMeasure d m η w) x).IsHermitian)
          (k : Fin (Fintype.card (Fin d))),
          normalizedSpectrumInc hS σ k =
            if k.val < d - m then w ^ 2 / (w ^ 2 + σ ^ 2) else 1) := by
  let v : Fin d → ℝ := fun i ↦ if m ≤ i.val then w ^ 2 * σ ^ 2 / (w ^ 2 + σ ^ 2) else σ ^ 2
  have hv_pos : ∀ i, 0 < v i := fun i ↦ by dsimp only [v]; split_ifs <;> positivity
  let c₀ : ℝ := η * (2 * Real.pi * (w ^ 2 + σ ^ 2)) ^ (-((d - m : ℕ) : ℝ) / 2) *
    (∏ i : Fin d, Real.sqrt (2 * Real.pi * v i))⁻¹
  have hm_le : m ≤ d := hm.le
  have hprod_eq : ∀ y : EuclideanSpace ℝ (Fin d),
      normGaussianKernel d σ (x - y) * subspaceGaussianDensity d m η w y =
        c₀ * gaussProd v x y := fun y ↦ by
    simpa [c₀, v] using normGaussianKernel_mul_subspaceDensity_eq hm_le hw hσ hx y
  have hρ_meas : Measurable fun y : EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (subspaceGaussianDensity d m η w y) :=
    (subspaceGaussianDensity_measurable d m η w).ennreal_ofReal
  have hρ_lt : ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      ENNReal.ofReal (subspaceGaussianDensity d m η w y) < ∞ :=
    Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have htoReal : ∀ y : EuclideanSpace ℝ (Fin d),
      (ENNReal.ofReal (subspaceGaussianDensity d m η w y)).toReal =
        subspaceGaussianDensity d m η w y := fun y ↦
    ENNReal.toReal_ofReal (subspaceGaussianDensity_nonneg hη y)
  have hL : smoothedIntensity (normGaussianKernel d σ)
      (subspaceGaussianMeasure d m η w) x =
      η * (2 * Real.pi * (w ^ 2 + σ ^ 2)) ^ (-((d - m : ℕ) : ℝ) / 2) := by
    rw [smoothedIntensity_def, subspaceGaussianMeasure_def,
      integral_withDensity_eq_integral_toReal_smul hρ_meas hρ_lt]
    simp_rw [htoReal, smul_eq_mul, mul_comm (subspaceGaussianDensity d m η w _), hprod_eq,
      integral_const_mul, integral_gaussProd hv_pos x]
    have hp : ∏ i : Fin d, Real.sqrt (2 * Real.pi * v i) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ (Real.sqrt_pos.mpr (by positivity [hv_pos i])).ne'
    dsimp only [c₀]
    rw [mul_assoc, inv_mul_cancel₀ hp, mul_one]
  have hμ : localMean (normGaussianKernel d σ) (subspaceGaussianMeasure d m η w) x = x := by
    rw [localMean_def, subspaceGaussianMeasure_def,
      integral_withDensity_eq_integral_toReal_smul hρ_meas hρ_lt]
    have hsmul : (fun y : EuclideanSpace ℝ (Fin d) ↦
        (ENNReal.ofReal (subspaceGaussianDensity d m η w y)).toReal •
          (normGaussianKernel d σ (x - y) • y)) =
        fun y ↦ c₀ • (gaussProd v x y • y) := by
      ext y
      rw [htoReal, smul_smul, mul_comm, hprod_eq, smul_smul]
    simp_rw [hsmul, integral_smul, integral_gaussProd_smul hv_pos x, integral_gaussProd hv_pos x,
      smul_smul]
    rw [← subspaceGaussianMeasure_def, hL]
    have hp : ∏ i : Fin d, Real.sqrt (2 * Real.pi * v i) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ (Real.sqrt_pos.mpr (by positivity [hv_pos i])).ne'
    have hL0 : η * (2 * Real.pi * (w ^ 2 + σ ^ 2)) ^ (-((d - m : ℕ) : ℝ) / 2) ≠ 0 := by
      positivity
    have hcoef : (η * (2 * Real.pi * (w ^ 2 + σ ^ 2)) ^ (-((d - m : ℕ) : ℝ) / 2))⁻¹ *
        (c₀ * ∏ i : Fin d, Real.sqrt (2 * Real.pi * v i)) = 1 := by
      dsimp only [c₀]
      field_simp
    rw [hcoef, one_smul]
  let diag : Fin d → ℝ := fun i ↦
    if i.val < m then σ ^ 2 else σ ^ 2 * w ^ 2 / (w ^ 2 + σ ^ 2)
  have hCov : localCov (normGaussianKernel d σ) (subspaceGaussianMeasure d m η w) x =
      Matrix.diagonal diag := by
    ext a c
    rw [localCov_apply, hμ, subspaceGaussianMeasure_def,
      integral_withDensity_eq_integral_toReal_smul hρ_meas hρ_lt]
    have hfun : (fun y : EuclideanSpace ℝ (Fin d) ↦
        (ENNReal.ofReal (subspaceGaussianDensity d m η w y)).toReal •
          (normGaussianKernel d σ (x - y) * (y a - x a) * (y c - x c))) =
        fun y ↦ c₀ * (gaussProd v x y * (y a - x a) * (y c - x c)) := by
      ext y
      rw [htoReal, smul_eq_mul, ← mul_assoc, ← mul_assoc,
        mul_comm (subspaceGaussianDensity d m η w y), hprod_eq]
      ring
    simp_rw [hfun, integral_const_mul, integral_gaussProd_mul_sub_mul_sub hv_pos x a c,
      integral_gaussProd hv_pos x]
    rw [← subspaceGaussianMeasure_def, hL, Matrix.diagonal_apply]
    by_cases hac : a = c
    · subst hac
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      have hp : ∏ i : Fin d, Real.sqrt (2 * Real.pi * v i) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ ↦ (Real.sqrt_pos.mpr (by positivity [hv_pos i])).ne'
      have hL0 : η * (2 * Real.pi * (w ^ 2 + σ ^ 2)) ^ (-((d - m : ℕ) : ℝ) / 2) ≠ 0 := by
        positivity
      have hva : v a = diag a := by
        dsimp only [v, diag]
        by_cases ha : a.val < m
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le_of_gt ha)),
            ite_eq_left_iff.mpr (fun h ↦ absurd ha h)]
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (le_of_not_gt ha) h),
            ite_eq_right_iff.mpr (fun h ↦ absurd h ha)]
          ring
      rw [hva]
      dsimp only [c₀]
      field_simp
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hac),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hac), mul_zero, mul_zero]
  refine ⟨hL, hμ, hCov, fun hS k ↦ ?_⟩
  have hab : σ ^ 2 * w ^ 2 / (w ^ 2 + σ ^ 2) ≤ σ ^ 2 := by
    have hle : w ^ 2 ≤ w ^ 2 + σ ^ 2 := le_add_of_nonneg_right (sq_nonneg σ)
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg σ]
  have hD : (Matrix.diagonal diag).IsHermitian := isHermitian_diagonal_real diag
  have heig_congr := Matrix.IsHermitian.eigenvaluesInc_congr hCov hS hD
  have hk_eq := eigenvaluesInc_diagonal_two_block hm_le hab hD k
  rw [normalizedSpectrumInc_def, congrFun heig_congr k, hk_eq]
  split_ifs
  · have hσ0 : σ ≠ 0 := hσ.ne'
    field_simp
  · have hσ0 : σ ≠ 0 := hσ.ne'
    field_simp

/-- Proposition 6.1 (threshold criterion): the number of normalized eigenvalues strictly exceeding
`1 / 2` equals the ridge dimension `m` if and only if `w ≤ σ` (and strictly below `1 / 2` in
normal directions if and only if `w < σ`). -/
theorem prop_6_1_dimCount_iff {d m : ℕ} (hm : m < d) {η w σ : ℝ} (hη : 0 < η)
    (hw : 0 < w) (hσ : 0 < σ) {x : EuclideanSpace ℝ (Fin d)}
    (hx : ∀ i : Fin d, m ≤ i.val → x i = 0)
    (hS : (localCov (normGaussianKernel d σ) (subspaceGaussianMeasure d m η w) x).IsHermitian) :
    dimCountAboveHalf (normalizedSpectrumInc hS σ) = m ↔ w ≤ σ := by
  have hspec := (prop_6_1_subspace_spectrum hm hη hw hσ hx).2.2.2 hS
  rw [dimCountAboveHalf_def]
  have hcard : (Finset.univ.filter fun k : Fin (Fintype.card (Fin d)) ↦
      (1 / 2 : ℝ) < normalizedSpectrumInc hS σ k).card =
      if (1 / 2 : ℝ) < w ^ 2 / (w ^ 2 + σ ^ 2) then d else m := by
    have hfilt : (Finset.univ.filter fun k : Fin (Fintype.card (Fin d)) ↦
        (1 / 2 : ℝ) < normalizedSpectrumInc hS σ k) =
        Finset.univ.filter fun k : Fin (Fintype.card (Fin d)) ↦
          if k.val < d - m then (1 / 2 : ℝ) < w ^ 2 / (w ^ 2 + σ ^ 2) else True := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hspec k]
      split_ifs
      · rfl
      · norm_num
    rw [hfilt]
    split_ifs with hhalf
    · have huniv : (Finset.univ.filter fun k : Fin (Fintype.card (Fin d)) ↦
          if k.val < d - m then (1 / 2 : ℝ) < w ^ 2 / (w ^ 2 + σ ^ 2) else True) = Finset.univ := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        split_ifs
        exact hhalf
      rw [huniv, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
    · have hge : (Finset.univ.filter fun k : Fin (Fintype.card (Fin d)) ↦
          if k.val < d - m then (1 / 2 : ℝ) < w ^ 2 / (w ^ 2 + σ ^ 2) else True) =
          Finset.univ.filter fun k : Fin (Fintype.card (Fin d)) ↦ d - m ≤ k.val := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        split_ifs with hk
        · exact ⟨fun h ↦ absurd h hhalf, fun h ↦ absurd hk (not_lt_of_ge h)⟩
        · exact ⟨fun _ ↦ le_of_not_gt hk, fun _ ↦ trivial⟩
      rw [hge]
      let f : Fin m → Fin (Fintype.card (Fin d)) := fun j ↦
        ⟨(d - m) + j.val, by rw [Fintype.card_fin]; omega⟩
      let e : Fin m ↪ Fin (Fintype.card (Fin d)) :=
        ⟨f, fun a b hab ↦ Fin.ext (by
          have hv := congrArg Fin.val hab
          change (d - m) + a.val = (d - m) + b.val at hv
          omega)⟩
      have himg : (Finset.univ.filter fun k : Fin (Fintype.card (Fin d)) ↦ d - m ≤ k.val) =
          Finset.univ.map e := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, e, f]
        constructor
        · intro hk
          have hlt : k.val < d := by simpa [Fintype.card_fin] using k.isLt
          refine ⟨⟨k.val - (d - m), by omega⟩, Fin.ext ?_⟩
          change (d - m) + (k.val - (d - m)) = k.val
          omega
        · rintro ⟨j, rfl⟩
          change d - m ≤ (d - m) + j.val
          omega
      rw [himg, Finset.card_map, Finset.card_fin]
  rw [hcard]
  have hlt_half : ¬ ((1 / 2 : ℝ) < w ^ 2 / (w ^ 2 + σ ^ 2)) ↔ w ≤ σ := by
    rw [not_lt, div_le_iff₀ (by positivity)]
    constructor
    · intro h
      have hsq : w ^ 2 ≤ σ ^ 2 := by linarith
      exact (sq_le_sq₀ hw.le hσ.le).mp hsq
    · intro h
      have hsq : w ^ 2 ≤ σ ^ 2 := (sq_le_sq₀ hw.le hσ.le).mpr h
      linarith
  have hgt_half : (1 / 2 : ℝ) < w ^ 2 / (w ^ 2 + σ ^ 2) ↔ σ < w := by
    have := not_iff_not.mpr hlt_half
    push Not at this
    exact this
  split_ifs with h
  · have hne : d ≠ m := hm.ne'
    have hnw : ¬ (w ≤ σ) := not_le_of_gt (hgt_half.mp h)
    exact iff_of_false hne hnw
  · exact iff_of_true rfl (hlt_half.mp h)

end Proposition61

/-! ### 4. Theorem 6.2: Contamination Law and Affine Equivariance -/

section Theorem62

private lemma contaminationMeasure_moment_integrable {d m : ℕ} (hm : m ≤ d)
    {η w ρ_b σ : ℝ} (hη : 0 < η) (hw : 0 < w) (hρ : 0 < ρ_b) (hσ : 0 < σ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ∀ i : Fin d, m ≤ i.val → x i = 0) :
    Integrable (fun y ↦ normGaussianKernel d σ (x - y)) (contaminationMeasure d m η w ρ_b) ∧
      Integrable (fun y ↦ normGaussianKernel d σ (x - y) • y) (contaminationMeasure d m η w ρ_b) ∧
      ∀ a c : Fin d, Integrable (fun y ↦ normGaussianKernel d σ (x - y) * (y a - x a) * (y c - x c))
        (contaminationMeasure d m η w ρ_b) := by
  let v_r : Fin d → ℝ := fun i ↦ if m ≤ i.val then w ^ 2 * σ ^ 2 / (w ^ 2 + σ ^ 2) else σ ^ 2
  have hvr_pos : ∀ i, 0 < v_r i := fun i ↦ by dsimp only [v_r]; split_ifs <;> positivity
  let v_b : Fin d → ℝ := fun _ ↦ σ ^ 2
  have hvb_pos : ∀ i, 0 < v_b i := fun _ ↦ sq_pos_of_pos hσ
  let c_r : ℝ := η * (2 * Real.pi * (w ^ 2 + σ ^ 2)) ^ (-((d - m : ℕ) : ℝ) / 2) *
    (∏ i : Fin d, Real.sqrt (2 * Real.pi * v_r i))⁻¹
  let c_b : ℝ := (∏ _i : Fin d, Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹
  have hρ_meas : Measurable fun y : EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (subspaceGaussianDensity d m η w y) :=
    (subspaceGaussianDensity_measurable d m η w).ennreal_ofReal
  have hρ_lt : ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      ENNReal.ofReal (subspaceGaussianDensity d m η w y) < ∞ :=
    Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have htoReal : ∀ y : EuclideanSpace ℝ (Fin d),
      (ENNReal.ofReal (subspaceGaussianDensity d m η w y)).toReal =
        subspaceGaussianDensity d m η w y := fun y ↦
    ENNReal.toReal_ofReal (subspaceGaussianDensity_nonneg hη y)
  have hc_ne0 : ENNReal.ofReal ρ_b ≠ 0 := (ENNReal.ofReal_pos.mpr hρ).ne'
  have hc_netop : ENNReal.ofReal ρ_b ≠ ∞ := ENNReal.ofReal_ne_top
  have h0_r : Integrable (fun y ↦ normGaussianKernel d σ (x - y))
      (subspaceGaussianMeasure d m η w) := by
    rw [subspaceGaussianMeasure_def, integrable_withDensity_iff hρ_meas hρ_lt]
    refine ((integrable_gaussProd hvr_pos x).const_mul c_r).congr
      (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [htoReal, ← normGaussianKernel_mul_subspaceDensity_eq hm hw hσ hx y]
  have h0_b : Integrable (fun y ↦ normGaussianKernel d σ (x - y))
      ((ENNReal.ofReal ρ_b) • volume) := by
    rw [integrable_smul_measure hc_ne0 hc_netop]
    refine ((integrable_gaussProd hvb_pos x).const_mul c_b).congr
      (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    exact (normGaussianKernel_eq_gaussProd hσ x y).symm
  have h1_r : Integrable (fun y ↦ normGaussianKernel d σ (x - y) • y)
      (subspaceGaussianMeasure d m η w) := by
    rw [subspaceGaussianMeasure_def, integrable_withDensity_iff_integrable_smul' hρ_meas hρ_lt]
    have hint_y : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ gaussProd v_r x y • y) := by
      refine ((integrable_gaussProd_smul_sub hvr_pos x).add
        ((integrable_gaussProd hvr_pos x).smul_const x)).congr ?_
      exact Filter.Eventually.of_forall fun y ↦ by simp [smul_sub]
    refine (Integrable.smul c_r hint_y).congr (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [Pi.smul_apply, htoReal, smul_smul, smul_smul,
      ← normGaussianKernel_mul_subspaceDensity_eq hm hw hσ hx y, mul_comm]
  have h1_b : Integrable (fun y ↦ normGaussianKernel d σ (x - y) • y)
      ((ENNReal.ofReal ρ_b) • volume) := by
    rw [integrable_smul_measure hc_ne0 hc_netop]
    have hint_y : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ gaussProd v_b x y • y) := by
      refine ((integrable_gaussProd_smul_sub hvb_pos x).add
        ((integrable_gaussProd hvb_pos x).smul_const x)).congr ?_
      exact Filter.Eventually.of_forall fun y ↦ by simp [smul_sub]
    refine (Integrable.smul c_b hint_y).congr (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [Pi.smul_apply, normGaussianKernel_eq_gaussProd hσ x y, smul_smul]
  refine ⟨?_, ?_, fun a c ↦ ?_⟩
  · rw [contaminationMeasure_def, integrable_add_measure]; exact ⟨h0_r, h0_b⟩
  · rw [contaminationMeasure_def, integrable_add_measure]; exact ⟨h1_r, h1_b⟩
  · have h2_r : Integrable (fun y ↦ normGaussianKernel d σ (x - y) * (y a - x a) * (y c - x c))
        (subspaceGaussianMeasure d m η w) := by
      rw [subspaceGaussianMeasure_def, integrable_withDensity_iff hρ_meas hρ_lt]
      refine ((integrable_gaussProd_mul_sub_mul_sub hvr_pos x a c).const_mul c_r).congr
        (Filter.Eventually.of_forall fun y ↦ ?_)
      dsimp only
      rw [htoReal]
      have hp := normGaussianKernel_mul_subspaceDensity_eq hm (η := η) hw hσ hx y
      symm
      calc normGaussianKernel d σ (x - y) * (y a - x a) * (y c - x c) *
              subspaceGaussianDensity d m η w y
          = (normGaussianKernel d σ (x - y) * subspaceGaussianDensity d m η w y) *
              (y a - x a) * (y c - x c) := by ring
        _ = c_r * (gaussProd v_r x y * (y a - x a) * (y c - x c)) := by rw [hp]; ring
    have h2_b : Integrable (fun y ↦ normGaussianKernel d σ (x - y) * (y a - x a) * (y c - x c))
        ((ENNReal.ofReal ρ_b) • volume) := by
      rw [integrable_smul_measure hc_ne0 hc_netop]
      refine ((integrable_gaussProd_mul_sub_mul_sub hvb_pos x a c).const_mul c_b).congr
        (Filter.Eventually.of_forall fun y ↦ ?_)
      dsimp only
      rw [normGaussianKernel_eq_gaussProd hσ x y]; ring
    rw [contaminationMeasure_def, integrable_add_measure]; exact ⟨h2_r, h2_b⟩

/-- Theorem 6.2 (Contamination law): when a Gaussian ridge of width `w > 0` and surface
density `η > 0` is superimposed on a homogeneous background of intensity `ρ_b > 0`, at every
ridge point `x` and smoothing scale `σ > 0`, the smoothed intensity is `A + ρ_b`, the local mean
is `x`, the local covariance is diagonal with entries `σ^2` (tangential) and
`σ^2 * s_N(σ)` (normal), and the normalized eigenvalues are `s_N(σ)` and `1`. -/
theorem thm_6_2_contamination_law {d m : ℕ} (hm : m < d) {η w ρ_b σ : ℝ}
    (hη : 0 < η) (hw : 0 < w) (hρ : 0 < ρ_b) (hσ : 0 < σ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ∀ i : Fin d, m ≤ i.val → x i = 0) :
    let A := η * (2 * Real.pi * (w ^ 2 + σ ^ 2)) ^ (-((d - m : ℕ) : ℝ) / 2)
    smoothedIntensity (normGaussianKernel d σ) (contaminationMeasure d m η w ρ_b) x = A + ρ_b ∧
      localMean (normGaussianKernel d σ) (contaminationMeasure d m η w ρ_b) x = x ∧
      localCov (normGaussianKernel d σ) (contaminationMeasure d m η w ρ_b) x =
        Matrix.diagonal (fun i : Fin d ↦
          if i.val < m then σ ^ 2 else σ ^ 2 * normalNormSpectrum (d - m) η ρ_b w σ) ∧
      ∀ (hS : (localCov (normGaussianKernel d σ)
          (contaminationMeasure d m η w ρ_b) x).IsHermitian)
        (k : Fin (Fintype.card (Fin d))),
        normalizedSpectrumInc hS σ k =
          if k.val < d - m then normalNormSpectrum (d - m) η ρ_b w σ else 1 := by
  intro A
  have hm_le : m ≤ d := hm.le
  obtain ⟨hint0, hint1, hint2⟩ := contaminationMeasure_moment_integrable hm_le hη hw hρ hσ hx
  rw [contaminationMeasure_def, integrable_add_measure] at hint0 hint1
  have hint2' : ∀ a c : Fin d,
      Integrable (fun y ↦ normGaussianKernel d σ (x - y) * (y a - x a) * (y c - x c))
        (subspaceGaussianMeasure d m η w) ∧
      Integrable (fun y ↦ normGaussianKernel d σ (x - y) * (y a - x a) * (y c - x c))
        ((ENNReal.ofReal ρ_b) • volume) := fun a c ↦ by
    have h := hint2 a c
    rwa [contaminationMeasure_def, integrable_add_measure] at h
  have hprop61 := prop_6_1_subspace_spectrum hm hη hw hσ hx
  have hL_r : smoothedIntensity (normGaussianKernel d σ) (subspaceGaussianMeasure d m η w) x = A :=
    hprop61.1
  have hμ_r : localMean (normGaussianKernel d σ) (subspaceGaussianMeasure d m η w) x = x :=
    hprop61.2.1
  have hCov_r := hprop61.2.2.1
  have hA_pos : 0 < A := by dsimp only [A]; positivity
  have hAρ_ne : A + ρ_b ≠ 0 := by positivity
  let v_b : Fin d → ℝ := fun _ ↦ σ ^ 2
  have hvb_pos : ∀ i, 0 < v_b i := fun _ ↦ sq_pos_of_pos hσ
  let c_b : ℝ := (∏ _i : Fin d, Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹
  have hcb_prod : c_b * (∏ _i : Fin d, Real.sqrt (2 * Real.pi * σ ^ 2)) = 1 := by
    have hp : ∏ _i : Fin d, Real.sqrt (2 * Real.pi * σ ^ 2) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun _ _ ↦ (Real.sqrt_pos.mpr (by positivity)).ne'
    dsimp only [c_b]; exact inv_mul_cancel₀ hp
  have hL_b : ∫ y : EuclideanSpace ℝ (Fin d), normGaussianKernel d σ (x - y)
      ∂((ENNReal.ofReal ρ_b) • volume) = ρ_b := by
    rw [integral_smul_measure, ENNReal.toReal_ofReal hρ.le, smul_eq_mul]
    simp_rw [normGaussianKernel_eq_gaussProd hσ x]
    rw [integral_const_mul, integral_gaussProd hvb_pos x]
    dsimp only [v_b]; rw [hcb_prod, mul_one]
  have hL : smoothedIntensity (normGaussianKernel d σ) (contaminationMeasure d m η w ρ_b) x =
      A + ρ_b := by
    rw [smoothedIntensity_def, contaminationMeasure_def, integral_add_measure hint0.1 hint0.2,
      ← smoothedIntensity_def, hL_r, hL_b]
  have h1_r : ∫ y : EuclideanSpace ℝ (Fin d), normGaussianKernel d σ (x - y) • y
      ∂(subspaceGaussianMeasure d m η w) = A • x := by
    have h := congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ A • z) hμ_r
    rw [localMean_def, hL_r, smul_smul, mul_inv_cancel₀ hA_pos.ne', one_smul] at h
    exact h
  have h1_b : ∫ y : EuclideanSpace ℝ (Fin d), normGaussianKernel d σ (x - y) • y
      ∂((ENNReal.ofReal ρ_b) • volume) = ρ_b • x := by
    rw [integral_smul_measure, ENNReal.toReal_ofReal hρ.le]
    have hfun : (fun y : EuclideanSpace ℝ (Fin d) ↦ normGaussianKernel d σ (x - y) • y) =
        fun y ↦ c_b • (gaussProd v_b x y • y) := by
      ext y; rw [normGaussianKernel_eq_gaussProd hσ x y, smul_smul]
    simp_rw [hfun, integral_smul, integral_gaussProd_smul hvb_pos x, integral_gaussProd hvb_pos x,
      smul_smul]
    dsimp only [v_b]; rw [hcb_prod, mul_one]
  have hμ : localMean (normGaussianKernel d σ) (contaminationMeasure d m η w ρ_b) x = x := by
    rw [localMean_def, hL, contaminationMeasure_def, integral_add_measure hint1.1 hint1.2,
      h1_r, h1_b, ← add_smul, smul_smul, inv_mul_cancel₀ hAρ_ne, one_smul]
  let diag : Fin d → ℝ := fun i ↦
    if i.val < m then σ ^ 2 else σ ^ 2 * normalNormSpectrum (d - m) η ρ_b w σ
  have hCov : localCov (normGaussianKernel d σ) (contaminationMeasure d m η w ρ_b) x =
      Matrix.diagonal diag := by
    ext a c
    rw [localCov_apply, hL, hμ, contaminationMeasure_def,
      integral_add_measure (hint2' a c).1 (hint2' a c).2, Matrix.diagonal_apply]
    have h2_r : ∫ y : EuclideanSpace ℝ (Fin d),
        normGaussianKernel d σ (x - y) * (y a - x a) * (y c - x c)
          ∂(subspaceGaussianMeasure d m η w) =
        A * (if a = c then (if a.val < m then σ ^ 2 else σ ^ 2 * w ^ 2 / (w ^ 2 +
          σ ^ 2)) else 0) := by
      have hc_entry := congrFun (congrFun hCov_r a) c
      rw [localCov_apply, hL_r, hμ_r, Matrix.diagonal_apply] at hc_entry
      have h := congrArg (fun r : ℝ ↦ A * r) hc_entry
      dsimp only at h
      rwa [← mul_assoc, mul_inv_cancel₀ hA_pos.ne', one_mul] at h
    have h2_b : ∫ y : EuclideanSpace ℝ (Fin d),
        normGaussianKernel d σ (x - y) * (y a - x a) * (y c - x c)
          ∂((ENNReal.ofReal ρ_b) • volume) =
        ρ_b * (if a = c then σ ^ 2 else 0) := by
      rw [integral_smul_measure, ENNReal.toReal_ofReal hρ.le, smul_eq_mul]
      have hfun : (fun y : EuclideanSpace ℝ (Fin d) ↦
          normGaussianKernel d σ (x - y) * (y a - x a) * (y c - x c)) =
          fun y ↦ c_b * (gaussProd v_b x y * (y a - x a) * (y c - x c)) := by
        ext y; rw [normGaussianKernel_eq_gaussProd hσ x y]; ring
      simp_rw [hfun, integral_const_mul, integral_gaussProd_mul_sub_mul_sub hvb_pos x a c,
        integral_gaussProd hvb_pos x]
      dsimp only [v_b]
      split_ifs with hac
      · calc ρ_b * (c_b * (σ ^ 2 * ∏ _i : Fin d, Real.sqrt (2 * Real.pi * σ ^ 2)))
            = ρ_b * σ ^ 2 * (c_b * ∏ _i : Fin d, Real.sqrt (2 * Real.pi * σ ^ 2)) := by ring
          _ = ρ_b * σ ^ 2 := by rw [hcb_prod, mul_one]
      · simp
    rw [h2_r, h2_b]
    by_cases hac : a = c
    · subst hac
      simp only [↓reduceIte]
      dsimp only [diag]
      split_ifs with ha
      · field_simp
      · rw [normalNormSpectrum_def, contaminationContrast_def]
        have hpi_ws : 0 < 2 * Real.pi * (w ^ 2 + σ ^ 2) := by positivity
        have hA_eq : A = η / (2 * Real.pi * (w ^ 2 + σ ^ 2)) ^ (((d - m : ℕ) : ℝ) / 2) := by
          dsimp only [A]
          rw [neg_div, Real.rpow_neg hpi_ws.le, ← div_eq_mul_inv]
        rw [hA_eq]
        have hpow_ne : (2 * Real.pi * (w ^ 2 + σ ^ 2)) ^ (((d - m : ℕ) : ℝ) / 2) ≠ 0 :=
          (Real.rpow_pos_of_pos hpi_ws _).ne'
        have hρ_ne : ρ_b ≠ 0 := hρ.ne'
        have hws_ne : w ^ 2 + σ ^ 2 ≠ 0 := by positivity
        have hden1 : η / (2 * Real.pi * (w ^ 2 + σ ^ 2)) ^ (((d - m : ℕ) : ℝ) / 2) + ρ_b ≠ 0 := by
          positivity
        have hden2 : 1 + η / (ρ_b * (2 * Real.pi * (w ^ 2 + σ ^ 2)) ^ (((d - m : ℕ) : ℝ) / 2)) ≠
          0 := by
          positivity
        field_simp
        ring
    · simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h hac), mul_zero, add_zero]
  refine ⟨hL, hμ, hCov, fun hS k ↦ ?_⟩
  have hsn_le : normalNormSpectrum (d - m) η ρ_b w σ ≤ 1 := by
    rw [normalNormSpectrum_def]
    have hc_pos : 0 < contaminationContrast (d - m) η ρ_b w σ := by
      rw [contaminationContrast_def]; positivity
    have hdiv_le : σ ^ 2 / (1 + contaminationContrast (d - m) η ρ_b w σ) ≤ σ ^ 2 :=
      div_le_self (sq_nonneg σ) (by linarith)
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hab : σ ^ 2 * normalNormSpectrum (d - m) η ρ_b w σ ≤ σ ^ 2 :=
    mul_le_of_le_one_right (sq_nonneg σ) hsn_le
  have hD : (Matrix.diagonal diag).IsHermitian := isHermitian_diagonal_real diag
  have heig_congr := Matrix.IsHermitian.eigenvaluesInc_congr hCov hS hD
  have hk_eq := eigenvaluesInc_diagonal_two_block hm_le hab hD k
  rw [normalizedSpectrumInc_def, congrFun heig_congr k, hk_eq]
  have hσ0 : σ ≠ 0 := hσ.ne'
  split_ifs <;> field_simp

/-- Theorem 6.2 (Affine equivariance): pushing forward the ridge measure by an arbitrary linear
isometry `U` and translation `x_0` leaves the smoothed intensity, centered covariance spectrum,
and normalized eigenvalues at `U x + x_0` invariant, and maps the local mean to `U x + x_0`. -/
theorem thm_6_2_affine_equivariance {d m : ℕ} (hm : m < d) {η w ρ_b σ : ℝ}
    (hη : 0 < η) (hw : 0 < w) (hρ : 0 < ρ_b) (hσ : 0 < σ)
    (U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (x_0 : EuclideanSpace ℝ (Fin d))
    {x : EuclideanSpace ℝ (Fin d)} (hx : ∀ i : Fin d, m ≤ i.val → x i = 0) :
    let lam_aff := affineSubspaceGaussianMeasure d m η w U x_0 + (ENNReal.ofReal ρ_b) • volume
    smoothedIntensity (normGaussianKernel d σ) lam_aff (U x + x_0) =
        smoothedIntensity (normGaussianKernel d σ) (contaminationMeasure d m η w ρ_b) x ∧
      localMean (normGaussianKernel d σ) lam_aff (U x + x_0) = U x + x_0 ∧
      ∀ (hS_aff : (localCov (normGaussianKernel d σ) lam_aff (U x + x_0)).IsHermitian)
        (k : Fin (Fintype.card (Fin d))),
        normalizedSpectrumInc hS_aff σ k =
          if k.val < d - m then normalNormSpectrum (d - m) η ρ_b w σ else 1 := by
  intro lam_aff
  let φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun y ↦ U y + x_0
  have hφ_emb : MeasurableEmbedding φ :=
    (U.toHomeomorph.trans (Homeomorph.addRight x_0)).measurableEmbedding
  have hφ_mp : MeasurePreserving φ volume volume :=
    (measurePreserving_add_right volume x_0).comp U.measurePreserving
  have hlam_eq : lam_aff = (contaminationMeasure d m η w ρ_b).map φ := by
    dsimp only [lam_aff]
    rw [affineSubspaceGaussianMeasure_def, contaminationMeasure_def,
      Measure.map_add _ _ hφ_emb.measurable,
      Measure.map_smul (ENNReal.ofReal ρ_b) hφ_emb.measurable.aemeasurable,
      hφ_mp.map_eq]
  have hkern_inv : ∀ y : EuclideanSpace ℝ (Fin d),
      normGaussianKernel d σ ((U x + x_0) - φ y) = normGaussianKernel d σ (x - y) := fun y ↦ by
    dsimp only [φ]
    rw [normGaussianKernel_def, normGaussianKernel_def, gaussianKernel_def, gaussianKernel_def]
    have hdiff : (U x + x_0) - (U y + x_0) = U (x - y) := by
      rw [add_sub_add_right_eq_sub, ← map_sub]
    rw [hdiff, U.norm_map]
  have hlaw := thm_6_2_contamination_law hm hη hw hρ hσ hx
  dsimp only at hlaw
  set lam₀ := contaminationMeasure d m η w ρ_b
  set A := η * (2 * Real.pi * (w ^ 2 + σ ^ 2)) ^ (-((d - m : ℕ) : ℝ) / 2)
  have hA_pos : 0 < A := by dsimp only [A]; positivity
  have hL0 : smoothedIntensity (normGaussianKernel d σ) lam₀ x = A + ρ_b := hlaw.1
  have hμ0 : localMean (normGaussianKernel d σ) lam₀ x = x := hlaw.2.1
  have hL_aff : smoothedIntensity (normGaussianKernel d σ) lam_aff (U x + x_0) =
      smoothedIntensity (normGaussianKernel d σ) lam₀ x := by
    rw [smoothedIntensity_def, hlam_eq, hφ_emb.integral_map]
    simp_rw [hkern_inv]
    rw [← smoothedIntensity_def]
  obtain ⟨hint0, hint1, hint2⟩ := contaminationMeasure_moment_integrable hm.le hη hw hρ hσ hx
  have hμ_aff : localMean (normGaussianKernel d σ) lam_aff (U x + x_0) = U x + x_0 := by
    rw [localMean_def, hL_aff, hL0, hlam_eq, hφ_emb.integral_map]
    have hfun : (fun y : EuclideanSpace ℝ (Fin d) ↦
        normGaussianKernel d σ ((U x + x_0) - φ y) • φ y) =
        fun y ↦ U.toContinuousLinearMap (normGaussianKernel d σ (x - y) • y) +
          normGaussianKernel d σ (x - y) • x_0 := by
      ext y
      rw [hkern_inv y]
      dsimp only [φ]
      rw [smul_add, ContinuousLinearMap.map_smul]
      rfl
    have hint_u : Integrable
        (fun y : EuclideanSpace ℝ (Fin d) ↦
          U.toContinuousLinearMap (normGaussianKernel d σ (x - y) • y)) lam₀ :=
      U.toContinuousLinearMap.integrable_comp hint1
    have hint_c : Integrable
        (fun y : EuclideanSpace ℝ (Fin d) ↦ normGaussianKernel d σ (x - y) • x_0) lam₀ :=
      hint0.smul_const x_0
    simp_rw [hfun]
    rw [integral_add hint_u hint_c, U.toContinuousLinearMap.integral_comp_comm hint1,
      integral_smul_const]
    have h1_eq : ∫ y : EuclideanSpace ℝ (Fin d), normGaussianKernel d σ (x - y) • y ∂lam₀ =
        (A + ρ_b) • x := by
      have h := congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ (A + ρ_b) • z) hμ0
      rw [localMean_def, hL0, smul_smul, mul_inv_cancel₀ (by positivity), one_smul] at h
      exact h
    have h0_eq : ∫ y : EuclideanSpace ℝ (Fin d), normGaussianKernel d σ (x - y) ∂lam₀ =
      A + ρ_b := by
      rw [← smoothedIntensity_def]
      exact hL0
    rw [h1_eq, h0_eq]
    change (A + ρ_b)⁻¹ • (U ((A + ρ_b) • x) + (A + ρ_b) • x_0) = U x + x_0
    rw [map_smul, ← smul_add, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
  refine ⟨hL_aff, hμ_aff, fun hS_aff k ↦ ?_⟩
  let Q : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i a ↦ U (EuclideanSpace.single a 1) i
  have hU_coord : ∀ (z : EuclideanSpace ℝ (Fin d)) (i : Fin d),
      U z i = ∑ a : Fin d, Q i a * z a := by
    intro z i
    have hz_exp : z = ∑ a : Fin d, z a • EuclideanSpace.single a (1 : ℝ) := by
      ext j
      have hsum_apply : ∀ (s : Finset (Fin d)) (g : Fin d → EuclideanSpace ℝ (Fin d)),
          (∑ a ∈ s, g a) j = ∑ a ∈ s, g a j := by
        intro s g
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih => simp [Finset.sum_insert ha, PiLp.add_apply, ih]
      rw [hsum_apply]
      simp only [PiLp.smul_apply, EuclideanSpace.single, PiLp.single_apply, smul_eq_mul]
      rw [Finset.sum_eq_single j]
      · simp
      · intro a _ haj; simp [haj.symm]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    conv_lhs => rw [hz_exp, map_sum]
    have hsum_apply : ∀ (s : Finset (Fin d)) (g : Fin d → EuclideanSpace ℝ (Fin d)),
        (∑ a ∈ s, g a) i = ∑ a ∈ s, g a i := by
      intro s g
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih => simp [Finset.sum_insert ha, PiLp.add_apply, ih]
    rw [hsum_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_smul, PiLp.smul_apply, smul_eq_mul]
    dsimp only [Q]
    rw [Matrix.of_apply, mul_comm]
  have hQ_orth : Qᵀ * Q = 1 := by
    ext a c
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Q, Matrix.transpose_apply, Matrix.of_apply]
    have hinner : inner ℝ (U (EuclideanSpace.single a (1 : ℝ)))
        (U (EuclideanSpace.single c (1 : ℝ))) =
        inner ℝ (EuclideanSpace.single a (1 : ℝ)) (EuclideanSpace.single c (1 : ℝ)) :=
      U.inner_map_map _ _
    have hlhs : inner ℝ (U (EuclideanSpace.single a (1 : ℝ)))
        (U (EuclideanSpace.single c (1 : ℝ))) =
        ∑ i : Fin d, U (EuclideanSpace.single a (1 : ℝ)) i *
          U (EuclideanSpace.single c (1 : ℝ)) i := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial, mul_comm]
    have hrhs : inner ℝ (EuclideanSpace.single a (1 : ℝ)) (EuclideanSpace.single c (1 : ℝ)) =
        if a = c then (1 : ℝ) else 0 := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial,
        EuclideanSpace.single, PiLp.single_apply]
      by_cases hac : a = c
      · subst hac
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), Finset.sum_eq_single a]
        · simp
        · intro i _ hia; simp [hia]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hac)]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        by_cases hia : i = a
        · subst hia; simp [hac]
        · simp [hia]
    rw [← hlhs, hinner, hrhs]
  set Sigma₀ := localCov (normGaussianKernel d σ) lam₀ x
  have hCov_conj : localCov (normGaussianKernel d σ) lam_aff (U x + x_0) = Q * Sigma₀ * Qᵀ := by
    ext i j
    rw [localCov_apply, hL_aff, hL0, hμ_aff, hlam_eq, hφ_emb.integral_map]
    have hfun : (fun y : EuclideanSpace ℝ (Fin d) ↦
        normGaussianKernel d σ ((U x + x_0) - φ y) *
          (φ y i - (U x + x_0) i) * (φ y j - (U x + x_0) j)) =
        fun y ↦ ∑ a : Fin d, ∑ c : Fin d,
          Q i a * (normGaussianKernel d σ (x - y) * (y a - x a) * (y c - x c)) * Q j c := by
      ext y
      rw [hkern_inv y]
      have hdiff : φ y - (U x + x_0) = U (y - x) := by
        dsimp only [φ]
        rw [add_sub_add_right_eq_sub, ← map_sub]
      have hi : φ y i - (U x + x_0) i = U (y - x) i := (PiLp.ext_iff.mp hdiff) i
      have hj : φ y j - (U x + x_0) j = U (y - x) j := (PiLp.ext_iff.mp hdiff) j
      rw [hi, hj, hU_coord (y - x) i, hU_coord (y - x) j]
      calc normGaussianKernel d σ (x - y) * (∑ a, Q i a * (y - x) a) * (∑ c, Q j c * (y - x) c)
          = (∑ a, normGaussianKernel d σ (x - y) * (Q i a * (y - x) a)) *
              (∑ c, Q j c * (y - x) c) := by congr 1; exact Finset.mul_sum _ _ _
        _ = ∑ a, (normGaussianKernel d σ (x - y) * (Q i a * (y - x) a)) *
              (∑ c, Q j c * (y - x) c) := Finset.sum_mul _ _ _
        _ = ∑ a, ∑ c, Q i a * (normGaussianKernel d σ (x - y) * (y a - x a) * (y c - x c)) *
              Q j c := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun c _ ↦ ?_
            simp only [PiLp.sub_apply]
            ring
    simp_rw [hfun]
    have houter_int :
        (∫ y : EuclideanSpace ℝ (Fin d), ∑ a : Fin d, ∑ c : Fin d,
          Q i a * (normGaussianKernel d σ (x - y) * (y a - x a) * (y c - x c)) * Q j c ∂lam₀) =
        ∑ a : Fin d, ∫ y : EuclideanSpace ℝ (Fin d), ∑ c : Fin d,
          Q i a * (normGaussianKernel d σ (x - y) * (y a - x a) * (y c - x c)) * Q j c ∂lam₀ :=
      integral_finsetSum Finset.univ fun a _ ↦
        integrable_finsetSum Finset.univ fun c _ ↦ ((hint2 a c).const_mul (Q i a)).mul_const (Q j c)
    have hinner_int : ∀ a : Fin d,
        (∫ y : EuclideanSpace ℝ (Fin d), ∑ c : Fin d,
          Q i a * (normGaussianKernel d σ (x - y) * (y a - x a) * (y c - x c)) * Q j c ∂lam₀) =
        ∑ c : Fin d, ∫ y : EuclideanSpace ℝ (Fin d),
          Q i a * (normGaussianKernel d σ (x - y) * (y a - x a) * (y c - x c)) * Q j c ∂lam₀ :=
      fun a ↦ integral_finsetSum Finset.univ fun c _ ↦
        ((hint2 a c).const_mul (Q i a)).mul_const (Q j c)
    rw [houter_int]
    simp_rw [hinner_int]
    rw [Finset.sum_comm, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [integral_mul_const, integral_const_mul, Matrix.transpose_apply]
    have hSigma₀ : Sigma₀ a c = (A + ρ_b)⁻¹ *
        ∫ y : EuclideanSpace ℝ (Fin d),
          normGaussianKernel d σ (x - y) * (y a - x a) * (y c - x c) ∂lam₀ := by
      dsimp only [Sigma₀]; rw [localCov_apply, hL0, hμ0]
    rw [hSigma₀]
    ring
  have hchar : (localCov (normGaussianKernel d σ) lam_aff (U x + x_0)).charpoly =
      Sigma₀.charpoly := by
    rw [hCov_conj, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hQ_orth, Matrix.one_mul]
  have hS₀ : Sigma₀.IsHermitian := by
    rw [show Sigma₀ = Matrix.diagonal (fun i : Fin d ↦
        if i.val < m then σ ^ 2 else σ ^ 2 * normalNormSpectrum (d - m) η ρ_b w σ) from hlaw.2.2.1]
    exact isHermitian_diagonal_real _
  have hof : List.ofFn hS_aff.eigenvalues₀ = List.ofFn hS₀.eigenvalues₀ := by
    rw [← hS_aff.sort_roots_charpoly_eq_eigenvalues₀, hchar,
      hS₀.sort_roots_charpoly_eq_eigenvalues₀]
  have heq_fn : hS_aff.eigenvalues₀ = hS₀.eigenvalues₀ := List.ofFn_inj.mp hof
  rw [normalizedSpectrumInc_def, Matrix.IsHermitian.eigenvaluesInc_def, heq_fn,
    ← Matrix.IsHermitian.eigenvaluesInc_def, ← normalizedSpectrumInc_def]
  exact hlaw.2.2.2 hS₀ k

/-- Proposition 6.1 (Affine equivariance): for an arbitrary affine `m`-subspace
`x_0 + U(ℝ^m × {0})` with Gaussian normal profile of width `w > 0` and surface density `η > 0`,
at every ridge point `U x + x_0` and scale `σ > 0`, the smoothed intensity, local mean, normalized
covariance spectrum, and half-threshold count (`= m ↔ w ≤ σ`) match the coordinate ridge formulas
(`main.tex:339-345`). -/
theorem prop_6_1_affine_equivariance {d m : ℕ} (hm : m < d) {η w σ : ℝ}
    (hη : 0 < η) (hw : 0 < w) (hσ : 0 < σ)
    (U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (x_0 : EuclideanSpace ℝ (Fin d))
    {x : EuclideanSpace ℝ (Fin d)} (hx : ∀ i : Fin d, m ≤ i.val → x i = 0) :
    let lam_aff := affineSubspaceGaussianMeasure d m η w U x_0
    smoothedIntensity (normGaussianKernel d σ) lam_aff (U x + x_0) =
        smoothedIntensity (normGaussianKernel d σ) (subspaceGaussianMeasure d m η w) x ∧
      localMean (normGaussianKernel d σ) lam_aff (U x + x_0) = U x + x_0 ∧
      (∀ (hS_aff : (localCov (normGaussianKernel d σ) lam_aff (U x + x_0)).IsHermitian)
        (k : Fin (Fintype.card (Fin d))),
        normalizedSpectrumInc hS_aff σ k =
          if k.val < d - m then w ^ 2 / (w ^ 2 + σ ^ 2) else 1) ∧
      ∀ (hS_aff : (localCov (normGaussianKernel d σ) lam_aff (U x + x_0)).IsHermitian),
        dimCountAboveHalf (normalizedSpectrumInc hS_aff σ) = m ↔ w ≤ σ := by
  intro lam_aff
  let φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun y ↦ U y + x_0
  have hφ_emb : MeasurableEmbedding φ :=
    (U.toHomeomorph.trans (Homeomorph.addRight x_0)).measurableEmbedding
  have hlam_eq : lam_aff = (subspaceGaussianMeasure d m η w).map φ :=
    affineSubspaceGaussianMeasure_def d m η w U x_0
  have hkern_inv : ∀ y : EuclideanSpace ℝ (Fin d),
      normGaussianKernel d σ ((U x + x_0) - φ y) = normGaussianKernel d σ (x - y) := fun y ↦ by
    dsimp only [φ]
    rw [normGaussianKernel_def, normGaussianKernel_def, gaussianKernel_def, gaussianKernel_def]
    have hdiff : (U x + x_0) - (U y + x_0) = U (x - y) := by
      rw [add_sub_add_right_eq_sub, ← map_sub]
    rw [hdiff, U.norm_map]
  have hprop := prop_6_1_subspace_spectrum hm hη hw hσ hx
  dsimp only at hprop
  set lam₀ := subspaceGaussianMeasure d m η w
  set A := η * (2 * Real.pi * (w ^ 2 + σ ^ 2)) ^ (-((d - m : ℕ) : ℝ) / 2)
  have hA_pos : 0 < A := by dsimp only [A]; positivity
  have hL0 : smoothedIntensity (normGaussianKernel d σ) lam₀ x = A := hprop.1
  have hμ0 : localMean (normGaussianKernel d σ) lam₀ x = x := hprop.2.1
  have hL_aff : smoothedIntensity (normGaussianKernel d σ) lam_aff (U x + x_0) =
      smoothedIntensity (normGaussianKernel d σ) lam₀ x := by
    rw [smoothedIntensity_def, hlam_eq, hφ_emb.integral_map]
    simp_rw [hkern_inv]
    rw [← smoothedIntensity_def]
  obtain ⟨hint0c, hint1c, hint2c⟩ :=
    contaminationMeasure_moment_integrable hm.le hη hw zero_lt_one hσ hx
  rw [contaminationMeasure_def, integrable_add_measure] at hint0c hint1c
  have hint0 := hint0c.1
  have hint1 := hint1c.1
  have hint2 : ∀ a c : Fin d,
      Integrable (fun y ↦ normGaussianKernel d σ (x - y) * (y a - x a) * (y c - x c)) lam₀ :=
    fun a c ↦ (integrable_add_measure.mp (by rw [← contaminationMeasure_def]; exact hint2c a c)).1
  have hμ_aff : localMean (normGaussianKernel d σ) lam_aff (U x + x_0) = U x + x_0 := by
    rw [localMean_def, hL_aff, hL0, hlam_eq, hφ_emb.integral_map]
    have hfun : (fun y : EuclideanSpace ℝ (Fin d) ↦
        normGaussianKernel d σ ((U x + x_0) - φ y) • φ y) =
        fun y ↦ U.toContinuousLinearMap (normGaussianKernel d σ (x - y) • y) +
          normGaussianKernel d σ (x - y) • x_0 := by
      ext y; rw [hkern_inv y]; dsimp only [φ]
      rw [smul_add, ContinuousLinearMap.map_smul]; rfl
    simp_rw [hfun]
    rw [integral_add (U.toContinuousLinearMap.integrable_comp hint1) (hint0.smul_const x_0),
      U.toContinuousLinearMap.integral_comp_comm hint1, integral_smul_const]
    have h1_eq : ∫ y : EuclideanSpace ℝ (Fin d), normGaussianKernel d σ (x - y) • y ∂lam₀ =
        A • x := by
      have h := congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ A • z) hμ0
      rwa [localMean_def, hL0, smul_smul, mul_inv_cancel₀ hA_pos.ne', one_smul] at h
    have h0_eq : ∫ y : EuclideanSpace ℝ (Fin d), normGaussianKernel d σ (x - y) ∂lam₀ = A := by
      rw [← smoothedIntensity_def]; exact hL0
    rw [h1_eq, h0_eq]
    change A⁻¹ • (U (A • x) + A • x_0) = U x + x_0
    rw [map_smul, ← smul_add, smul_smul, inv_mul_cancel₀ hA_pos.ne', one_smul]
  have hspec_eq :
      ∀ (hS_aff : (localCov (normGaussianKernel d σ) lam_aff (U x + x_0)).IsHermitian),
        ∃ (hS₀ : (localCov (normGaussianKernel d σ) lam₀ x).IsHermitian),
          normalizedSpectrumInc hS_aff σ = normalizedSpectrumInc hS₀ σ := by
    intro hS_aff
    let Q : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i a ↦ U (EuclideanSpace.single a 1) i
    have hsum_apply : ∀ (s : Finset (Fin d)) (g : Fin d → EuclideanSpace ℝ (Fin d)) (i : Fin d),
        (∑ a ∈ s, g a) i = ∑ a ∈ s, g a i := by
      intro s g i
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih => simp [Finset.sum_insert ha, PiLp.add_apply, ih]
    have hU_coord : ∀ (z : EuclideanSpace ℝ (Fin d)) (i : Fin d),
        U z i = ∑ a : Fin d, Q i a * z a := by
      intro z i
      have hz_exp : z = ∑ a : Fin d, z a • EuclideanSpace.single a (1 : ℝ) := by
        ext j; rw [hsum_apply]
        simp only [PiLp.smul_apply, EuclideanSpace.single, PiLp.single_apply, smul_eq_mul]
        rw [Finset.sum_eq_single j]
        · simp
        · intro a _ haj; simp [haj.symm]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      conv_lhs => rw [hz_exp, map_sum]
      rw [hsum_apply]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [map_smul, PiLp.smul_apply, smul_eq_mul]; dsimp only [Q]
      rw [Matrix.of_apply, mul_comm]
    have hQ_orth : Qᵀ * Q = 1 := by
      ext a c; rw [Matrix.mul_apply, Matrix.one_apply]
      simp only [Q, Matrix.transpose_apply, Matrix.of_apply]
      have hinner := U.inner_map_map (EuclideanSpace.single a (1 : ℝ))
        (EuclideanSpace.single c (1 : ℝ))
      have hlhs : inner ℝ (U (EuclideanSpace.single a (1 : ℝ)))
          (U (EuclideanSpace.single c (1 : ℝ))) =
          ∑ i : Fin d, U (EuclideanSpace.single a (1 : ℝ)) i *
            U (EuclideanSpace.single c (1 : ℝ)) i := by
        simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial, mul_comm]
      have hrhs : inner ℝ (EuclideanSpace.single a (1 : ℝ)) (EuclideanSpace.single c (1 : ℝ)) =
          if a = c then (1 : ℝ) else 0 := by
        simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial,
          EuclideanSpace.single, PiLp.single_apply]
        by_cases hac : a = c
        · subst hac
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), Finset.sum_eq_single a]
          · simp
          · intro i _ hia; simp [hia]
          · intro ha; exact absurd (Finset.mem_univ a) ha
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hac)]
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          by_cases hia : i = a
          · subst hia; simp [hac]
          · simp [hia]
      rw [← hlhs, hinner, hrhs]
    set Sigma₀ := localCov (normGaussianKernel d σ) lam₀ x
    have hCov_conj : localCov (normGaussianKernel d σ) lam_aff (U x + x_0) = Q * Sigma₀ * Qᵀ := by
      ext i j
      rw [localCov_apply, hL_aff, hL0, hμ_aff, hlam_eq, hφ_emb.integral_map]
      have hfun : (fun y : EuclideanSpace ℝ (Fin d) ↦
          normGaussianKernel d σ ((U x + x_0) - φ y) *
            (φ y i - (U x + x_0) i) * (φ y j - (U x + x_0) j)) =
          fun y ↦ ∑ a : Fin d, ∑ c : Fin d,
            Q i a * (normGaussianKernel d σ (x - y) * (y a - x a) * (y c - x c)) * Q j c := by
        ext y; rw [hkern_inv y]
        have hdiff : φ y - (U x + x_0) = U (y - x) := by
          dsimp only [φ]; rw [add_sub_add_right_eq_sub, ← map_sub]
        have hi : φ y i - (U x + x_0) i = U (y - x) i := (PiLp.ext_iff.mp hdiff) i
        have hj : φ y j - (U x + x_0) j = U (y - x) j := (PiLp.ext_iff.mp hdiff) j
        rw [hi, hj, hU_coord (y - x) i, hU_coord (y - x) j]
        calc normGaussianKernel d σ (x - y) * (∑ a, Q i a * (y - x) a) *
              (∑ c, Q j c * (y - x) c)
            = (∑ a, normGaussianKernel d σ (x - y) * (Q i a * (y - x) a)) *
                (∑ c, Q j c * (y - x) c) := by congr 1; exact Finset.mul_sum _ _ _
          _ = ∑ a, (normGaussianKernel d σ (x - y) * (Q i a * (y - x) a)) *
                (∑ c, Q j c * (y - x) c) := Finset.sum_mul _ _ _
          _ = ∑ a, ∑ c, Q i a * (normGaussianKernel d σ (x - y) * (y a - x a) * (y c - x c)) *
                Q j c := by
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun c _ ↦ ?_
              simp only [PiLp.sub_apply]; ring
      simp_rw [hfun]
      have houter_int :
          (∫ y : EuclideanSpace ℝ (Fin d), ∑ a : Fin d, ∑ c : Fin d,
            Q i a * (normGaussianKernel d σ (x - y) * (y a - x a) * (y c - x c)) * Q j c ∂lam₀) =
          ∑ a : Fin d, ∫ y : EuclideanSpace ℝ (Fin d), ∑ c : Fin d,
            Q i a * (normGaussianKernel d σ (x - y) * (y a - x a) * (y c - x c)) * Q j c ∂lam₀ :=
        integral_finsetSum Finset.univ fun a _ ↦
          integrable_finsetSum Finset.univ fun c _ ↦
            ((hint2 a c).const_mul (Q i a)).mul_const (Q j c)
      have hinner_int : ∀ a : Fin d,
          (∫ y : EuclideanSpace ℝ (Fin d), ∑ c : Fin d,
            Q i a * (normGaussianKernel d σ (x - y) * (y a - x a) * (y c - x c)) * Q j c ∂lam₀) =
          ∑ c : Fin d, ∫ y : EuclideanSpace ℝ (Fin d),
            Q i a * (normGaussianKernel d σ (x - y) * (y a - x a) * (y c - x c)) * Q j c ∂lam₀ :=
        fun a ↦ integral_finsetSum Finset.univ fun c _ ↦
          ((hint2 a c).const_mul (Q i a)).mul_const (Q j c)
      rw [houter_int]; simp_rw [hinner_int]
      rw [Finset.sum_comm, Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [integral_mul_const, integral_const_mul, Matrix.transpose_apply]
      have hSigma₀ : Sigma₀ a c = A⁻¹ *
          ∫ y : EuclideanSpace ℝ (Fin d),
            normGaussianKernel d σ (x - y) * (y a - x a) * (y c - x c) ∂lam₀ := by
        dsimp only [Sigma₀]; rw [localCov_apply, hL0, hμ0]
      rw [hSigma₀]; ring
    have hchar : (localCov (normGaussianKernel d σ) lam_aff (U x + x_0)).charpoly =
        Sigma₀.charpoly := by
      rw [hCov_conj, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hQ_orth, Matrix.one_mul]
    have hS₀ : Sigma₀.IsHermitian := by
      rw [show Sigma₀ = Matrix.diagonal (fun i : Fin d ↦
          if i.val < m then σ ^ 2 else σ ^ 2 * w ^ 2 / (w ^ 2 + σ ^ 2)) from hprop.2.2.1]
      exact isHermitian_diagonal_real _
    have hof : List.ofFn hS_aff.eigenvalues₀ = List.ofFn hS₀.eigenvalues₀ := by
      rw [← hS_aff.sort_roots_charpoly_eq_eigenvalues₀, hchar,
        hS₀.sort_roots_charpoly_eq_eigenvalues₀]
    have heq_fn : hS_aff.eigenvalues₀ = hS₀.eigenvalues₀ := List.ofFn_inj.mp hof
    refine ⟨hS₀, funext fun k ↦ ?_⟩
    rw [normalizedSpectrumInc_def, normalizedSpectrumInc_def,
      Matrix.IsHermitian.eigenvaluesInc_def, Matrix.IsHermitian.eigenvaluesInc_def, heq_fn]
  refine ⟨hL_aff, hμ_aff, fun hS_aff k ↦ ?_, fun hS_aff ↦ ?_⟩
  · obtain ⟨hS₀, hspec⟩ := hspec_eq hS_aff
    rw [hspec]
    exact hprop.2.2.2 hS₀ k
  · obtain ⟨hS₀, hspec⟩ := hspec_eq hS_aff
    rw [hspec]
    exact prop_6_1_dimCount_iff hm hη hw hσ hx hS₀

end Theorem62

end Papers.arxiv_2609_16497
