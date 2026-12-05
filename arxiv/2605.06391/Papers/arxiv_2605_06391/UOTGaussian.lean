module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haruto Nakashima, Siddhartha Ganguly, Kenji
   Kashima, "Unbalanced Optimal Transport and Density Control for Discrete-Time Linear Systems",
   arXiv:2605.06391, https://arxiv.org/abs/2605.06391. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Haruto Nakashima, Siddhartha Ganguly, and
Kenji Kashima, "Unbalanced Optimal Transport and Density Control for Discrete-Time Linear
Systems", arXiv:2605.06391, https://arxiv.org/abs/2605.06391. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See Papers/arxiv_2605_06391/README.md.
-/
public import Papers.arxiv_2605_06391.ScaledGaussianKL

import PaperLib.MeasureTheory.OptimalTransport.GaussianBures
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Gelbrich Lower Bound and Gaussian Marginal Reduction for Unbalanced Optimal Transport

This module formalizes the unbalanced optimal transport (UOT) problem setup, the Gelbrich quadratic
transport lower bound, the deterministic affine Gaussian transport plan, and the Gaussian marginal
optimality theorem of Haruto Nakashima, Siddhartha Ganguly, and Kenji Kashima, *Unbalanced Optimal
Transport and Density Control for Discrete-Time Linear Systems* (`arXiv:2605.06391`, Sections 3.1
and 4.1).

## Main declarations

* `Papers.arxiv_2605_06391.IsScaledCoupling`,
  `Papers.arxiv_2605_06391.momentCouplingSet`,
  `Papers.arxiv_2605_06391.gelbrich_le_integral_of_isScaledCoupling`,
  `Papers.arxiv_2605_06391.gelbrich_le_integral_of_mem_momentCouplingSet`,
  `Papers.arxiv_2605_06391.gelbrich_le_sInf_momentCouplingSet`,
  `Papers.arxiv_2605_06391.uotOptimalMatrix`,
  `Papers.arxiv_2605_06391.uotOptimalAffineMap`,
  `Papers.arxiv_2605_06391.uotAffineCoupling`,
  `Papers.arxiv_2605_06391.isLeast_integral_scaledGaussianCoupling`,
  `Papers.arxiv_2605_06391.isLeast_integral_momentCouplingSet`.
* `Papers.arxiv_2605_06391.uotObjective`,
  `Papers.arxiv_2605_06391.uotMarginalsObjective`,
  `Papers.arxiv_2605_06391.iInf_uotMarginalsObjective_eq_iInf_uotObjective`,
  `Papers.arxiv_2605_06391.exists_gaussian_coupling_uotObjective_le`,
  `Papers.arxiv_2605_06391.uotObjective_uotAffineCoupling_le`,
  `Papers.arxiv_2605_06391.uotObjective_uotAffineCoupling_le_of_ne_top`.

## Source correspondence

* Section 3.1 in
  `arXiv:2605.06391`: `IsScaledCoupling`, `uotObjective`, `uotMarginalsObjective`,
  `iInf_uotMarginalsObjective_eq_iInf_uotObjective`, `uotObjective_zero`.
* Section 4.1, Proposition 1 in `arXiv:2605.06391`: `momentCouplingSet`,
  `gelbrich_le_integral_of_isScaledCoupling`, `gelbrich_le_integral_of_mem_momentCouplingSet`,
  `gelbrich_le_sInf_momentCouplingSet`, `uotOptimalMatrix`, `uotOptimalAffineMap`,
  `uotAffineCoupling`, `integral_norm_sub_sq_uotAffineCoupling`,
  `isLeast_integral_scaledGaussianCoupling`, `isLeast_integral_momentCouplingSet`.
* Section 4.1, Theorem 3 in `arXiv:2605.06391`:
  `exists_gaussian_coupling_uotObjective_le`, `uotObjective_uotAffineCoupling_le`,
  `uotObjective_uotAffineCoupling_le_of_ne_top`.

## Formalization Notes

* **Source covariance invertibility in Proposition 1 and Theorem 3**: Gaussian measures
  $c\,\mathcal{N}(m, \Sigma)$ in Section 2
  allow positive-semidefinite covariances $\Sigma \succeq O$. Equality in `\label{eq:gelbrich}` and
  Gaussian optimality in `\label{thm:gaussian-optimality}` hold for all $\Sigma_1, \Sigma_2 \succeq
  O$ via a joint Gaussian coupling (`isLeast_integral_scaledGaussianCoupling`,
  `exists_gaussian_coupling_uotObjective_le`), while the deterministic affine map
  $T = \Sigma_1^{-1/2}(\Sigma_1^{1/2}\Sigma_2\Sigma_1^{1/2})^{1/2}\Sigma_1^{-1/2}$ requires
  $\Sigma_1 \succ O$, which holds automatically whenever $\pi_1 \ll \mathrm{Leb}$ as in Section 3.1
  (`uotObjective_uotAffineCoupling_le`) or whenever $J(\pi) < \infty$
  (`uotObjective_uotAffineCoupling_le_of_ne_top`).
-/

public section

namespace Papers.arxiv_2605_06391

open MeasureTheory ProbabilityTheory InformationTheory Matrix Ring Set
open scoped ENNReal NNReal MatrixOrder RealInnerProductSpace

/-! ### 1. Scaled couplings and the Gelbrich lower bound -/

section ScaledCouplings

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- `IsScaledCoupling π π₁ π₂` states that `π` is a nonnegative measure on `X × Y` whose pushforward
marginals are `π.fst = π₁` and `π.snd = π₂` (allowing arbitrary common total mass). -/
def IsScaledCoupling (π : Measure (X × Y)) (π₁ : Measure X) (π₂ : Measure Y) : Prop :=
  π.fst = π₁ ∧ π.snd = π₂

theorem isScaledCoupling_def (π : Measure (X × Y)) (π₁ : Measure X) (π₂ : Measure Y) :
    IsScaledCoupling π π₁ π₂ = (π.fst = π₁ ∧ π.snd = π₂) := (rfl)

@[simp, grind =] theorem isScaledCoupling_iff {π : Measure (X × Y)} {π₁ : Measure X}
    {π₂ : Measure Y} : IsScaledCoupling π π₁ π₂ ↔ π.fst = π₁ ∧ π.snd = π₂ := Iff.rfl

theorem isScaledCoupling_iff_isCoupling {π : Measure (X × Y)} {π₁ : Measure X} {π₂ : Measure Y} :
    IsScaledCoupling π π₁ π₂ ↔ TauCeti.IsCoupling π π₁ π₂ :=
  ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩, fun h ↦ ⟨h.fst_eq, h.snd_eq⟩⟩

theorem IsScaledCoupling.toIsCoupling {π : Measure (X × Y)} {π₁ : Measure X} {π₂ : Measure Y}
    (h : IsScaledCoupling π π₁ π₂) : TauCeti.IsCoupling π π₁ π₂ := ⟨h.1, h.2⟩

/-- The zero product measure is a scaled coupling of zero marginals. -/
theorem isScaledCoupling_zero :
    IsScaledCoupling (0 : Measure (X × Y)) (0 : Measure X) (0 : Measure Y) :=
  ⟨Measure.fst_zero, Measure.snd_zero⟩

theorem IsScaledCoupling.fst_eq {π : Measure (X × Y)} {π₁ : Measure X} {π₂ : Measure Y}
    (h : IsScaledCoupling π π₁ π₂) : π.fst = π₁ := h.1

theorem IsScaledCoupling.snd_eq {π : Measure (X × Y)} {π₁ : Measure X} {π₂ : Measure Y}
    (h : IsScaledCoupling π π₁ π₂) : π.snd = π₂ := h.2

theorem IsScaledCoupling.measure_univ_left {π : Measure (X × Y)} {π₁ : Measure X} {π₂ : Measure Y}
    (h : IsScaledCoupling π π₁ π₂) : π₁ Set.univ = π Set.univ := h.toIsCoupling.measure_univ_left

theorem IsScaledCoupling.measure_univ_right {π : Measure (X × Y)} {π₁ : Measure X} {π₂ : Measure Y}
    (h : IsScaledCoupling π π₁ π₂) : π₂ Set.univ = π Set.univ := h.toIsCoupling.measure_univ_right

theorem IsScaledCoupling.measureMass_left {π : Measure (X × Y)} {π₁ : Measure X} {π₂ : Measure Y}
    (h : IsScaledCoupling π π₁ π₂) : measureMass π₁ = measureMass π := h.fst_eq ▸ measureMass_fst π

theorem IsScaledCoupling.measureMass_right {π : Measure (X × Y)} {π₁ : Measure X} {π₂ : Measure Y}
    (h : IsScaledCoupling π π₁ π₂) : measureMass π₂ = measureMass π := h.snd_eq ▸ measureMass_snd π

theorem IsScaledCoupling.measureMass_eq {π : Measure (X × Y)} {π₁ : Measure X} {π₂ : Measure Y}
    (h : IsScaledCoupling π π₁ π₂) : measureMass π₁ = measureMass π₂ :=
  h.measureMass_left.trans h.measureMass_right.symm

/-- Scaling a coupling by `c : ℝ≥0∞` scales both marginals by `c`. -/
theorem IsScaledCoupling.smul {π : Measure (X × Y)} {π₁ : Measure X} {π₂ : Measure Y}
    (h : IsScaledCoupling π π₁ π₂) (c : ℝ≥0∞) :
    IsScaledCoupling (c • π) (c • π₁) (c • π₂) :=
  isScaledCoupling_iff_isCoupling.mpr (h.toIsCoupling.smul c)

/-- Normalizing a scaled coupling yields a probability coupling of the normalized marginals. -/
theorem IsScaledCoupling.isCoupling_normalizeMeasure {π : Measure (X × Y)} {π₁ : Measure X}
    {π₂ : Measure Y} (h : IsScaledCoupling π π₁ π₂) :
    TauCeti.IsCoupling (normalizeMeasure π) (normalizeMeasure π₁) (normalizeMeasure π₂) := by
  rw [normalizeMeasure_def, normalizeMeasure_def, normalizeMeasure_def, h.measure_univ_left,
    h.measure_univ_right]
  exact h.toIsCoupling.smul (π Set.univ)⁻¹

end ScaledCouplings

/-- Any scaled coupling of two `MemFiniteMomentPlus 2` marginals automatically belongs to
`MemFiniteMomentPlus 2`. -/
theorem IsScaledCoupling.memFiniteMomentPlus_two {X Y : Type*} [NormedAddCommGroup X]
    [NormedAddCommGroup Y] [MeasurableSpace X] [MeasurableSpace Y]
    [OpensMeasurableSpace X] [OpensMeasurableSpace Y] [SecondCountableTopologyEither X Y]
    {π : Measure (X × Y)} {π₁ : Measure X} {π₂ : Measure Y}
    (hcpl : IsScaledCoupling π π₁ π₂)
    (h₁ : MemFiniteMomentPlus 2 π₁) (h₂ : MemFiniteMomentPlus 2 π₂) :
    MemFiniteMomentPlus 2 π := by
  have := h₁.isFiniteMeasure
  have := hcpl.toIsCoupling.isFiniteMeasure
  rw [memFiniteMomentPlus_iff]
  refine ⟨inferInstance, ?_⟩
  have hbound : Integrable (fun z : X × Y ↦ ‖z.1‖ ^ (2 : ℝ) + ‖z.2‖ ^ (2 : ℝ)) π :=
    (hcpl.toIsCoupling.integrable_comp_fst h₁.integrable_norm_rpow).add
      (hcpl.toIsCoupling.integrable_comp_snd h₂.integrable_norm_rpow)
  refine hbound.mono' (by fun_prop) (.of_forall fun z ↦ ?_)
  simp only [Real.rpow_two]
  rw [Real.norm_of_nonneg (sq_nonneg _), Prod.norm_def]
  rcases le_total ‖z.1‖ ‖z.2‖ with hle | hle
  · rw [max_eq_right hle]; linarith [sq_nonneg ‖z.1‖]
  · rw [max_eq_left hle]; linarith [sq_nonneg ‖z.2‖]

section MomentCouplingSet

variable {d : ℕ}

/-- Moment-constrained coupling set $\mathcal{C}$ of nonnegative finite-second-moment plans `π` on
`EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)` with mass `c₁` and normalized marginal means
and covariances `(m₁, S₁)` and `(m₂, S₂)`. -/
def momentCouplingSet (c₁ : ℝ)
    (m₁ : EuclideanSpace ℝ (Fin d)) (S₁ : Matrix (Fin d) (Fin d) ℝ)
    (m₂ : EuclideanSpace ℝ (Fin d)) (S₂ : Matrix (Fin d) (Fin d) ℝ) :
    Set (Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :=
  {π | MemFiniteMomentPlus 2 π ∧ measureMass π = c₁ ∧
    (∫ x, x ∂normalizeMeasure π.fst) = m₁ ∧ TauCeti.covMatrix (normalizeMeasure π.fst) = S₁ ∧
    (∫ y, y ∂normalizeMeasure π.snd) = m₂ ∧ TauCeti.covMatrix (normalizeMeasure π.snd) = S₂}

/-- Definitional unfolding of `momentCouplingSet`. -/
theorem momentCouplingSet_def (c₁ : ℝ)
    (m₁ : EuclideanSpace ℝ (Fin d)) (S₁ : Matrix (Fin d) (Fin d) ℝ)
    (m₂ : EuclideanSpace ℝ (Fin d)) (S₂ : Matrix (Fin d) (Fin d) ℝ) :
    momentCouplingSet c₁ m₁ S₁ m₂ S₂ =
      {π | MemFiniteMomentPlus 2 π ∧ measureMass π = c₁ ∧
        (∫ x, x ∂normalizeMeasure π.fst) = m₁ ∧ TauCeti.covMatrix (normalizeMeasure π.fst) = S₁ ∧
        (∫ y, y ∂normalizeMeasure π.snd) = m₂ ∧
          TauCeti.covMatrix (normalizeMeasure π.snd) = S₂} := (rfl)

@[simp, grind =] theorem mem_momentCouplingSet_iff {c₁ : ℝ}
    {m₁ : EuclideanSpace ℝ (Fin d)} {S₁ : Matrix (Fin d) (Fin d) ℝ}
    {m₂ : EuclideanSpace ℝ (Fin d)} {S₂ : Matrix (Fin d) (Fin d) ℝ}
    {π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} :
    π ∈ momentCouplingSet c₁ m₁ S₁ m₂ S₂ ↔
      MemFiniteMomentPlus 2 π ∧ measureMass π = c₁ ∧
        (∫ x, x ∂normalizeMeasure π.fst) = m₁ ∧ TauCeti.covMatrix (normalizeMeasure π.fst) = S₁ ∧
        (∫ y, y ∂normalizeMeasure π.snd) = m₂ ∧
          TauCeti.covMatrix (normalizeMeasure π.snd) = S₂ := Iff.rfl

theorem mem_momentCouplingSet_of_isScaledCoupling {c₁ : ℝ}
    {m₁ m₂ : EuclideanSpace ℝ (Fin d)} {S₁ S₂ : Matrix (Fin d) (Fin d) ℝ}
    {π₁ π₂ : Measure (EuclideanSpace ℝ (Fin d))}
    {π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hπ : MemFiniteMomentPlus 2 π) (hcpl : IsScaledCoupling π π₁ π₂) (hmass : measureMass π = c₁)
    (hm₁ : ∫ x, x ∂normalizeMeasure π₁ = m₁) (hS₁ : TauCeti.covMatrix (normalizeMeasure π₁) = S₁)
    (hm₂ : ∫ y, y ∂normalizeMeasure π₂ = m₂) (hS₂ : TauCeti.covMatrix (normalizeMeasure π₂) = S₂) :
    π ∈ momentCouplingSet c₁ m₁ S₁ m₂ S₂ := by
  rw [mem_momentCouplingSet_iff, hcpl.fst_eq, hcpl.snd_eq]; exact ⟨hπ, hmass, hm₁, hS₁, hm₂, hS₂⟩

/-- Every scaled coupling of `scaledGaussian c₁ m₁ S₁` and `scaledGaussian c₁ m₂ S₂` (`0 < c₁`,
`S₁.PosSemidef`, `S₂.PosSemidef`) belongs to `momentCouplingSet c₁ m₁ S₁ m₂ S₂`. -/
theorem mem_momentCouplingSet_of_isScaledCoupling_scaledGaussian {c₁ : ℝ} (hc₁ : 0 < c₁)
    (m₁ m₂ : EuclideanSpace ℝ (Fin d)) {S₁ S₂ : Matrix (Fin d) (Fin d) ℝ}
    (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef)
    {π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hcpl : IsScaledCoupling π (scaledGaussian c₁ m₁ S₁) (scaledGaussian c₁ m₂ S₂)) :
    π ∈ momentCouplingSet c₁ m₁ S₁ m₂ S₂ := by
  have hπ := hcpl.memFiniteMomentPlus_two (memFiniteMomentPlus_two_scaledGaussian c₁ m₁ S₁)
    (memFiniteMomentPlus_two_scaledGaussian c₁ m₂ S₂)
  refine mem_momentCouplingSet_of_isScaledCoupling hπ hcpl ?_ ?_ ?_ ?_ ?_
  · rw [← hcpl.measureMass_left, measureMass_scaledGaussian hc₁.le]
  · rw [normalizeMeasure_scaledGaussian hc₁, integral_id_multivariateGaussian]
  · rw [normalizeMeasure_scaledGaussian hc₁,
      TauCeti.Probability.covMatrix_multivariateGaussian _ hS₁]
  · rw [normalizeMeasure_scaledGaussian hc₁, integral_id_multivariateGaussian]
  · rw [normalizeMeasure_scaledGaussian hc₁,
      TauCeti.Probability.covMatrix_multivariateGaussian _ hS₂]

/-- Nonemptiness of `momentCouplingSet c₁ m₁ S₁ m₂ S₂` for `0 < c₁` and `S₁, S₂` PSD. -/
theorem momentCouplingSet_nonempty_of_posSemidef {c₁ : ℝ} (hc₁ : 0 < c₁)
    (m₁ m₂ : EuclideanSpace ℝ (Fin d)) {S₁ S₂ : Matrix (Fin d) (Fin d) ℝ}
    (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef) :
    (momentCouplingSet c₁ m₁ S₁ m₂ S₂).Nonempty := by
  refine ⟨ENNReal.ofReal c₁ • (multivariateGaussian m₁ S₁).prod (multivariateGaussian m₂ S₂),
    mem_momentCouplingSet_of_isScaledCoupling_scaledGaussian hc₁ m₁ m₂ hS₁ hS₂ ?_⟩
  rw [scaledGaussian_def, scaledGaussian_def]
  exact (isScaledCoupling_iff_isCoupling.mpr
    (TauCeti.isCoupling_prod (multivariateGaussian m₁ S₁) (multivariateGaussian m₂ S₂))).smul
    (ENNReal.ofReal c₁)

/-- **Scaled Gelbrich lower bound (coupling form)**: for any `MemFiniteMomentPlus 2` plan `π` of
positive mass `c₁` coupling `π₁` and `π₂`, `∫ z, ‖z.2 - z.1‖ ^ 2 ∂π` is bounded below by `c₁` times
the Bures–Wasserstein expression of the normalized marginals. -/
theorem gelbrich_le_integral_of_isScaledCoupling {c₁ : ℝ} (hc₁ : 0 < c₁)
    {π₁ π₂ : Measure (EuclideanSpace ℝ (Fin d))}
    {π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hπ : MemFiniteMomentPlus 2 π) (hcpl : IsScaledCoupling π π₁ π₂) (hmass : measureMass π = c₁) :
    c₁ * TauCeti.gaussianWassersteinSq (∫ x, x ∂normalizeMeasure π₁) (∫ y, y ∂normalizeMeasure π₂)
        (TauCeti.covMatrix (normalizeMeasure π₁)) (TauCeti.covMatrix (normalizeMeasure π₂)) ≤
      ∫ z, ‖z.2 - z.1‖ ^ 2 ∂π := by
  have := hπ.isFiniteMeasure
  have hπ₁ : MemFiniteMomentPlus 2 π₁ := hcpl.fst_eq ▸ hπ.fst two_pos.le
  have hπ₂ : MemFiniteMomentPlus 2 π₂ := hcpl.snd_eq ▸ hπ.snd two_pos.le
  have := hπ₁.isFiniteMeasure; have := hπ₂.isFiniteMeasure
  have : IsProbabilityMeasure (normalizeMeasure π₁) :=
    isProbabilityMeasure_normalizeMeasure (hcpl.measureMass_left.trans hmass ▸ hc₁)
  have : IsProbabilityMeasure (normalizeMeasure π₂) :=
    isProbabilityMeasure_normalizeMeasure (hcpl.measureMass_right.trans hmass ▸ hc₁)
  have hgel := gelbrich_le_integral_norm_sub_sq hcpl.isCoupling_normalizeMeasure
    (memLp_two_normalizeMeasure hπ₁) (memLp_two_normalizeMeasure hπ₂)
  have hsymm : ∫ z, ‖z.1 - z.2‖ ^ 2 ∂normalizeMeasure π =
      ∫ z, ‖z.2 - z.1‖ ^ 2 ∂normalizeMeasure π :=
    integral_congr_ae (.of_forall fun z ↦ by dsimp only; rw [norm_sub_rev])
  have hscale : ∫ z, ‖z.2 - z.1‖ ^ 2 ∂π = c₁ * ∫ z, ‖z.2 - z.1‖ ^ 2 ∂normalizeMeasure π := by
    conv_lhs => rw [← smul_normalizeMeasure π, hmass]
    rw [integral_smul_measure, ENNReal.toReal_ofReal hc₁.le, smul_eq_mul]
  rw [hscale, ← hsymm]; exact mul_le_mul_of_nonneg_left hgel hc₁.le

/-- **Scaled Gelbrich lower bound (`momentCouplingSet` form)**. -/
theorem gelbrich_le_integral_of_mem_momentCouplingSet {c₁ : ℝ} (hc₁ : 0 < c₁)
    {m₁ m₂ : EuclideanSpace ℝ (Fin d)} {S₁ S₂ : Matrix (Fin d) (Fin d) ℝ}
    {π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hπ : π ∈ momentCouplingSet c₁ m₁ S₁ m₂ S₂) :
    c₁ * TauCeti.gaussianWassersteinSq m₁ m₂ S₁ S₂ ≤ ∫ z, ‖z.2 - z.1‖ ^ 2 ∂π := by
  obtain ⟨hfin, hmass, hm₁, hS₁, hm₂, hS₂⟩ := hπ
  have hle := gelbrich_le_integral_of_isScaledCoupling hc₁ hfin ⟨rfl, rfl⟩ hmass
  rwa [hm₁, hS₁, hm₂, hS₂] at hle

/-- **Scaled Gelbrich infimum lower bound** over a nonempty `momentCouplingSet`. -/
theorem gelbrich_le_sInf_momentCouplingSet {c₁ : ℝ} (hc₁ : 0 < c₁)
    {m₁ m₂ : EuclideanSpace ℝ (Fin d)} {S₁ S₂ : Matrix (Fin d) (Fin d) ℝ}
    (hne : (momentCouplingSet c₁ m₁ S₁ m₂ S₂).Nonempty) :
    c₁ * TauCeti.gaussianWassersteinSq m₁ m₂ S₁ S₂ ≤
      sInf ((fun π ↦ ∫ z, ‖z.2 - z.1‖ ^ 2 ∂π) '' momentCouplingSet c₁ m₁ S₁ m₂ S₂) := by
  refine le_csInf (hne.image _) ?_; rintro _ ⟨π, hπ, rfl⟩
  exact gelbrich_le_integral_of_mem_momentCouplingSet hc₁ hπ

/-- Extended-nonnegative infimum form of the scaled Gelbrich bound over `momentCouplingSet`. -/
theorem ofReal_gelbrich_le_iInf_momentCouplingSet {c₁ : ℝ} (hc₁ : 0 < c₁)
    (m₁ m₂ : EuclideanSpace ℝ (Fin d)) (S₁ S₂ : Matrix (Fin d) (Fin d) ℝ) :
    ENNReal.ofReal (c₁ * TauCeti.gaussianWassersteinSq m₁ m₂ S₁ S₂) ≤
      ⨅ (π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
        (_ : π ∈ momentCouplingSet c₁ m₁ S₁ m₂ S₂), ∫⁻ z, ENNReal.ofReal (‖z.2 - z.1‖ ^ 2) ∂π := by
  refine le_iInf₂ fun π hπ ↦ ?_
  rw [MemFiniteMomentPlus.lintegral_norm_sub_sq_eq hπ.1]
  exact ENNReal.ofReal_le_ofReal (gelbrich_le_integral_of_mem_momentCouplingSet hc₁ hπ)

end MomentCouplingSet

/-! ### 2. Affine Gaussian optimal transport and degenerate PSD attainment -/

section AffineTransport

variable {d : ℕ}

/-- Optimal linear transport matrix
$T = \Sigma_1^{-1/2}(\Sigma_1^{1/2}\Sigma_2\Sigma_1^{1/2})^{1/2}\Sigma_1^{-1/2}$ between Gaussian
marginals when $\Sigma_1 \succ O$. -/
noncomputable def uotOptimalMatrix (S₁ S₂ : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (CFC.sqrt S₁)⁻¹ * CFC.sqrt (CFC.sqrt S₁ * S₂ * CFC.sqrt S₁) * (CFC.sqrt S₁)⁻¹

theorem uotOptimalMatrix_def (S₁ S₂ : Matrix (Fin d) (Fin d) ℝ) :
    uotOptimalMatrix S₁ S₂ =
      (CFC.sqrt S₁)⁻¹ * CFC.sqrt (CFC.sqrt S₁ * S₂ * CFC.sqrt S₁) * (CFC.sqrt S₁)⁻¹ := (rfl)

/-- Optimal affine transport map $x \mapsto T x + (m_2 - T m_1)$ associated with
`uotOptimalMatrix S₁ S₂`. -/
noncomputable def uotOptimalAffineMap (m₁ m₂ : EuclideanSpace ℝ (Fin d))
    (S₁ S₂ : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (uotOptimalMatrix S₁ S₂).toEuclideanLin x + (m₂ - (uotOptimalMatrix S₁ S₂).toEuclideanLin m₁)

theorem uotOptimalAffineMap_def (m₁ m₂ : EuclideanSpace ℝ (Fin d))
    (S₁ S₂ : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    uotOptimalAffineMap m₁ m₂ S₁ S₂ x =
      (uotOptimalMatrix S₁ S₂).toEuclideanLin x +
        (m₂ - (uotOptimalMatrix S₁ S₂).toEuclideanLin m₁) := (rfl)

@[simp, grind =] theorem uotOptimalAffineMap_apply_self (m₁ m₂ : EuclideanSpace ℝ (Fin d))
    (S₁ S₂ : Matrix (Fin d) (Fin d) ℝ) : uotOptimalAffineMap m₁ m₂ S₁ S₂ m₁ = m₂ := by
  rw [uotOptimalAffineMap_def]; abel

theorem uotOptimalAffineMap_eq_sub (m₁ m₂ : EuclideanSpace ℝ (Fin d))
    (S₁ S₂ : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    uotOptimalAffineMap m₁ m₂ S₁ S₂ x =
      (uotOptimalMatrix S₁ S₂).toEuclideanLin (x - m₁) + m₂ := by
  rw [uotOptimalAffineMap_def, map_sub]; abel

@[continuity, fun_prop] theorem continuous_uotOptimalAffineMap (m₁ m₂ : EuclideanSpace ℝ (Fin d))
    (S₁ S₂ : Matrix (Fin d) (Fin d) ℝ) : Continuous (uotOptimalAffineMap m₁ m₂ S₁ S₂) := by
  unfold uotOptimalAffineMap; fun_prop

@[fun_prop] theorem measurable_uotOptimalAffineMap (m₁ m₂ : EuclideanSpace ℝ (Fin d))
    (S₁ S₂ : Matrix (Fin d) (Fin d) ℝ) : Measurable (uotOptimalAffineMap m₁ m₂ S₁ S₂) :=
  (continuous_uotOptimalAffineMap m₁ m₂ S₁ S₂).measurable

/-- Scaled deterministic graph coupling $c_1\,(\mathrm{id}, T_{m_1, m_2, \Sigma_1, \Sigma_2})_\#
\mathcal{N}(m_1, \Sigma_1)$ induced by `uotOptimalAffineMap`. -/
noncomputable def uotAffineCoupling (c₁ : ℝ) (m₁ m₂ : EuclideanSpace ℝ (Fin d))
    (S₁ S₂ : Matrix (Fin d) (Fin d) ℝ) :
    Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
  ENNReal.ofReal c₁ •
    TauCeti.graphPlan (uotOptimalAffineMap m₁ m₂ S₁ S₂) (multivariateGaussian m₁ S₁)

theorem uotAffineCoupling_def (c₁ : ℝ) (m₁ m₂ : EuclideanSpace ℝ (Fin d))
    (S₁ S₂ : Matrix (Fin d) (Fin d) ℝ) :
    uotAffineCoupling c₁ m₁ m₂ S₁ S₂ =
      ENNReal.ofReal c₁ •
        TauCeti.graphPlan (uotOptimalAffineMap m₁ m₂ S₁ S₂) (multivariateGaussian m₁ S₁) := (rfl)

/-- Every `uotAffineCoupling` is a finite measure. -/
instance instIsFiniteMeasureUotAffineCoupling (c₁ : ℝ) (m₁ m₂ : EuclideanSpace ℝ (Fin d))
    (S₁ S₂ : Matrix (Fin d) (Fin d) ℝ) :
    IsFiniteMeasure (uotAffineCoupling c₁ m₁ m₂ S₁ S₂) :=
  ⟨by rw [uotAffineCoupling_def, smul_apply, measure_univ, smul_eq_mul, mul_one]
      exact ENNReal.ofReal_lt_top⟩

@[simp] theorem uotAffineCoupling_zero_left {c₁ : ℝ} (hc₁ : c₁ ≤ 0)
    (m₁ m₂ : EuclideanSpace ℝ (Fin d)) (S₁ S₂ : Matrix (Fin d) (Fin d) ℝ) :
    uotAffineCoupling c₁ m₁ m₂ S₁ S₂ = 0 := by
  rw [uotAffineCoupling_def, ENNReal.ofReal_eq_zero.mpr hc₁, zero_smul]

@[simp, grind =] theorem measureMass_uotAffineCoupling {c₁ : ℝ} (hc₁ : 0 ≤ c₁)
    (m₁ m₂ : EuclideanSpace ℝ (Fin d)) (S₁ S₂ : Matrix (Fin d) (Fin d) ℝ) :
    measureMass (uotAffineCoupling c₁ m₁ m₂ S₁ S₂) = c₁ := by
  rw [uotAffineCoupling_def, measureMass_ofReal_smul hc₁, measureMass_prob, mul_one]

@[simp, grind =] theorem normalizeMeasure_uotAffineCoupling {c₁ : ℝ} (hc₁ : 0 < c₁)
    (m₁ m₂ : EuclideanSpace ℝ (Fin d)) (S₁ S₂ : Matrix (Fin d) (Fin d) ℝ) :
    normalizeMeasure (uotAffineCoupling c₁ m₁ m₂ S₁ S₂) =
      TauCeti.graphPlan (uotOptimalAffineMap m₁ m₂ S₁ S₂) (multivariateGaussian m₁ S₁) := by
  rw [uotAffineCoupling_def, normalizeMeasure_ofReal_smul_prob hc₁]

/-- For positive-definite `S₁`, `uotOptimalMatrix S₁ S₂` agrees with the matrix geometric mean
`TauCeti.geometricMean S₁⁻¹ʳ S₂`. -/
theorem uotOptimalMatrix_eq_geometricMean {S₁ : Matrix (Fin d) (Fin d) ℝ}
    (hS₁ : S₁.PosDef) (S₂ : Matrix (Fin d) (Fin d) ℝ) :
    uotOptimalMatrix S₁ S₂ = TauCeti.geometricMean S₁⁻¹ʳ S₂ := by
  rw [uotOptimalMatrix_def, ← hS₁.geometricMean_ringInverse_eq_sqrt_mul_mul_sqrt]

/-- For positive-definite `S₁`, `uotOptimalAffineMap m₁ m₂ S₁ S₂` agrees with
`TauCeti.Probability.affineGeometricMean S₁ S₂ m₁ m₂`. -/
theorem uotOptimalAffineMap_eq_affineGeometricMean (m₁ m₂ : EuclideanSpace ℝ (Fin d))
    {S₁ : Matrix (Fin d) (Fin d) ℝ} (hS₁ : S₁.PosDef) (S₂ : Matrix (Fin d) (Fin d) ℝ) :
    uotOptimalAffineMap m₁ m₂ S₁ S₂ = TauCeti.Probability.affineGeometricMean S₁ S₂ m₁ m₂ := by
  funext x
  rw [uotOptimalAffineMap_eq_sub, uotOptimalMatrix_eq_geometricMean hS₁ S₂,
    TauCeti.Probability.affineGeometricMean_sub]

/-- The unscaled graph plan of `uotOptimalAffineMap` over `multivariateGaussian m₁ S₁` is a joint
Gaussian probability measure on `EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)`. -/
instance instIsGaussianGraphPlanUotOptimalAffineMap (m₁ m₂ : EuclideanSpace ℝ (Fin d))
    (S₁ S₂ : Matrix (Fin d) (Fin d) ℝ) :
    IsGaussian
      (TauCeti.graphPlan (uotOptimalAffineMap m₁ m₂ S₁ S₂) (multivariateGaussian m₁ S₁)) := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ]
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
    (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))).prod
      (uotOptimalMatrix S₁ S₂).toEuclideanLin.toContinuousLinearMap
  let b : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
    (0, m₂ - (uotOptimalMatrix S₁ S₂).toEuclideanLin m₁)
  have hmap : TauCeti.graphPlan (uotOptimalAffineMap m₁ m₂ S₁ S₂) (multivariateGaussian m₁ S₁) =
      ((multivariateGaussian m₁ S₁).map L).map (fun z ↦ z + b) := by
    rw [TauCeti.graphPlan_def, Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1; funext x; simp [L, b, uotOptimalAffineMap_def]
  rw [hmap]; infer_instance

/-- For `0 < c₁`, normalizing `uotAffineCoupling c₁ m₁ m₂ S₁ S₂` yields a joint Gaussian measure. -/
theorem isGaussian_normalizeMeasure_uotAffineCoupling {c₁ : ℝ} (hc₁ : 0 < c₁)
    (m₁ m₂ : EuclideanSpace ℝ (Fin d)) (S₁ S₂ : Matrix (Fin d) (Fin d) ℝ) :
    IsGaussian (normalizeMeasure (uotAffineCoupling c₁ m₁ m₂ S₁ S₂)) := by
  rw [normalizeMeasure_uotAffineCoupling hc₁]; infer_instance

/-- Every `uotAffineCoupling c₁ m₁ m₂ S₁ S₂` belongs to `MemFiniteMomentPlus 2`. -/
theorem memFiniteMomentPlus_two_uotAffineCoupling (c₁ : ℝ)
    (m₁ m₂ : EuclideanSpace ℝ (Fin d)) (S₁ S₂ : Matrix (Fin d) (Fin d) ℝ) :
    MemFiniteMomentPlus 2 (uotAffineCoupling c₁ m₁ m₂ S₁ S₂) :=
  (memFiniteMomentPlus_two_iff_memLp.mpr
    ⟨inferInstance, IsGaussian.memLp_two_id (μ := TauCeti.graphPlan
      (uotOptimalAffineMap m₁ m₂ S₁ S₂) (multivariateGaussian m₁ S₁))⟩).smul_ofReal c₁

/-- When `S₁.PosDef` and `S₂.PosSemidef`, `uotAffineCoupling c₁ m₁ m₂ S₁ S₂` is a scaled coupling of
`scaledGaussian c₁ m₁ S₁` and `scaledGaussian c₁ m₂ S₂`. -/
theorem isScaledCoupling_uotAffineCoupling (c₁ : ℝ) (m₁ m₂ : EuclideanSpace ℝ (Fin d))
    {S₁ S₂ : Matrix (Fin d) (Fin d) ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosSemidef) :
    IsScaledCoupling (uotAffineCoupling c₁ m₁ m₂ S₁ S₂)
      (scaledGaussian c₁ m₁ S₁) (scaledGaussian c₁ m₂ S₂) := by
  have hlaw : HasLaw (uotOptimalAffineMap m₁ m₂ S₁ S₂)
      (multivariateGaussian m₂ S₂) (multivariateGaussian m₁ S₁) :=
    ⟨(measurable_uotOptimalAffineMap m₁ m₂ S₁ S₂).aemeasurable,
      uotOptimalAffineMap_eq_affineGeometricMean m₁ m₂ hS₁ S₂ ▸
        TauCeti.Probability.map_affineGeometricMean_multivariateGaussian m₁ m₂ hS₁ hS₂⟩
  rw [uotAffineCoupling_def, scaledGaussian_def, scaledGaussian_def]
  exact (isScaledCoupling_iff_isCoupling.mpr (TauCeti.isCoupling_graphPlan hlaw)).smul
    (ENNReal.ofReal c₁)

/-- **Exact quadratic transport cost of `uotAffineCoupling`**: when `0 ≤ c₁`, `S₁.PosDef`, and
`S₂.PosSemidef`, the quadratic cost of `uotAffineCoupling c₁ m₁ m₂ S₁ S₂` equals
`c₁ * TauCeti.gaussianWassersteinSq m₁ m₂ S₁ S₂`. -/
theorem integral_norm_sub_sq_uotAffineCoupling {c₁ : ℝ} (hc₁ : 0 ≤ c₁)
    (m₁ m₂ : EuclideanSpace ℝ (Fin d)) {S₁ S₂ : Matrix (Fin d) (Fin d) ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosSemidef) :
    ∫ z, ‖z.2 - z.1‖ ^ 2 ∂(uotAffineCoupling c₁ m₁ m₂ S₁ S₂) =
      c₁ * TauCeti.gaussianWassersteinSq m₁ m₂ S₁ S₂ := by
  rw [uotAffineCoupling_def, integral_smul_measure, ENNReal.toReal_ofReal hc₁, smul_eq_mul,
    TauCeti.integral_graphPlan (measurable_uotOptimalAffineMap m₁ m₂ S₁ S₂).aemeasurable
      (by fun_prop)]
  have hcongr : (fun x ↦ ‖uotOptimalAffineMap m₁ m₂ S₁ S₂ x - x‖ ^ 2) =
      fun x ↦ ‖x - TauCeti.Probability.affineGeometricMean S₁ S₂ m₁ m₂ x‖ ^ 2 :=
    funext fun x ↦ by rw [uotOptimalAffineMap_eq_affineGeometricMean m₁ m₂ hS₁ S₂, norm_sub_rev]
  rw [hcongr, TauCeti.Probability.integral_norm_sub_affineGeometricMean_sq hS₁ hS₂ m₁ m₂]

/-- Lower-integral form of `integral_norm_sub_sq_uotAffineCoupling`. -/
theorem lintegral_norm_sub_sq_uotAffineCoupling {c₁ : ℝ} (hc₁ : 0 ≤ c₁)
    (m₁ m₂ : EuclideanSpace ℝ (Fin d)) {S₁ S₂ : Matrix (Fin d) (Fin d) ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosSemidef) :
    ∫⁻ z, ENNReal.ofReal (‖z.2 - z.1‖ ^ 2) ∂(uotAffineCoupling c₁ m₁ m₂ S₁ S₂) =
      ENNReal.ofReal (c₁ * TauCeti.gaussianWassersteinSq m₁ m₂ S₁ S₂) := by
  rw [MemFiniteMomentPlus.lintegral_norm_sub_sq_eq
      (memFiniteMomentPlus_two_uotAffineCoupling c₁ m₁ m₂ S₁ S₂),
    integral_norm_sub_sq_uotAffineCoupling hc₁ m₁ m₂ hS₁ hS₂]

end AffineTransport

section DegenerateGaussianAttainment

variable {d : ℕ}

private lemma sqrt_mul_transpose_self_eq {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) : CFC.sqrt S * (CFC.sqrt S)ᵀ = S := by
  have hsymm : (CFC.sqrt S)ᵀ = CFC.sqrt S := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian.eq
  rw [hsymm]
  exact CFC.sqrt_mul_sqrt_self S hS.nonneg

private lemma isGaussian_gaussianFactorCoupling
    (m₁ m₂ : EuclideanSpace ℝ (Fin d)) (L M P : Matrix (Fin d) (Fin d) ℝ) :
    IsGaussian (gaussianFactorCoupling m₁ m₂ L M P) := by
  let A : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →L[ℝ]
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    (L.toEuclideanLin.toContinuousLinearMap.comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))).prod
      (M.toEuclideanLin.toContinuousLinearMap.comp
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))))
  have hmap : gaussianFactorCoupling m₁ m₂ L M P =
      ((gaussianWhiteNoisePair P).map A).map (fun z ↦ (m₁, m₂) + z) := by
    rw [gaussianFactorCoupling_def, Measure.map_map (by fun_prop) (by fun_prop)]; rfl
  rw [hmap]; infer_instance

/-- **Existence of an optimal scaled Gaussian coupling for arbitrary PSD covariances**: for any
`0 < c₁` and positive-semidefinite matrices `S₁, S₂` (including singular `S₁`), there exists a
`MemFiniteMomentPlus 2` coupling `πG` of `scaledGaussian c₁ m₁ S₁` and `scaledGaussian c₁ m₂ S₂`
whose normalized law is jointly Gaussian and whose quadratic cost equals
`c₁ * TauCeti.gaussianWassersteinSq m₁ m₂ S₁ S₂`. -/
theorem exists_gaussian_isScaledCoupling_integral_eq {c₁ : ℝ} (hc₁ : 0 < c₁)
    (m₁ m₂ : EuclideanSpace ℝ (Fin d)) {S₁ S₂ : Matrix (Fin d) (Fin d) ℝ}
    (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef) :
    ∃ πG : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)),
      MemFiniteMomentPlus 2 πG ∧
        IsGaussian (normalizeMeasure πG) ∧
        IsScaledCoupling πG (scaledGaussian c₁ m₁ S₁) (scaledGaussian c₁ m₂ S₂) ∧
        ∫ z, ‖z.2 - z.1‖ ^ 2 ∂πG = c₁ * TauCeti.gaussianWassersteinSq m₁ m₂ S₁ S₂ := by
  let L := CFC.sqrt S₁; let M := CFC.sqrt S₂
  obtain ⟨Q, _, hopt⟩ := exists_isOptimalCoupling_gaussianFactorCoupling m₁ m₂ L M
  rw [sqrt_mul_transpose_self_eq hS₁, sqrt_mul_transpose_self_eq hS₂] at hopt
  let π₀ := gaussianFactorCoupling m₁ m₂ L M Qᵀ
  have hgauss₀ : IsGaussian π₀ := isGaussian_gaussianFactorCoupling m₁ m₂ L M Qᵀ
  have hπ₀_fin : MemFiniteMomentPlus 2 π₀ :=
    memFiniteMomentPlus_two_iff_memLp.mpr ⟨inferInstance, IsGaussian.memLp_two_id⟩
  have hcost₀ : ∫ z, ‖z.2 - z.1‖ ^ 2 ∂π₀ = TauCeti.gaussianWassersteinSq m₁ m₂ S₁ S₂ := by
    have hsub : Integrable (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ‖z.1 - z.2‖ ^ 2) π₀ := by
      simpa only [norm_sub_rev] using hπ₀_fin.integrable_norm_sub_sq
    have hlint : ∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂π₀ = ENNReal.ofReal (∫ z, ‖z.1 - z.2‖ ^ 2 ∂π₀) := by
      simpa only [ENNReal.rpow_two] using TauCeti.lintegral_edist_sq_eq_ofReal_integral hsub
    have htc : TauCeti.transportCost (fun z : EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin d) ↦ edist z.1 z.2 ^ (2 : ℝ))
        (multivariateGaussian m₁ S₁) (multivariateGaussian m₂ S₂) =
        ENNReal.ofReal (TauCeti.gaussianWassersteinSq m₁ m₂ S₁ S₂) := by
      have hbr := TauCeti.wassersteinEDist_rpow_eq_transportCost measurable_edist two_ne_zero
        ENNReal.ofNat_ne_top (multivariateGaussian m₁ S₁) (multivariateGaussian m₂ S₂)
      simpa only [ENNReal.toReal_ofNat] using hbr.symm.trans
        (wassersteinEDist_two_multivariateGaussian_rpow_two_of_posSemidef hS₁ hS₂ m₁ m₂)
    have heq := hlint.symm.trans (hopt.lintegral_eq.trans htc)
    simpa only [norm_sub_rev] using (ENNReal.ofReal_eq_ofReal_iff
      (integral_nonneg fun _ ↦ sq_nonneg _)
      (gaussianWassersteinSq_nonneg_of_posSemidef hS₁ hS₂ m₁ m₂)).mp heq
  refine ⟨ENNReal.ofReal c₁ • π₀, hπ₀_fin.smul_ofReal c₁, ?_, ?_, ?_⟩
  · rwa [normalizeMeasure_ofReal_smul_prob hc₁]
  · rw [scaledGaussian_def, scaledGaussian_def]
    exact (isScaledCoupling_iff_isCoupling.mpr hopt.toIsCoupling).smul (ENNReal.ofReal c₁)
  · rw [integral_smul_measure, ENNReal.toReal_ofReal hc₁.le, smul_eq_mul, hcost₀]

/-- **Attainment of the Gelbrich bound for arbitrary PSD scaled Gaussian marginals**. -/
theorem isLeast_integral_scaledGaussianCoupling {c₁ : ℝ} (hc₁ : 0 < c₁)
    (m₁ m₂ : EuclideanSpace ℝ (Fin d)) {S₁ S₂ : Matrix (Fin d) (Fin d) ℝ}
    (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef) :
    IsLeast
      ((fun π ↦ ∫ z, ‖z.2 - z.1‖ ^ 2 ∂π) ''
        {π | MemFiniteMomentPlus 2 π ∧
          IsScaledCoupling π (scaledGaussian c₁ m₁ S₁) (scaledGaussian c₁ m₂ S₂)})
      (c₁ * TauCeti.gaussianWassersteinSq m₁ m₂ S₁ S₂) := by
  refine ⟨?_, fun _ ⟨π, ⟨_, hcpl⟩, h⟩ ↦ h ▸ gelbrich_le_integral_of_mem_momentCouplingSet hc₁
    (mem_momentCouplingSet_of_isScaledCoupling_scaledGaussian hc₁ m₁ m₂ hS₁ hS₂ hcpl)⟩
  obtain ⟨πG, hfin, _, hcpl, hcost⟩ :=
    exists_gaussian_isScaledCoupling_integral_eq hc₁ m₁ m₂ hS₁ hS₂
  exact ⟨πG, ⟨hfin, hcpl⟩, hcost⟩

/-- **Attainment of the Gelbrich bound over `momentCouplingSet`**. -/
theorem isLeast_integral_momentCouplingSet {c₁ : ℝ} (hc₁ : 0 < c₁)
    (m₁ m₂ : EuclideanSpace ℝ (Fin d)) {S₁ S₂ : Matrix (Fin d) (Fin d) ℝ}
    (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef) :
    IsLeast
      ((fun π ↦ ∫ z, ‖z.2 - z.1‖ ^ 2 ∂π) '' momentCouplingSet c₁ m₁ S₁ m₂ S₂)
      (c₁ * TauCeti.gaussianWassersteinSq m₁ m₂ S₁ S₂) := by
  refine ⟨?_, fun _ ⟨π, hπ, h⟩ ↦ h ▸ gelbrich_le_integral_of_mem_momentCouplingSet hc₁ hπ⟩
  obtain ⟨πG, _, _, hcpl, hcost⟩ := exists_gaussian_isScaledCoupling_integral_eq hc₁ m₁ m₂ hS₁ hS₂
  exact ⟨πG, mem_momentCouplingSet_of_isScaledCoupling_scaledGaussian hc₁ m₁ m₂ hS₁ hS₂ hcpl, hcost⟩

/-- Exact `sInf` formula over `momentCouplingSet` when `0 < c₁` and `S₁, S₂` are PSD. -/
theorem sInf_integral_momentCouplingSet_eq {c₁ : ℝ} (hc₁ : 0 < c₁)
    (m₁ m₂ : EuclideanSpace ℝ (Fin d)) {S₁ S₂ : Matrix (Fin d) (Fin d) ℝ}
    (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef) :
    sInf ((fun π ↦ ∫ z, ‖z.2 - z.1‖ ^ 2 ∂π) '' momentCouplingSet c₁ m₁ S₁ m₂ S₂) =
      c₁ * TauCeti.gaussianWassersteinSq m₁ m₂ S₁ S₂ :=
  (isLeast_integral_momentCouplingSet hc₁ m₁ m₂ hS₁ hS₂).csInf_eq

end DegenerateGaussianAttainment

/-! ### 3. Unbalanced optimal transport objective and Gaussian optimality -/

section UOTObjective

variable {d : ℕ}

/-- Extended-nonnegative unbalanced optimal transport (UOT) objective
$J(\pi) = \int \|x_2 - x_1\|^2\,\mathrm{d}\pi + \gamma D_{\mathrm{KL}}(\pi_1 \parallel \alpha) +
\gamma D_{\mathrm{KL}}(\pi_2 \parallel \beta)$ with marginals $\pi_1 = \pi.\mathrm{fst}$ and
$\pi_2 = \pi.\mathrm{snd}$. -/
noncomputable def uotObjective (γ : ℝ) (α β : Measure (EuclideanSpace ℝ (Fin d)))
    (π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) : ℝ≥0∞ :=
  (∫⁻ z, ENNReal.ofReal (‖z.2 - z.1‖ ^ 2) ∂π) +
    ENNReal.ofReal γ * klDiv π.fst α + ENNReal.ofReal γ * klDiv π.snd β

theorem uotObjective_def (γ : ℝ) (α β : Measure (EuclideanSpace ℝ (Fin d)))
    (π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    uotObjective γ α β π = (∫⁻ z, ENNReal.ofReal (‖z.2 - z.1‖ ^ 2) ∂π) +
      ENNReal.ofReal γ * klDiv π.fst α + ENNReal.ofReal γ * klDiv π.snd β := (rfl)

/-- Marginal-variable formulation of the unbalanced optimal transport objective taking explicit
candidate marginals `π₁, π₂`. -/
noncomputable def uotMarginalsObjective (γ : ℝ) (α β π₁ π₂ : Measure (EuclideanSpace ℝ (Fin d)))
    (π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) : ℝ≥0∞ :=
  (∫⁻ z, ENNReal.ofReal (‖z.2 - z.1‖ ^ 2) ∂π) +
    ENNReal.ofReal γ * klDiv π₁ α + ENNReal.ofReal γ * klDiv π₂ β

theorem uotMarginalsObjective_def (γ : ℝ) (α β π₁ π₂ : Measure (EuclideanSpace ℝ (Fin d)))
    (π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    uotMarginalsObjective γ α β π₁ π₂ π = (∫⁻ z, ENNReal.ofReal (‖z.2 - z.1‖ ^ 2) ∂π) +
      ENNReal.ofReal γ * klDiv π₁ α + ENNReal.ofReal γ * klDiv π₂ β := (rfl)

@[simp, grind =] theorem uotMarginalsObjective_self (γ : ℝ)
    (α β : Measure (EuclideanSpace ℝ (Fin d)))
    (π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    uotMarginalsObjective γ α β π.fst π.snd π = uotObjective γ α β π := (rfl)

theorem IsScaledCoupling.uotMarginalsObjective_eq (γ : ℝ)
    (α β : Measure (EuclideanSpace ℝ (Fin d))) {π₁ π₂ : Measure (EuclideanSpace ℝ (Fin d))}
    {π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hcpl : IsScaledCoupling π π₁ π₂) :
    uotMarginalsObjective γ α β π₁ π₂ π = uotObjective γ α β π := by
  rw [← hcpl.fst_eq, ← hcpl.snd_eq, uotMarginalsObjective_self]

/-- **Equivalence of the joint and explicit-marginal UOT formulations**: minimizing
`uotMarginalsObjective` over `(π, π₁, π₂)` subject to `IsScaledCoupling π π₁ π₂` equals minimizing
`uotObjective` over `π`. -/
theorem iInf_uotMarginalsObjective_eq_iInf_uotObjective (γ : ℝ)
    (α β : Measure (EuclideanSpace ℝ (Fin d))) :
    (⨅ (π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
      (π₁ : Measure (EuclideanSpace ℝ (Fin d))) (π₂ : Measure (EuclideanSpace ℝ (Fin d)))
      (_ : IsScaledCoupling π π₁ π₂), uotMarginalsObjective γ α β π₁ π₂ π) =
      ⨅ π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)), uotObjective γ α β π :=
  le_antisymm
    (le_iInf fun π ↦ iInf_le_of_le π (iInf_le_of_le π.fst
      (iInf_le_of_le π.snd (iInf_le_of_le ⟨rfl, rfl⟩ le_rfl))))
    (le_iInf fun π ↦ le_iInf fun _ ↦ le_iInf fun _ ↦ le_iInf fun hcpl ↦
      hcpl.uotMarginalsObjective_eq γ α β ▸ iInf_le _ π)

/-- Finite-second-moment domain version of `iInf_uotMarginalsObjective_eq_iInf_uotObjective`. -/
theorem iInf_memFiniteMomentPlus_uotMarginalsObjective_eq (γ : ℝ)
    (α β : Measure (EuclideanSpace ℝ (Fin d))) :
    (⨅ (π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
      (_ : MemFiniteMomentPlus 2 π) (π₁ : Measure (EuclideanSpace ℝ (Fin d)))
      (π₂ : Measure (EuclideanSpace ℝ (Fin d))) (_ : IsScaledCoupling π π₁ π₂),
      uotMarginalsObjective γ α β π₁ π₂ π) =
      ⨅ (π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
        (_ : MemFiniteMomentPlus 2 π), uotObjective γ α β π :=
  le_antisymm
    (le_iInf₂ fun π hπ ↦ iInf_le_of_le π (iInf_le_of_le hπ (iInf_le_of_le π.fst
      (iInf_le_of_le π.snd (iInf_le_of_le ⟨rfl, rfl⟩ le_rfl)))))
    (le_iInf₂ fun π hπ ↦ le_iInf fun _ ↦ le_iInf fun _ ↦ le_iInf fun hcpl ↦
      hcpl.uotMarginalsObjective_eq γ α β ▸ iInf₂_le π hπ)

/-- At the zero transport plan `π = 0` (`0 ≤ γ`), `uotObjective γ α β 0` evaluates to
`ENNReal.ofReal (γ * (measureMass α + measureMass β))`. -/
@[simp] theorem uotObjective_zero {γ : ℝ} (hγ : 0 ≤ γ)
    (α β : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure α] [IsFiniteMeasure β] :
    uotObjective γ α β 0 = ENNReal.ofReal (γ * (measureMass α + measureMass β)) := by
  rw [uotObjective_def, lintegral_zero_measure, Measure.fst_zero, Measure.snd_zero,
    klDiv_zero_left, klDiv_zero_left, zero_add, ← ofReal_measureMass α, ← ofReal_measureMass β,
    ← ENNReal.ofReal_mul hγ, ← ENNReal.ofReal_mul hγ,
    ← ENNReal.ofReal_add (mul_nonneg hγ (measureMass_nonneg α))
      (mul_nonneg hγ (measureMass_nonneg β)), mul_add]

end UOTObjective

section GaussianOptimality

variable {d : ℕ}

/-- **Gaussian optimality for unbalanced optimal transport**: for any feasible finite-second-moment
solution `(π₁, π₂, π)` of positive mass `c` and any positive-mass nondegenerate Gaussian references
`α = scaledGaussian cα mα Sα` and `β = scaledGaussian cβ mβ Sβ` with `0 < γ`, there exists a
`MemFiniteMomentPlus 2` plan `πG` whose normalized law is jointly Gaussian, whose marginals are the
moment-matched Gaussian measures `scaledGaussian c m₁ S₁` and `scaledGaussian c m₂ S₂`, whose
transport cost achieves `c * TauCeti.gaussianWassersteinSq m₁ m₂ S₁ S₂`, and whose UOT objective is
at most that of `π`. -/
theorem exists_gaussian_coupling_uotObjective_le {γ c cα cβ : ℝ}
    (hγ : 0 < γ) (hc : 0 < c) (hcα : 0 < cα) (hcβ : 0 < cβ)
    (mα mβ : EuclideanSpace ℝ (Fin d)) {Sα Sβ : Matrix (Fin d) (Fin d) ℝ}
    (hSα : Sα.PosDef) (hSβ : Sβ.PosDef)
    {π₁ π₂ : Measure (EuclideanSpace ℝ (Fin d))}
    {π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hπ : MemFiniteMomentPlus 2 π) (hcpl : IsScaledCoupling π π₁ π₂)
    (hmass : measureMass π = c) :
    let m₁ := ∫ x, x ∂normalizeMeasure π₁
    let S₁ := TauCeti.covMatrix (normalizeMeasure π₁)
    let m₂ := ∫ x, x ∂normalizeMeasure π₂
    let S₂ := TauCeti.covMatrix (normalizeMeasure π₂)
    ∃ πG : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)),
      MemFiniteMomentPlus 2 πG ∧
        IsGaussian (normalizeMeasure πG) ∧
        IsScaledCoupling πG (scaledGaussian c m₁ S₁) (scaledGaussian c m₂ S₂) ∧
        ∫ z, ‖z.2 - z.1‖ ^ 2 ∂πG = c * TauCeti.gaussianWassersteinSq m₁ m₂ S₁ S₂ ∧
        uotMarginalsObjective γ (scaledGaussian cα mα Sα) (scaledGaussian cβ mβ Sβ)
            (scaledGaussian c m₁ S₁) (scaledGaussian c m₂ S₂) πG ≤
          uotMarginalsObjective γ (scaledGaussian cα mα Sα) (scaledGaussian cβ mβ Sβ) π₁ π₂ π ∧
        uotObjective γ (scaledGaussian cα mα Sα) (scaledGaussian cβ mβ Sβ) πG ≤
          uotObjective γ (scaledGaussian cα mα Sα) (scaledGaussian cβ mβ Sβ) π := by
  intro m₁ S₁ m₂ S₂
  have hπ₁ : MemFiniteMomentPlus 2 π₁ := hcpl.fst_eq ▸ hπ.fst two_pos.le
  have hπ₂ : MemFiniteMomentPlus 2 π₂ := hcpl.snd_eq ▸ hπ.snd two_pos.le
  have := hπ₁.isFiniteMeasure; have := hπ₂.isFiniteMeasure
  have hmass₁ : measureMass π₁ = c := hcpl.measureMass_left.trans hmass
  have hmass₂ : measureMass π₂ = c := hcpl.measureMass_right.trans hmass
  have : IsProbabilityMeasure (normalizeMeasure π₁) :=
    isProbabilityMeasure_normalizeMeasure (hmass₁ ▸ hc)
  have : IsProbabilityMeasure (normalizeMeasure π₂) :=
    isProbabilityMeasure_normalizeMeasure (hmass₂ ▸ hc)
  have hS₁ : S₁.PosSemidef := TauCeti.posSemidef_covMatrix _ (memLp_two_normalizeMeasure hπ₁)
  have hS₂ : S₂.PosSemidef := TauCeti.posSemidef_covMatrix _ (memLp_two_normalizeMeasure hπ₂)
  obtain ⟨πG, hπG_fin, hπG_gauss, hπG_cpl, hπG_cost⟩ :=
    exists_gaussian_isScaledCoupling_integral_eq hc m₁ m₂ hS₁ hS₂
  have hcost_le : (∫⁻ z, ENNReal.ofReal (‖z.2 - z.1‖ ^ 2) ∂πG) ≤
      ∫⁻ z, ENNReal.ofReal (‖z.2 - z.1‖ ^ 2) ∂π := by
    rw [MemFiniteMomentPlus.lintegral_norm_sub_sq_eq hπG_fin,
      MemFiniteMomentPlus.lintegral_norm_sub_sq_eq hπ, hπG_cost]
    exact ENNReal.ofReal_le_ofReal (gelbrich_le_integral_of_isScaledCoupling hc hπ hcpl hmass)
  have hγ_ne : ENNReal.ofReal γ ≠ 0 := (ENNReal.ofReal_pos.mpr hγ).ne'
  have hkl₁ := (ENNReal.mul_le_mul_iff_right hγ_ne ENNReal.ofReal_ne_top).mpr
    (klDiv_scaledGaussian_covMatrix_le_klDiv hc hcα mα hSα hπ₁ hmass₁)
  have hkl₂ := (ENNReal.mul_le_mul_iff_right hγ_ne ENNReal.ofReal_ne_top).mpr
    (klDiv_scaledGaussian_covMatrix_le_klDiv hc hcβ mβ hSβ hπ₂ hmass₂)
  have hmarg_le : uotMarginalsObjective γ (scaledGaussian cα mα Sα) (scaledGaussian cβ mβ Sβ)
      (scaledGaussian c m₁ S₁) (scaledGaussian c m₂ S₂) πG ≤
      uotMarginalsObjective γ (scaledGaussian cα mα Sα) (scaledGaussian cβ mβ Sβ) π₁ π₂ π :=
    add_le_add (add_le_add hcost_le hkl₁) hkl₂
  refine ⟨πG, hπG_fin, hπG_gauss, hπG_cpl, hπG_cost, hmarg_le, ?_⟩
  rwa [← hπG_cpl.uotMarginalsObjective_eq, ← hcpl.uotMarginalsObjective_eq]

/-- **Explicit affine Gaussian coupling optimality under Lebesgue-AC first marginal**: when in
addition `π₁ ≪ volume`, the normalized covariance `S₁ = TauCeti.covMatrix (normalizeMeasure π₁)` is
automatically positive definite, and the explicit affine coupling
`uotAffineCoupling c m₁ m₂ S₁ S₂` couples `scaledGaussian c m₁ S₁` to `scaledGaussian c m₂ S₂` with
UOT objective at most `uotObjective γ α β π`. -/
theorem uotObjective_uotAffineCoupling_le {γ c cα cβ : ℝ}
    (hγ : 0 < γ) (hc : 0 < c) (hcα : 0 < cα) (hcβ : 0 < cβ)
    (mα mβ : EuclideanSpace ℝ (Fin d)) {Sα Sβ : Matrix (Fin d) (Fin d) ℝ}
    (hSα : Sα.PosDef) (hSβ : Sβ.PosDef)
    {π₁ π₂ : Measure (EuclideanSpace ℝ (Fin d))}
    {π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hπ : MemFiniteMomentPlus 2 π) (hcpl : IsScaledCoupling π π₁ π₂)
    (hmass : measureMass π = c) (hac₁ : π₁ ≪ volume) :
    let m₁ := ∫ x, x ∂normalizeMeasure π₁
    let S₁ := TauCeti.covMatrix (normalizeMeasure π₁)
    let m₂ := ∫ x, x ∂normalizeMeasure π₂
    let S₂ := TauCeti.covMatrix (normalizeMeasure π₂)
    S₁.PosDef ∧
      IsScaledCoupling (uotAffineCoupling c m₁ m₂ S₁ S₂)
        (scaledGaussian c m₁ S₁) (scaledGaussian c m₂ S₂) ∧
      uotObjective γ (scaledGaussian cα mα Sα) (scaledGaussian cβ mβ Sβ)
          (uotAffineCoupling c m₁ m₂ S₁ S₂) ≤
        uotObjective γ (scaledGaussian cα mα Sα) (scaledGaussian cβ mβ Sβ) π := by
  intro m₁ S₁ m₂ S₂
  have hπ₁ : MemFiniteMomentPlus 2 π₁ := hcpl.fst_eq ▸ hπ.fst two_pos.le
  have hπ₂ : MemFiniteMomentPlus 2 π₂ := hcpl.snd_eq ▸ hπ.snd two_pos.le
  have := hπ₂.isFiniteMeasure
  have hmass₁ : measureMass π₁ = c := hcpl.measureMass_left.trans hmass
  have hmass₂ : measureMass π₂ = c := hcpl.measureMass_right.trans hmass
  have : IsProbabilityMeasure (normalizeMeasure π₂) :=
    isProbabilityMeasure_normalizeMeasure (hmass₂ ▸ hc)
  have hS₁ : S₁.PosDef := posDef_covMatrix_normalizeMeasure_of_ac_volume (hmass₁ ▸ hc) hπ₁ hac₁
  have hS₂ : S₂.PosSemidef := TauCeti.posSemidef_covMatrix _ (memLp_two_normalizeMeasure hπ₂)
  have haff_cpl := isScaledCoupling_uotAffineCoupling c m₁ m₂ hS₁ hS₂
  have hcost_le : (∫⁻ z, ENNReal.ofReal (‖z.2 - z.1‖ ^ 2) ∂(uotAffineCoupling c m₁ m₂ S₁ S₂)) ≤
      ∫⁻ z, ENNReal.ofReal (‖z.2 - z.1‖ ^ 2) ∂π := by
    rw [lintegral_norm_sub_sq_uotAffineCoupling hc.le m₁ m₂ hS₁ hS₂,
      MemFiniteMomentPlus.lintegral_norm_sub_sq_eq hπ]
    exact ENNReal.ofReal_le_ofReal (gelbrich_le_integral_of_isScaledCoupling hc hπ hcpl hmass)
  have hγ_ne : ENNReal.ofReal γ ≠ 0 := (ENNReal.ofReal_pos.mpr hγ).ne'
  have hkl₁ := (ENNReal.mul_le_mul_iff_right hγ_ne ENNReal.ofReal_ne_top).mpr
    (klDiv_scaledGaussian_covMatrix_le_klDiv hc hcα mα hSα hπ₁ hmass₁)
  have hkl₂ := (ENNReal.mul_le_mul_iff_right hγ_ne ENNReal.ofReal_ne_top).mpr
    (klDiv_scaledGaussian_covMatrix_le_klDiv hc hcβ mβ hSβ hπ₂ hmass₂)
  refine ⟨hS₁, haff_cpl, ?_⟩
  rw [← haff_cpl.uotMarginalsObjective_eq, ← hcpl.uotMarginalsObjective_eq]
  exact add_le_add (add_le_add hcost_le hkl₁) hkl₂

/-- **Explicit affine Gaussian coupling optimality on the effective domain**: whenever a feasible
finite-second-moment plan `π` of positive mass `c` has finite UOT objective (`uotObjective γ α β π ≠
∞`) with `0 < γ`, both normalized marginal covariances `S₁, S₂` are positive definite, and
`uotAffineCoupling c m₁ m₂ S₁ S₂` has finite UOT objective bounded above by `uotObjective γ α β π`.
-/
theorem uotObjective_uotAffineCoupling_le_of_ne_top {γ c cα cβ : ℝ}
    (hγ : 0 < γ) (hc : 0 < c) (hcα : 0 < cα) (hcβ : 0 < cβ)
    (mα mβ : EuclideanSpace ℝ (Fin d)) {Sα Sβ : Matrix (Fin d) (Fin d) ℝ}
    (hSα : Sα.PosDef) (hSβ : Sβ.PosDef)
    {π₁ π₂ : Measure (EuclideanSpace ℝ (Fin d))}
    {π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hπ : MemFiniteMomentPlus 2 π) (hcpl : IsScaledCoupling π π₁ π₂)
    (hmass : measureMass π = c)
    (hfin : uotObjective γ (scaledGaussian cα mα Sα) (scaledGaussian cβ mβ Sβ) π ≠ ∞) :
    let m₁ := ∫ x, x ∂normalizeMeasure π₁
    let S₁ := TauCeti.covMatrix (normalizeMeasure π₁)
    let m₂ := ∫ x, x ∂normalizeMeasure π₂
    let S₂ := TauCeti.covMatrix (normalizeMeasure π₂)
    S₁.PosDef ∧ S₂.PosDef ∧
      IsScaledCoupling (uotAffineCoupling c m₁ m₂ S₁ S₂)
        (scaledGaussian c m₁ S₁) (scaledGaussian c m₂ S₂) ∧
      uotObjective γ (scaledGaussian cα mα Sα) (scaledGaussian cβ mβ Sβ)
          (uotAffineCoupling c m₁ m₂ S₁ S₂) ≤
        uotObjective γ (scaledGaussian cα mα Sα) (scaledGaussian cβ mβ Sβ) π := by
  intro m₁ S₁ m₂ S₂
  have hγ_ne : ENNReal.ofReal γ ≠ 0 := (ENNReal.ofReal_pos.mpr hγ).ne'
  have hfin_marg : uotMarginalsObjective γ (scaledGaussian cα mα Sα) (scaledGaussian cβ mβ Sβ)
      π₁ π₂ π ≠ ∞ := hcpl.uotMarginalsObjective_eq γ _ _ ▸ hfin
  rw [uotMarginalsObjective_def, ENNReal.add_ne_top, ENNReal.add_ne_top] at hfin_marg
  have hkl₁_ne : klDiv π₁ (scaledGaussian cα mα Sα) ≠ ∞ := fun htop ↦
    hfin_marg.1.2 (by rw [htop, ENNReal.mul_top hγ_ne])
  have hkl₂_ne : klDiv π₂ (scaledGaussian cβ mβ Sβ) ≠ ∞ := fun htop ↦
    hfin_marg.2 (by rw [htop, ENNReal.mul_top hγ_ne])
  have hac₁ : π₁ ≪ volume :=
    (absolutelyContinuous_scaledGaussian_iff_volume hcα mα hSα).mp (klDiv_ne_top_iff.mp hkl₁_ne).1
  have hac₂ : π₂ ≪ volume :=
    (absolutelyContinuous_scaledGaussian_iff_volume hcβ mβ hSβ).mp (klDiv_ne_top_iff.mp hkl₂_ne).1
  have hπ₂ : MemFiniteMomentPlus 2 π₂ := hcpl.snd_eq ▸ hπ.snd two_pos.le
  have hS₂ : S₂.PosDef :=
    posDef_covMatrix_normalizeMeasure_of_ac_volume (hcpl.measureMass_right.trans hmass ▸ hc) hπ₂
      hac₂
  obtain ⟨hS₁, haff_cpl, hle⟩ :=
    uotObjective_uotAffineCoupling_le hγ hc hcα hcβ mα mβ hSα hSβ hπ hcpl hmass hac₁
  exact ⟨hS₁, hS₂, haff_cpl, hle⟩

end GaussianOptimality

end Papers.arxiv_2605_06391

end
