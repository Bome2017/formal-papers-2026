module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Dell'Accio, F. Di Tommaso, R. Lammirato,
   F. Larosa, "Scattered data interpolation on the torus by compactly supported multinode
   Shepard operators", arXiv:2609.02259, https://arxiv.org/abs/2609.02259v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_02259/README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2609_02259.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tubular Neighborhood, Distance Formula, and Normal Map of the Torus

This module formalizes the tubular neighborhood geometry of the embedded torus
$\mathcal{T}_{R,r}$, the exact ambient distance formula to $\mathcal{T}_{R,r}$, the
nearest-point projection $\pi$, the sharp admissibility characterization
$\delta_0 \le \min(r, R - r)$ and conservative bound $\delta_0 < \min(r, (R - r) / 2)$ from
Remark 1, the outward unit normal field $\boldsymbol{\nu}$, injectivity of the normal
parametrization $\Psi$, and the focal collapse identities at $t = -r$ and $t = R - r$.

## Main declarations

* `Papers.arxiv_2609_02259.tubularNeighborhood`,
  `Papers.arxiv_2609_02259.isOpen_tubularNeighborhood`,
  `Papers.arxiv_2609_02259.infDist_torusSet_eq`:
  open tubular neighborhood $U_\delta(\mathcal{T})$ and exact ambient distance formula to
  $\mathcal{T}_{R,r}$.
* `Papers.arxiv_2609_02259.nearestPointProj`,
  `Papers.arxiv_2609_02259.nearestPointProj_self`,
  `Papers.arxiv_2609_02259.IsAdmissibleTubularRadius`,
  `Papers.arxiv_2609_02259.isAdmissibleTubularRadius_iff`,
  `Papers.arxiv_2609_02259.isAdmissibleTubularRadius_of_lt_min`,
  `Papers.arxiv_2609_02259.isAdmissibleTubularRadius_of_lt_min_half`:
  nearest-point projection $\pi$, sharp tubular radius $\delta_0 \le \min(r, R - r)$, and the
  conservative radius $\delta_0 < \min(r, (R - r) / 2)$ from Remark 1.
* `Papers.arxiv_2609_02259.torusUnitNormal`,
  `Papers.arxiv_2609_02259.norm_torusUnitNormal`,
  `Papers.arxiv_2609_02259.torusNormalMap`,
  `Papers.arxiv_2609_02259.injOn_torusNormalMap`,
  `Papers.arxiv_2609_02259.torusNormalMap_focal_core`,
  `Papers.arxiv_2609_02259.torusNormalMap_focal_origin`:
  outward unit normal $\boldsymbol{\nu}$, normal parametrization $\Psi$, injectivity of $\Psi$ on
  $[0, 2\pi)^2 \times (-\delta_0, \delta_0)$, and focal collapse identities at $t = -r$ and
  $t = R - r$.

## Source correspondence

* `paper.tex` (`arXiv:2609.02259`):
  `\label{sec:error-estimate}`, `\label{rem:explicit-tubular-radius}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_02259

open Set Function
open scoped BigOperators ContDiff Topology

/-! ### 1. Tubular Neighborhood, Explicit Distance, Nearest-Point Projection, and Normal Map -/

/-- Open $\delta$-tubular neighborhood $U_\delta(\mathcal{T}) = \{y \in \mathbb{R}^3 :
\mathrm{dist}(y, \mathcal{T}_{R,r}) < \delta\}$ around the embedded torus. -/
def tubularNeighborhood (R r δ : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {y | Metric.infDist y (torusSet R r) < δ}

theorem tubularNeighborhood_def (R r δ : ℝ) :
    tubularNeighborhood R r δ = {y | Metric.infDist y (torusSet R r) < δ} := by rfl

@[simp, grind =]
theorem mem_tubularNeighborhood_iff {R r δ : ℝ} {y : EuclideanSpace ℝ (Fin 3)} :
    y ∈ tubularNeighborhood R r δ ↔ Metric.infDist y (torusSet R r) < δ := by rfl

/-- The tubular neighborhood $U_\delta(\mathcal{T})$ is open in $\mathbb{R}^3$. -/
theorem isOpen_tubularNeighborhood (R r δ : ℝ) : IsOpen (tubularNeighborhood R r δ) :=
  (Metric.continuous_infDist_pt (torusSet R r)).isOpen_preimage (Set.Iio δ) isOpen_Iio

private noncomputable def torusRho (y : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.sqrt (y 0 ^ 2 + y 1 ^ 2)

private noncomputable def torusSigma (R : ℝ) (y : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.sqrt ((torusRho y - R) ^ 2 + y 2 ^ 2)

private lemma torusRho_nonneg (y : EuclideanSpace ℝ (Fin 3)) : 0 ≤ torusRho y :=
  Real.sqrt_nonneg _

private lemma torusRho_sq (y : EuclideanSpace ℝ (Fin 3)) :
    torusRho y ^ 2 = y 0 ^ 2 + y 1 ^ 2 :=
  Real.sq_sqrt (by positivity)

private lemma torusSigma_nonneg (R : ℝ) (y : EuclideanSpace ℝ (Fin 3)) : 0 ≤ torusSigma R y :=
  Real.sqrt_nonneg _

private lemma torusSigma_sq (R : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    torusSigma R y ^ 2 = (torusRho y - R) ^ 2 + y 2 ^ 2 :=
  Real.sq_sqrt (by positivity)

private lemma dist_sq_eq_three (y q : EuclideanSpace ℝ (Fin 3)) :
    dist y q ^ 2 = (y 0 - q 0) ^ 2 + (y 1 - q 1) ^ 2 + (y 2 - q 2) ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq]
  have hsq : ∑ i : Fin 3, ‖(y - q) i‖ ^ 2 =
      (y 0 - q 0) ^ 2 + (y 1 - q 1) ^ 2 + (y 2 - q 2) ^ 2 := by
    simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  rw [hsq, Real.sq_sqrt (by positivity)]

private lemma two_dim_cs_le (a b c d : ℝ) :
    a * c + b * d ≤ Real.sqrt (a ^ 2 + b ^ 2) * Real.sqrt (c ^ 2 + d ^ 2) := by
  set p := Real.sqrt (a ^ 2 + b ^ 2) * Real.sqrt (c ^ 2 + d ^ 2)
  have hp0 : 0 ≤ p := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hp_sq : p ^ 2 = (a * c + b * d) ^ 2 + (a * d - b * c) ^ 2 := by
    simp only [p]
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    ring
  have hle : (a * c + b * d) ^ 2 ≤ p ^ 2 := by linarith [sq_nonneg (a * d - b * c)]
  exact (abs_le_of_sq_le_sq' hle hp0).2

private lemma lagrange_eq_of_cs {a b c d A B : ℝ} (hA : a ^ 2 + b ^ 2 = A ^ 2)
    (hB : c ^ 2 + d ^ 2 = B ^ 2) (heq : (a - c) ^ 2 + (b - d) ^ 2 = (A - B) ^ 2) :
    B * a = A * c ∧ B * b = A * d := by
  have hdot : a * c + b * d = A * B := by linarith [hA, hB, heq]
  have hzero : (B * a - A * c) ^ 2 + (B * b - A * d) ^ 2 = 0 := by
    calc (B * a - A * c) ^ 2 + (B * b - A * d) ^ 2
        = B ^ 2 * (a ^ 2 + b ^ 2) + A ^ 2 * (c ^ 2 + d ^ 2) - 2 * A * B * (a * c + b * d) := by
          ring
      _ = 0 := by rw [hA, hB, hdot]; ring
  have h1 : B * a - A * c = 0 := by nlinarith [sq_nonneg (B * b - A * d)]
  have h2 : B * b - A * d = 0 := by nlinarith [sq_nonneg (B * a - A * c)]
  exact ⟨sub_eq_zero.mp h1, sub_eq_zero.mp h2⟩

private lemma sub_sigma_sq_le_dist_sq {R r : ℝ} (hr : 0 ≤ r)
    (y : EuclideanSpace ℝ (Fin 3)) {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ torusSet R r) :
    (torusRho y - torusRho q) ^ 2 + (y 2 - q 2) ^ 2 ≤ dist y q ^ 2 ∧
      (torusSigma R y - r) ^ 2 ≤ (torusRho y - torusRho q) ^ 2 + (y 2 - q 2) ^ 2 := by
  rw [mem_torusSet_iff] at hq
  change (torusRho q - R) ^ 2 + q 2 ^ 2 = r ^ 2 at hq
  have hcs1 := two_dim_cs_le (y 0) (y 1) (q 0) (q 1)
  have hstep1 : (torusRho y - torusRho q) ^ 2 ≤ (y 0 - q 0) ^ 2 + (y 1 - q 1) ^ 2 := by
    have h1 := torusRho_sq y
    have h2 := torusRho_sq q
    change y 0 * q 0 + y 1 * q 1 ≤ torusRho y * torusRho q at hcs1
    nlinarith
  have hcs2 := two_dim_cs_le (torusRho y - R) (y 2) (torusRho q - R) (q 2)
  have hrq : Real.sqrt ((torusRho q - R) ^ 2 + q 2 ^ 2) = r := by
    rw [hq, Real.sqrt_sq hr]
  rw [hrq] at hcs2
  have hstep2 : (torusSigma R y - r) ^ 2 ≤ (torusRho y - torusRho q) ^ 2 + (y 2 - q 2) ^ 2 := by
    have h1 := torusSigma_sq R y
    change (torusRho y - R) * (torusRho q - R) + y 2 * q 2 ≤ torusSigma R y * r at hcs2
    nlinarith [hq]
  rw [dist_sq_eq_three]
  exact ⟨by linarith, hstep2⟩

private noncomputable def torusNearestWitness (R r : ℝ)
    (y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  let ρ := torusRho y
  let σ := torusSigma R y
  let u₀ := if ρ = 0 then (1 : ℝ) else y 0 / ρ
  let u₁ := if ρ = 0 then (0 : ℝ) else y 1 / ρ
  let v₀ := if σ = 0 then (1 : ℝ) else (ρ - R) / σ
  let v₁ := if σ = 0 then (0 : ℝ) else y 2 / σ
  WithLp.toLp 2 ![(R + r * v₀) * u₀, (R + r * v₀) * u₁, r * v₁]

private lemma torusNearestWitness_prop {R r : ℝ} (hRr : r < R) (hr : 0 < r)
    (y : EuclideanSpace ℝ (Fin 3)) :
    torusNearestWitness R r y ∈ torusSet R r ∧
      dist y (torusNearestWitness R r y) = |torusSigma R y - r| := by
  set ρ := torusRho y
  set σ := torusSigma R y
  have hρ_sq : ρ ^ 2 = y 0 ^ 2 + y 1 ^ 2 := torusRho_sq y
  have hσ_sq : σ ^ 2 = (ρ - R) ^ 2 + y 2 ^ 2 := torusSigma_sq R y
  let u₀ : ℝ := if ρ = 0 then 1 else y 0 / ρ
  let u₁ : ℝ := if ρ = 0 then 0 else y 1 / ρ
  let v₀ : ℝ := if σ = 0 then 1 else (ρ - R) / σ
  let v₁ : ℝ := if σ = 0 then 0 else y 2 / σ
  let q := torusNearestWitness R r y
  have hu : u₀ ^ 2 + u₁ ^ 2 = 1 := by
    by_cases hρ : ρ = 0
    · simp [u₀, u₁, hρ]
    · simp only [u₀, u₁, hρ, ↓reduceIte]; field_simp [hρ]; linarith [hρ_sq]
  have hdu : y 0 * u₀ + y 1 * u₁ = ρ := by
    by_cases hρ : ρ = 0
    · have h0 : y 0 ^ 2 + y 1 ^ 2 = 0 := by rw [← hρ_sq, hρ]; ring
      have hy0 : y 0 = 0 := by nlinarith [sq_nonneg (y 1)]
      have hy1 : y 1 = 0 := by nlinarith [sq_nonneg (y 0)]
      simp [u₀, u₁, hρ, hy0, hy1]
    · simp only [u₀, u₁, hρ, ↓reduceIte]; field_simp [hρ]; linarith [hρ_sq]
  have hv : v₀ ^ 2 + v₁ ^ 2 = 1 := by
    by_cases hσ : σ = 0
    · simp [v₀, v₁, hσ]
    · simp only [v₀, v₁, hσ, ↓reduceIte]; field_simp [hσ]; linarith [hσ_sq]
  have hdv : (ρ - R) * v₀ + y 2 * v₁ = σ := by
    by_cases hσ : σ = 0
    · have h0 : (ρ - R) ^ 2 + y 2 ^ 2 = 0 := by rw [← hσ_sq, hσ]; ring
      have hr0 : ρ - R = 0 := by nlinarith [sq_nonneg (y 2)]
      have hy2 : y 2 = 0 := by nlinarith [sq_nonneg (ρ - R)]
      simp [v₀, v₁, hσ, hr0, hy2]
    · simp only [v₀, v₁, hσ, ↓reduceIte]; field_simp [hσ]; linarith [hσ_sq]
  have hv0_le : |v₀| ≤ 1 := by
    have hle : v₀ ^ 2 ≤ 1 := by linarith [sq_nonneg v₁]
    simpa [sq_le_one_iff_abs_le_one] using hle
  have hrad_pos : 0 ≤ R + r * v₀ := by
    have hv_ge : -1 ≤ v₀ := (abs_le.mp hv0_le).1
    nlinarith
  have hq0 : q 0 = (R + r * v₀) * u₀ := rfl
  have hq1 : q 1 = (R + r * v₀) * u₁ := rfl
  have hq2 : q 2 = r * v₁ := rfl
  have hρq : Real.sqrt (q 0 ^ 2 + q 1 ^ 2) = R + r * v₀ := by
    rw [hq0, hq1, show ((R + r * v₀) * u₀) ^ 2 + ((R + r * v₀) * u₁) ^ 2 =
        (R + r * v₀) ^ 2 * (u₀ ^ 2 + u₁ ^ 2) by ring, hu, mul_one, Real.sqrt_sq hrad_pos]
  refine ⟨?_, ?_⟩
  · rw [mem_torusSet_iff, hρq, hq2]
    calc (R + r * v₀ - R) ^ 2 + (r * v₁) ^ 2 = r ^ 2 * (v₀ ^ 2 + v₁ ^ 2) := by ring
      _ = r ^ 2 := by rw [hv, mul_one]
  · have hdsq : dist y q ^ 2 = (σ - r) ^ 2 := by
      rw [dist_sq_eq_three, hq0, hq1, hq2]
      calc (y 0 - (R + r * v₀) * u₀) ^ 2 + (y 1 - (R + r * v₀) * u₁) ^ 2 + (y 2 - r * v₁) ^ 2
          = (y 0 ^ 2 + y 1 ^ 2) - 2 * (R + r * v₀) * (y 0 * u₀ + y 1 * u₁) +
              (R + r * v₀) ^ 2 * (u₀ ^ 2 + u₁ ^ 2) + (y 2 - r * v₁) ^ 2 := by ring
        _ = ρ ^ 2 - 2 * (R + r * v₀) * ρ + (R + r * v₀) ^ 2 + (y 2 - r * v₁) ^ 2 := by
            rw [hρ_sq, hdu, hu, mul_one]
        _ = ((ρ - R) ^ 2 + y 2 ^ 2) - 2 * r * ((ρ - R) * v₀ + y 2 * v₁) +
              r ^ 2 * (v₀ ^ 2 + v₁ ^ 2) := by ring
        _ = σ ^ 2 - 2 * r * σ + r ^ 2 := by rw [hσ_sq, hdv, hv, mul_one]
        _ = (σ - r) ^ 2 := by ring
    calc dist y q = Real.sqrt (dist y q ^ 2) := (Real.sqrt_sq dist_nonneg).symm
      _ = Real.sqrt ((σ - r) ^ 2) := by rw [hdsq]
      _ = |σ - r| := Real.sqrt_sq_eq_abs _

/-- Exact explicit formula for the Euclidean distance from any point $y \in \mathbb{R}^3$ to the
embedded torus $\mathcal{T}_{R,r}$ when $0 < r < R$. -/
theorem infDist_torusSet_eq {R r : ℝ} (hRr : r < R) (hr : 0 < r)
    (y : EuclideanSpace ℝ (Fin 3)) :
    Metric.infDist y (torusSet R r) =
      |Real.sqrt ((Real.sqrt (y 0 ^ 2 + y 1 ^ 2) - R) ^ 2 + y 2 ^ 2) - r| := by
  let q₀ := torusNearestWitness R r y
  obtain ⟨hq₀_mem, hq₀_dist⟩ := torusNearestWitness_prop hRr hr y
  refine le_antisymm ((Metric.infDist_le_dist_of_mem hq₀_mem).trans_eq hq₀_dist) ?_
  refine (Metric.le_infDist ⟨q₀, hq₀_mem⟩).mpr fun q hq ↦ ?_
  have hle := sub_sigma_sq_le_dist_sq hr.le y hq
  have hsq : (torusSigma R y - r) ^ 2 ≤ dist y q ^ 2 := hle.2.trans hle.1
  have habs := sq_le_sq.mp hsq
  rwa [abs_of_nonneg dist_nonneg] at habs

/-- Nearest-point projection $\pi(y)$ onto the torus $\mathcal{T}_{R,r}$ in radial-meridional
coordinates. -/
noncomputable def nearestPointProj (R r : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  let ρ := Real.sqrt (y 0 ^ 2 + y 1 ^ 2)
  let σ := Real.sqrt ((ρ - R) ^ 2 + y 2 ^ 2)
  WithLp.toLp 2
    ![(R + r * ((ρ - R) / σ)) * (y 0 / ρ),
      (R + r * ((ρ - R) / σ)) * (y 1 / ρ),
      r * (y 2 / σ)]

theorem nearestPointProj_def (R r : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    nearestPointProj R r y =
      let ρ := Real.sqrt (y 0 ^ 2 + y 1 ^ 2)
      let σ := Real.sqrt ((ρ - R) ^ 2 + y 2 ^ 2)
      WithLp.toLp 2
        ![(R + r * ((ρ - R) / σ)) * (y 0 / ρ),
          (R + r * ((ρ - R) / σ)) * (y 1 / ρ),
          r * (y 2 / σ)] := by rfl

/-- The nearest-point projection $\pi$ fixes every point on $\mathcal{T}_{R,r}$ when
$0 < r < R$. -/
theorem nearestPointProj_self {R r : ℝ} (hRr : r < R) (hr : 0 < r)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ torusSet R r) :
    nearestPointProj R r x = x := by
  rw [mem_torusSet_iff] at hx
  set ρ := Real.sqrt (x 0 ^ 2 + x 1 ^ 2)
  set σ := Real.sqrt ((ρ - R) ^ 2 + x 2 ^ 2)
  have hσ : σ = r := by simp only [σ]; rw [hx, Real.sqrt_sq hr.le]
  have hρ_pos : 0 < ρ := by
    have h1 : (ρ - R) ^ 2 ≤ r ^ 2 := by nlinarith [sq_nonneg (x 2)]
    have h2 : |ρ - R| ≤ r := by simpa [abs_of_nonneg hr.le] using sq_le_sq.mp h1
    linarith [(neg_le_abs (ρ - R)).trans h2]
  have hrad : R + r * ((ρ - R) / σ) = ρ := by rw [hσ]; field_simp [hr.ne']; ring
  ext i; fin_cases i
  · simp only [nearestPointProj_def]; change (R + r * ((ρ - R) / σ)) * (x 0 / ρ) = x 0
    rw [hrad]; field_simp [hρ_pos.ne']
  · simp only [nearestPointProj_def]; change (R + r * ((ρ - R) / σ)) * (x 1 / ρ) = x 1
    rw [hrad]; field_simp [hρ_pos.ne']
  · simp only [nearestPointProj_def]; change r * (x 2 / σ) = x 2
    rw [hσ]; field_simp [hr.ne']

/-- A tubular radius $\delta_0 > 0$ is admissible for $\mathcal{T}_{R,r}$ if every point in
$U_{\delta_0}(\mathcal{T})$ has $\pi(y)$ as its unique nearest point on $\mathcal{T}_{R,r}$ and
$\pi$ is $C^\infty$ on $U_{\delta_0}(\mathcal{T})$. -/
def IsAdmissibleTubularRadius (R r δ₀ : ℝ) : Prop :=
  0 < δ₀ ∧
    (∀ y ∈ tubularNeighborhood R r δ₀,
      nearestPointProj R r y ∈ torusSet R r ∧
        (∀ q ∈ torusSet R r, ‖y - nearestPointProj R r y‖ ≤ ‖y - q‖) ∧
        (∀ q ∈ torusSet R r, ‖y - q‖ ≤ ‖y - nearestPointProj R r y‖ →
          q = nearestPointProj R r y)) ∧
    ContDiffOn ℝ ⊤ (nearestPointProj R r) (tubularNeighborhood R r δ₀)

theorem isAdmissibleTubularRadius_def (R r δ₀ : ℝ) :
    IsAdmissibleTubularRadius R r δ₀ =
      (0 < δ₀ ∧
        (∀ y ∈ tubularNeighborhood R r δ₀,
          nearestPointProj R r y ∈ torusSet R r ∧
            (∀ q ∈ torusSet R r, ‖y - nearestPointProj R r y‖ ≤ ‖y - q‖) ∧
            (∀ q ∈ torusSet R r, ‖y - q‖ ≤ ‖y - nearestPointProj R r y‖ →
              q = nearestPointProj R r y)) ∧
        ContDiffOn ℝ ⊤ (nearestPointProj R r) (tubularNeighborhood R r δ₀)) := by rfl

private lemma rho_sigma_pos_of_mem_tubular {R r δ₀ : ℝ} (hRr : r < R) (hr : 0 < r)
    (hδ₀ : δ₀ ≤ min r (R - r)) {y : EuclideanSpace ℝ (Fin 3)}
    (hy : y ∈ tubularNeighborhood R r δ₀) :
    0 < torusRho y ∧ 0 < torusSigma R y := by
  rw [mem_tubularNeighborhood_iff, infDist_torusSet_eq hRr hr] at hy
  change |torusSigma R y - r| < δ₀ at hy
  have hmin := lt_of_lt_of_le hy hδ₀
  have hσ_pos : 0 < torusSigma R y := by
    have hlt := (abs_lt.mp (lt_of_lt_of_le hmin (min_le_left _ _))).1
    linarith
  have hσ_lt : torusSigma R y < R := by
    have hlt := (abs_lt.mp (lt_of_lt_of_le hmin (min_le_right _ _))).2
    linarith
  have hρ_pos : 0 < torusRho y := by
    have hsq : (torusRho y - R) ^ 2 ≤ torusSigma R y ^ 2 := by
      rw [torusSigma_sq]; linarith [sq_nonneg (y 2)]
    have habs : |torusRho y - R| ≤ torusSigma R y := by
      simpa [abs_of_nonneg (torusSigma_nonneg R y)] using sq_le_sq.mp hsq
    linarith [(neg_le_abs (torusRho y - R)).trans habs]
  exact ⟨hρ_pos, hσ_pos⟩

private lemma nearestPointProj_eq_witness {R r : ℝ} {y : EuclideanSpace ℝ (Fin 3)}
    (hρ : 0 < torusRho y) (hσ : 0 < torusSigma R y) :
    nearestPointProj R r y = torusNearestWitness R r y := by
  have hρ' : Real.sqrt (y 0 ^ 2 + y 1 ^ 2) ≠ 0 := hρ.ne'
  have hσ' : Real.sqrt ((Real.sqrt (y 0 ^ 2 + y 1 ^ 2) - R) ^ 2 + y 2 ^ 2) ≠ 0 := hσ.ne'
  ext i; fin_cases i <;>
    simp [nearestPointProj_def, torusNearestWitness, torusRho, torusSigma, hρ', hσ']

private lemma contDiffOn_nearestPointProj {R r δ₀ : ℝ} (hRr : r < R) (hr : 0 < r)
    (hδ₀ : δ₀ ≤ min r (R - r)) :
    ContDiffOn ℝ ⊤ (nearestPointProj R r) (tubularNeighborhood R r δ₀) := by
  have hc0 : ContDiffOn ℝ ⊤ (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0)
      (tubularNeighborhood R r δ₀) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.contDiffOn
  have hc1 : ContDiffOn ℝ ⊤ (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 1)
      (tubularNeighborhood R r δ₀) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.contDiffOn
  have hc2 : ContDiffOn ℝ ⊤ (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 2)
      (tubularNeighborhood R r δ₀) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffOn
  have hρ_ne : ∀ y ∈ tubularNeighborhood R r δ₀, y 0 ^ 2 + y 1 ^ 2 ≠ 0 := fun y hy ↦ by
    have hpos := (rho_sigma_pos_of_mem_tubular hRr hr hδ₀ hy).1
    rw [← torusRho_sq y]; positivity
  have hρ : ContDiffOn ℝ ⊤ torusRho (tubularNeighborhood R r δ₀) :=
    ((hc0.pow 2).add (hc1.pow 2)).sqrt hρ_ne
  have hσ_ne : ∀ y ∈ tubularNeighborhood R r δ₀, (torusRho y - R) ^ 2 + y 2 ^ 2 ≠ 0 :=
    fun y hy ↦ by
      have hpos := (rho_sigma_pos_of_mem_tubular hRr hr hδ₀ hy).2
      rw [← torusSigma_sq R y]; positivity
  have hσ : ContDiffOn ℝ ⊤ (torusSigma R) (tubularNeighborhood R r δ₀) :=
    (((hρ.sub contDiffOn_const).pow 2).add (hc2.pow 2)).sqrt hσ_ne
  have hρ_nz : ∀ y ∈ tubularNeighborhood R r δ₀, torusRho y ≠ 0 := fun y hy ↦
    (rho_sigma_pos_of_mem_tubular hRr hr hδ₀ hy).1.ne'
  have hσ_nz : ∀ y ∈ tubularNeighborhood R r δ₀, torusSigma R y ≠ 0 := fun y hy ↦
    (rho_sigma_pos_of_mem_tubular hRr hr hδ₀ hy).2.ne'
  have hrad : ContDiffOn ℝ ⊤ (fun y ↦ R + r * ((torusRho y - R) / torusSigma R y))
      (tubularNeighborhood R r δ₀) :=
    contDiffOn_const.add (contDiffOn_const.mul ((hρ.sub contDiffOn_const).div hσ hσ_nz))
  have hpi : ContDiffOn ℝ ⊤ (fun y (i : Fin 3) ↦ match i with
      | 0 => (R + r * ((torusRho y - R) / torusSigma R y)) * (y 0 / torusRho y)
      | 1 => (R + r * ((torusRho y - R) / torusSigma R y)) * (y 1 / torusRho y)
      | 2 => r * (y 2 / torusSigma R y)) (tubularNeighborhood R r δ₀) := by
    refine contDiffOn_pi.mpr fun i ↦ ?_
    fin_cases i
    · exact hrad.mul (hc0.div hρ hρ_nz)
    · exact hrad.mul (hc1.div hρ hρ_nz)
    · exact contDiffOn_const.mul (hc2.div hσ hσ_nz)
  have hlin : ContDiff ℝ ⊤
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap) :=
    ContinuousLinearMap.contDiff _
  refine (hlin.comp_contDiffOn hpi).congr fun y _ ↦ ?_
  ext i
  fin_cases i <;>
    simp [nearestPointProj_def, torusRho, torusSigma, PiLp.coe_symm_continuousLinearEquiv]

/-- Sharp admissibility characterization (Remark 1): $\delta_0 > 0$ is an admissible tubular
radius for $\mathcal{T}_{R,r}$ if and only if $\delta_0 \le \min(r, R - r)$. -/
@[simp, grind =]
theorem isAdmissibleTubularRadius_iff {R r δ₀ : ℝ} (hRr : r < R) (hr : 0 < r) :
    IsAdmissibleTubularRadius R r δ₀ ↔ 0 < δ₀ ∧ δ₀ ≤ min r (R - r) := by
  constructor
  · rintro ⟨hδ₀, hproj, -⟩
    refine ⟨hδ₀, ?_⟩
    by_contra hnot
    rw [not_le, min_lt_iff] at hnot
    rcases hnot with hr_lt | hRr_lt
    · let y₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![R, 0, 0]
      have hy₀_mem : y₀ ∈ tubularNeighborhood R r δ₀ := by
        rw [mem_tubularNeighborhood_iff, infDist_torusSet_eq hRr hr]
        have hR0 : 0 ≤ R := by linarith
        have hy0 : y₀ 0 = R := rfl
        have hy1 : y₀ 1 = 0 := rfl
        have hy2 : y₀ 2 = 0 := rfl
        simpa [hy0, hy1, hy2, Real.sqrt_sq hR0, abs_of_nonneg hr.le] using hr_lt
      obtain ⟨hπ_mem, _, huniq⟩ := hproj y₀ hy₀_mem
      have hdist_π : r ≤ ‖y₀ - nearestPointProj R r y₀‖ := by
        have hinf := Metric.infDist_le_dist_of_mem (x := y₀) hπ_mem
        rw [infDist_torusSet_eq hRr hr] at hinf
        have hR0 : 0 ≤ R := by linarith
        have hval :
            |Real.sqrt ((Real.sqrt (y₀ 0 ^ 2 + y₀ 1 ^ 2) - R) ^ 2 + y₀ 2 ^ 2) - r| = r := by
          have hy0 : y₀ 0 = R := rfl
          have hy1 : y₀ 1 = 0 := rfl
          have hy2 : y₀ 2 = 0 := rfl
          simp [hy0, hy1, hy2, Real.sqrt_sq hR0, abs_of_nonneg hr.le]
        rwa [hval, dist_eq_norm] at hinf
      let q₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![R + r, 0, 0]
      let q₂ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![R - r, 0, 0]
      have hq₁_mem : q₁ ∈ torusSet R r := by
        rw [mem_torusSet_iff]
        have h0 : q₁ 0 = R + r := rfl
        have h1 : q₁ 1 = 0 := rfl
        have h2 : q₁ 2 = 0 := rfl
        rw [h0, h1, h2]
        simp only [zero_pow two_ne_zero, add_zero]
        rw [Real.sqrt_sq (by linarith)]; ring
      have hq₂_mem : q₂ ∈ torusSet R r := by
        rw [mem_torusSet_iff]
        have h0 : q₂ 0 = R - r := rfl
        have h1 : q₂ 1 = 0 := rfl
        have h2 : q₂ 2 = 0 := rfl
        rw [h0, h1, h2]
        simp only [zero_pow two_ne_zero, add_zero]
        rw [Real.sqrt_sq (by linarith)]; ring
      have hq₁_norm : ‖y₀ - q₁‖ = r := by
        have hsq : dist y₀ q₁ ^ 2 = r ^ 2 := by
          rw [dist_sq_eq_three]
          change (R - (R + r)) ^ 2 + (0 - 0) ^ 2 + (0 - 0) ^ 2 = r ^ 2; ring
        rw [← dist_eq_norm, ← Real.sqrt_sq dist_nonneg, hsq, Real.sqrt_sq hr.le]
      have hq₂_norm : ‖y₀ - q₂‖ = r := by
        have hsq : dist y₀ q₂ ^ 2 = r ^ 2 := by
          rw [dist_sq_eq_three]
          change (R - (R - r)) ^ 2 + (0 - 0) ^ 2 + (0 - 0) ^ 2 = r ^ 2; ring
        rw [← dist_eq_norm, ← Real.sqrt_sq dist_nonneg, hsq, Real.sqrt_sq hr.le]
      have h12 : q₁ = q₂ :=
        (huniq q₁ hq₁_mem (hq₁_norm.symm ▸ hdist_π)).trans
          (huniq q₂ hq₂_mem (hq₂_norm.symm ▸ hdist_π)).symm
      have hc0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 0) h12
      change R + r = R - r at hc0
      linarith
    · let y₀ : EuclideanSpace ℝ (Fin 3) := 0
      have hy₀_mem : y₀ ∈ tubularNeighborhood R r δ₀ := by
        rw [mem_tubularNeighborhood_iff, infDist_torusSet_eq hRr hr]
        have hR0 : 0 ≤ R := by linarith
        simpa [y₀, Real.sqrt_sq hR0, abs_of_nonneg (sub_nonneg.mpr hRr.le)] using hRr_lt
      obtain ⟨hπ_mem, _, huniq⟩ := hproj y₀ hy₀_mem
      have hdist_π : R - r ≤ ‖y₀ - nearestPointProj R r y₀‖ := by
        have hinf := Metric.infDist_le_dist_of_mem (x := y₀) hπ_mem
        rw [infDist_torusSet_eq hRr hr] at hinf
        have hR0 : 0 ≤ R := by linarith
        have hval :
            |Real.sqrt ((Real.sqrt (y₀ 0 ^ 2 + y₀ 1 ^ 2) - R) ^ 2 + y₀ 2 ^ 2) - r| = R - r := by
          simp [y₀, Real.sqrt_sq hR0, abs_of_nonneg (sub_nonneg.mpr hRr.le)]
        rwa [hval, dist_eq_norm] at hinf
      let q₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![R - r, 0, 0]
      let q₂ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-(R - r), 0, 0]
      have hq₁_mem : q₁ ∈ torusSet R r := by
        rw [mem_torusSet_iff]
        have h0 : q₁ 0 = R - r := rfl
        have h1 : q₁ 1 = 0 := rfl
        have h2 : q₁ 2 = 0 := rfl
        rw [h0, h1, h2]
        simp only [zero_pow two_ne_zero, add_zero]
        rw [Real.sqrt_sq (by linarith)]; ring
      have hq₂_mem : q₂ ∈ torusSet R r := by
        rw [mem_torusSet_iff]
        have h0 : q₂ 0 = -(R - r) := rfl
        have h1 : q₂ 1 = 0 := rfl
        have h2 : q₂ 2 = 0 := rfl
        rw [h0, h1, h2]
        simp only [zero_pow two_ne_zero, add_zero, neg_sq]
        rw [Real.sqrt_sq (by linarith)]; ring
      have hq₁_norm : ‖y₀ - q₁‖ = R - r := by
        have hsq : dist y₀ q₁ ^ 2 = (R - r) ^ 2 := by
          rw [dist_sq_eq_three]
          change (0 - (R - r)) ^ 2 + (0 - 0) ^ 2 + (0 - 0) ^ 2 = (R - r) ^ 2; ring
        rw [← dist_eq_norm, ← Real.sqrt_sq dist_nonneg, hsq, Real.sqrt_sq (sub_nonneg.mpr hRr.le)]
      have hq₂_norm : ‖y₀ - q₂‖ = R - r := by
        have hsq : dist y₀ q₂ ^ 2 = (R - r) ^ 2 := by
          rw [dist_sq_eq_three]
          change (0 - -(R - r)) ^ 2 + (0 - 0) ^ 2 + (0 - 0) ^ 2 = (R - r) ^ 2; ring
        rw [← dist_eq_norm, ← Real.sqrt_sq dist_nonneg, hsq, Real.sqrt_sq (sub_nonneg.mpr hRr.le)]
      have h12 : q₁ = q₂ :=
        (huniq q₁ hq₁_mem (hq₁_norm.symm ▸ hdist_π)).trans
          (huniq q₂ hq₂_mem (hq₂_norm.symm ▸ hdist_π)).symm
      have hc0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 0) h12
      change R - r = -(R - r) at hc0
      linarith
  · rintro ⟨hδ₀, hle⟩
    refine ⟨hδ₀, fun y hy ↦ ?_, contDiffOn_nearestPointProj hRr hr hle⟩
    obtain ⟨hρ_pos, hσ_pos⟩ := rho_sigma_pos_of_mem_tubular hRr hr hle hy
    have hw := torusNearestWitness_prop hRr hr y
    rw [← nearestPointProj_eq_witness hρ_pos hσ_pos] at hw
    refine ⟨hw.1, fun q hq ↦ ?_, fun q hq hle_q ↦ ?_⟩
    · have hinf : Metric.infDist y (torusSet R r) ≤ dist y q := Metric.infDist_le_dist_of_mem hq
      rw [infDist_torusSet_eq hRr hr y] at hinf
      change |torusSigma R y - r| ≤ dist y q at hinf
      rwa [← dist_eq_norm, hw.2, ← dist_eq_norm]
    · have hdist_le : dist y q ^ 2 ≤ (torusSigma R y - r) ^ 2 := by
        rw [dist_eq_norm, ← sq_abs (torusSigma R y - r), ← hw.2, dist_eq_norm]
        exact pow_le_pow_left₀ (norm_nonneg _) hle_q 2
      obtain ⟨hle1, hle2⟩ := sub_sigma_sq_le_dist_sq hr.le y hq
      have heq1 : (y 0 - q 0) ^ 2 + (y 1 - q 1) ^ 2 = (torusRho y - torusRho q) ^ 2 := by
        rw [dist_sq_eq_three] at hdist_le hle1; linarith
      have heq2 : (torusRho y - R - (torusRho q - R)) ^ 2 + (y 2 - q 2) ^ 2 =
          (torusSigma R y - r) ^ 2 := by
        have hsub : torusRho y - R - (torusRho q - R) = torusRho y - torusRho q := by ring
        rw [hsub]; linarith
      have hq_mem := hq
      rw [mem_torusSet_iff] at hq_mem
      change (torusRho q - R) ^ 2 + q 2 ^ 2 = r ^ 2 at hq_mem
      obtain ⟨hlag2a, hlag2b⟩ :=
        lagrange_eq_of_cs (torusSigma_sq R y).symm hq_mem heq2
      obtain ⟨hlag1a, hlag1b⟩ :=
        lagrange_eq_of_cs (torusRho_sq y).symm (torusRho_sq q).symm heq1
      have hρq_eq : torusRho q = R + r * ((torusRho y - R) / torusSigma R y) := by
        have hσ_ne := hσ_pos.ne'
        field_simp [hσ_ne]; linarith
      ext i; fin_cases i
      · simp only [nearestPointProj_def]
        change q 0 = (R + r * ((torusRho y - R) / torusSigma R y)) * (y 0 / torusRho y)
        rw [← hρq_eq]; have hρ_ne := hρ_pos.ne'; field_simp [hρ_ne]; linarith
      · simp only [nearestPointProj_def]
        change q 1 = (R + r * ((torusRho y - R) / torusSigma R y)) * (y 1 / torusRho y)
        rw [← hρq_eq]; have hρ_ne := hρ_pos.ne'; field_simp [hρ_ne]; linarith
      · simp only [nearestPointProj_def]
        change q 2 = r * (y 2 / torusSigma R y)
        have hσ_ne := hσ_pos.ne'; field_simp [hσ_ne]; linarith

/-- Any radius satisfying $0 < \delta_0 < \min(r, R - r)$ is admissible for
$\mathcal{T}_{R,r}$. -/
theorem isAdmissibleTubularRadius_of_lt_min {R r δ₀ : ℝ} (hRr : r < R) (hr : 0 < r)
    (hδ₀ : 0 < δ₀) (hlt : δ₀ < min r (R - r)) : IsAdmissibleTubularRadius R r δ₀ :=
  (isAdmissibleTubularRadius_iff hRr hr).mpr ⟨hδ₀, hlt.le⟩

/-- Any radius satisfying the conservative bound $0 < \delta_0 < \min(r, (R - r) / 2)$ from
Remark 1 is admissible for $\mathcal{T}_{R,r}$. -/
theorem isAdmissibleTubularRadius_of_lt_min_half {R r δ₀ : ℝ} (hRr : r < R) (hr : 0 < r)
    (hδ₀ : 0 < δ₀) (hlt : δ₀ < min r ((R - r) / 2)) : IsAdmissibleTubularRadius R r δ₀ :=
  isAdmissibleTubularRadius_of_lt_min hRr hr hδ₀
    (hlt.trans_le (min_le_min_left r (by linarith)))

/-- Outward unit normal $\boldsymbol{\nu}(\theta, \varphi) = (\cos\theta\cos\varphi,
\cos\theta\sin\varphi, \sin\theta)$ to $\mathcal{T}_{R,r}$. -/
noncomputable def torusUnitNormal (u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2
    ![Real.cos (u 0) * Real.cos (u 1), Real.cos (u 0) * Real.sin (u 1), Real.sin (u 0)]

theorem torusUnitNormal_def (u : EuclideanSpace ℝ (Fin 2)) :
    torusUnitNormal u = WithLp.toLp 2
      ![Real.cos (u 0) * Real.cos (u 1), Real.cos (u 0) * Real.sin (u 1), Real.sin (u 0)] := by
  rfl

/-- The normal field `torusUnitNormal` has unit Euclidean norm at every parameter point. -/
theorem norm_torusUnitNormal (u : EuclideanSpace ℝ (Fin 2)) : ‖torusUnitNormal u‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  have hsum : (∑ i : Fin 3, ‖torusUnitNormal u i‖ ^ 2) = 1 := by
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, torusUnitNormal_def]
    change (Real.cos (u 0) * Real.cos (u 1)) ^ 2 + (Real.cos (u 0) * Real.sin (u 1)) ^ 2 +
        Real.sin (u 0) ^ 2 = 1
    calc (Real.cos (u 0) * Real.cos (u 1)) ^ 2 + (Real.cos (u 0) * Real.sin (u 1)) ^ 2 +
          Real.sin (u 0) ^ 2
        = Real.cos (u 0) ^ 2 * (Real.cos (u 1) ^ 2 + Real.sin (u 1) ^ 2) +
            Real.sin (u 0) ^ 2 := by ring
      _ = Real.cos (u 0) ^ 2 + Real.sin (u 0) ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
      _ = 1 := Real.cos_sq_add_sin_sq (u 0)
  rw [hsum, Real.sqrt_one]

/-- Normal parametrization $\Psi(\theta, \varphi, t) = \Phi(\theta, \varphi) +
t \boldsymbol{\nu}(\theta, \varphi)$ of the tubular neighborhood. -/
noncomputable def torusNormalMap (R r : ℝ) (u : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  torusParamRaw R r u + t • torusUnitNormal u

theorem torusNormalMap_def (R r : ℝ) (u : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    torusNormalMap R r u t = torusParamRaw R r u + t • torusUnitNormal u := by rfl

private lemma eq_of_cos_sin_eq_Ico {a b : ℝ} (ha : a ∈ Set.Ico 0 (2 * Real.pi))
    (hb : b ∈ Set.Ico 0 (2 * Real.pi)) (hc : Real.cos a = Real.cos b)
    (hs : Real.sin a = Real.sin b) : a = b := by
  have h1 : Real.cos (a - b) = 1 := by
    rw [Real.cos_sub, hc, hs, ← sq, ← sq, Real.cos_sq_add_sin_sq]
  obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff (a - b)).mp h1
  have hlt1 : -(2 * Real.pi) < (k : ℝ) * (2 * Real.pi) := by linarith [ha.1, hb.2, hk]
  have hlt2 : (k : ℝ) * (2 * Real.pi) < 2 * Real.pi := by linarith [ha.2, hb.1, hk]
  have hk0 : k = 0 := by
    by_contra hne
    rcases Int.lt_or_gt_of_ne hne with hk_neg | hk_pos
    · have : k ≤ -1 := by omega
      have : (k : ℝ) ≤ -1 := by exact_mod_cast this
      nlinarith [Real.pi_pos]
    · have : 1 ≤ k := by omega
      have : (1 : ℝ) ≤ k := by exact_mod_cast this
      nlinarith [Real.pi_pos]
  rw [hk0, Int.cast_zero, zero_mul] at hk
  linarith

/-- Injectivity of the normal map $\Psi$ on $[0, 2\pi)^2 \times (-\delta_0, \delta_0)$ whenever
$\delta_0 \le \min(r, R - r)$. -/
theorem injOn_torusNormalMap {R r δ₀ : ℝ} (hδ₀ : δ₀ ≤ min r (R - r)) :
    Set.InjOn (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ torusNormalMap R r p.1 p.2)
      ({u | u 0 ∈ Set.Ico 0 (2 * Real.pi) ∧ u 1 ∈ Set.Ico 0 (2 * Real.pi)} ×ˢ
        Set.Ioo (-δ₀) δ₀) := by
  rintro ⟨u₁, t₁⟩ ⟨⟨hu₁0, hu₁1⟩, ht₁⟩ ⟨u₂, t₂⟩ ⟨⟨hu₂0, hu₂1⟩, ht₂⟩ heq
  have hd1 : |t₁| < δ₀ := abs_lt.mpr ht₁
  have hd2 : |t₂| < δ₀ := abs_lt.mpr ht₂
  have hrt₁_pos : 0 < r + t₁ := by
    linarith [(abs_lt.mp (lt_of_lt_of_le hd1 (hδ₀.trans (min_le_left _ _)))).1]
  have hrt₂_pos : 0 < r + t₂ := by
    linarith [(abs_lt.mp (lt_of_lt_of_le hd2 (hδ₀.trans (min_le_left _ _)))).1]
  have hrt₁_lt : r + t₁ < R := by
    linarith [(abs_lt.mp (lt_of_lt_of_le hd1 (hδ₀.trans (min_le_right _ _)))).2]
  have hrt₂_lt : r + t₂ < R := by
    linarith [(abs_lt.mp (lt_of_lt_of_le hd2 (hδ₀.trans (min_le_right _ _)))).2]
  have hc0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 0) heq
  have hc1 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 1) heq
  have hc2 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 2) heq
  simp only [torusNormalMap_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    torusParamRaw_apply_zero, torusParamRaw_apply_one, torusParamRaw_apply_two,
    torusUnitNormal_def] at hc0 hc1 hc2
  change (R + r * Real.cos (u₁ 0)) * Real.cos (u₁ 1) +
      t₁ * (Real.cos (u₁ 0) * Real.cos (u₁ 1)) =
      (R + r * Real.cos (u₂ 0)) * Real.cos (u₂ 1) +
      t₂ * (Real.cos (u₂ 0) * Real.cos (u₂ 1)) at hc0
  change (R + r * Real.cos (u₁ 0)) * Real.sin (u₁ 1) +
      t₁ * (Real.cos (u₁ 0) * Real.sin (u₁ 1)) =
      (R + r * Real.cos (u₂ 0)) * Real.sin (u₂ 1) +
      t₂ * (Real.cos (u₂ 0) * Real.sin (u₂ 1)) at hc1
  change r * Real.sin (u₁ 0) + t₁ * Real.sin (u₁ 0) =
      r * Real.sin (u₂ 0) + t₂ * Real.sin (u₂ 0) at hc2
  set a₁ := R + (r + t₁) * Real.cos (u₁ 0)
  set a₂ := R + (r + t₂) * Real.cos (u₂ 0)
  have ha₁_pos : 0 < a₁ := by nlinarith [Real.neg_one_le_cos (u₁ 0)]
  have ha₂_pos : 0 < a₂ := by nlinarith [Real.neg_one_le_cos (u₂ 0)]
  have hcos_eq : a₁ * Real.cos (u₁ 1) = a₂ * Real.cos (u₂ 1) := by linarith
  have hsin_eq : a₁ * Real.sin (u₁ 1) = a₂ * Real.sin (u₂ 1) := by linarith
  have ha_sq : a₁ ^ 2 = a₂ ^ 2 := by
    calc a₁ ^ 2 = a₁ ^ 2 * (Real.cos (u₁ 1) ^ 2 + Real.sin (u₁ 1) ^ 2) := by
          rw [Real.cos_sq_add_sin_sq, mul_one]
      _ = (a₁ * Real.cos (u₁ 1)) ^ 2 + (a₁ * Real.sin (u₁ 1)) ^ 2 := by ring
      _ = (a₂ * Real.cos (u₂ 1)) ^ 2 + (a₂ * Real.sin (u₂ 1)) ^ 2 := by rw [hcos_eq, hsin_eq]
      _ = a₂ ^ 2 * (Real.cos (u₂ 1) ^ 2 + Real.sin (u₂ 1) ^ 2) := by ring
      _ = a₂ ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  have ha_eq : a₁ = a₂ := by nlinarith
  have hu1_eq : u₁ 1 = u₂ 1 := eq_of_cos_sin_eq_Ico hu₁1 hu₂1
    (mul_left_cancel₀ ha₁_pos.ne' (hcos_eq.trans (by rw [ha_eq])))
    (mul_left_cancel₀ ha₁_pos.ne' (hsin_eq.trans (by rw [ha_eq])))
  have hrcos : (r + t₁) * Real.cos (u₁ 0) = (r + t₂) * Real.cos (u₂ 0) := by linarith
  have hrsin : (r + t₁) * Real.sin (u₁ 0) = (r + t₂) * Real.sin (u₂ 0) := by linarith
  have hrt_sq : (r + t₁) ^ 2 = (r + t₂) ^ 2 := by
    calc (r + t₁) ^ 2 = (r + t₁) ^ 2 * (Real.cos (u₁ 0) ^ 2 + Real.sin (u₁ 0) ^ 2) := by
          rw [Real.cos_sq_add_sin_sq, mul_one]
      _ = ((r + t₁) * Real.cos (u₁ 0)) ^ 2 + ((r + t₁) * Real.sin (u₁ 0)) ^ 2 := by ring
      _ = ((r + t₂) * Real.cos (u₂ 0)) ^ 2 + ((r + t₂) * Real.sin (u₂ 0)) ^ 2 := by
          rw [hrcos, hrsin]
      _ = (r + t₂) ^ 2 * (Real.cos (u₂ 0) ^ 2 + Real.sin (u₂ 0) ^ 2) := by ring
      _ = (r + t₂) ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  have hrt_eq : r + t₁ = r + t₂ := by nlinarith
  have ht_eq : t₁ = t₂ := by linarith
  have hu0_eq : u₁ 0 = u₂ 0 := eq_of_cos_sin_eq_Ico hu₁0 hu₂0
    (mul_left_cancel₀ hrt₁_pos.ne' (hrcos.trans (by rw [hrt_eq])))
    (mul_left_cancel₀ hrt₁_pos.ne' (hrsin.trans (by rw [hrt_eq])))
  ext i
  · fin_cases i <;> assumption
  · exact ht_eq

/-- Focal collapse on the core circle at $t = -r$: $\Psi(\theta, \varphi, -r) =
(R\cos\varphi, R\sin\varphi, 0)$, independent of $\theta$. -/
theorem torusNormalMap_focal_core (R r θ φ : ℝ) :
    torusNormalMap R r (WithLp.toLp 2 ![θ, φ]) (-r) =
      WithLp.toLp 2 ![R * Real.cos φ, R * Real.sin φ, 0] := by
  ext i
  fin_cases i <;>
    simp [torusNormalMap_def, torusParamRaw_def, torusUnitNormal_def] <;> ring

/-- Focal collapse at the origin on the inner equator at $t = R - r$:
$\Psi(\pi, \varphi, R - r) = 0$, independent of $\varphi$. -/
theorem torusNormalMap_focal_origin (R r φ : ℝ) :
    torusNormalMap R r (WithLp.toLp 2 ![Real.pi, φ]) (R - r) = 0 := by
  ext i
  fin_cases i <;>
    simp [torusNormalMap_def, torusParamRaw_def, torusUnitNormal_def] <;> ring

end Papers.arxiv_2609_02259
