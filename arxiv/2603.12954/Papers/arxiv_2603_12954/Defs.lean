module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paz Hashash, Arkady Poliakovsky, "Fine
   properties of Besov functions $B^r_{q,\infty}$ in metric spaces", arXiv:2603.12954 (v1),
   https://arxiv.org/abs/2603.12954. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.MetricMeasure.AhlforsRegular
public import PaperLib.MeasureTheory.Covering.ApproximateContinuity
public import PaperLib.MeasureTheory.Geometric.MetricDensity
public import Mathlib.MeasureTheory.Measure.Prod

import PaperLib.Topology.MetricSpace.Doubling
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.MeasureTheory.Integral.Average

/-!
# Core Definitions for Besov and Fractional Sobolev Fine Properties

This module defines the metric-measure function spaces, Lebesgue-point hierarchies, Carathéodory
constructions, and upper/lower ball densities needed to formalize *Fine properties of Besov
functions $B^r_{q,\infty}$ in metric spaces* (`arXiv:2603.12954v1`), reusing canonical
`Mathlib` and `PaperLib` carriers (`MeasureTheory.IsAhlforsRegular`, `MeasureTheory.dimH`,
`MeasureTheory.IsClosedBallLebesguePoint`, `MeasureTheory.upperBallDensity`).

## Main declarations

* `HasPosFiniteBalls`, `MemLocalLqProd`: positive finite closed-ball measure condition and local
  $L^q(X \times X, \mu \times \mu)$ pairing condition for $F_u(x, z) := \rho(u(x), u(z))$.
* `IsLebesguePointAt`, `IsLebesguePoint`, `IsAvgLebesguePoint`, `IsGenAvgLebesguePoint`,
  `isLebesguePointAt_one_iff_isClosedBallLebesguePoint`,
  `isAvgLebesguePoint_iff_tendsto_oscillation`, `isGenAvgLebesguePoint_iff_liminf_oscillation`:
  Lebesgue points, average Lebesgue points, and general average Lebesgue points, together with the
  normed-space oscillation equivalences for $q \ge 1$.
* `besovEnergy`, `besovSeminorm`, `MemBesov`, `MemBV`, `MemSobolevOne`: metric-valued Besov
  space $B^r_{q,\infty}(X, \mu; Y)$ and endpoint identifications $BV$ ($r=1, q=1$) and $W^{1,q}$
  ($r=1, q>1$).
* `IsPaperAhlforsRegular`, `isAhlforsRegular_iff_isPaperAhlforsRegular`: bridge between the
  paper's diameter-bounded Ahlfors $s$-regularity condition and `MeasureTheory.IsAhlforsRegular`.
* `sobolevEnergyOn`, `sobolevEnergy`, `MemFractionalSobolev`, `MemFractionalSobolevLoc`:
  fractional Sobolev spaces $W^{r,q}(X, \mu; Y)$ and $W^{r,q}_{\mathrm{loc}}(X, \mu; Y)$.
* `caratheodoryApprox`, `caratheodoryOuter`, `caratheodoryMeasure`, `IsCaratheodoryAdmissible`,
  `caratheodoryMeasure_apply`: Carathéodory construction from Borel set functions $\zeta$, its
  trim/Borel-regularity property, and admissibility conditions on closed balls.
* `upperDimDensity`, `lowerDimDensity`: $s$-dimensional upper and lower ball densities.

## Source correspondence

* `def:lower average Lebesgue point` (`Fine_properties_of_Besov_functions_-_13.3.2026.tex:257-288`)
* `def:Besov functions` (`Fine_properties_of_Besov_functions_-_13.3.2026.tex:293-326`)
* Ahlfors $s$-regularity (`Fine_properties_of_Besov_functions_-_13.3.2026.tex:330-336`)
* Fractional Sobolev space (`Fine_properties_of_Besov_functions_-_13.3.2026.tex:366-381`)
* Carathéodory's construction (`Fine_properties_of_Besov_functions_-_13.3.2026.tex:411-438`)
* `rem:densities` (`Fine_properties_of_Besov_functions_-_13.3.2026.tex:619-629`)
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2603_12954

/-! ### 1. Positive Finite Balls and Local $L^q(X \times X)$ Pairs -/

section LocalPair

section PosFiniteBalls

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- A Borel measure `μ` satisfies `HasPosFiniteBalls` if every positive-radius closed ball has
strictly positive and finite `μ`-measure. -/
def HasPosFiniteBalls (μ : Measure X) : Prop :=
  ∀ (x : X) {r : ℝ}, 0 < r → 0 < μ (closedBall x r) ∧ μ (closedBall x r) < ⊤

/-- Definitional unfolding of `HasPosFiniteBalls`. -/
theorem hasPosFiniteBalls_def (μ : Measure X) :
    HasPosFiniteBalls μ =
      (∀ (x : X) {r : ℝ}, 0 < r → 0 < μ (closedBall x r) ∧ μ (closedBall x r) < ⊤) := by
  rfl

/-- Logical characterization of `HasPosFiniteBalls`. -/
@[simp, grind =]
theorem hasPosFiniteBalls_iff {μ : Measure X} :
    HasPosFiniteBalls μ ↔
      ∀ (x : X) {r : ℝ}, 0 < r → 0 < μ (closedBall x r) ∧ μ (closedBall x r) < ⊤ := by
  rfl

/-- Positivity of `μ (closedBall x r)` for `r > 0` under `HasPosFiniteBalls`. -/
theorem HasPosFiniteBalls.measure_closedBall_pos {μ : Measure X} (hμ : HasPosFiniteBalls μ)
    (x : X) {r : ℝ} (hr : 0 < r) : 0 < μ (closedBall x r) :=
  (hμ x hr).1

/-- Non-zeroness of `μ (closedBall x r)` for `r > 0` under `HasPosFiniteBalls`. -/
theorem HasPosFiniteBalls.measure_closedBall_ne_zero {μ : Measure X} (hμ : HasPosFiniteBalls μ)
    (x : X) {r : ℝ} (hr : 0 < r) : μ (closedBall x r) ≠ 0 :=
  (hμ.measure_closedBall_pos x hr).ne'

/-- Finiteness of `μ (closedBall x r)` for `r > 0` under `HasPosFiniteBalls`. -/
theorem HasPosFiniteBalls.measure_closedBall_lt_top {μ : Measure X} (hμ : HasPosFiniteBalls μ)
    (x : X) {r : ℝ} (hr : 0 < r) : μ (closedBall x r) < ⊤ :=
  (hμ x hr).2

/-- `μ (closedBall x r) ≠ ⊤` for `r > 0` under `HasPosFiniteBalls`. -/
theorem HasPosFiniteBalls.measure_closedBall_ne_top {μ : Measure X} (hμ : HasPosFiniteBalls μ)
    (x : X) {r : ℝ} (hr : 0 < r) : μ (closedBall x r) ≠ ⊤ :=
  (hμ.measure_closedBall_lt_top x hr).ne

/-- A measure with finite positive-radius closed balls is `σ`-finite. -/
theorem HasPosFiniteBalls.sigmaFinite {μ : Measure X} (hμ : HasPosFiniteBalls μ) :
    SigmaFinite μ := by
  by_cases hne : Nonempty X
  · obtain ⟨x₀⟩ := hne
    refine ⟨⟨fun n ↦ closedBall x₀ ((n : ℝ) + 1), fun _ ↦ mem_univ _, ?_, ?_⟩⟩
    · intro n; exact hμ.measure_closedBall_lt_top x₀ (by positivity)
    · ext y
      simp only [mem_iUnion, mem_closedBall, mem_univ, iff_true]
      obtain ⟨n, hn⟩ := exists_nat_gt (dist y x₀)
      exact ⟨n, by linarith⟩
  · refine ⟨⟨fun _ ↦ ∅, fun _ ↦ mem_univ _, fun _ ↦ by simp, ?_⟩⟩
    ext y
    exact (hne ⟨y⟩).elim

/-- On a proper space, a locally finite open-positive measure satisfies `HasPosFiniteBalls`. -/
theorem hasPosFiniteBalls_of_isLocallyFinite_isOpenPos [ProperSpace X] (μ : Measure X)
    [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure] : HasPosFiniteBalls μ := by
  intro x r hr
  refine ⟨?_, measure_closedBall_lt_top⟩
  exact (isOpen_ball.measure_pos μ ⟨x, mem_ball_self hr⟩).trans_le
    (measure_mono ball_subset_closedBall)

end PosFiniteBalls

section MemLocalLqProdDefs

variable {X Y : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [PseudoMetricSpace Y]

/-- The pair distance function `F_u(x, z) := edist (u x) (u z)` belongs locally to `L^q` on
`X × X` with respect to `μ × μ`. -/
def MemLocalLqProd (μ : Measure X) (q : ℝ) (u : X → Y) : Prop :=
  AEMeasurable (fun p : X × X ↦ edist (u p.1) (u p.2)) (μ.prod μ) ∧
    ∀ (x₁ x₂ : X) {r : ℝ}, 0 < r →
      ∫⁻ p in closedBall x₁ r ×ˢ closedBall x₂ r, (edist (u p.1) (u p.2)) ^ q ∂(μ.prod μ) < ⊤

/-- Definitional unfolding of `MemLocalLqProd`. -/
theorem memLocalLqProd_def (μ : Measure X) (q : ℝ) (u : X → Y) :
    MemLocalLqProd μ q u =
      (AEMeasurable (fun p : X × X ↦ edist (u p.1) (u p.2)) (μ.prod μ) ∧
        ∀ (x₁ x₂ : X) {r : ℝ}, 0 < r →
          ∫⁻ p in closedBall x₁ r ×ˢ closedBall x₂ r,
            (edist (u p.1) (u p.2)) ^ q ∂(μ.prod μ) < ⊤) := by
  rfl

/-- Logical characterization of `MemLocalLqProd`. -/
@[simp, grind =]
theorem memLocalLqProd_iff {μ : Measure X} {q : ℝ} {u : X → Y} :
    MemLocalLqProd μ q u ↔
      AEMeasurable (fun p : X × X ↦ edist (u p.1) (u p.2)) (μ.prod μ) ∧
        ∀ (x₁ x₂ : X) {r : ℝ}, 0 < r →
          ∫⁻ p in closedBall x₁ r ×ˢ closedBall x₂ r,
            (edist (u p.1) (u p.2)) ^ q ∂(μ.prod μ) < ⊤ := by
  rfl

end MemLocalLqProdDefs

/-- On metric spaces, `MemLocalLqProd` is equivalent to local `L^q` integrability of
`p ↦ (dist (u p.1) (u p.2)) ^ q` on every closed ball of `X × X`. -/
theorem memLocalLqProd_iff_integrableOn {X Y : Type*} [MetricSpace X] [MeasurableSpace X]
    [MetricSpace Y] {μ : Measure X} (hμ : HasPosFiniteBalls μ) {q : ℝ} (hq : 0 < q) {u : X → Y} :
    MemLocalLqProd μ q u ↔
      ∀ (p₀ : X × X) {r : ℝ}, 0 < r →
        IntegrableOn (fun p : X × X ↦ (dist (u p.1) (u p.2)) ^ q) (closedBall p₀ r) (μ.prod μ) := by
  have : SigmaFinite μ := hμ.sigmaFinite
  constructor
  · intro ⟨hmeas, hfin⟩ ⟨x₁, x₂⟩ r hr
    have hball : closedBall (x₁, x₂) r = closedBall x₁ r ×ˢ closedBall x₂ r :=
      (closedBall_prod_same x₁ x₂ r).symm
    rw [hball]
    have hmeas_pow : AEStronglyMeasurable (fun p : X × X ↦ (dist (u p.1) (u p.2)) ^ q)
        ((μ.prod μ).restrict (closedBall x₁ r ×ˢ closedBall x₂ r)) := by
      have hdist : AEMeasurable (fun p : X × X ↦ dist (u p.1) (u p.2)) (μ.prod μ) := by
        simpa only [dist_edist] using hmeas.ennreal_toReal
      exact (hdist.pow_const q).aestronglyMeasurable.restrict
    refine ⟨hmeas_pow, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have hle : ∀ p : X × X, ‖(dist (u p.1) (u p.2)) ^ q‖ₑ = (edist (u p.1) (u p.2)) ^ q := by
      intro p
      have hd : 0 ≤ dist (u p.1) (u p.2) := dist_nonneg
      rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg hd q), ← ENNReal.ofReal_rpow_of_nonneg hd hq.le,
        ← edist_dist]
    simp_rw [hle]
    exact hfin x₁ x₂ hr
  · intro hint
    have hmeas_all : AEMeasurable (fun p : X × X ↦ edist (u p.1) (u p.2)) (μ.prod μ) := by
      rcases isEmpty_or_nonempty X with hempty | hne
      · have : IsEmpty (X × X) := ⟨fun p ↦ hempty.false p.1⟩
        exact (measurable_of_empty _).aemeasurable
      · obtain ⟨x₀⟩ := hne
        have huniv : (univ : Set (X × X)) = ⋃ n : ℕ, closedBall (x₀, x₀) ((n : ℝ) + 1) := by
          ext ⟨a, b⟩
          simp only [mem_univ, mem_iUnion, mem_closedBall, true_iff]
          obtain ⟨n, hn⟩ := exists_nat_gt (dist (a, b) (x₀, x₀))
          exact ⟨n, by linarith⟩
        rw [← Measure.restrict_univ (μ := μ.prod μ), huniv, aemeasurable_iUnion_iff]
        intro n
        have hn :=
          (hint (x₀, x₀) (by positivity : (0 : ℝ) < (n : ℝ) + 1)).aestronglyMeasurable.aemeasurable
        have heq : (fun p : X × X ↦ edist (u p.1) (u p.2)) =
            fun p ↦ ENNReal.ofReal (((dist (u p.1) (u p.2)) ^ q) ^ q⁻¹) := by
          ext p
          rw [Real.rpow_rpow_inv dist_nonneg hq.ne', edist_dist]
        rw [heq]
        exact (hn.pow_const q⁻¹).ennreal_ofReal
    refine ⟨hmeas_all, fun x₁ x₂ r hr ↦ ?_⟩
    have hfin := (hint (x₁, x₂) hr).2
    rw [hasFiniteIntegral_iff_eNorm, ← closedBall_prod_same] at hfin
    have hle : ∀ p : X × X, ‖(dist (u p.1) (u p.2)) ^ q‖ₑ = (edist (u p.1) (u p.2)) ^ q := by
      intro p
      have hd : 0 ≤ dist (u p.1) (u p.2) := dist_nonneg
      rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg hd q), ← ENNReal.ofReal_rpow_of_nonneg hd hq.le,
        ← edist_dist]
    simpa only [hle] using hfin

/-- For fixed `y : Y`, local `L^q` pairing implies `z ↦ (edist (u z) y) ^ q` is locally
integrable on every closed ball (assuming `MeasurableSpace Y`, `BorelSpace Y`, and `0 < q`). -/
theorem MemLocalLqProd.lintegral_edist_const_lt_top {X Y : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] {μ : Measure X}
    (hμ : HasPosFiniteBalls μ) {q : ℝ} (hq : 0 < q) {u : X → Y} (hu : AEMeasurable u μ)
    (hloc : MemLocalLqProd μ q u) (y : Y) (x₀ : X) {r : ℝ} (hr : 0 < r) :
    ∫⁻ z in closedBall x₀ r, (edist (u z) y) ^ q ∂μ < ⊤ := by
  have : SigmaFinite μ := hμ.sigmaFinite
  have hprod : ∫⁻ p in closedBall x₀ r ×ˢ closedBall x₀ r,
      (edist (u p.1) (u p.2)) ^ q ∂(μ.prod μ) < ⊤ := hloc.2 x₀ x₀ hr
  have hmeas_prod : AEMeasurable (fun p : X × X ↦ (edist (u p.1) (u p.2)) ^ q)
      (μ.prod μ) := hloc.1.pow_const q
  have hmeas_rest : AEMeasurable (fun p : X × X ↦ (edist (u p.1) (u p.2)) ^ q)
      ((μ.restrict (closedBall x₀ r)).prod (μ.restrict (closedBall x₀ r))) := by
    rw [Measure.prod_restrict]
    exact hmeas_prod.restrict
  have htonelli : (∫⁻ v in closedBall x₀ r, ∫⁻ z in closedBall x₀ r,
      (edist (u z) (u v)) ^ q ∂μ ∂μ) =
      ∫⁻ p in closedBall x₀ r ×ˢ closedBall x₀ r, (edist (u p.1) (u p.2)) ^ q ∂(μ.prod μ) :=
    (setLIntegral_prod_symm (fun p : X × X ↦ (edist (u p.1) (u p.2)) ^ q)
      hmeas_prod.restrict).symm
  have hlt : ∫⁻ v in closedBall x₀ r, ∫⁻ z in closedBall x₀ r,
      (edist (u z) (u v)) ^ q ∂μ ∂μ < ⊤ := htonelli ▸ hprod
  have hae : ∀ᵐ v ∂(μ.restrict (closedBall x₀ r)),
      ∫⁻ z in closedBall x₀ r, (edist (u z) (u v)) ^ q ∂μ < ⊤ :=
    ae_lt_top' (AEMeasurable.lintegral_prod_left' hmeas_rest) hlt.ne
  have hpos_rest : μ.restrict (closedBall x₀ r) univ ≠ 0 := by
    rw [Measure.restrict_apply_univ]
    exact hμ.measure_closedBall_ne_zero x₀ hr
  have hae_nonempty : ∃ v, ∫⁻ z in closedBall x₀ r, (edist (u z) (u v)) ^ q ∂μ < ⊤ := by
    by_contra hnone
    push Not at hnone
    have hzero : μ.restrict (closedBall x₀ r) univ = 0 := by
      have : ∀ᵐ v ∂(μ.restrict (closedBall x₀ r)), False := by
        filter_upwards [hae] with v hv
        exact (hnone v).not_gt hv
      simpa using ae_iff.mp this
    exact hpos_rest hzero
  obtain ⟨v, hv⟩ := hae_nonempty
  have htri : ∀ z : X, (edist (u z) y) ^ q ≤
      (2 : ℝ≥0∞) ^ q * ((edist (u z) (u v)) ^ q + (edist (u v) y) ^ q) := by
    intro z
    have h1 : edist (u z) y ≤ 2 * max (edist (u z) (u v)) (edist (u v) y) := by
      calc edist (u z) y ≤ edist (u z) (u v) + edist (u v) y := edist_triangle _ _ _
        _ ≤ max (edist (u z) (u v)) (edist (u v) y) +
            max (edist (u z) (u v)) (edist (u v) y) :=
            add_le_add (le_max_left _ _) (le_max_right _ _)
        _ = 2 * max (edist (u z) (u v)) (edist (u v) y) := (two_mul _).symm
    calc (edist (u z) y) ^ q
      _ ≤ (2 * max (edist (u z) (u v)) (edist (u v) y)) ^ q :=
          ENNReal.rpow_le_rpow h1 hq.le
      _ = (2 : ℝ≥0∞) ^ q * (max (edist (u z) (u v)) (edist (u v) y)) ^ q :=
          ENNReal.mul_rpow_of_nonneg _ _ hq.le
      _ ≤ (2 : ℝ≥0∞) ^ q * ((edist (u z) (u v)) ^ q + (edist (u v) y) ^ q) := by
          gcongr
          rcases le_total (edist (u z) (u v)) (edist (u v) y) with hle | hle
          · rw [max_eq_right hle]; exact le_add_self
          · rw [max_eq_left hle]; exact le_self_add
  have hmeas_z : AEMeasurable (fun z ↦ (edist (u z) (u v)) ^ q) (μ.restrict (closedBall x₀ r)) :=
    ((measurable_edist_left.comp_aemeasurable hu).pow_const q).restrict
  have hconst_fin : ∫⁻ _ in closedBall x₀ r, (edist (u v) y) ^ q ∂μ < ⊤ := by
    rw [setLIntegral_const]
    exact ENNReal.mul_lt_top (ENNReal.rpow_ne_top_of_nonneg hq.le (edist_ne_top _ _)).lt_top
      (hμ.measure_closedBall_lt_top x₀ hr)
  calc ∫⁻ z in closedBall x₀ r, (edist (u z) y) ^ q ∂μ
    _ ≤ ∫⁻ z in closedBall x₀ r,
        (2 : ℝ≥0∞) ^ q * ((edist (u z) (u v)) ^ q + (edist (u v) y) ^ q) ∂μ :=
        lintegral_mono htri
    _ = (2 : ℝ≥0∞) ^ q * ((∫⁻ z in closedBall x₀ r, (edist (u z) (u v)) ^ q ∂μ) +
        (∫⁻ _ in closedBall x₀ r, (edist (u v) y) ^ q ∂μ)) := by
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq.le (by simp)),
          lintegral_add_left' hmeas_z]
    _ < ⊤ := ENNReal.mul_lt_top (ENNReal.rpow_ne_top_of_nonneg hq.le (by simp)).lt_top
        (ENNReal.add_lt_top.mpr ⟨hv, hconst_fin⟩)

end LocalPair

/-! ### 2. Lebesgue Points, Average Lebesgue Points, and Normed Oscillation Equivalence -/

section LebesguePoints

variable {X Y : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [PseudoMetricSpace Y]

/-- A point `x : X` is a `q`-Lebesgue point of `u : X → Y` with limit value `y : Y` if
`⨍⁻ z in closedBall x ε, (edist (u z) y) ^ q ∂μ → 0` as `ε → 0⁺`. -/
def IsLebesguePointAt (μ : Measure X) (q : ℝ) (u : X → Y) (x : X) (y : Y) : Prop :=
  Tendsto (fun ε : ℝ ↦ ⨍⁻ z in closedBall x ε, (edist (u z) y) ^ q ∂μ) (𝓝[>] 0) (𝓝 0)

/-- Definitional unfolding of `IsLebesguePointAt`. -/
theorem isLebesguePointAt_def (μ : Measure X) (q : ℝ) (u : X → Y) (x : X) (y : Y) :
    IsLebesguePointAt μ q u x y =
      Tendsto (fun ε : ℝ ↦ ⨍⁻ z in closedBall x ε, (edist (u z) y) ^ q ∂μ) (𝓝[>] 0) (𝓝 0) := by
  rfl

/-- Characterization of `IsLebesguePointAt`. -/
@[simp, grind =]
theorem isLebesguePointAt_iff {μ : Measure X} {q : ℝ} {u : X → Y} {x : X} {y : Y} :
    IsLebesguePointAt μ q u x y ↔
      Tendsto (fun ε : ℝ ↦ ⨍⁻ z in closedBall x ε, (edist (u z) y) ^ q ∂μ) (𝓝[>] 0) (𝓝 0) := by
  rfl

/-- A point `x : X` is a `q`-Lebesgue point of `u : X → Y` if there exists `y : Y` with
`IsLebesguePointAt μ q u x y`. -/
def IsLebesguePoint (μ : Measure X) (q : ℝ) (u : X → Y) (x : X) : Prop :=
  ∃ y : Y, IsLebesguePointAt μ q u x y

/-- Definitional unfolding of `IsLebesguePoint`. -/
theorem isLebesguePoint_def (μ : Measure X) (q : ℝ) (u : X → Y) (x : X) :
    IsLebesguePoint μ q u x = ∃ y : Y, IsLebesguePointAt μ q u x y := by
  rfl

/-- Characterization of `IsLebesguePoint`. -/
@[simp, grind =]
theorem isLebesguePoint_iff {μ : Measure X} {q : ℝ} {u : X → Y} {x : X} :
    IsLebesguePoint μ q u x ↔ ∃ y : Y, IsLebesguePointAt μ q u x y := by
  rfl

/-- A point `x : X` is a `q`-average Lebesgue point of `u : X → Y` if the double average
`⨍⁻ z in closedBall x ε, ⨍⁻ v in closedBall x ε, (edist (u z) (u v)) ^ q ∂μ ∂μ → 0`
as `ε → 0⁺`. -/
def IsAvgLebesguePoint (μ : Measure X) (q : ℝ) (u : X → Y) (x : X) : Prop :=
  Tendsto (fun ε : ℝ ↦ ⨍⁻ z in closedBall x ε,
    ⨍⁻ v in closedBall x ε, (edist (u z) (u v)) ^ q ∂μ ∂μ) (𝓝[>] 0) (𝓝 0)

/-- Definitional unfolding of `IsAvgLebesguePoint`. -/
theorem isAvgLebesguePoint_def (μ : Measure X) (q : ℝ) (u : X → Y) (x : X) :
    IsAvgLebesguePoint μ q u x =
      Tendsto (fun ε : ℝ ↦ ⨍⁻ z in closedBall x ε,
        ⨍⁻ v in closedBall x ε, (edist (u z) (u v)) ^ q ∂μ ∂μ) (𝓝[>] 0) (𝓝 0) := by
  rfl

/-- Characterization of `IsAvgLebesguePoint`. -/
@[simp, grind =]
theorem isAvgLebesguePoint_iff {μ : Measure X} {q : ℝ} {u : X → Y} {x : X} :
    IsAvgLebesguePoint μ q u x ↔
      Tendsto (fun ε : ℝ ↦ ⨍⁻ z in closedBall x ε,
        ⨍⁻ v in closedBall x ε, (edist (u z) (u v)) ^ q ∂μ ∂μ) (𝓝[>] 0) (𝓝 0) := by
  rfl

/-- A point `x : X` is a general `q`-average Lebesgue point of `u : X → Y` if the lower limit
of the double average `⨍⁻ z in B_ε(x), ⨍⁻ v in B_ε(x), edist(u(z), u(v))^q` as `ε → 0⁺` is `0`. -/
def IsGenAvgLebesguePoint (μ : Measure X) (q : ℝ) (u : X → Y) (x : X) : Prop :=
  liminf (fun ε : ℝ ↦ ⨍⁻ z in closedBall x ε,
    ⨍⁻ v in closedBall x ε, (edist (u z) (u v)) ^ q ∂μ ∂μ) (𝓝[>] 0) = 0

/-- Definitional unfolding of `IsGenAvgLebesguePoint`. -/
theorem isGenAvgLebesguePoint_def (μ : Measure X) (q : ℝ) (u : X → Y) (x : X) :
    IsGenAvgLebesguePoint μ q u x =
      (liminf (fun ε : ℝ ↦ ⨍⁻ z in closedBall x ε,
        ⨍⁻ v in closedBall x ε, (edist (u z) (u v)) ^ q ∂μ ∂μ) (𝓝[>] 0) = 0) := by
  rfl

/-- Characterization of `IsGenAvgLebesguePoint`. -/
@[simp, grind =]
theorem isGenAvgLebesguePoint_iff {μ : Measure X} {q : ℝ} {u : X → Y} {x : X} :
    IsGenAvgLebesguePoint μ q u x ↔
      liminf (fun ε : ℝ ↦ ⨍⁻ z in closedBall x ε,
        ⨍⁻ v in closedBall x ε, (edist (u z) (u v)) ^ q ∂μ ∂μ) (𝓝[>] 0) = 0 := by
  rfl

private lemma setLAverage_const_add_le {α : Type*} {m : MeasurableSpace α}
    (μ : Measure α) (s : Set α) (c : ℝ≥0∞) (f : α → ℝ≥0∞) :
    ⨍⁻ z in s, (f z + c) ∂μ ≤ (⨍⁻ z in s, f z ∂μ) + c := by
  simp only [setLAverage_eq, ENNReal.div_eq_inv_mul]
  rw [lintegral_add_right _ measurable_const, setLIntegral_const]
  have hinv : (μ s)⁻¹ * μ s ≤ 1 := by
    by_cases h0 : μ s = 0
    · simp [h0]
    · by_cases htop : μ s = ⊤
      · simp [htop]
      · rw [ENNReal.inv_mul_cancel h0 htop]
  calc (μ s)⁻¹ * ((∫⁻ z in s, f z ∂μ) + c * μ s)
    _ = (μ s)⁻¹ * ∫⁻ z in s, f z ∂μ + ((μ s)⁻¹ * μ s) * c := by ring
    _ ≤ (μ s)⁻¹ * ∫⁻ z in s, f z ∂μ + 1 * c := by gcongr
    _ = (μ s)⁻¹ * ∫⁻ z in s, f z ∂μ + c := by rw [one_mul]

/-- Every `q`-Lebesgue point (`q > 0`) of `u` is a `q`-average Lebesgue point. -/
theorem IsLebesguePoint.isAvgLebesguePoint {μ : Measure X} {q : ℝ} (hq : 0 < q)
    {u : X → Y} {x : X} (hx : IsLebesguePoint μ q u x) : IsAvgLebesguePoint μ q u x := by
  obtain ⟨y, hy⟩ := hx
  rw [isAvgLebesguePoint_iff]
  have hle : ∀ ε : ℝ, (⨍⁻ z in closedBall x ε,
      ⨍⁻ v in closedBall x ε, (edist (u z) (u v)) ^ q ∂μ ∂μ) ≤
      (2 : ℝ≥0∞) ^ q * (2 * ⨍⁻ z in closedBall x ε, (edist (u z) y) ^ q ∂μ) := by
    intro ε
    have hpt : ∀ z v : X, (edist (u z) (u v)) ^ q ≤
        (2 : ℝ≥0∞) ^ q * ((edist (u z) y) ^ q + (edist (u v) y) ^ q) := fun z v ↦ by
      have h1 : edist (u z) (u v) ≤ 2 * max (edist (u z) y) (edist (u v) y) := by
        calc edist (u z) (u v) ≤ edist (u z) y + edist y (u v) := edist_triangle _ _ _
          _ = edist (u z) y + edist (u v) y := by rw [edist_comm y (u v)]
          _ ≤ max (edist (u z) y) (edist (u v) y) + max (edist (u z) y) (edist (u v) y) :=
              add_le_add (le_max_left _ _) (le_max_right _ _)
          _ = 2 * max (edist (u z) y) (edist (u v) y) := (two_mul _).symm
      calc (edist (u z) (u v)) ^ q
        _ ≤ (2 * max (edist (u z) y) (edist (u v) y)) ^ q := ENNReal.rpow_le_rpow h1 hq.le
        _ = (2 : ℝ≥0∞) ^ q * (max (edist (u z) y) (edist (u v) y)) ^ q :=
            ENNReal.mul_rpow_of_nonneg _ _ hq.le
        _ ≤ (2 : ℝ≥0∞) ^ q * ((edist (u z) y) ^ q + (edist (u v) y) ^ q) := by
            gcongr
            rcases le_total (edist (u z) y) (edist (u v) y) with hle' | hle'
            · rw [max_eq_right hle']; exact le_add_self
            · rw [max_eq_left hle']; exact le_self_add
    have h2q_ne : (2 : ℝ≥0∞) ^ q ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hq.le (by simp)
    have hinner : ∀ z : X, (⨍⁻ v in closedBall x ε, (edist (u z) (u v)) ^ q ∂μ) ≤
        (2 : ℝ≥0∞) ^ q * ((edist (u z) y) ^ q +
          ⨍⁻ v in closedBall x ε, (edist (u v) y) ^ q ∂μ) := by
      intro z
      calc ⨍⁻ v in closedBall x ε, (edist (u z) (u v)) ^ q ∂μ
        _ ≤ ⨍⁻ v in closedBall x ε,
            (2 : ℝ≥0∞) ^ q * ((edist (u v) y) ^ q + (edist (u z) y) ^ q) ∂μ :=
            setLAverage_mono_ae _ (.of_forall fun v ↦
              (hpt z v).trans_eq (by rw [add_comm ((edist (u z) y) ^ q)]))
        _ = (2 : ℝ≥0∞) ^ q * ⨍⁻ v in closedBall x ε,
            ((edist (u v) y) ^ q + (edist (u z) y) ^ q) ∂μ := by
            simp only [setLAverage_eq, ENNReal.div_eq_inv_mul]
            rw [lintegral_const_mul' _ _ h2q_ne, mul_left_comm]
        _ ≤ (2 : ℝ≥0∞) ^ q * ((⨍⁻ v in closedBall x ε, (edist (u v) y) ^ q ∂μ) +
            (edist (u z) y) ^ q) := by
            gcongr
            exact setLAverage_const_add_le μ (closedBall x ε) _ _
        _ = (2 : ℝ≥0∞) ^ q * ((edist (u z) y) ^ q +
            ⨍⁻ v in closedBall x ε, (edist (u v) y) ^ q ∂μ) := by rw [add_comm]
    calc ⨍⁻ z in closedBall x ε, ⨍⁻ v in closedBall x ε, (edist (u z) (u v)) ^ q ∂μ ∂μ
      _ ≤ ⨍⁻ z in closedBall x ε, (2 : ℝ≥0∞) ^ q * ((edist (u z) y) ^ q +
          ⨍⁻ v in closedBall x ε, (edist (u v) y) ^ q ∂μ) ∂μ :=
          setLAverage_mono_ae _ (.of_forall hinner)
      _ = (2 : ℝ≥0∞) ^ q * ⨍⁻ z in closedBall x ε, ((edist (u z) y) ^ q +
          ⨍⁻ v in closedBall x ε, (edist (u v) y) ^ q ∂μ) ∂μ := by
          simp only [setLAverage_eq, ENNReal.div_eq_inv_mul]
          rw [lintegral_const_mul' _ _ h2q_ne, mul_left_comm]
      _ ≤ (2 : ℝ≥0∞) ^ q * (⨍⁻ z in closedBall x ε, (edist (u z) y) ^ q ∂μ +
          ⨍⁻ v in closedBall x ε, (edist (u v) y) ^ q ∂μ) := by
          gcongr
          exact setLAverage_const_add_le μ (closedBall x ε) _ _
      _ = (2 : ℝ≥0∞) ^ q * (2 * ⨍⁻ z in closedBall x ε, (edist (u z) y) ^ q ∂μ) := by
          rw [two_mul]
  have htend_rhs : Tendsto (fun ε : ℝ ↦ (2 : ℝ≥0∞) ^ q *
      (2 * ⨍⁻ z in closedBall x ε, (edist (u z) y) ^ q ∂μ)) (𝓝[>] 0) (𝓝 0) := by
    have h2 : (2 : ℝ≥0∞) ^ q * (2 * (0 : ℝ≥0∞)) = 0 := by simp
    rw [← h2]
    refine ENNReal.Tendsto.const_mul ?_ (Or.inr (ENNReal.rpow_ne_top_of_nonneg hq.le (by simp)))
    exact ENNReal.Tendsto.const_mul hy (Or.inr (by simp))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_rhs
    (fun _ ↦ zero_le) hle

/-- Every `q`-average Lebesgue point of `u` is a general `q`-average Lebesgue point. -/
theorem IsAvgLebesguePoint.isGenAvgLebesguePoint {μ : Measure X} {q : ℝ} {u : X → Y} {x : X}
    (hx : IsAvgLebesguePoint μ q u x) : IsGenAvgLebesguePoint μ q u x :=
  (isGenAvgLebesguePoint_iff).mpr hx.liminf_eq

/-- For `q = 1` and a seminormed additive commutative group target `E`, `IsLebesguePointAt μ 1 u x`
at `(u x)` coincides with `MeasureTheory.IsClosedBallLebesguePoint μ u x`. -/
theorem isLebesguePointAt_one_iff_isClosedBallLebesguePoint {E : Type*} [SeminormedAddCommGroup E]
    {μ : Measure X} {u : X → E} {x : X} :
    IsLebesguePointAt μ 1 u x (u x) ↔ IsClosedBallLebesguePoint μ u x := by
  simp only [isLebesguePointAt_iff, isClosedBallLebesguePoint_iff, eDist_eq_eNorm_sub,
    ENNReal.rpow_one]

section NormedOscillation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Jensen / Hölder oscillation upper bound on a closed ball `B` of positive finite measure for
`1 ≤ q`: average oscillation around the ball mean `⨍ v in B, u v ∂μ` is bounded by the double
average difference. -/
theorem laverage_sub_setAverage_rpow_le [CompleteSpace E] {μ : Measure X}
    (hμ : HasPosFiniteBalls μ) {q : ℝ} (hq : 1 ≤ q) {u : X → E}
    (hu_int : ∀ (x₀ : X) {r : ℝ}, 0 < r → IntegrableOn u (closedBall x₀ r) μ)
    (x : X) {ε : ℝ} (hε : 0 < ε) :
    ⨍⁻ z in closedBall x ε, ‖u z - ⨍ v in closedBall x ε, u v ∂μ‖ₑ ^ q ∂μ ≤
      ⨍⁻ z in closedBall x ε, ⨍⁻ v in closedBall x ε, ‖u z - u v‖ₑ ^ q ∂μ ∂μ := by
  set B : Set X := closedBall x ε
  have hB0 : μ B ≠ 0 := hμ.measure_closedBall_ne_zero x hε
  have hBtop : μ B ≠ ⊤ := hμ.measure_closedBall_ne_top x hε
  have hint_B : IntegrableOn u B μ := hu_int x hε
  have hpt : ∀ z : X, ‖u z - ⨍ v in B, u v ∂μ‖ₑ ^ q ≤
      ⨍⁻ v in B, ‖u z - u v‖ₑ ^ q ∂μ := by
    intro z
    have hconst : IntegrableOn (fun _ : X ↦ u z) B μ := integrableOn_const (hs := hBtop)
    have havg_sub : u z - ⨍ v in B, u v ∂μ = ⨍ v in B, (u z - u v) ∂μ := by
      rw [setAverage_fun_sub hconst hint_B, setAverage_const hB0 hBtop]
    rw [havg_sub, setLAverage_eq, ENNReal.div_eq_inv_mul]
    exact TauCeti.enorm_setAverage_rpow_le hq
  exact setLAverage_mono_ae B (.of_forall hpt)

/-- Reverse triangle-inequality comparison on a closed ball `B`: the double average difference
is bounded by `2 ^ (q + 1)` times the average oscillation around the ball mean (`0 < q`). -/
theorem double_laverage_le_mul_laverage_sub_setAverage {μ : Measure X} {q : ℝ} (hq : 0 < q)
    (u : X → E) (x : X) (ε : ℝ) :
    ⨍⁻ z in closedBall x ε, ⨍⁻ v in closedBall x ε, ‖u z - u v‖ₑ ^ q ∂μ ∂μ ≤
      (2 : ℝ≥0∞) ^ q *
        (2 * ⨍⁻ z in closedBall x ε, ‖u z - ⨍ v in closedBall x ε, u v ∂μ‖ₑ ^ q ∂μ) := by
  set B : Set X := closedBall x ε
  let m : E := ⨍ v in B, u v ∂μ
  have h2q_ne : (2 : ℝ≥0∞) ^ q ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hq.le (by simp)
  have hpt : ∀ z v : X, ‖u z - u v‖ₑ ^ q ≤
      (2 : ℝ≥0∞) ^ q * (‖u z - m‖ₑ ^ q + ‖u v - m‖ₑ ^ q) := fun z v ↦ by
    have h1 : ‖u z - u v‖ₑ ≤ 2 * max ‖u z - m‖ₑ ‖u v - m‖ₑ := by
      calc ‖u z - u v‖ₑ = edist (u z) (u v) := (eDist_eq_eNorm_sub _ _).symm
        _ ≤ edist (u z) m + edist m (u v) := edist_triangle _ _ _
        _ = ‖u z - m‖ₑ + ‖u v - m‖ₑ := by
            rw [edist_comm m (u v), eDist_eq_eNorm_sub, eDist_eq_eNorm_sub]
        _ ≤ max ‖u z - m‖ₑ ‖u v - m‖ₑ + max ‖u z - m‖ₑ ‖u v - m‖ₑ :=
            add_le_add (le_max_left _ _) (le_max_right _ _)
        _ = 2 * max ‖u z - m‖ₑ ‖u v - m‖ₑ := (two_mul _).symm
    calc ‖u z - u v‖ₑ ^ q
      _ ≤ (2 * max ‖u z - m‖ₑ ‖u v - m‖ₑ) ^ q := ENNReal.rpow_le_rpow h1 hq.le
      _ = (2 : ℝ≥0∞) ^ q * (max ‖u z - m‖ₑ ‖u v - m‖ₑ) ^ q := ENNReal.mul_rpow_of_nonneg _ _ hq.le
      _ ≤ (2 : ℝ≥0∞) ^ q * (‖u z - m‖ₑ ^ q + ‖u v - m‖ₑ ^ q) := by
          gcongr
          rcases le_total ‖u z - m‖ₑ ‖u v - m‖ₑ with hle | hle
          · rw [max_eq_right hle]; exact le_add_self
          · rw [max_eq_left hle]; exact le_self_add
  have hinner : ∀ z : X, (⨍⁻ v in B, ‖u z - u v‖ₑ ^ q ∂μ) ≤
      (2 : ℝ≥0∞) ^ q * (‖u z - m‖ₑ ^ q + ⨍⁻ v in B, ‖u v - m‖ₑ ^ q ∂μ) := by
    intro z
    calc ⨍⁻ v in B, ‖u z - u v‖ₑ ^ q ∂μ
      _ ≤ ⨍⁻ v in B, (2 : ℝ≥0∞) ^ q * (‖u v - m‖ₑ ^ q + ‖u z - m‖ₑ ^ q) ∂μ :=
          setLAverage_mono_ae _ (.of_forall fun v ↦
            (hpt z v).trans_eq (by rw [add_comm (‖u z - m‖ₑ ^ q)]))
      _ = (2 : ℝ≥0∞) ^ q * ⨍⁻ v in B, (‖u v - m‖ₑ ^ q + ‖u z - m‖ₑ ^ q) ∂μ := by
          simp only [setLAverage_eq, ENNReal.div_eq_inv_mul]
          rw [lintegral_const_mul' _ _ h2q_ne, mul_left_comm]
      _ ≤ (2 : ℝ≥0∞) ^ q * ((⨍⁻ v in B, ‖u v - m‖ₑ ^ q ∂μ) + ‖u z - m‖ₑ ^ q) := by
          gcongr; exact setLAverage_const_add_le μ B _ _
      _ = (2 : ℝ≥0∞) ^ q * (‖u z - m‖ₑ ^ q + ⨍⁻ v in B, ‖u v - m‖ₑ ^ q ∂μ) := by rw [add_comm]
  calc ⨍⁻ z in B, ⨍⁻ v in B, ‖u z - u v‖ₑ ^ q ∂μ ∂μ
    _ ≤ ⨍⁻ z in B, (2 : ℝ≥0∞) ^ q * (‖u z - m‖ₑ ^ q + ⨍⁻ v in B, ‖u v - m‖ₑ ^ q ∂μ) ∂μ :=
        setLAverage_mono_ae _ (.of_forall hinner)
    _ = (2 : ℝ≥0∞) ^ q * ⨍⁻ z in B, (‖u z - m‖ₑ ^ q + ⨍⁻ v in B, ‖u v - m‖ₑ ^ q ∂μ) ∂μ := by
        simp only [setLAverage_eq, ENNReal.div_eq_inv_mul]
        rw [lintegral_const_mul' _ _ h2q_ne, mul_left_comm]
    _ ≤ (2 : ℝ≥0∞) ^ q * (⨍⁻ z in B, ‖u z - m‖ₑ ^ q ∂μ + ⨍⁻ v in B, ‖u v - m‖ₑ ^ q ∂μ) := by
        gcongr; exact setLAverage_const_add_le μ B _ _
    _ = (2 : ℝ≥0∞) ^ q * (2 * ⨍⁻ z in B, ‖u z - m‖ₑ ^ q ∂μ) := by rw [two_mul]

/-- Equivalence between average Lebesgue points and vanishing mean `q`-oscillation around ball
averages (`q ≥ 1`) in normed spaces. -/
theorem isAvgLebesguePoint_iff_tendsto_oscillation [CompleteSpace E] {μ : Measure X}
    (hμ : HasPosFiniteBalls μ) {q : ℝ} (hq : 1 ≤ q) {u : X → E}
    (hu_int : ∀ (x₀ : X) {r : ℝ}, 0 < r → IntegrableOn u (closedBall x₀ r) μ) (x : X) :
    IsAvgLebesguePoint μ q u x ↔
      Tendsto (fun ε : ℝ ↦ ⨍⁻ z in closedBall x ε,
        ‖u z - ⨍ v in closedBall x ε, u v ∂μ‖ₑ ^ q ∂μ) (𝓝[>] 0) (𝓝 0) := by
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  rw [isAvgLebesguePoint_iff]
  simp_rw [eDist_eq_eNorm_sub]
  constructor
  · intro h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
      (Eventually.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact laverage_sub_setAverage_rpow_le hμ hq hu_int x hε
  · intro h
    have htend : Tendsto (fun ε : ℝ ↦ (2 : ℝ≥0∞) ^ q *
        (2 * ⨍⁻ z in closedBall x ε, ‖u z - ⨍ v in closedBall x ε, u v ∂μ‖ₑ ^ q ∂μ))
        (𝓝[>] 0) (𝓝 0) := by
      have h0 : (2 : ℝ≥0∞) ^ q * (2 * (0 : ℝ≥0∞)) = 0 := by simp
      rw [← h0]
      refine ENNReal.Tendsto.const_mul ?_
        (Or.inr (ENNReal.rpow_ne_top_of_nonneg hq_pos.le (by simp)))
      exact ENNReal.Tendsto.const_mul h (Or.inr (by simp))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend
      (fun _ ↦ zero_le) (fun ε ↦ double_laverage_le_mul_laverage_sub_setAverage hq_pos u x ε)

/-- Equivalence between general average Lebesgue points and vanishing lower-limit mean
`q`-oscillation around ball averages (`q ≥ 1`) in normed spaces. -/
theorem isGenAvgLebesguePoint_iff_liminf_oscillation [CompleteSpace E] {μ : Measure X}
    (hμ : HasPosFiniteBalls μ) {q : ℝ} (hq : 1 ≤ q) {u : X → E}
    (hu_int : ∀ (x₀ : X) {r : ℝ}, 0 < r → IntegrableOn u (closedBall x₀ r) μ) (x : X) :
    IsGenAvgLebesguePoint μ q u x ↔
      liminf (fun ε : ℝ ↦ ⨍⁻ z in closedBall x ε,
        ‖u z - ⨍ v in closedBall x ε, u v ∂μ‖ₑ ^ q ∂μ) (𝓝[>] 0) = 0 := by
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  rw [isGenAvgLebesguePoint_iff]
  simp_rw [eDist_eq_eNorm_sub]
  constructor
  · intro h
    refine le_antisymm ?_ zero_le
    calc liminf (fun ε : ℝ ↦ ⨍⁻ z in closedBall x ε,
          ‖u z - ⨍ v in closedBall x ε, u v ∂μ‖ₑ ^ q ∂μ) (𝓝[>] 0)
      _ ≤ liminf (fun ε : ℝ ↦ ⨍⁻ z in closedBall x ε,
          ⨍⁻ v in closedBall x ε, ‖u z - u v‖ₑ ^ q ∂μ ∂μ) (𝓝[>] 0) :=
          liminf_le_liminf (by
            filter_upwards [self_mem_nhdsWithin] with ε hε
            exact laverage_sub_setAverage_rpow_le hμ hq hu_int x hε)
      _ = 0 := h
  · intro h
    refine le_antisymm ?_ zero_le
    have hc : (2 : ℝ≥0∞) ^ q * 2 ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hq_pos.le (by simp)) (by simp)
    calc liminf (fun ε : ℝ ↦ ⨍⁻ z in closedBall x ε,
          ⨍⁻ v in closedBall x ε, ‖u z - u v‖ₑ ^ q ∂μ ∂μ) (𝓝[>] 0)
      _ ≤ liminf (fun ε : ℝ ↦ ((2 : ℝ≥0∞) ^ q * 2) *
          ⨍⁻ z in closedBall x ε, ‖u z - ⨍ v in closedBall x ε, u v ∂μ‖ₑ ^ q ∂μ) (𝓝[>] 0) :=
          liminf_le_liminf (Eventually.of_forall fun ε ↦ by
            simpa only [mul_assoc] using
              double_laverage_le_mul_laverage_sub_setAverage hq_pos u x ε)
      _ = ((2 : ℝ≥0∞) ^ q * 2) * liminf (fun ε : ℝ ↦ ⨍⁻ z in closedBall x ε,
          ‖u z - ⨍ v in closedBall x ε, u v ∂μ‖ₑ ^ q ∂μ) (𝓝[>] 0) :=
          ENNReal.liminf_const_mul_of_ne_top hc
      _ = 0 := by rw [h, mul_zero]

end NormedOscillation

end LebesguePoints

/-! ### 3. Besov Space $B^r_{q,\infty}(X, \mu; Y)$ and Ahlfors $s$-Regularity -/

section BesovAndAhlfors

variable {X Y : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [PseudoMetricSpace Y]

/-- The `q`-th power of the homogeneous Besov seminorm `‖u‖_{B^r_{q,∞}(X, μ; Y)}^q` in `ℝ≥0∞`,
given by `⨆ t > 0, ∫⁻ x, (⨍⁻ z in closedBall x t, (edist (u x) (u z)) ^ q / t^(rq) ∂μ) ∂μ`. -/
noncomputable def besovEnergy (μ : Measure X) (r q : ℝ) (u : X → Y) : ℝ≥0∞ :=
  ⨆ (t : ℝ) (_ : 0 < t),
    ∫⁻ x, (⨍⁻ z in closedBall x t, (edist (u x) (u z)) ^ q / ENNReal.ofReal t ^ (r * q) ∂μ) ∂μ

/-- Definitional unfolding of `besovEnergy`. -/
theorem besovEnergy_def (μ : Measure X) (r q : ℝ) (u : X → Y) :
    besovEnergy μ r q u = ⨆ (t : ℝ) (_ : 0 < t),
      ∫⁻ x, (⨍⁻ z in closedBall x t,
        (edist (u x) (u z)) ^ q / ENNReal.ofReal t ^ (r * q) ∂μ) ∂μ := by
  rfl

/-- Scale-wise upper bound for `besovEnergy`. -/
theorem lintegral_laverage_besov_le (μ : Measure X) {r q t : ℝ} (ht : 0 < t) (u : X → Y) :
    (∫⁻ x, (⨍⁻ z in closedBall x t,
        (edist (u x) (u z)) ^ q / ENNReal.ofReal t ^ (r * q) ∂μ) ∂μ) ≤
      besovEnergy μ r q u := by
  rw [besovEnergy_def]
  exact le_iSup₂ (f := fun (t : ℝ) (_ : 0 < t) ↦ ∫⁻ x,
    (⨍⁻ z in closedBall x t, (edist (u x) (u z)) ^ q / ENNReal.ofReal t ^ (r * q) ∂μ) ∂μ) t ht

/-- Homogeneous Besov seminorm `‖u‖_{B^r_{q,∞}(X, μ; Y)} := (besovEnergy μ r q u) ^ (1 / q)`. -/
noncomputable def besovSeminorm (μ : Measure X) (r q : ℝ) (u : X → Y) : ℝ≥0∞ :=
  besovEnergy μ r q u ^ (1 / q)

/-- Definitional unfolding of `besovSeminorm`. -/
theorem besovSeminorm_def (μ : Measure X) (r q : ℝ) (u : X → Y) :
    besovSeminorm μ r q u = besovEnergy μ r q u ^ (1 / q) := by
  rfl

/-- Relating `besovSeminorm μ r q u ^ q` back to `besovEnergy μ r q u` (`q ≠ 0`). -/
theorem besovSeminorm_rpow (μ : Measure X) (r : ℝ) {q : ℝ} (hq : q ≠ 0) (u : X → Y) :
    besovSeminorm μ r q u ^ q = besovEnergy μ r q u := by
  rw [besovSeminorm_def, ← ENNReal.rpow_mul, one_div_mul_cancel hq, ENNReal.rpow_one]

/-- Membership predicate for the metric-valued Besov space `B^r_{q,∞}(X, μ; Y)`:
`μ` has positive finite closed balls, `0 < q`, `0 ≤ r ≤ 1`, `u` is `μ`-measurable,
`F_u ∈ L^q_{loc}(X × X, μ × μ)`, and `besovEnergy μ r q u < ⊤`. -/
def MemBesov [MeasurableSpace Y] (μ : Measure X) (r q : ℝ) (u : X → Y) : Prop :=
  HasPosFiniteBalls μ ∧ 0 < q ∧ 0 ≤ r ∧ r ≤ 1 ∧ AEMeasurable u μ ∧ MemLocalLqProd μ q u ∧
    besovEnergy μ r q u < ⊤

/-- Definitional unfolding of `MemBesov`. -/
theorem memBesov_def [MeasurableSpace Y] (μ : Measure X) (r q : ℝ) (u : X → Y) :
    MemBesov μ r q u =
      (HasPosFiniteBalls μ ∧ 0 < q ∧ 0 ≤ r ∧ r ≤ 1 ∧ AEMeasurable u μ ∧ MemLocalLqProd μ q u ∧
        besovEnergy μ r q u < ⊤) := by
  rfl

/-- Logical characterization of `MemBesov`. -/
@[simp, grind =]
theorem memBesov_iff [MeasurableSpace Y] {μ : Measure X} {r q : ℝ} {u : X → Y} :
    MemBesov μ r q u ↔
      HasPosFiniteBalls μ ∧ 0 < q ∧ 0 ≤ r ∧ r ≤ 1 ∧ AEMeasurable u μ ∧ MemLocalLqProd μ q u ∧
        besovEnergy μ r q u < ⊤ := by
  rfl

/-- Metric-valued bounded variation space `BV(X, μ; Y) := B^1_{1,∞}(X, μ; Y)`. -/
def MemBV [MeasurableSpace Y] (μ : Measure X) (u : X → Y) : Prop :=
  MemBesov μ 1 1 u

/-- Logical characterization of `MemBV`. -/
@[simp, grind =]
theorem memBV_iff [MeasurableSpace Y] {μ : Measure X} {u : X → Y} :
    MemBV μ u ↔ MemBesov μ 1 1 u := by
  rfl

/-- First-order metric-valued Sobolev space `W^{1,q}(X, μ; Y) := B^1_{q,∞}(X, μ; Y)` (`q > 1`). -/
def MemSobolevOne [MeasurableSpace Y] (μ : Measure X) (q : ℝ) (u : X → Y) : Prop :=
  1 < q ∧ MemBesov μ 1 q u

/-- Logical characterization of `MemSobolevOne`. -/
@[simp, grind =]
theorem memSobolevOne_iff [MeasurableSpace Y] {μ : Measure X} {q : ℝ} {u : X → Y} :
    MemSobolevOne μ q u ↔ 1 < q ∧ MemBesov μ 1 q u := by
  rfl

/-- The paper's definition of Ahlfors `s`-regularity (`s > 0`): there exist `c, C > 0` such that
`c r^s ≤ μ (closedBall x r) ≤ C r^s` for all `x : X` and `0 < r < diam X`. -/
def IsPaperAhlforsRegular (s : ℝ) (μ : Measure X) : Prop :=
  0 < s ∧ ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (x : X) {r : ℝ}, 0 < r →
    ENNReal.ofReal r < ediam (univ : Set X) →
    ENNReal.ofReal (c * r ^ s) ≤ μ (closedBall x r) ∧
      μ (closedBall x r) ≤ ENNReal.ofReal (C * r ^ s)

/-- Definitional unfolding of `IsPaperAhlforsRegular`. -/
theorem isPaperAhlforsRegular_def (s : ℝ) (μ : Measure X) :
    IsPaperAhlforsRegular s μ = (0 < s ∧ ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (x : X) {r : ℝ}, 0 < r →
      ENNReal.ofReal r < ediam (univ : Set X) →
      ENNReal.ofReal (c * r ^ s) ≤ μ (closedBall x r) ∧
        μ (closedBall x r) ≤ ENNReal.ofReal (C * r ^ s)) := by
  rfl

/-- Logical characterization of `IsPaperAhlforsRegular`. -/
@[simp, grind =]
theorem isPaperAhlforsRegular_iff {s : ℝ} {μ : Measure X} :
    IsPaperAhlforsRegular s μ ↔ 0 < s ∧ ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (x : X) {r : ℝ}, 0 < r →
      ENNReal.ofReal r < ediam (univ : Set X) →
      ENNReal.ofReal (c * r ^ s) ≤ μ (closedBall x r) ∧
        μ (closedBall x r) ≤ ENNReal.ofReal (C * r ^ s) := by
  rfl

/-- Canonical `MeasureTheory.IsAhlforsRegular s μ` (`s > 0`) implies `IsPaperAhlforsRegular s μ`. -/
theorem isPaperAhlforsRegular_of_isAhlforsRegular {s : ℝ} (hs : 0 < s) (μ : Measure X)
    [IsAhlforsRegular s μ] : IsPaperAhlforsRegular s μ := by
  have h := isAhlforsRegularWith_constants s μ
  refine ⟨hs, lowerAhlforsRegularConstant s μ, upperAhlforsRegularConstant s μ,
    h.left_pos, h.right_pos, fun x r hr hdiam ↦ ?_⟩
  constructor
  · rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_rpow_of_pos hr]
    exact h.le_measure_closedBall x hr hdiam
  · rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_rpow_of_pos hr]
    exact h.measure_closedBall_le x hr

/-- On any space with `0 < ediam univ` and finite closed balls, `IsPaperAhlforsRegular s μ`
implies the canonical `MeasureTheory.IsAhlforsRegular s μ` typeclass. -/
theorem IsPaperAhlforsRegular.isAhlforsRegular {s : ℝ} {μ : Measure X}
    (h : IsPaperAhlforsRegular s μ) (hdiam : 0 < ediam (univ : Set X))
    (hfin : ∀ (x : X) {r : ℝ}, 0 < r → μ (closedBall x r) < ⊤) : IsAhlforsRegular s μ := by
  rcases h with ⟨hs, c, C, hc, hC, hbound⟩
  let c₀ : ℝ≥0 := ⟨c, hc.le⟩
  have hc₀ : 0 < c₀ := hc
  have hlow : IsLowerAhlforsRegularWith s c₀ μ := by
    refine ⟨hc₀, fun x r hr hr_diam ↦ ?_⟩
    have h1 := (hbound x hr hr_diam).1
    rw [ENNReal.ofReal_mul hc.le, ← ENNReal.ofReal_rpow_of_pos hr,
      ENNReal.ofReal_eq_coe_nnreal hc.le] at h1
    exact h1
  by_cases htop : ediam (univ : Set X) = ⊤
  · let C₀ : ℝ≥0 := ⟨C, hC.le⟩
    have hupp : IsUpperAhlforsRegularWith s C₀ μ := by
      refine ⟨hC, fun x r hr ↦ ?_⟩
      have hr_diam : ENNReal.ofReal r < ediam (univ : Set X) := htop ▸ ENNReal.ofReal_lt_top
      have h2 := (hbound x hr hr_diam).2
      rw [ENNReal.ofReal_mul hC.le, ← ENNReal.ofReal_rpow_of_pos hr,
        ENNReal.ofReal_eq_coe_nnreal hC.le] at h2
      exact h2
    exact (IsAhlforsRegularWith.isAhlforsRegular ⟨hlow, hupp⟩)
  · have hD_pos : 0 < (ediam (univ : Set X)).toReal := ENNReal.toReal_pos hdiam.ne' htop
    have hne_X : Nonempty X := by
      by_contra hempty
      have : IsEmpty X := not_nonempty_iff.mp hempty
      rw [univ_eq_empty_iff.mpr this, ediam_empty] at hdiam
      exact absurd hdiam (lt_irrefl 0)
    obtain ⟨x₀⟩ := hne_X
    have huniv_eq : (univ : Set X) ⊆ closedBall x₀ ((ediam (univ : Set X)).toReal) := by
      intro y _
      rw [mem_closedBall, dist_edist]
      exact ENNReal.toReal_mono htop (edist_le_ediam_of_mem (mem_univ y) (mem_univ x₀))
    have hμ_univ : μ univ < ⊤ :=
      (measure_mono huniv_eq).trans_lt (hfin x₀ hD_pos)
    let D : ℝ := (ediam (univ : Set X)).toReal
    let C₁_real : ℝ := max C (μ.real univ / D ^ s)
    have hC₁_pos : 0 < C₁_real := lt_of_lt_of_le hC (le_max_left _ _)
    let C₁ : ℝ≥0 := ⟨C₁_real, hC₁_pos.le⟩
    have hupp : IsUpperAhlforsRegularWith s C₁ μ := by
      refine ⟨hC₁_pos, fun x r hr ↦ ?_⟩
      by_cases hlt : ENNReal.ofReal r < ediam (univ : Set X)
      · have h2 := (hbound x hr hlt).2
        rw [ENNReal.ofReal_mul hC.le, ← ENNReal.ofReal_rpow_of_pos hr] at h2
        refine h2.trans ?_
        gcongr
        rw [ENNReal.ofReal_eq_coe_nnreal hC.le]
        exact ENNReal.coe_le_coe.mpr (le_max_left _ _)
      · push Not at hlt
        have hDr : D ≤ r := by
          have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlt
          rwa [ENNReal.toReal_ofReal hr.le] at this
        have hDs_pos : 0 < D ^ s := Real.rpow_pos_of_pos hD_pos s
        have hμ_le : μ (closedBall x r) ≤ μ univ := measure_mono (subset_univ _)
        have hμ_eq : μ univ = ENNReal.ofReal (μ.real univ) :=
          (ofReal_measureReal hμ_univ.ne).symm
        calc μ (closedBall x r) ≤ μ univ := hμ_le
          _ = ENNReal.ofReal ((μ.real univ / D ^ s) * D ^ s) := by
              rw [hμ_eq, div_mul_cancel₀ _ hDs_pos.ne']
          _ ≤ ENNReal.ofReal (C₁_real * r ^ s) := by
              refine ENNReal.ofReal_le_ofReal (mul_le_mul (le_max_right _ _) ?_ hDs_pos.le
                hC₁_pos.le)
              exact Real.rpow_le_rpow hD_pos.le hDr hs.le
          _ = (C₁ : ℝ≥0∞) * ENNReal.ofReal r ^ s := by
              rw [ENNReal.ofReal_mul hC₁_pos.le, ← ENNReal.ofReal_rpow_of_pos hr,
                ENNReal.ofReal_eq_coe_nnreal hC₁_pos.le]
              rfl
    exact IsAhlforsRegularWith.isAhlforsRegular ⟨hlow, hupp⟩

/-- Equivalence between `IsPaperAhlforsRegular` and `MeasureTheory.IsAhlforsRegular` when
`s > 0`, `0 < ediam univ`, and closed balls have finite measure. -/
theorem isAhlforsRegular_iff_isPaperAhlforsRegular {s : ℝ} (hs : 0 < s) {μ : Measure X}
    (hdiam : 0 < ediam (univ : Set X))
    (hfin : ∀ (x : X) {r : ℝ}, 0 < r → μ (closedBall x r) < ⊤) :
    IsAhlforsRegular s μ ↔ IsPaperAhlforsRegular s μ :=
  ⟨fun _ ↦ isPaperAhlforsRegular_of_isAhlforsRegular hs μ, fun h ↦ h.isAhlforsRegular hdiam hfin⟩

/-- Any space with `0 < ediam univ` and `IsAhlforsRegular s μ` satisfies `HasPosFiniteBalls μ`. -/
theorem IsAhlforsRegular.hasPosFiniteBalls {s : ℝ} (μ : Measure X) [IsAhlforsRegular s μ]
    (hdiam : 0 < ediam (univ : Set X)) : HasPosFiniteBalls μ := by
  have h := isAhlforsRegularWith_constants s μ
  intro x r hr
  refine ⟨?_, h.2.measure_closedBall_lt_top x hr⟩
  by_cases hr_diam : ENNReal.ofReal r < ediam (univ : Set X)
  · refine (ENNReal.mul_pos (ENNReal.coe_ne_zero.mpr h.left_pos.ne') ?_).trans_le
      (h.le_measure_closedBall x hr hr_diam)
    exact (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hr) ENNReal.ofReal_ne_top).ne'
  · by_cases htop : ediam (univ : Set X) = ⊤
    · exact absurd (htop ▸ ENNReal.ofReal_lt_top) hr_diam
    · have hD_pos : 0 < (ediam (univ : Set X)).toReal := ENNReal.toReal_pos hdiam.ne' htop
      set r₀ : ℝ := min r ((ediam (univ : Set X)).toReal / 2)
      have hr₀_pos : 0 < r₀ := lt_min hr (half_pos hD_pos)
      have hr₀_diam : ENNReal.ofReal r₀ < ediam (univ : Set X) := by
        calc ENNReal.ofReal r₀ ≤ ENNReal.ofReal ((ediam (univ : Set X)).toReal / 2) :=
              ENNReal.ofReal_le_ofReal (min_le_right _ _)
          _ < ENNReal.ofReal ((ediam (univ : Set X)).toReal) :=
              (ENNReal.ofReal_lt_ofReal_iff hD_pos).mpr (half_lt_self hD_pos)
          _ = ediam (univ : Set X) := ENNReal.ofReal_toReal htop
      have hpos₀ : 0 < μ (closedBall x r₀) :=
        (ENNReal.mul_pos (ENNReal.coe_ne_zero.mpr h.left_pos.ne')
          (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hr₀_pos)
            ENNReal.ofReal_ne_top).ne').trans_le (h.le_measure_closedBall x hr₀_pos hr₀_diam)
      exact hpos₀.trans_le (measure_mono (closedBall_subset_closedBall (min_le_left _ _)))

/-- An opens-measurable Ahlfors `s`-regular space (`0 ≤ s`) is separable. -/
theorem IsAhlforsRegular.separableSpace [OpensMeasurableSpace X] (μ : Measure X)
    {s : ℝ} (hs : 0 ≤ s) [IsAhlforsRegular s μ] : TopologicalSpace.SeparableSpace X := by
  have : Metric.IsDoubling X := IsAhlforsRegular.isDoubling μ hs
  rcases isEmpty_or_nonempty X with _ | hne
  · infer_instance
  · obtain ⟨x₀⟩ := hne
    have hsep : ∀ n : ℕ, TopologicalSpace.IsSeparable (closedBall x₀ ((n : ℝ) + 1)) := fun n ↦
      (Metric.IsBounded.totallyBounded_of_isDoubling isBounded_closedBall).isSeparable
    have huniv : TopologicalSpace.IsSeparable (univ : Set X) := by
      have heq : (univ : Set X) = ⋃ n : ℕ, closedBall x₀ ((n : ℝ) + 1) := by
        ext y
        simp only [mem_univ, mem_iUnion, mem_closedBall, true_iff]
        obtain ⟨n, hn⟩ := exists_nat_gt (dist y x₀)
        exact ⟨n, by linarith⟩
      rw [heq]
      exact TopologicalSpace.isSeparable_iUnion.mpr hsep
    exact TopologicalSpace.isSeparable_univ_iff.mp huniv

/-- An opens-measurable Ahlfors `s`-regular space (`0 ≤ s`) has second countable topology. -/
theorem IsAhlforsRegular.secondCountableTopology [OpensMeasurableSpace X] (μ : Measure X)
    {s : ℝ} (hs : 0 ≤ s) [IsAhlforsRegular s μ] : SecondCountableTopology X := by
  have : TopologicalSpace.SeparableSpace X := IsAhlforsRegular.separableSpace μ hs
  exact UniformSpace.secondCountable_of_separable X

end BesovAndAhlfors

/-! ### 4. Fractional Sobolev Spaces $W^{r,q}(X, \mu; Y)$ and $W^{r,q}_{\mathrm{loc}}(X, \mu; Y)$ -/

section FractionalSobolev

variable {X Y : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [PseudoMetricSpace Y]

/-- Restricted fractional Sobolev energy `∫⁻_{B × B} (edist (u x) (u z))^q / (edist x z)^(rq+s)`
in `ℝ≥0∞`. -/
noncomputable def sobolevEnergyOn (μ : Measure X) (s r q : ℝ) (B : Set X) (u : X → Y) :
    ℝ≥0∞ :=
  ∫⁻ p in B ×ˢ B, (edist (u p.1) (u p.2)) ^ q / (edist p.1 p.2) ^ (r * q + s) ∂(μ.prod μ)

/-- Definitional unfolding of `sobolevEnergyOn`. -/
theorem sobolevEnergyOn_def (μ : Measure X) (s r q : ℝ) (B : Set X) (u : X → Y) :
    sobolevEnergyOn μ s r q B u =
      ∫⁻ p in B ×ˢ B,
        (edist (u p.1) (u p.2)) ^ q / (edist p.1 p.2) ^ (r * q + s) ∂(μ.prod μ) := by
  rfl

/-- Global fractional Sobolev energy `‖u‖_{W^{r,q}(X, μ; Y)}^q` in `ℝ≥0∞`. -/
noncomputable def sobolevEnergy (μ : Measure X) (s r q : ℝ) (u : X → Y) : ℝ≥0∞ :=
  sobolevEnergyOn μ s r q univ u

/-- Definitional unfolding of `sobolevEnergy`. -/
theorem sobolevEnergy_def (μ : Measure X) (s r q : ℝ) (u : X → Y) :
    sobolevEnergy μ s r q u =
      ∫⁻ p in univ ×ˢ univ,
        (edist (u p.1) (u p.2)) ^ q / (edist p.1 p.2) ^ (r * q + s) ∂(μ.prod μ) := by
  rfl

/-- `sobolevEnergy` as an unrestricted integral over `X × X`. -/
theorem sobolevEnergy_eq_lintegral (μ : Measure X) (s r q : ℝ) (u : X → Y) :
    sobolevEnergy μ s r q u =
      ∫⁻ p : X × X, (edist (u p.1) (u p.2)) ^ q / (edist p.1 p.2) ^ (r * q + s) ∂(μ.prod μ) := by
  rw [sobolevEnergy_def, univ_prod_univ, Measure.restrict_univ]

/-- Membership predicate for `W^{r,q}(X, μ; Y)` on an Ahlfors `s`-regular space. -/
def MemFractionalSobolev [MeasurableSpace Y] (μ : Measure X) (s r q : ℝ)
    (u : X → Y) : Prop :=
  0 < s ∧ 0 < r ∧ r < 1 ∧ 0 < q ∧ IsAhlforsRegular s μ ∧ AEMeasurable u μ ∧
    MemLocalLqProd μ q u ∧ sobolevEnergy μ s r q u < ⊤

/-- Definitional unfolding of `MemFractionalSobolev`. -/
theorem memFractionalSobolev_def [MeasurableSpace Y] (μ : Measure X) (s r q : ℝ) (u : X → Y) :
    MemFractionalSobolev μ s r q u =
      (0 < s ∧ 0 < r ∧ r < 1 ∧ 0 < q ∧ IsAhlforsRegular s μ ∧ AEMeasurable u μ ∧
        MemLocalLqProd μ q u ∧ sobolevEnergy μ s r q u < ⊤) := by
  rfl

/-- Logical characterization of `MemFractionalSobolev`. -/
@[simp, grind =]
theorem memFractionalSobolev_iff [MeasurableSpace Y] {μ : Measure X} {s r q : ℝ} {u : X → Y} :
    MemFractionalSobolev μ s r q u ↔
      0 < s ∧ 0 < r ∧ r < 1 ∧ 0 < q ∧ IsAhlforsRegular s μ ∧ AEMeasurable u μ ∧
        MemLocalLqProd μ q u ∧ sobolevEnergy μ s r q u < ⊤ := by
  rfl

/-- Membership predicate for `W^{r,q}_{loc}(X, μ; Y)` (`u ∈ W^{r,q}(B, μ; Y)` for every ball
`B ⊂ X`). -/
def MemFractionalSobolevLoc [MeasurableSpace Y] (μ : Measure X) (s r q : ℝ)
    (u : X → Y) : Prop :=
  0 < s ∧ 0 < r ∧ r < 1 ∧ 0 < q ∧ IsAhlforsRegular s μ ∧ AEMeasurable u μ ∧
    MemLocalLqProd μ q u ∧ ∀ (x : X) {R : ℝ}, 0 < R → sobolevEnergyOn μ s r q (ball x R) u < ⊤

/-- Definitional unfolding of `MemFractionalSobolevLoc`. -/
theorem memFractionalSobolevLoc_def [MeasurableSpace Y] (μ : Measure X) (s r q : ℝ)
    (u : X → Y) :
    MemFractionalSobolevLoc μ s r q u =
      (0 < s ∧ 0 < r ∧ r < 1 ∧ 0 < q ∧ IsAhlforsRegular s μ ∧ AEMeasurable u μ ∧
        MemLocalLqProd μ q u ∧
        ∀ (x : X) {R : ℝ}, 0 < R → sobolevEnergyOn μ s r q (ball x R) u < ⊤) := by
  rfl

/-- Logical characterization of `MemFractionalSobolevLoc`. -/
@[simp, grind =]
theorem memFractionalSobolevLoc_iff [MeasurableSpace Y] {μ : Measure X} {s r q : ℝ}
    {u : X → Y} :
    MemFractionalSobolevLoc μ s r q u ↔
      0 < s ∧ 0 < r ∧ r < 1 ∧ 0 < q ∧ IsAhlforsRegular s μ ∧ AEMeasurable u μ ∧
        MemLocalLqProd μ q u ∧
        ∀ (x : X) {R : ℝ}, 0 < R → sobolevEnergyOn μ s r q (ball x R) u < ⊤ := by
  rfl

/-- Local fractional Sobolev membership implies finiteness on all closed balls. -/
theorem MemFractionalSobolevLoc.sobolevEnergyOn_closedBall_lt_top [MeasurableSpace Y]
    {μ : Measure X} {s r q : ℝ} {u : X → Y} (hu : MemFractionalSobolevLoc μ s r q u)
    (x : X) {R : ℝ} (hR : 0 < R) :
    sobolevEnergyOn μ s r q (closedBall x R) u < ⊤ := by
  rw [sobolevEnergyOn_def]
  have hsub : closedBall x R ×ˢ closedBall x R ⊆ ball x (R + 1) ×ˢ ball x (R + 1) :=
    prod_mono (closedBall_subset_ball (lt_add_one R)) (closedBall_subset_ball (lt_add_one R))
  exact (lintegral_mono_set hsub).trans_lt (hu.2.2.2.2.2.2.2 x (by linarith))

/-- Every global fractional Sobolev function is locally in `W^{r,q}_{loc}`. -/
theorem MemFractionalSobolev.memFractionalSobolevLoc [MeasurableSpace Y] {μ : Measure X}
    {s r q : ℝ} {u : X → Y} (hu : MemFractionalSobolev μ s r q u) :
    MemFractionalSobolevLoc μ s r q u := by
  refine ⟨hu.1, hu.2.1, hu.2.2.1, hu.2.2.2.1, hu.2.2.2.2.1, hu.2.2.2.2.2.1, hu.2.2.2.2.2.2.1,
    fun x R _ ↦ ?_⟩
  rw [sobolevEnergyOn_def]
  have h := hu.2.2.2.2.2.2.2
  rw [sobolevEnergy_def] at h
  exact (lintegral_mono_set (prod_mono (subset_univ _) (subset_univ _))).trans_lt h

end FractionalSobolev

/-! ### 5. Carathéodory's Construction and Ball Densities -/

section Caratheodory

variable {X : Type*} [EMetricSpace X] [MeasurableSpace X]

/-- The `δ`-approximating Carathéodory outer measure `φ_δ` constructed from Borel sets and a set
function `ζ : Set X → ℝ≥0∞`. -/
noncomputable def caratheodoryApprox (ζ : Set X → ℝ≥0∞) (δ : ℝ≥0∞) : OuterMeasure X :=
  OuterMeasure.boundedBy (fun S : Set X ↦ ⨅ (_ : MeasurableSet S ∧ ediam S ≤ δ), ζ S)

/-- Definitional unfolding of `caratheodoryApprox`. -/
theorem caratheodoryApprox_def (ζ : Set X → ℝ≥0∞) (δ : ℝ≥0∞) :
    caratheodoryApprox ζ δ =
      OuterMeasure.boundedBy (fun S : Set X ↦ ⨅ (_ : MeasurableSet S ∧ ediam S ≤ δ), ζ S) := by
  rfl

/-- Covering-infimum formula for `caratheodoryApprox ζ δ`. -/
theorem caratheodoryApprox_apply (ζ : Set X → ℝ≥0∞) (δ : ℝ≥0∞) (A : Set X) :
    caratheodoryApprox ζ δ A =
      ⨅ (t : ℕ → Set X) (_ : A ⊆ iUnion t),
        ∑' n, ⨆ _ : (t n).Nonempty, ⨅ (_ : MeasurableSet (t n) ∧ ediam (t n) ≤ δ), ζ (t n) := by
  rw [caratheodoryApprox_def, OuterMeasure.boundedBy_apply]

/-- Upper bound on `caratheodoryApprox ζ δ A` from an explicit countable Borel cover of diameter
at most `δ`. -/
theorem caratheodoryApprox_le_tsum {ζ : Set X → ℝ≥0∞} {δ : ℝ≥0∞} {A : Set X}
    {t : ℕ → Set X} (hcov : A ⊆ ⋃ n, t n) (hmeas : ∀ n, (t n).Nonempty → MeasurableSet (t n))
    (hdiam : ∀ n, (t n).Nonempty → ediam (t n) ≤ δ) :
    caratheodoryApprox ζ δ A ≤ ∑' n, ⨆ _ : (t n).Nonempty, ζ (t n) := by
  rw [caratheodoryApprox_apply]
  refine iInf₂_le_of_le t hcov (tsum_le_tsum fun n ↦ ?_)
  by_cases hne : (t n).Nonempty
  · rw [iSup_pos hne, iSup_pos hne, iInf_pos ⟨hmeas n hne, hdiam n hne⟩]
  · simp [hne]

/-- Monotonicity of `caratheodoryApprox ζ δ` in `δ`: smaller scale `σ ≤ δ` yields larger
approximating measure `φ_δ ≤ φ_σ`. -/
theorem caratheodoryApprox_antitone (ζ : Set X → ℝ≥0∞) {σ δ : ℝ≥0∞} (h : σ ≤ δ) :
    caratheodoryApprox ζ δ ≤ caratheodoryApprox ζ σ := by
  intro A
  rw [caratheodoryApprox_apply, caratheodoryApprox_apply]
  refine iInf₂_mono fun t _ ↦ tsum_le_tsum fun n ↦ iSup_mono fun _ ↦ ?_
  exact iInf_mono' fun ⟨hm, hd⟩ ↦ ⟨⟨hm, hd.trans h⟩, le_rfl⟩

/-- `caratheodoryApprox ζ δ` equals `OuterMeasure.mkMetric'.pre` of the Borel-extended
set function `S ↦ ⨅ (_ : MeasurableSet S), ζ S`. -/
theorem caratheodoryApprox_eq_mkMetric_pre (ζ : Set X → ℝ≥0∞) (δ : ℝ≥0∞) :
    caratheodoryApprox ζ δ =
      OuterMeasure.mkMetric'.pre (fun S : Set X ↦ ⨅ (_ : MeasurableSet S), ζ S) δ := by
  rw [caratheodoryApprox_def, OuterMeasure.mkMetric'.pre]
  congr 1 with S
  simp only [extend]
  apply le_antisymm
  · exact le_iInf fun hd ↦ le_iInf fun hm ↦ iInf_le _ ⟨hm, hd⟩
  · exact le_iInf fun ⟨hm, hd⟩ ↦ (iInf_le_of_le hd (iInf_le _ hm))

/-- The limiting Carathéodory outer measure `⨆ δ > 0, caratheodoryApprox ζ δ`. -/
noncomputable def caratheodoryOuter (ζ : Set X → ℝ≥0∞) : OuterMeasure X :=
  ⨆ (δ : ℝ≥0∞) (_ : 0 < δ), caratheodoryApprox ζ δ

/-- Definitional unfolding of `caratheodoryOuter`. -/
theorem caratheodoryOuter_def (ζ : Set X → ℝ≥0∞) :
    caratheodoryOuter ζ = ⨆ (δ : ℝ≥0∞) (_ : 0 < δ), caratheodoryApprox ζ δ := by
  rfl

/-- `caratheodoryOuter ζ` coincides with `OuterMeasure.mkMetric'` of
`S ↦ ⨅ (_ : MeasurableSet S), ζ S`. -/
theorem caratheodoryOuter_eq_mkMetric' (ζ : Set X → ℝ≥0∞) :
    caratheodoryOuter ζ =
      OuterMeasure.mkMetric' (fun S : Set X ↦ ⨅ (_ : MeasurableSet S), ζ S) := by
  simp_rw [caratheodoryOuter_def, caratheodoryApprox_eq_mkMetric_pre]
  rfl

/-- `caratheodoryApprox ζ δ` is always trimmed because covers consist of measurable sets. -/
theorem trim_caratheodoryApprox (ζ : Set X → ℝ≥0∞) (δ : ℝ≥0∞) :
    (caratheodoryApprox ζ δ).trim = caratheodoryApprox ζ δ := by
  classical
  refine le_antisymm (fun A ↦ ?_) (OuterMeasure.le_trim _)
  rw [OuterMeasure.trim_eq_iInf]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε hA ↦ ?_
  rw [caratheodoryApprox_apply] at hA
  have hlt : (⨅ (t : ℕ → Set X) (_ : A ⊆ iUnion t),
      ∑' n, ⨆ _ : (t n).Nonempty,
        ⨅ (_ : MeasurableSet (t n) ∧ ediam (t n) ≤ δ), ζ (t n)) <
      caratheodoryApprox ζ δ A + ε := by
    rw [← caratheodoryApprox_apply]
    exact ENNReal.lt_add_right hA.ne (ENNReal.coe_ne_zero.mpr hε.ne')
  obtain ⟨t, ht⟩ := iInf_lt_iff.mp hlt
  obtain ⟨hcov, hsum⟩ := iInf_lt_iff.mp ht
  by_cases hgood : ∀ n, (t n).Nonempty → MeasurableSet (t n) ∧ ediam (t n) ≤ δ
  · let B : Set X := ⋃ n, if (t n).Nonempty then t n else ∅
    have hB_meas : MeasurableSet B := MeasurableSet.iUnion fun n ↦ by
      by_cases hne : (t n).Nonempty
      · simp only [hne, ↓reduceIte]; exact (hgood n hne).1
      · simp only [hne, ↓reduceIte]; exact MeasurableSet.empty
    have hAB : A ⊆ B := fun x hx ↦ by
      obtain ⟨n, hn⟩ := mem_iUnion.mp (hcov hx)
      refine mem_iUnion.mpr ⟨n, ?_⟩
      simp only [show (t n).Nonempty from ⟨x, hn⟩, ↓reduceIte]
      exact hn
    have hB_le : caratheodoryApprox ζ δ B ≤ ∑' n, ⨆ _ : (t n).Nonempty,
        ⨅ (_ : MeasurableSet (t n) ∧ ediam (t n) ≤ δ), ζ (t n) := by
      rw [caratheodoryApprox_apply]
      refine iInf₂_le_of_le (fun n ↦ if (t n).Nonempty then t n else ∅) subset_rfl
        (tsum_le_tsum fun n ↦ ?_)
      by_cases hne : (t n).Nonempty
      · simp only [hne, ↓reduceIte, le_rfl]
      · simp [hne]
    exact (iInf₂_le_of_le B hAB (iInf_le_of_le hB_meas hB_le)).trans hsum.le
  · push Not at hgood
    obtain ⟨n₀, hne₀, hbad⟩ := hgood
    have hinf_top : (⨅ (_ : MeasurableSet (t n₀) ∧ ediam (t n₀) ≤ δ), ζ (t n₀)) = ⊤ :=
      iInf_eq_top.mpr fun h ↦ absurd h.2 (not_le_of_gt (hbad h.1))
    have hsum_top : (∑' n, ⨆ _ : (t n).Nonempty,
        ⨅ (_ : MeasurableSet (t n) ∧ ediam (t n) ≤ δ), ζ (t n)) = ⊤ := by
      refine tsum_eq_top_of_eq_top ⟨n₀, ?_⟩
      rw [iSup_pos hne₀, hinf_top]
    rw [hsum_top] at hsum
    exact (not_top_lt hsum).elim

/-- `caratheodoryOuter ζ` is trimmed. -/
theorem trim_caratheodoryOuter (ζ : Set X → ℝ≥0∞) :
    (caratheodoryOuter ζ).trim = caratheodoryOuter ζ := by
  rw [caratheodoryOuter_eq_mkMetric', OuterMeasure.mkMetric'.eq_iSup_nat, OuterMeasure.trim_iSup]
  congr 1 with n : 1
  rw [← caratheodoryApprox_eq_mkMetric_pre]
  exact trim_caratheodoryApprox ζ n⁻¹

/-- The Borel regular measure `ψ` resulting from Carathéodory's construction applied to `ζ`. -/
noncomputable def caratheodoryMeasure [BorelSpace X] (ζ : Set X → ℝ≥0∞) : Measure X :=
  Measure.mkMetric' (fun S : Set X ↦ ⨅ (_ : MeasurableSet S), ζ S)

/-- Definitional unfolding of `caratheodoryMeasure`. -/
theorem caratheodoryMeasure_def [BorelSpace X] (ζ : Set X → ℝ≥0∞) :
    caratheodoryMeasure ζ = Measure.mkMetric' (fun S : Set X ↦ ⨅ (_ : MeasurableSet S), ζ S) := by
  rfl

/-- `caratheodoryMeasure ζ` agrees on EVERY set `A` (measurable or not) with
`⨆ δ > 0, caratheodoryApprox ζ δ A` (the Borel-regularity / trim property). -/
theorem caratheodoryMeasure_apply [BorelSpace X] (ζ : Set X → ℝ≥0∞) (A : Set X) :
    caratheodoryMeasure ζ A = ⨆ (δ : ℝ≥0∞) (_ : 0 < δ), caratheodoryApprox ζ δ A := by
  have h1 : (caratheodoryMeasure ζ).toOuterMeasure = caratheodoryOuter ζ := by
    rw [caratheodoryMeasure_def, Measure.mkMetric'_toOuterMeasure, ← caratheodoryOuter_eq_mkMetric',
      trim_caratheodoryOuter]
  change (caratheodoryMeasure ζ).toOuterMeasure A = _
  rw [h1, caratheodoryOuter_def, OuterMeasure.iSup_apply]
  congr 1 with δ
  rw [OuterMeasure.iSup_apply]

/-- `caratheodoryApprox ζ δ A` is bounded above by `caratheodoryMeasure ζ A` for all `δ > 0`. -/
theorem caratheodoryApprox_le_caratheodoryMeasure [BorelSpace X] (ζ : Set X → ℝ≥0∞)
    {δ : ℝ≥0∞} (hδ : 0 < δ) (A : Set X) :
    caratheodoryApprox ζ δ A ≤ caratheodoryMeasure ζ A := by
  rw [caratheodoryMeasure_apply]
  exact le_iSup₂ (f := fun (δ : ℝ≥0∞) (_ : 0 < δ) ↦ caratheodoryApprox ζ δ A) δ hδ

/-- Limit formula: `caratheodoryApprox ζ δ A → caratheodoryMeasure ζ A` as `δ → 0⁺`. -/
theorem tendsto_caratheodoryApprox_caratheodoryMeasure [BorelSpace X] (ζ : Set X → ℝ≥0∞)
    (A : Set X) :
    Tendsto (fun δ : ℝ≥0∞ ↦ caratheodoryApprox ζ δ A) (𝓝[>] 0) (𝓝 (caratheodoryMeasure ζ A)) := by
  have h_eq : caratheodoryMeasure ζ A =
      OuterMeasure.mkMetric' (fun S : Set X ↦ ⨅ (_ : MeasurableSet S), ζ S) A := by
    change (caratheodoryMeasure ζ).toOuterMeasure A = _
    rw [caratheodoryMeasure_def, Measure.mkMetric'_toOuterMeasure, ← caratheodoryOuter_eq_mkMetric',
      trim_caratheodoryOuter, caratheodoryOuter_eq_mkMetric']
  rw [h_eq]
  simp_rw [caratheodoryApprox_eq_mkMetric_pre]
  exact OuterMeasure.mkMetric'.tendsto_pre _ A

end Caratheodory

section Density

variable {X : Type*} [PseudoMetricSpace X]

/-- Admissibility conditions on a set function `ζ : Set X → ℝ≥0∞` for Carathéodory density
estimates: positive finite values on small closed balls (`0 < R < I`) and `5`-ball doubling
(`ζ(B_{5R}(x)) ≤ λ * ζ(B_R(x))` for `0 < R < γ`). -/
def IsCaratheodoryAdmissible (ζ : Set X → ℝ≥0∞)
    (I : ℝ≥0∞) (lam : ℝ≥0) (γ : ℝ≥0∞) : Prop :=
  0 < I ∧ 0 < lam ∧ 0 < γ ∧
    (∀ (x : X) {R : ℝ}, 0 < R → ENNReal.ofReal R < I →
      0 < ζ (closedBall x R) ∧ ζ (closedBall x R) < ⊤) ∧
    (∀ (x : X) {R : ℝ}, 0 < R → ENNReal.ofReal R < γ →
      ζ (closedBall x (5 * R)) ≤ (lam : ℝ≥0∞) * ζ (closedBall x R))

/-- Definitional unfolding of `IsCaratheodoryAdmissible`. -/
theorem isCaratheodoryAdmissible_def (ζ : Set X → ℝ≥0∞)
    (I : ℝ≥0∞) (lam : ℝ≥0) (γ : ℝ≥0∞) :
    IsCaratheodoryAdmissible ζ I lam γ =
      (0 < I ∧ 0 < lam ∧ 0 < γ ∧
        (∀ (x : X) {R : ℝ}, 0 < R → ENNReal.ofReal R < I →
          0 < ζ (closedBall x R) ∧ ζ (closedBall x R) < ⊤) ∧
        (∀ (x : X) {R : ℝ}, 0 < R → ENNReal.ofReal R < γ →
          ζ (closedBall x (5 * R)) ≤ (lam : ℝ≥0∞) * ζ (closedBall x R))) := by
  rfl

/-- Logical characterization of `IsCaratheodoryAdmissible`. -/
@[simp, grind =]
theorem isCaratheodoryAdmissible_iff {ζ : Set X → ℝ≥0∞}
    {I : ℝ≥0∞} {lam : ℝ≥0} {γ : ℝ≥0∞} :
    IsCaratheodoryAdmissible ζ I lam γ ↔
      0 < I ∧ 0 < lam ∧ 0 < γ ∧
        (∀ (x : X) {R : ℝ}, 0 < R → ENNReal.ofReal R < I →
          0 < ζ (closedBall x R) ∧ ζ (closedBall x R) < ⊤) ∧
        (∀ (x : X) {R : ℝ}, 0 < R → ENNReal.ofReal R < γ →
          ζ (closedBall x (5 * R)) ≤ (lam : ℝ≥0∞) * ζ (closedBall x R)) := by
  rfl

section DimDensity

variable [MeasurableSpace X]

/-- `s`-dimensional upper density `Θ*_s(μ, x) := limsup_{ρ → 0⁺} μ(closedBall x ρ) / ρ^s`,
matching `MeasureTheory.upperBallDensity` (`MetricDensity.lean`). -/
noncomputable def upperDimDensity (μ : Measure X) (s : ℝ) (x : X) : ℝ≥0∞ :=
  limsup (fun ρ : ℝ ↦ μ (closedBall x ρ) / ENNReal.ofReal ρ ^ s) (𝓝[>] 0)

/-- Definitional unfolding of `upperDimDensity`. -/
theorem upperDimDensity_def (μ : Measure X) (s : ℝ) (x : X) :
    upperDimDensity μ s x =
      limsup (fun ρ : ℝ ↦ μ (closedBall x ρ) / ENNReal.ofReal ρ ^ s) (𝓝[>] 0) := by
  rfl

/-- `s`-dimensional lower density `Θ_{*s}(μ, x) := liminf_{ρ → 0⁺} μ(closedBall x ρ) / ρ^s`,
matching `MeasureTheory.lowerBallDensity` (`MetricDensity.lean`). -/
noncomputable def lowerDimDensity (μ : Measure X) (s : ℝ) (x : X) : ℝ≥0∞ :=
  liminf (fun ρ : ℝ ↦ μ (closedBall x ρ) / ENNReal.ofReal ρ ^ s) (𝓝[>] 0)

/-- Definitional unfolding of `lowerDimDensity`. -/
theorem lowerDimDensity_def (μ : Measure X) (s : ℝ) (x : X) :
    lowerDimDensity μ s x =
      liminf (fun ρ : ℝ ↦ μ (closedBall x ρ) / ENNReal.ofReal ρ ^ s) (𝓝[>] 0) := by
  rfl

/-- `upperDimDensity` coincides with `MeasureTheory.upperBallDensity` from
`PaperLib.MeasureTheory.Geometric.MetricDensity`. -/
theorem upperDimDensity_eq_upperBallDensity (μ : Measure X) (s : ℝ) (x : X) :
    upperDimDensity μ s x = upperBallDensity μ s x :=
  (upperBallDensity_eq_closedBall μ s x).symm

/-- `lowerDimDensity` coincides with `MeasureTheory.lowerBallDensity` from
`PaperLib.MeasureTheory.Geometric.MetricDensity`. -/
theorem lowerDimDensity_eq_lowerBallDensity (μ : Measure X) (s : ℝ) (x : X) :
    lowerDimDensity μ s x = lowerBallDensity μ s x :=
  (lowerBallDensity_eq_closedBall μ s x).symm

end DimDensity

end Density

end Papers.arxiv_2603_12954
