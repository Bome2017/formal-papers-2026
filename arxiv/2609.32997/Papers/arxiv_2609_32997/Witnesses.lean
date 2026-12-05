/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lateef O. Jolaoso, Professer V. Ndlovu, Maggie Aphane, "A Riemannian Inertial Adaptive Gradient
Method with Momentum Restart", arXiv:2609.32997, https://arxiv.org/abs/2609.32997. Original paper
copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2609_32997/README.md. -/

public import PaperLib.Optimization.RiemannianGradient.Smoothness
public import Papers.arxiv_2609_32997.Algorithm
public import Papers.arxiv_2609_32997.Convergence
public import TauCeti.Geometry.Manifold.Riemannian.Distance
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
public import TauCeti.Geometry.Sphere.Connected

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Completeness
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic

/-!
# Joint Intended-Domain Witnesses for RIAG-R

This module verifies that every theorem hypothesis bundle in `Papers.arxiv_2609_32997.Convergence`
is jointly consistent and inhabited on non-degenerate manifolds and objectives from the paper:

1. **Curved `S²` Rayleigh-quotient witness** (Section 4.1, `\label{subsec:sphere}`):
   On the round unit sphere `Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1` equipped with its
   intrinsic Riemannian metric `TauCeti.MetricSpace.ofRiemannianMetric (𝓡 2) _`, symmetric
   Rayleigh quotients `q ↦ ⟪q, A q⟫` (`A` nonzero self-adjoint) jointly satisfy Lemma 3.2,
   Lemma 3.4 (stability criterion + positive step-size infimum), Theorem 3.5 (`O(ε⁻²)`
   complexity), and Theorem 3.6 (existence and criticality of cluster points), instantiated at
   `A = diag(1, 2, 3)` with distinct initial iterates `x₀ ≠ x₁`.
2. **Flat `ℝ²` Polyak–Łojasiewicz quadratic witnesses** (Proposition 3.7, `\label{cor:linear-rate}`,
   and Remarks 3.3 and 3.8): on `EuclideanSpace ℝ (Fin 2)`, `f x = (1 / 2) * ‖x‖ ^ 2` with
   `L = 1`, `m = 1`, `fStar = 0` jointly satisfies Lemma 3.2, Lemma 3.4, Theorem 3.5, Theorem 3.6,
   and Proposition 3.7 for both positive momentum `μ = 1 / 2` and zero momentum `μ = 0`.

## Main declarations

* `Papers.arxiv_2609_32997.completeSpace_sphere_of_riemannianMetric`
* `Papers.arxiv_2609_32997.s2_rayleigh_joint_satisfiability`
* `Papers.arxiv_2609_32997.s2_diag_rayleigh_witness`
* `Papers.arxiv_2609_32997.fin2_quadratic_pl_joint_satisfiability`
* `Papers.arxiv_2609_32997.fin2_quadratic_pl_zero_momentum_witness`

## Source correspondence

Anchored to `RIAG-R_Main_paper.tex` (`arXiv:2609.32997`):
* `\label{subsec:sphere}` (`eq:sphere-problem`): `s2_rayleigh_joint_satisfiability`,
  `s2_diag_rayleigh_witness`.
* `\label{cor:linear-rate}` and Remarks 3.3 / 3.8: `fin2_quadratic_pl_joint_satisfiability`,
  `fin2_quadratic_pl_zero_momentum_witness`.
-/

@[expose] public section

open Bundle Filter Finset Manifold Metric Optimization Set TauCeti TauCeti.Manifold Topology
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2609_32997

section SphereWitness

/-- The unit 2-sphere `S²` equipped with its intrinsic Riemannian metric is complete by
compactness. -/
theorem completeSpace_sphere_of_riemannianMetric :
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
    have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      TauCeti.connectedSpace_sphere 2
    let ms := TauCeti.MetricSpace.ofRiemannianMetric (𝓡 2)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    @CompleteSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ms.toUniformSpace := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    TauCeti.connectedSpace_sphere 2
  let ms := TauCeti.MetricSpace.ofRiemannianMetric (𝓡 2)
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
  exact (@completeSpace_iff_isComplete_univ _ ms.toUniformSpace).mpr
    (@IsCompact.isComplete _ ms.toUniformSpace (s := Set.univ) isCompact_univ)

/-- **Joint satisfiability on curved `S²`**:
For every nonzero symmetric linear operator `A` on `ℝ³` and any initial points `x₀, x₁ ∈ S²`, the
Rayleigh quotient `f q = ⟪q, A q⟫` (`L = 4 * ‖A‖ > 0`, lower bound `fStar = -‖A‖`) with parameters
`μ = 1 / 2`, `ε = 1`, `η = 1 / (2 * lyapSmoothConst L (1 / 2))` jointly satisfies the descent,
summability, complexity, and cluster-point hypotheses, and its deterministic RIAG-R trajectory
admits a critical cluster point `xStar` with `mgradient (𝓡 2) f xStar = 0`. -/
theorem s2_rayleigh_joint_satisfiability
    (A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (hA : A.toLinearMap.IsSymmetric) (hAne : A ≠ 0)
    (x₀ x₁ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
    have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      TauCeti.connectedSpace_sphere 2
    let ms := TauCeti.MetricSpace.ofRiemannianMetric (𝓡 2)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    let hcomp := completeSpace_sphere_of_riemannianMetric
    let f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ :=
      fun q ↦ inner ℝ (q : EuclideanSpace ℝ (Fin 3)) (A (q : EuclideanSpace ℝ (Fin 3)))
    let L : ℝ := 4 * ‖A‖
    let fStar : ℝ := -‖A‖
    let μ : ℝ := 1 / 2
    let ε : ℝ := 1
    let η : ℝ := 1 / (2 * lyapSmoothConst L μ)
    let x := @riagRSeq (EuclideanSpace ℝ (Fin 2)) _ _ _ (EuclideanSpace ℝ (Fin 2)) _ (𝓡 2) _
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ms _ _ _ _ inferInstance hcomp
      f η μ ε x₀ x₁
    let w := @riagRSeqW (EuclideanSpace ℝ (Fin 2)) _ _ _ (EuclideanSpace ℝ (Fin 2)) _ (𝓡 2) _
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ms _ _ _ _ inferInstance hcomp
      f η μ ε x₀ x₁
    let alpha := @riagRSeqAlpha (EuclideanSpace ℝ (Fin 2)) _ _ _ (EuclideanSpace ℝ (Fin 2)) _
      (𝓡 2) _ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ms _ _ _ _ inferInstance hcomp
      f η μ ε x₀ x₁
    0 < L ∧ 0 < η ∧ 0 < ε ∧ 0 < μ ∧ μ < 1 ∧
      (∀ z, fStar ≤ f z) ∧
      @HasRiemannianLipschitzGrad (EuclideanSpace ℝ (Fin 2)) _ _ _ (EuclideanSpace ℝ (Fin 2)) _
        (𝓡 2) _ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ms _ _ _ _ f L ∧
      η / ε ≤ 1 / (2 * lyapSmoothConst L μ) ∧
      (∀ n : ℕ, 1 ≤ n → alpha n ≤ η / ε) ∧ L * (η / ε) < 1 ∧
      0 < sInf (Set.range fun k : ℕ ↦ alpha (k + 1)) ∧
      Tendsto (fun n : ℕ ↦ ‖mgradient (𝓡 2) f (w n)‖) atTop (𝓝 0) ∧
      @Bornology.IsBounded _ ms.toPseudoMetricSpace.toBornology (Set.range x) ∧
      (∃ xStar : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        MapClusterPt xStar atTop x ∧ mgradient (𝓡 2) f xStar = 0) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    TauCeti.connectedSpace_sphere 2
  let ms := TauCeti.MetricSpace.ofRiemannianMetric (𝓡 2)
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
  have hcomp : @CompleteSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ms.toUniformSpace :=
    completeSpace_sphere_of_riemannianMetric
  let f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ :=
    fun q ↦ inner ℝ (q : EuclideanSpace ℝ (Fin 3)) (A (q : EuclideanSpace ℝ (Fin 3)))
  let L : ℝ := 4 * ‖A‖
  let fStar : ℝ := -‖A‖
  let μ : ℝ := 1 / 2
  let ε : ℝ := 1
  let η : ℝ := 1 / (2 * lyapSmoothConst L μ)
  have hAnorm : 0 < ‖A‖ := norm_pos_iff.mpr hAne
  have hL_pos : 0 < L := by dsimp only [L]; positivity
  have hμ0 : (0 : ℝ) ≤ μ := by norm_num [μ]
  have hμ_pos : (0 : ℝ) < μ := by norm_num [μ]
  have hμ1 : μ < 1 := by norm_num [μ]
  have hε_pos : (0 : ℝ) < ε := by norm_num [ε]
  have hκ_pos : 0 < kappaMu L μ := by
    have hden : 0 < 1 - μ ^ 2 := by norm_num [μ]
    rw [kappaMu_def, betaConst_def]
    positivity
  have hL'_pos : 0 < lyapSmoothConst L μ := by
    rw [lyapSmoothConst_def]
    linarith
  have hη_pos : 0 < η := by dsimp only [η]; positivity
  have hstab : η / ε ≤ 1 / (2 * lyapSmoothConst L μ) := by simp [η, ε]
  have hlow : ∀ z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, fStar ≤ f z := by
    intro z
    have hnormz : ‖(z : EuclideanSpace ℝ (Fin 3))‖ = 1 := norm_eq_of_mem_sphere z
    have h1 : |f z| ≤ ‖A‖ := by
      calc |inner ℝ (z : EuclideanSpace ℝ (Fin 3)) (A (z : EuclideanSpace ℝ (Fin 3)))|
          ≤ ‖(z : EuclideanSpace ℝ (Fin 3))‖ * ‖A (z : EuclideanSpace ℝ (Fin 3))‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ ‖(z : EuclideanSpace ℝ (Fin 3))‖ * (‖A‖ * ‖(z : EuclideanSpace ℝ (Fin 3))‖) :=
            mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg _)
        _ = ‖A‖ := by rw [hnormz]; ring
    linarith [neg_le_abs (f z)]
  have hlip :
      @HasRiemannianLipschitzGrad (EuclideanSpace ℝ (Fin 2)) _ _ _ (EuclideanSpace ℝ (Fin 2)) _
        (𝓡 2) _ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ms _ _ _ _ f L :=
    hasRiemannianLipschitzGrad_rayleigh_sphere (n := 2) A hA
  let x := @riagRSeq (EuclideanSpace ℝ (Fin 2)) _ _ _ (EuclideanSpace ℝ (Fin 2)) _ (𝓡 2) _
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ms _ _ _ _ inferInstance hcomp
    f η μ ε x₀ x₁
  let w := @riagRSeqW (EuclideanSpace ℝ (Fin 2)) _ _ _ (EuclideanSpace ℝ (Fin 2)) _ (𝓡 2) _
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ms _ _ _ _ inferInstance hcomp
    f η μ ε x₀ x₁
  let d := @riagRSeqD (EuclideanSpace ℝ (Fin 2)) _ _ _ (EuclideanSpace ℝ (Fin 2)) _ (𝓡 2) _
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ms _ _ _ _ inferInstance hcomp
    f η μ ε x₀ x₁
  let muBar := @riagRSeqMuBar (EuclideanSpace ℝ (Fin 2)) _ _ _ (EuclideanSpace ℝ (Fin 2)) _ (𝓡 2) _
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ms _ _ _ _ inferInstance hcomp
    f η μ ε x₀ x₁
  let muTilde := @riagRSeqMuTilde (EuclideanSpace ℝ (Fin 2)) _ _ _ (EuclideanSpace ℝ (Fin 2)) _
    (𝓡 2) _ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ms _ _ _ _ inferInstance hcomp
    f η μ ε x₀ x₁
  let G := @riagRSeqG (EuclideanSpace ℝ (Fin 2)) _ _ _ (EuclideanSpace ℝ (Fin 2)) _ (𝓡 2) _
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ms _ _ _ _ inferInstance hcomp
    f η μ ε x₀ x₁
  let alpha := @riagRSeqAlpha (EuclideanSpace ℝ (Fin 2)) _ _ _ (EuclideanSpace ℝ (Fin 2)) _
    (𝓡 2) _ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ms _ _ _ _ inferInstance hcomp
    f η μ ε x₀ x₁
  have hseq :
      @IsRIAGRSeq (EuclideanSpace ℝ (Fin 2)) _ _ _ (EuclideanSpace ℝ (Fin 2)) _ (𝓡 2)
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ms _ _ _ _
        f η μ ε x w d muBar muTilde G alpha :=
    @riagRSeq_isRIAGRSeq (EuclideanSpace ℝ (Fin 2)) _ _ _ (EuclideanSpace ℝ (Fin 2)) _ (𝓡 2) _
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ms _ _ _ _ inferInstance hcomp
      f η μ ε x₀ x₁
  have hα_bar : ∀ n : ℕ, 1 ≤ n → alpha n ≤ η / ε := fun _ hn ↦
    @IsRIAGRSeq.alpha_le (EuclideanSpace ℝ (Fin 2)) _ _ _ (EuclideanSpace ℝ (Fin 2)) _ (𝓡 2)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ms _ _ _ _
      f η μ ε x w d muBar muTilde G alpha hseq hη_pos hε_pos _ hn
  have hLα_lt : L * (η / ε) < 1 := by
    have hLlt : L < 2 * lyapSmoothConst L μ := by
      rw [lyapSmoothConst_def]
      linarith
    have hdiv : L / (2 * lyapSmoothConst L μ) < 1 := (div_lt_one (by positivity)).mpr hLlt
    simpa only [η, ε, div_one, mul_one_div] using hdiv
  have hα_inf : 0 < sInf (Set.range fun k : ℕ ↦ alpha (k + 1)) :=
    @riagR_pos_inf_alpha_of_stability (EuclideanSpace ℝ (Fin 2)) _ _ _
      (EuclideanSpace ℝ (Fin 2)) _ (𝓡 2) _
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ms _ _ _ _ inferInstance hcomp
      f L fStar η μ ε x w d muBar muTilde G alpha
      hlip hlow hη_pos hε_pos hμ0 hμ1 hstab hseq
  have htend_w : Tendsto (fun n : ℕ ↦ ‖mgradient (𝓡 2) f (w n)‖) atTop (𝓝 0) :=
    @riagR_tendsto_grad_zero_of_pos_inf (EuclideanSpace ℝ (Fin 2)) _ _ _
      (EuclideanSpace ℝ (Fin 2)) _ (𝓡 2) _
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ms _ _ _ _ inferInstance
      f η μ ε x w d muBar muTilde G alpha hη_pos hε_pos hμ0 hμ1 hseq hα_inf
  have hbdd : @Bornology.IsBounded _ ms.toPseudoMetricSpace.toBornology (Set.range x) :=
    (@IsCompact.isBounded _ ms.toPseudoMetricSpace (Set.univ : Set _) isCompact_univ).subset
      (Set.subset_univ _)
  have hclust :=
    @riagR_cluster_points_critical (EuclideanSpace ℝ (Fin 2)) _ _ _
      (EuclideanSpace ℝ (Fin 2)) _ (𝓡 2) _
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ms _ _ _ _ inferInstance hcomp
      f L η μ ε x w d muBar muTilde G alpha
      hlip hη_pos hε_pos hμ0 hμ1 hseq hα_inf hbdd
  obtain ⟨xStar, hxStar⟩ := hclust.1
  refine ⟨hL_pos, hη_pos, hε_pos, hμ_pos, hμ1, hlow, hlip, hstab, hα_bar, hLα_lt, hα_inf,
    htend_w, hbdd, xStar, hxStar, hclust.2 xStar hxStar⟩

/-- Concrete non-degenerate `S²` witness using `A = diag(1, 2, 3)` and distinct initial points
`x₀ = e₀ ≠ e₁ = x₁`, verifying `x₀ ≠ x₁`, `f x₀ < f x₁`, `0 < ‖A‖`, and existence of a critical
cluster point `xStar` (`mgradient (𝓡 2) f xStar = 0`) of the RIAG-R trajectory. -/
theorem s2_diag_rayleigh_witness :
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
    have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      TauCeti.connectedSpace_sphere 2
    let ms := TauCeti.MetricSpace.ofRiemannianMetric (𝓡 2)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    let hcomp := completeSpace_sphere_of_riemannianMetric
    let e0 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    let e1 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
    let e2 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
    let A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      (innerSL ℝ e0).smulRight e0 + (2 : ℝ) • (innerSL ℝ e1).smulRight e1 +
        (3 : ℝ) • (innerSL ℝ e2).smulRight e2
    let x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
      ⟨e0, by simp [e0, (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)).1 0]⟩
    let x₁ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
      ⟨e1, by simp [e1, (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)).1 1]⟩
    let f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ :=
      fun q ↦ inner ℝ (q : EuclideanSpace ℝ (Fin 3)) (A (q : EuclideanSpace ℝ (Fin 3)))
    let η : ℝ := 1 / (2 * lyapSmoothConst (4 * ‖A‖) (1 / 2))
    let x := @riagRSeq (EuclideanSpace ℝ (Fin 2)) _ _ _ (EuclideanSpace ℝ (Fin 2)) _ (𝓡 2) _
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ms _ _ _ _ inferInstance hcomp
      f η (1 / 2) 1 x₀ x₁
    x₀ ≠ x₁ ∧ f x₀ < f x₁ ∧ 0 < ‖A‖ ∧
      ∃ xStar : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        MapClusterPt xStar atTop x ∧ mgradient (𝓡 2) f xStar = 0 := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    TauCeti.connectedSpace_sphere 2
  let e0 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  let e2 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
  let A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (innerSL ℝ e0).smulRight e0 + (2 : ℝ) • (innerSL ℝ e1).smulRight e1 +
      (3 : ℝ) • (innerSL ℝ e2).smulRight e2
  have hon := EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)
  have hrank1_sym : ∀ u : EuclideanSpace ℝ (Fin 3),
      ((innerSL ℝ u).smulRight u).toLinearMap.IsSymmetric := fun u u1 u2 ↦ by
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply, inner_smul_left, inner_smul_right, conj_trivial]
    rw [real_inner_comm u u1, real_inner_comm u2 u]
    ring
  have hA_sym : A.toLinearMap.IsSymmetric := by
    simp only [A, ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul]
    exact ((hrank1_sym e0).add ((hrank1_sym e1).smul rfl)).add ((hrank1_sym e2).smul rfl)
  have he0_inner : ∀ (i j : Fin 3),
      inner ℝ (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) =
        if i = j then (1 : ℝ) else 0 := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simp [hon.1 i]
    · simpa only [hij, ↓reduceIte] using hon.2 hij
  have hAe0 : A e0 = e0 := by
    simp [A, e0, e1, e2, he0_inner]
  have hAe1 : A e1 = (2 : ℝ) • e1 := by
    simp [A, e0, e1, e2, he0_inner]
  have hAne : A ≠ 0 := by
    intro h0
    have hz : A e0 = 0 := by simp [h0]
    rw [hAe0] at hz
    have hn : ‖e0‖ = 1 := hon.1 0
    rw [hz, norm_zero] at hn
    norm_num at hn
  let x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨e0, by simp [e0, hon.1 0]⟩
  let x₁ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨e1, by simp [e1, hon.1 1]⟩
  have hne : x₀ ≠ x₁ := by
    intro heq
    have hval : e0 = e1 := congrArg Subtype.val heq
    have h0 : inner ℝ e0 e1 = 0 := he0_inner 0 1
    rw [hval, real_inner_self_eq_norm_sq, hon.1 1] at h0
    norm_num at h0
  have hf_lt :
      inner ℝ (x₀ : EuclideanSpace ℝ (Fin 3)) (A (x₀ : EuclideanSpace ℝ (Fin 3))) <
        inner ℝ (x₁ : EuclideanSpace ℝ (Fin 3)) (A (x₁ : EuclideanSpace ℝ (Fin 3))) := by
    change inner ℝ e0 (A e0) < inner ℝ e1 (A e1)
    rw [hAe0, hAe1, real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      hon.1 0, hon.1 1]
    norm_num
  have hjoint := s2_rayleigh_joint_satisfiability A hA_sym hAne x₀ x₁
  refine ⟨hne, hf_lt, ?_, hjoint.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  linarith [hjoint.1]

end SphereWitness

section EuclideanPLWitness

/-- **Joint satisfiability on `ℝ²` with positive momentum (`μ = 1 / 2`)**:
The quadratic `f x = (1 / 2) * ‖x‖ ^ 2` (`L = 1`, `m = 1`, `fStar = 0`) with `η = 1 / 8`,
`μ = 1 / 2`, `ε = 1` jointly satisfies the descent, summability, complexity, cluster-point, and
Riemannian Polyak–Łojasiewicz linear-rate hypotheses for the initial pair `x₀ = e₀ ≠ e₁ = x₁`. -/
theorem fin2_quadratic_pl_joint_satisfiability :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    let x₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let x₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    let η : ℝ := 1 / 8
    let μ : ℝ := 1 / 2
    let ε : ℝ := 1
    let x := riagRSeq 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) f η μ ε x₀ x₁
    let alpha := riagRSeqAlpha 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) f η μ ε x₀ x₁
    let alphaEff : ℝ :=
      sInf (Set.range fun k : ℕ ↦ alpha (k + 1) * (1 - 1 * alpha (k + 1) / 2))
    let D : ℝ := ∑' k : ℕ, dist (x (k + 1)) (x k) ^ 2
    x₀ ≠ x₁ ∧
      HasRiemannianLipschitzGrad 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) f 1 ∧
      HasRiemannianPL 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) f 0 1 ∧
      η / ε ≤ 1 / (2 * lyapSmoothConst 1 μ) ∧
      0 < alphaEff ∧ alphaEff * 1 < 1 ∧
      Summable (fun k : ℕ ↦ dist (x (k + 1)) (x k) ^ 2) ∧
      (∀ n : ℕ, 1 ≤ n →
        f (x n) - 0 ≤ (1 - alphaEff * 1) ^ (n - 1) * (f (x 1) - 0) +
          1 * μ ^ 2 * (alphaEff * 1 + 1 / 2) * D) ∧
      (∃ xStar : EuclideanSpace ℝ (Fin 2),
        MapClusterPt xStar atTop x ∧ mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) f xStar = 0) := by
  intro f x₀ x₁ η μ ε x alpha alphaEff D
  have hon := EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)
  have hne : x₀ ≠ x₁ := by
    intro heq
    have h0 : inner ℝ x₀ x₁ = 0 := hon.2 (by decide : (0 : Fin 2) ≠ 1)
    rw [heq, real_inner_self_eq_norm_sq, hon.1 1] at h0
    norm_num at h0
  have hlip : HasRiemannianLipschitzGrad 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) f 1 :=
    hasRiemannianLipschitzGrad_half_norm_sq
  have hPL : HasRiemannianPL 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) f 0 1 :=
    hasRiemannianPL_half_norm_sq
  have hlow : ∀ z : EuclideanSpace ℝ (Fin 2), (0 : ℝ) ≤ f z := fun z ↦ by
    dsimp only [f]
    positivity
  have hη : (0 : ℝ) < η := by norm_num [η]
  have hε : (0 : ℝ) < ε := by norm_num [ε]
  have hμ0 : (0 : ℝ) ≤ μ := by norm_num [μ]
  have hμ1 : μ < 1 := by norm_num [μ]
  have hL'_eq : lyapSmoothConst 1 μ = 29 / 18 := by
    norm_num [lyapSmoothConst_def, kappaMu_def, betaConst_def, μ]
  have hstab : η / ε ≤ 1 / (2 * lyapSmoothConst 1 μ) := by
    rw [hL'_eq]
    norm_num [η, ε]
  let w := riagRSeqW 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) f η μ ε x₀ x₁
  let d := riagRSeqD 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) f η μ ε x₀ x₁
  let muBar := riagRSeqMuBar 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) f η μ ε x₀ x₁
  let muTilde := riagRSeqMuTilde 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) f η μ ε x₀ x₁
  let G := riagRSeqG 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) f η μ ε x₀ x₁
  have hseq := riagRSeq_isRIAGRSeq 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) f η μ ε x₀ x₁
  have hα_inf : 0 < sInf (Set.range fun k : ℕ ↦ alpha (k + 1)) :=
    riagR_pos_inf_alpha_of_stability hlip hlow hη hε hμ0 hμ1 hstab hseq
  set alphaInf : ℝ := sInf (Set.range fun k : ℕ ↦ alpha (k + 1))
  have hbdd_α : BddBelow (Set.range fun k : ℕ ↦ alpha (k + 1)) :=
    ⟨0, by rintro _ ⟨k, rfl⟩; exact (hseq.alpha_pos hη hε (Nat.succ_pos k)).le⟩
  have hα_eff_pos : 0 < alphaEff := by
    have hlow_eff : (15 / 16 : ℝ) * alphaInf ≤ alphaEff := by
      refine le_csInf (Set.range_nonempty _) ?_
      rintro _ ⟨k, rfl⟩
      have hge : alphaInf ≤ alpha (k + 1) := csInf_le hbdd_α ⟨k, rfl⟩
      have hle : alpha (k + 1) ≤ 1 / 8 := by
        simpa only [η, ε, div_one] using hseq.alpha_le hη hε (Nat.succ_pos k)
      nlinarith
    exact lt_of_lt_of_le (mul_pos (by norm_num) hα_inf) hlow_eff
  have hbdd_eff :
      BddBelow (Set.range fun k : ℕ ↦ alpha (k + 1) * (1 - 1 * alpha (k + 1) / 2)) :=
    ⟨0, by
      rintro _ ⟨k, rfl⟩
      have hpos := hseq.alpha_pos hη hε (Nat.succ_pos k)
      have hle : alpha (k + 1) ≤ 1 / 8 := by
        simpa only [η, ε, div_one] using hseq.alpha_le hη hε (Nat.succ_pos k)
      nlinarith⟩
  have hαm : alphaEff * 1 < 1 := by
    have h1 : alphaEff ≤ alpha 1 * (1 - 1 * alpha 1 / 2) := csInf_le hbdd_eff ⟨0, rfl⟩
    have hpos1 := hseq.alpha_pos hη hε (le_refl 1)
    have hle1 : alpha 1 ≤ 1 / 8 := by
      simpa only [η, ε, div_one] using hseq.alpha_le hη hε (le_refl 1)
    nlinarith
  have hrate := riagR_linear_rate_pl hlip hPL hη hε hμ0 hμ1 hseq hα_eff_pos hαm
  have hbdd_x : Bornology.IsBounded (Set.range x) := by
    let B : ℝ := |f (x 1)| + 1 * μ ^ 2 * (alphaEff * 1 + 1 / 2) * D
    have hD_nn : 0 ≤ D := tsum_nonneg fun _ ↦ sq_nonneg _
    have hB_nn : 0 ≤ B := by positivity
    rw [Metric.isBounded_iff]
    refine ⟨2 * Real.sqrt (2 * (‖x 0‖ ^ 2 / 2 + B)) + 1, ?_⟩
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    have hfx_le : ∀ n : ℕ, f (x n) ≤ f (x 0) + B := by
      intro n
      rcases n with _ | k
      · linarith
      · have hlin := hrate.2 (k + 1) (Nat.succ_pos k)
        have hpow_le : (1 - alphaEff * 1) ^ k ≤ 1 := by
          refine pow_le_one₀ (by linarith) (by nlinarith [hα_eff_pos])
        have hfx1_pos : 0 ≤ f (x 1) := hlow (x 1)
        have hterm1 : (1 - alphaEff * 1) ^ (k + 1 - 1) * (f (x 1) - 0) ≤ f (x 1) := by
          rw [Nat.add_sub_cancel, sub_zero]
          exact mul_le_of_le_one_left hfx1_pos hpow_le
        have hle_abs : f (x 1) ≤ |f (x 1)| := le_abs_self _
        have hfx0_nn : 0 ≤ f (x 0) := hlow (x 0)
        dsimp only [B]
        linarith
    have hnorm_le : ∀ n : ℕ, ‖x n‖ ≤ Real.sqrt (2 * (‖x 0‖ ^ 2 / 2 + B)) := by
      intro n
      have h1 : (1 / 2 : ℝ) * ‖x n‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖x 0‖ ^ 2 + B := hfx_le n
      have h2 : ‖x n‖ ^ 2 ≤ 2 * (‖x 0‖ ^ 2 / 2 + B) := by linarith
      calc ‖x n‖ = Real.sqrt (‖x n‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt (2 * (‖x 0‖ ^ 2 / 2 + B)) := Real.sqrt_le_sqrt h2
    calc dist (x i) (x j) ≤ ‖x i‖ + ‖x j‖ := dist_le_norm_add_norm (x i) (x j)
      _ ≤ 2 * Real.sqrt (2 * (‖x 0‖ ^ 2 / 2 + B)) + 1 := by
          linarith [hnorm_le i, hnorm_le j]
  have hclust := riagR_cluster_points_critical hlip hη hε hμ0 hμ1 hseq hα_inf hbdd_x
  obtain ⟨xStar, hxStar⟩ := hclust.1
  refine ⟨hne, hlip, hPL, hstab, hα_eff_pos, hαm, hrate.1, hrate.2,
    xStar, hxStar, hclust.2 xStar hxStar⟩

/-- **Zero-momentum specialization on `ℝ²`**:
With `μ = 0`, `η = 1 / 4`, `ε = 1`, `f x = (1 / 2) * ‖x‖ ^ 2`, RIAG-R reduces to AdaGrad
Riemannian gradient descent (`w n = x n`) and achieves pure residual-free geometric decay
`f (x n) ≤ (1 - alphaEff) ^ (n - 1) * f (x 1)`. -/
theorem fin2_quadratic_pl_zero_momentum_witness :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    let x₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let x₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    let x := riagRSeq 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) f (1 / 4) 0 1 x₀ x₁
    let w := riagRSeqW 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) f (1 / 4) 0 1 x₀ x₁
    let alpha := riagRSeqAlpha 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) f (1 / 4) 0 1 x₀ x₁
    let alphaEff : ℝ :=
      sInf (Set.range fun k : ℕ ↦ alpha (k + 1) * (1 - 1 * alpha (k + 1) / 2))
    0 < alphaEff ∧ alphaEff * 1 < 1 ∧
      (∀ n : ℕ, 1 ≤ n → w n = x n ∧
        f (x n) - 0 ≤ (1 - alphaEff * 1) ^ (n - 1) * (f (x 1) - 0)) := by
  intro f x₀ x₁ x w alpha alphaEff
  have hlip : HasRiemannianLipschitzGrad 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) f 1 :=
    hasRiemannianLipschitzGrad_half_norm_sq
  have hPL : HasRiemannianPL 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) f 0 1 :=
    hasRiemannianPL_half_norm_sq
  have hlow : ∀ z : EuclideanSpace ℝ (Fin 2), (0 : ℝ) ≤ f z := fun z ↦ by
    dsimp only [f]
    positivity
  have hη : (0 : ℝ) < 1 / 4 := by norm_num
  have hε : (0 : ℝ) < 1 := by norm_num
  have hstab : (1 / 4 : ℝ) / 1 ≤ 1 / (2 * lyapSmoothConst 1 0) := by
    norm_num [lyapSmoothConst_zero]
  have hseq := riagRSeq_isRIAGRSeq 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) f (1 / 4) 0 1 x₀ x₁
  have hα_inf : 0 < sInf (Set.range fun k : ℕ ↦ alpha (k + 1)) :=
    riagR_pos_inf_alpha_of_stability hlip hlow hη hε le_rfl zero_lt_one hstab hseq
  set alphaInf : ℝ := sInf (Set.range fun k : ℕ ↦ alpha (k + 1))
  have hbdd_α : BddBelow (Set.range fun k : ℕ ↦ alpha (k + 1)) :=
    ⟨0, by rintro _ ⟨k, rfl⟩; exact (hseq.alpha_pos hη hε (Nat.succ_pos k)).le⟩
  have hα_eff_pos : 0 < alphaEff := by
    have hlow_eff : (7 / 8 : ℝ) * alphaInf ≤ alphaEff := by
      refine le_csInf (Set.range_nonempty _) ?_
      rintro _ ⟨k, rfl⟩
      have hge : alphaInf ≤ alpha (k + 1) := csInf_le hbdd_α ⟨k, rfl⟩
      have hle : alpha (k + 1) ≤ 1 / 4 := by
        simpa only [div_one] using hseq.alpha_le hη hε (Nat.succ_pos k)
      nlinarith
    exact lt_of_lt_of_le (mul_pos (by norm_num) hα_inf) hlow_eff
  have hbdd_eff :
      BddBelow (Set.range fun k : ℕ ↦ alpha (k + 1) * (1 - 1 * alpha (k + 1) / 2)) :=
    ⟨0, by
      rintro _ ⟨k, rfl⟩
      have hpos := hseq.alpha_pos hη hε (Nat.succ_pos k)
      have hle : alpha (k + 1) ≤ 1 / 4 := by
        simpa only [div_one] using hseq.alpha_le hη hε (Nat.succ_pos k)
      nlinarith⟩
  have hαm : alphaEff * 1 < 1 := by
    have h1 : alphaEff ≤ alpha 1 * (1 - 1 * alpha 1 / 2) := csInf_le hbdd_eff ⟨0, rfl⟩
    have hpos1 := hseq.alpha_pos hη hε (le_refl 1)
    have hle1 : alpha 1 ≤ 1 / 4 := by
      simpa only [div_one] using hseq.alpha_le hη hε (le_refl 1)
    nlinarith
  refine ⟨hα_eff_pos, hαm, fun n hn ↦ ⟨?_, ?_⟩⟩
  · exact (riagR_one_step_descent_zero_momentum hlip hseq hn).2.1
  · exact riagR_linear_rate_pl_zero_momentum hlip hPL hη hε hseq hα_eff_pos hαm hn

end EuclideanPLWitness

end Papers.arxiv_2609_32997

end
