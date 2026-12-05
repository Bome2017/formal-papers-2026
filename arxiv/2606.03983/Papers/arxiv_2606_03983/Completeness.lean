module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miguel Pino Carmona, "Cylindrical
   generalized Ricci solitons in three dimensions", arXiv:2606.03983,
   https://arxiv.org/abs/2606.03983. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Geometry.Manifold.Instances.Real
public import Papers.arxiv_2606_03983.AxisSmoothness
public import Papers.arxiv_2606_03983.ExplicitIntegration
public import Papers.arxiv_2606_03983.ExplicitProfiles
public import TauCeti.Geometry.Manifold.Riemannian.Distance
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.HopfRinow
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Geometry.Manifold.Riemannian.MetricBridge
import TauCeti.Geometry.Manifold.Riemannian.PathELength

/-!
# Completeness of Cylindrical Generalized Ricci Solitons

This module formalizes Section 4.2 (`Completeness of solutions`) and the global completeness and
classification theorem (`Theorem 1.1` / `\label{thm:main}`) of Miguel Pino Carmona,
*Cylindrical generalized Ricci solitons in three dimensions* (`arXiv:2606.03983`):

1. **Monotonicity of `ψ` and `L / ψ(L)`**: For every `k > 0` and `C ≥ 0`, the axial warping
   coefficient `t ↦ explicitPsi k C t` satisfies `0 < ψ(t) ≤ 1` and is strictly decreasing on
   `[0, ∞)`, while `L ↦ L / ψ(L)` is strictly increasing on `[0, ∞)`.
2. **Smooth Cartesian Riemannian manifold**: Equipping `ℝ × ℝ × ℝ` with the smooth positive-definite
   Cartesian extension `solitonCartMetric hk hC` (`cartCylMetric`) via `TauCeti.WithMetric` and
   `TauCeti.MetricSpace.ofRiemannianMetric` yields a genuine `C^∞` Riemannian manifold
   `SolitonManifold hk hC`.
3. **Radial and axial distance lower bounds**: Any `C¹` path from the origin `p₀ = (0, 0, 0)` to
   `q = (x, y, z)` of length `L` satisfies `√(x² + y²) ≤ L` (proved via smooth `ε`-regularizations
   `√(x² + y² + ε²)` across the `z`-axis) and `ψ(L) |z| ≤ L`, yielding `√(x² + y²) ≤ dist p₀ q`
   and `|z| ≤ dist p₀ q / ψ(dist p₀ q)`.
4. **Properness, metric completeness, and geodesic completeness**: Every closed metric ball
   `Metric.closedBall p₀ R` lies inside a compact Cartesian box, so `SolitonManifold hk hC` is a
   `ProperSpace`, `CompleteSpace`, and geodesically complete at every point by the Hopf–Rinow
   theorem (`TauCeti.Manifold.tfae_expDomain_eq_univ`).

## Main declarations

- `explicitPsi_le_one`, `strictAntiOn_explicitPsi`, `strictMonoOn_id_div_explicitPsi`:
  monotonicity of `ψ(t)` and `L / ψ(L)` on `[0, ∞)`.
- `axisMetricSmoothCond_explicit`, `solitonCartMetric`, `SolitonManifold`, `solitonMetricSpace`:
  the smooth global Cartesian Riemannian metric and induced metric space for `(k, C)`.
- `cylRad_le_dist`, `mul_abs_z_le_dist`, `mem_closedBall_bounds`: radial and axial bounds on
  Riemannian distance from `(0, 0, 0)`.
- `isCompact_closedBall_origin`, `properSpace_soliton`, `completeSpace_soliton`,
  `isGeodesicallyCompleteAt_soliton`, `expDomain_eq_univ_soliton`: properness, completeness, and
  geodesic completeness via Hopf–Rinow.
- `theorem_main`: complete existence, uniqueness, smoothness, and completeness classification
  (`Theorem 1.1` / `\label{thm:main}`).

## Formalization Notes

None.
-/

@[expose] public section

open Bundle Filter Manifold Metric Set Topology
open scoped ContDiff ENNReal Manifold NNReal Topology

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

noncomputable section

namespace Papers.arxiv_2606_03983

/-! ### 1. Monotonicity of `ψ` and `L ↦ L / ψ(L)` on `[0, ∞)` -/

/-- Upper bound `explicitPsi k C t ≤ 1` for all `t : ℝ` when `C ≥ 0`. -/
theorem explicitPsi_le_one {C : ℝ} (hC : 0 ≤ C) (k t : ℝ) :
    explicitPsi k C t ≤ 1 := by
  rcases eq_or_lt_of_le hC with rfl | hCpos
  · rw [explicitPsi_zero_C, psiZero_apply]
    have hnn : 0 ≤ (k * t / 2) ^ 2 := sq_nonneg _
    have hge : 1 ≤ Real.sqrt (1 + (k * t / 2) ^ 2) := Real.one_le_sqrt.mpr (by linarith)
    exact div_le_one_of_le₀ hge (by linarith)
  · rw [explicitPsi_of_ne_zero hCpos.ne', psiPos_apply]
    have hnn : 0 ≤ (k ^ 2 / C) * Real.tanh (Real.sqrt C * t / 2) ^ 2 :=
      mul_nonneg (div_nonneg (sq_nonneg k) hCpos.le) (sq_nonneg _)
    have hge : 1 ≤ Real.sqrt (1 + (k ^ 2 / C) * Real.tanh (Real.sqrt C * t / 2) ^ 2) :=
      Real.one_le_sqrt.mpr (by linarith)
    exact div_le_one_of_le₀ hge (by linarith)

private lemma strictMonoOn_sqrt_denom_zero {k : ℝ} (hk : 0 < k) :
    StrictMonoOn (fun t : ℝ ↦ Real.sqrt (1 + (k * t / 2) ^ 2)) (Ici 0) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  have h1 : 0 ≤ k * t₁ / 2 := div_nonneg (mul_nonneg hk.le ht₁) zero_le_two
  have h2 : k * t₁ / 2 < k * t₂ / 2 := by linarith [mul_lt_mul_of_pos_left hlt hk]
  have hsq : (k * t₁ / 2) ^ 2 < (k * t₂ / 2) ^ 2 := sq_lt_sq' (by linarith) h2
  exact Real.sqrt_lt_sqrt (by linarith [sq_nonneg (k * t₁ / 2)]) (by linarith)

private lemma strictMonoOn_sqrt_denom_pos {k C : ℝ} (hk : 0 < k) (hC : 0 < C) :
    StrictMonoOn
      (fun t : ℝ ↦ Real.sqrt (1 + (k ^ 2 / C) * Real.tanh (Real.sqrt C * t / 2) ^ 2))
      (Ici 0) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  have hsqC : 0 < Real.sqrt C := Real.sqrt_pos.mpr hC
  have harg1 : 0 ≤ Real.sqrt C * t₁ / 2 := div_nonneg (mul_nonneg hsqC.le ht₁) zero_le_two
  have harg2 : Real.sqrt C * t₁ / 2 < Real.sqrt C * t₂ / 2 := by
    linarith [mul_lt_mul_of_pos_left hlt hsqC]
  have htanh1 : 0 ≤ Real.tanh (Real.sqrt C * t₁ / 2) := Real.tanh_nonneg harg1
  have htanh2 : Real.tanh (Real.sqrt C * t₁ / 2) < Real.tanh (Real.sqrt C * t₂ / 2) :=
    Real.tanh_strictMono harg2
  have hsq : Real.tanh (Real.sqrt C * t₁ / 2) ^ 2 < Real.tanh (Real.sqrt C * t₂ / 2) ^ 2 :=
    sq_lt_sq' (by linarith) htanh2
  have hcoeff : 0 < k ^ 2 / C := div_pos (sq_pos_of_pos hk) hC
  have hmul : (k ^ 2 / C) * Real.tanh (Real.sqrt C * t₁ / 2) ^ 2 <
      (k ^ 2 / C) * Real.tanh (Real.sqrt C * t₂ / 2) ^ 2 :=
    mul_lt_mul_of_pos_left hsq hcoeff
  have hnn : 0 ≤ 1 + (k ^ 2 / C) * Real.tanh (Real.sqrt C * t₁ / 2) ^ 2 :=
    by linarith [mul_nonneg hcoeff.le (sq_nonneg (Real.tanh (Real.sqrt C * t₁ / 2)))]
  exact Real.sqrt_lt_sqrt hnn (by linarith)

/-- For `k > 0` and `C ≥ 0`, `t ↦ explicitPsi k C t` is strictly decreasing on `[0, ∞)`
(`Section 4.2`). -/
theorem strictAntiOn_explicitPsi {k C : ℝ} (hk : 0 < k) (hC : 0 ≤ C) :
    StrictAntiOn (explicitPsi k C) (Ici 0) := by
  rcases eq_or_lt_of_le hC with rfl | hCpos
  · intro t₁ ht₁ t₂ ht₂ hlt
    simp only [explicitPsi_zero_C, psiZero_apply, one_div]
    exact inv_strictAnti₀ (Real.sqrt_pos.mpr (by linarith [sq_nonneg (k * t₁ / 2)]))
      (strictMonoOn_sqrt_denom_zero hk ht₁ ht₂ hlt)
  · intro t₁ ht₁ t₂ ht₂ hlt
    simp only [explicitPsi_of_ne_zero hCpos.ne', psiPos_apply, one_div]
    have hpos1 : 0 < 1 + (k ^ 2 / C) * Real.tanh (Real.sqrt C * t₁ / 2) ^ 2 := by
      have : 0 ≤ (k ^ 2 / C) * Real.tanh (Real.sqrt C * t₁ / 2) ^ 2 :=
        mul_nonneg (div_nonneg (sq_nonneg k) hCpos.le) (sq_nonneg _)
      linarith
    exact inv_strictAnti₀ (Real.sqrt_pos.mpr hpos1)
      (strictMonoOn_sqrt_denom_pos hk hCpos ht₁ ht₂ hlt)

/-- For `k > 0` and `C ≥ 0`, `L ↦ L / explicitPsi k C L` is strictly increasing on `[0, ∞)`
(`Section 4.2`). -/
theorem strictMonoOn_id_div_explicitPsi {k C : ℝ} (hk : 0 < k) (hC : 0 ≤ C) :
    StrictMonoOn (fun L : ℝ ↦ L / explicitPsi k C L) (Ici 0) := by
  rcases eq_or_lt_of_le hC with rfl | hCpos
  · intro L₁ hL₁ L₂ hL₂ hlt
    dsimp only
    have heq : ∀ L : ℝ, L / explicitPsi k 0 L = L * Real.sqrt (1 + (k * L / 2) ^ 2) := by
      intro L
      rw [explicitPsi_zero_C, psiZero_apply, div_eq_mul_inv, one_div, inv_inv]
    rw [heq L₁, heq L₂]
    exact mul_lt_mul'' hlt (strictMonoOn_sqrt_denom_zero hk hL₁ hL₂ hlt) hL₁
      (Real.sqrt_nonneg _)
  · intro L₁ hL₁ L₂ hL₂ hlt
    dsimp only
    have heq : ∀ L : ℝ, L / explicitPsi k C L =
        L * Real.sqrt (1 + (k ^ 2 / C) * Real.tanh (Real.sqrt C * L / 2) ^ 2) := by
      intro L
      rw [explicitPsi_of_ne_zero hCpos.ne', psiPos_apply, div_eq_mul_inv, one_div, inv_inv]
    rw [heq L₁, heq L₂]
    exact mul_lt_mul'' hlt (strictMonoOn_sqrt_denom_pos hk hCpos hL₁ hL₂ hlt) hL₁
      (Real.sqrt_nonneg _)

/-! ### 2. Smooth Cartesian Riemannian Structure for the Explicit Solitons -/

/-- The explicit profiles `(explicitPhi k C, explicitPsi k C)` satisfy the smooth axis
compatibility conditions `AxisMetricSmoothCond` for every `k > 0` and `C ≥ 0`. -/
theorem axisMetricSmoothCond_explicit {k C : ℝ} (hk : 0 < k) (hC : 0 ≤ C) :
    AxisMetricSmoothCond (explicitPhi k C) (explicitPsi k C) :=
  ⟨explicitPhi_neg k C, explicitPsi_neg k C, explicitPhi_at_zero k C,
    deriv_explicitPhi_zero hk hC, by simp, fun _ ht ↦ explicitPhi_pos hC ht k,
    fun t ↦ explicitPsi_pos hC k t⟩

/-- Smooth positive-definite Cartesian Riemannian metric on `ℝ × ℝ × ℝ` extending the cylindrical
soliton metric `dt² + φ(t)² dθ² + ψ(t)² dz²` across the `z`-axis `t = 0`. -/
def solitonCartMetric {k C : ℝ} (hk : 0 < k) (hC : 0 ≤ C) :
    ContMDiffRiemannianMetric 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (ℝ × ℝ × ℝ)
      (fun x : ℝ × ℝ × ℝ ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x) :=
  cartCylMetric (explicitPhi k C) (explicitPsi k C)
    ((contDiff_explicitPhi hC k).of_le (le_top : (∞ : ℕ∞ω) ≤ ⊤))
    ((contDiff_explicitPsi hC k).of_le (le_top : (∞ : ℕ∞ω) ≤ ⊤))
    (axisMetricSmoothCond_explicit hk hC)

/-- The smooth three-dimensional Riemannian manifold `(ℝ × ℝ × ℝ, solitonCartMetric hk hC)`. -/
abbrev SolitonManifold {k C : ℝ} (hk : 0 < k) (hC : 0 ≤ C) :=
  TauCeti.WithMetric (solitonCartMetric hk hC)

/-- The Riemannian metric space structure on `SolitonManifold hk hC`. -/
@[instance_reducible]
def solitonMetricSpace {k C : ℝ} (hk : 0 < k) (hC : 0 ≤ C) :
    MetricSpace (SolitonManifold hk hC) :=
  let g := solitonCartMetric hk hC
  have : T3Space (TauCeti.WithMetric g) :=
    (TauCeti.WithMetric.homeomorph (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) g).isEmbedding.t3Space
  have : PreconnectedSpace (TauCeti.WithMetric g) :=
    ⟨by
      rw [← (TauCeti.WithMetric.homeomorph (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) g).symm.surjective.range_eq,
        ← Set.image_univ]
      exact isPreconnected_univ.image _
        (TauCeti.WithMetric.homeomorph (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) g).symm.continuous.continuousOn⟩
  TauCeti.MetricSpace.ofRiemannianMetric 𝓘(ℝ, ℝ × ℝ × ℝ) (TauCeti.WithMetric g)

/-- `SolitonManifold hk hC` equipped with `solitonMetricSpace hk hC` satisfies
`IsRiemannianManifold 𝓘(ℝ, ℝ × ℝ × ℝ)`. -/
theorem isRiemannianManifold_soliton {k C : ℝ} (hk : 0 < k) (hC : 0 ≤ C) :
    let : MetricSpace (SolitonManifold hk hC) := solitonMetricSpace hk hC
    IsRiemannianManifold 𝓘(ℝ, ℝ × ℝ × ℝ) (SolitonManifold hk hC) := by
  dsimp only
  let g := solitonCartMetric hk hC
  have : T3Space (TauCeti.WithMetric g) :=
    (TauCeti.WithMetric.homeomorph (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) g).isEmbedding.t3Space
  have : PreconnectedSpace (TauCeti.WithMetric g) :=
    ⟨by
      rw [← (TauCeti.WithMetric.homeomorph (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) g).symm.surjective.range_eq,
        ← Set.image_univ]
      exact isPreconnected_univ.image _
        (TauCeti.WithMetric.homeomorph (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) g).symm.continuous.continuousOn⟩
  exact inferInstance

/-! ### 3. Pointwise Radial and Axial Speed Lower Bounds -/

/-- Cylindrical radial coordinate `r(x, y, z) = √(x² + y²)` on `ℝ × ℝ × ℝ`. -/
def cylRad (p : ℝ × ℝ × ℝ) : ℝ :=
  Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2)

theorem cylRad_def (p : ℝ × ℝ × ℝ) :
    cylRad p = Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2) := rfl

@[simp]
theorem cylRad_zero : cylRad (0, 0, 0) = 0 := by
  simp [cylRad]

theorem cylRad_nonneg (p : ℝ × ℝ × ℝ) : 0 ≤ cylRad p :=
  Real.sqrt_nonneg _

theorem cylRad_sq (p : ℝ × ℝ × ℝ) : cylRad p ^ 2 = p.1 ^ 2 + p.2.1 ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- Regularized radial function `r_ε(x, y, z) = √(x² + y² + ε²)` on `ℝ × ℝ × ℝ`. -/
private def radEps (ε : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2 + ε ^ 2)

private lemma radEps_pos {ε : ℝ} (hε : 0 < ε) (p : ℝ × ℝ × ℝ) : 0 < radEps ε p :=
  Real.sqrt_pos.mpr (by positivity)

private lemma contDiff_radEps {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ ∞ (radEps ε) := by
  unfold radEps
  have hsum : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦ p.1 ^ 2 + p.2.1 ^ 2 + ε ^ 2) :=
    ((contDiff_fst.pow 2).add ((contDiff_fst.comp contDiff_snd).pow 2)).add contDiff_const
  exact hsum.sqrt (fun p ↦ by positivity)

private lemma hasFDerivAt_radEps {ε : ℝ} (hε : 0 < ε) (p : ℝ × ℝ × ℝ) :
    HasFDerivAt (radEps ε)
      (((p.1 / radEps ε p) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) +
        ((p.2.1 / radEps ε p) •
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))) p := by
  have hfst1 : HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ q.1)
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) p := hasFDerivAt_fst
  have hfst2 : HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ q.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p :=
    hasFDerivAt_fst.comp p hasFDerivAt_snd
  have h1 : HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ q.1 ^ 2)
      ((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) p := by
    simpa [two_mul] using hfst1.pow 2
  have h2 : HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ q.2.1 ^ 2)
      ((2 * p.2.1) •
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) p := by
    simpa [two_mul] using hfst2.pow 2
  have hsum : HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ q.1 ^ 2 + q.2.1 ^ 2 + ε ^ 2)
      ((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
        (2 * p.2.1) •
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) p :=
    (h1.add h2).add_const (ε ^ 2)
  have hsqrt := hsum.sqrt (by positivity : p.1 ^ 2 + p.2.1 ^ 2 + ε ^ 2 ≠ 0)
  refine hsqrt.congr_fderiv ?_
  ext <;> simp [radEps] <;> field_simp [(radEps_pos hε p).ne']

private lemma fderiv_radEps_apply {ε : ℝ} (hε : 0 < ε) (p v : ℝ × ℝ × ℝ) :
    fderiv ℝ (radEps ε) p v = (p.1 * v.1 + p.2.1 * v.2.1) / radEps ε p := by
  rw [(hasFDerivAt_radEps hε p).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_snd',
    Function.comp_apply]
  ring

private lemma radial_and_axial_inner_bounds {k C : ℝ} (hk : 0 < k) (hC : 0 ≤ C)
    (p v : ℝ × ℝ × ℝ) :
    (p.1 * v.1 + p.2.1 * v.2.1) ^ 2 ≤
        (cylRad p) ^ 2 * (solitonCartMetric hk hC).inner p v v ∧
      (explicitPsi k C (cylRad p) * v.2.2) ^ 2 ≤ (solitonCartMetric hk hC).inner p v v := by
  let hφ := (contDiff_explicitPhi hC k).of_le (le_top : (∞ : ℕ∞ω) ≤ ⊤)
  let hψ := (contDiff_explicitPsi hC k).of_le (le_top : (∞ : ℕ∞ω) ≤ ⊤)
  let hcond := axisMetricSmoothCond_explicit hk hC
  let ex := exists_axisMetric_factors hφ hψ hcond
  let η := ex.choose
  let ψ_sq := ex.choose_spec.choose
  have hη_pos : ∀ s ≥ 0, 0 < 1 + s * η s := ex.choose_spec.choose_spec.2.2.1
  have hψ_id : ∀ t : ℝ, explicitPsi k C t ^ 2 = ψ_sq (t ^ 2) :=
    ex.choose_spec.choose_spec.2.2.2.2.2
  have hinner : (solitonCartMetric hk hC).inner p v v =
      v.1 * v.1 + v.2.1 * v.2.1 +
        η (p.1 ^ 2 + p.2.1 ^ 2) * (p.1 * v.2.1 - p.2.1 * v.1) * (p.1 * v.2.1 - p.2.1 * v.1) +
        ψ_sq (p.1 ^ 2 + p.2.1 ^ 2) * v.2.2 * v.2.2 := by
    let w : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p := v
    have h1 : (solitonCartMetric hk hC).inner p w w =
        cartCylBilin η ψ_sq p (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p w)
          (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p w) :=
      TauCeti.coerciveRiemannianMetric_inner _ _ _ _ p w w
    exact h1.trans (cartCylBilin_apply η ψ_sq p v v)
  set r2 := p.1 ^ 2 + p.2.1 ^ 2
  have hr2_nn : 0 ≤ r2 := by positivity
  set H := v.1 * v.1 + v.2.1 * v.2.1 +
    η r2 * (p.1 * v.2.1 - p.2.1 * v.1) * (p.1 * v.2.1 - p.2.1 * v.1)
  have hH_ident : r2 * H =
      (p.1 * v.1 + p.2.1 * v.2.1) ^ 2 + (1 + r2 * η r2) * (p.1 * v.2.1 - p.2.1 * v.1) ^ 2 := by
    dsimp only [r2, H]
    ring
  have hH_nn : 0 ≤ H := by
    rcases eq_or_lt_of_le hr2_nn with hr2_0 | hr2_pos
    · have hp1 : p.1 = 0 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2.1]
      have hp2 : p.2.1 = 0 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2.1]
      dsimp only [H]
      rw [hp1, hp2]
      nlinarith [sq_nonneg v.1, sq_nonneg v.2.1]
    · have hprod_nn : 0 ≤ r2 * H := by
        rw [hH_ident]
        have h1 := (hη_pos r2 hr2_nn).le
        positivity
      exact nonneg_of_mul_nonneg_right hprod_nn hr2_pos
  have hrad_H : (p.1 * v.1 + p.2.1 * v.2.1) ^ 2 ≤ r2 * H := by
    rw [hH_ident]
    have h1 := (hη_pos r2 hr2_nn).le
    have h2 : 0 ≤ (1 + r2 * η r2) * (p.1 * v.2.1 - p.2.1 * v.1) ^ 2 := by positivity
    linarith
  have hψ_term : (explicitPsi k C (cylRad p) * v.2.2) ^ 2 =
      ψ_sq r2 * v.2.2 * v.2.2 := by
    rw [mul_pow, hψ_id (cylRad p), cylRad_sq p]
    dsimp only [r2]
    ring
  have hψ_term_nn : 0 ≤ ψ_sq r2 * v.2.2 * v.2.2 := by
    rw [← hψ_term]
    exact sq_nonneg _
  rw [hinner, cylRad_sq p]
  refine ⟨?_, ?_⟩
  · calc (p.1 * v.1 + p.2.1 * v.2.1) ^ 2 ≤ r2 * H := hrad_H
      _ ≤ r2 * (H + ψ_sq r2 * v.2.2 * v.2.2) :=
          mul_le_mul_of_nonneg_left (by linarith) hr2_nn
  · rw [hψ_term]
    linarith

private lemma abs_fderiv_radEps_le_norm {k C : ℝ} (hk : 0 < k) (hC : 0 ≤ C)
    {ε : ℝ} (hε : 0 < ε) (x : SolitonManifold hk hC)
    (v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x) :
    |fderiv ℝ (radEps ε) x.ofWithMetric (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ)
      TauCeti.WithMetric.ofWithMetric x v)| ≤ ‖v‖ := by
  let g := solitonCartMetric hk hC
  change |fderiv ℝ (radEps ε) x.ofWithMetric
    (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) TauCeti.WithMetric.ofWithMetric x v)| ≤ ‖v‖
  rw [TauCeti.WithMetric.mfderiv_ofWithMetric_apply]
  let p := x.ofWithMetric
  let w : ℝ × ℝ × ℝ := v
  change |fderiv ℝ (radEps ε) p w| ≤ ‖v‖
  rw [fderiv_radEps_apply hε p w]
  have hrad_le : cylRad p ^ 2 ≤ radEps ε p ^ 2 := by
    rw [cylRad_sq, radEps, Real.sq_sqrt (by positivity)]
    linarith [sq_nonneg ε]
  have hinner_eq : g.inner p w w = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, TauCeti.WithMetric.inner_def,
      TauCeti.WithMetric.mfderiv_ofWithMetric_apply]
  have h1 := (radial_and_axial_inner_bounds hk hC p w).1
  change (p.1 * w.1 + p.2.1 * w.2.1) ^ 2 ≤ cylRad p ^ 2 * g.inner p w w at h1
  rw [hinner_eq] at h1
  have h2 : (p.1 * w.1 + p.2.1 * w.2.1) ^ 2 ≤ radEps ε p ^ 2 * ‖v‖ ^ 2 :=
    h1.trans (mul_le_mul_of_nonneg_right hrad_le (sq_nonneg _))
  have hdiv : ((p.1 * w.1 + p.2.1 * w.2.1) / radEps ε p) ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [div_pow, div_le_iff₀ (sq_pos_of_pos (radEps_pos hε p))]
    linarith
  have habs_sq : |((p.1 * w.1 + p.2.1 * w.2.1) / radEps ε p)| ^ 2 ≤ ‖v‖ ^ 2 := by
    rwa [sq_abs]
  nlinarith [abs_nonneg ((p.1 * w.1 + p.2.1 * w.2.1) / radEps ε p), norm_nonneg v]

private lemma mul_abs_z_le_norm {k C : ℝ} (hk : 0 < k) (hC : 0 ≤ C)
    (x : SolitonManifold hk hC) (v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x) :
    explicitPsi k C (cylRad x.ofWithMetric) * |v.2.2| ≤ ‖v‖ := by
  let g := solitonCartMetric hk hC
  let w : ℝ × ℝ × ℝ := v
  have hinner_eq : g.inner x.ofWithMetric w w = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, TauCeti.WithMetric.inner_def,
      TauCeti.WithMetric.mfderiv_ofWithMetric_apply]
  have h2 := (radial_and_axial_inner_bounds hk hC x.ofWithMetric w).2
  change (explicitPsi k C (cylRad x.ofWithMetric) * w.2.2) ^ 2 ≤
    g.inner x.ofWithMetric w w at h2
  rw [hinner_eq] at h2
  have hψ_pos := explicitPsi_pos hC k (cylRad x.ofWithMetric)
  have habs_sq : (explicitPsi k C (cylRad x.ofWithMetric) * |v.2.2|) ^ 2 ≤ ‖v‖ ^ 2 := by
    calc (explicitPsi k C (cylRad x.ofWithMetric) * |v.2.2|) ^ 2
        = (explicitPsi k C (cylRad x.ofWithMetric) * w.2.2) ^ 2 := by
            rw [mul_pow, sq_abs, ← mul_pow]
      _ ≤ ‖v‖ ^ 2 := h2
  have hnonneg : 0 ≤ explicitPsi k C (cylRad x.ofWithMetric) * |v.2.2| := by positivity
  nlinarith [norm_nonneg v]

/-! ### 4. Radial and Axial Distance Lower Bounds from `(0, 0, 0)` -/

/-- Along any `C¹` path in `SolitonManifold hk hC`, the change in cylindrical radius `√(x² + y²)`
is bounded above by the Riemannian path length (`Section 4.2`). -/
theorem cylRad_sub_le_pathELength {k C : ℝ} (hk : 0 < k) (hC : 0 ≤ C)
    {γ : ℝ → SolitonManifold hk hC} {a b : ℝ} (hab : a ≤ b)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) 1 γ (Icc a b)) :
    ENNReal.ofReal |cylRad (γ b).ofWithMetric - cylRad (γ a).ofWithMetric| ≤
      Manifold.pathELength 𝓘(ℝ, ℝ × ℝ × ℝ) γ a b := by
  have hε_bound : ∀ {ε : ℝ}, 0 < ε →
      ENNReal.ofReal |radEps ε (γ b).ofWithMetric - radEps ε (γ a).ofWithMetric| ≤
        Manifold.pathELength 𝓘(ℝ, ℝ × ℝ × ℝ) γ a b := by
    intro ε hε
    let g := solitonCartMetric hk hC
    let f : TauCeti.WithMetric g → ℝ := fun x ↦ radEps ε x.ofWithMetric
    have hf_smooth : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ) 1 f :=
      (((contDiff_radEps hε).of_le (WithTop.coe_le_coe.mpr le_top)).contMDiff).comp
        ((TauCeti.WithMetric.contMDiff_ofWithMetric (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (g := g)).of_le
          (WithTop.coe_le_coe.mpr le_top))
    have hbridge := TauCeti.Manifold.enorm_sub_le_mul_pathELength (I := 𝓘(ℝ, ℝ × ℝ × ℝ))
      (f := f) (C := 1) hab (hγ.mdifferentiableOn one_ne_zero)
      (hf_smooth.comp_contMDiffOn hγ)
      (fun t _ ↦ (hf_smooth (γ t)).mdifferentiableAt one_ne_zero)
      (fun t _ ↦ by
        rw [ENNReal.coe_one, one_mul, ← ofReal_norm, ← ofReal_norm]
        refine ENNReal.ofReal_le_ofReal ?_
        have hmf :=
          (hasFDerivAt_radEps hε (γ t).ofWithMetric).hasMFDerivAt.comp (γ t)
            (TauCeti.WithMetric.hasMFDerivAt_ofWithMetric (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (γ t))
        change ‖(mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ)
            (radEps ε ∘ TauCeti.WithMetric.ofWithMetric) (γ t))
          ((mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) γ (Icc a b) t) 1)‖ ≤
          ‖(mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) γ (Icc a b) t) 1‖
        rw [hmf.mfderiv]
        change ‖((((γ t).ofWithMetric.1 / radEps ε (γ t).ofWithMetric) •
              ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
            ((γ t).ofWithMetric.2.1 / radEps ε (γ t).ofWithMetric) •
              ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
                (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))
          ((mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) γ (Icc a b) t) 1))‖ ≤
          ‖(mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) γ (Icc a b) t) 1‖
        rw [← (hasFDerivAt_radEps hε (γ t).ofWithMetric).fderiv, Real.norm_eq_abs]
        simpa [TauCeti.WithMetric.mfderiv_ofWithMetric_apply] using
          abs_fderiv_radEps_le_norm hk hC hε (γ t)
            (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) γ (Icc a b) t 1))
    simpa [f, Real.eNorm_eq_ofReal_abs] using hbridge
  have htend : ∀ p : ℝ × ℝ × ℝ, Tendsto (fun ε : ℝ ↦ radEps ε p) (𝓝[>] 0) (𝓝 (cylRad p)) := by
    intro p
    have h0 : Tendsto (fun ε : ℝ ↦ Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2 + ε ^ 2)) (𝓝 0)
        (𝓝 (Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2 + 0 ^ 2))) :=
      (Real.continuous_sqrt.tendsto _).comp
        (tendsto_const_nhds.add (continuous_id.pow 2).continuousAt)
    simpa [radEps, cylRad] using h0.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto
      (fun ε : ℝ ↦ ENNReal.ofReal |radEps ε (γ b).ofWithMetric - radEps ε (γ a).ofWithMetric|)
      (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal |cylRad (γ b).ofWithMetric - cylRad (γ a).ofWithMetric|)) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (((htend (γ b).ofWithMetric).sub (htend (γ a).ofWithMetric)).abs)
  refine le_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  exact hε_bound hε

/-- **Radial distance lower bound (`Section 4.2`)**: for `p₀ = (0, 0, 0)`, every point
`q = (x, y, z)` satisfies `√(x² + y²) ≤ dist p₀ q`. -/
theorem cylRad_le_dist {k C : ℝ} (hk : 0 < k) (hC : 0 ≤ C)
    (q : SolitonManifold hk hC) :
    let : MetricSpace (SolitonManifold hk hC) := solitonMetricSpace hk hC
    cylRad q.ofWithMetric ≤
      dist (TauCeti.WithMetric.toWithMetric (solitonCartMetric hk hC) (0, 0, 0)) q := by
  dsimp only
  let _ : MetricSpace (SolitonManifold hk hC) := solitonMetricSpace hk hC
  have _ : IsRiemannianManifold 𝓘(ℝ, ℝ × ℝ × ℝ) (SolitonManifold hk hC) :=
    isRiemannianManifold_soliton hk hC
  let p₀ := TauCeti.WithMetric.toWithMetric (solitonCartMetric hk hC) (0, 0, 0)
  have hed : ENNReal.ofReal (cylRad q.ofWithMetric) ≤
      Manifold.riemannianEDist 𝓘(ℝ, ℝ × ℝ × ℝ) p₀ q := by
    refine TauCeti.Manifold.le_riemannianEDist_of_forall_le_pathELength fun γ hγ0 hγ1 hγ ↦ ?_
    have h1 := cylRad_sub_le_pathELength hk hC zero_le_one hγ
    rw [hγ0, hγ1] at h1
    simpa [p₀, abs_of_nonneg (cylRad_nonneg q.ofWithMetric)] using h1
  rw [TauCeti.IsRiemannianManifold.dist_eq_toReal_riemannianEDist 𝓘(ℝ, ℝ × ℝ × ℝ)]
  have hne : Manifold.riemannianEDist 𝓘(ℝ, ℝ × ℝ × ℝ) p₀ q ≠ ⊤ := by
    rw [← IsRiemannianManifold.out (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) p₀ q]
    exact edist_ne_top p₀ q
  have htoReal := ENNReal.toReal_mono hne hed
  rwa [ENNReal.toReal_ofReal (cylRad_nonneg q.ofWithMetric)] at htoReal

/-- Along any `C¹` path `γ` on `[0, 1]` from `p₀ = (0, 0, 0)` to `q` with length `< L`, we have
`explicitPsi k C L * |q.z| ≤ L` (`Section 4.2`). -/
theorem mul_abs_z_le_of_pathELength_lt {k C : ℝ} (hk : 0 < k) (hC : 0 ≤ C)
    {γ : ℝ → SolitonManifold hk hC} {q : SolitonManifold hk hC} {L : ℝ}
    (hγ0 : γ 0 = TauCeti.WithMetric.toWithMetric (solitonCartMetric hk hC) (0, 0, 0))
    (hγ1 : γ 1 = q) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) 1 γ (Icc 0 1))
    (hlen : Manifold.pathELength 𝓘(ℝ, ℝ × ℝ × ℝ) γ 0 1 < ENNReal.ofReal L) :
    explicitPsi k C L * |q.ofWithMetric.2.2| ≤ L := by
  have hL_pos : 0 < L := by
    by_contra hle
    push Not at hle
    rw [ENNReal.ofReal_of_nonpos hle] at hlen
    exact not_lt_zero hlen
  have hrad_le_L : ∀ s ∈ Icc (0 : ℝ) 1, cylRad (γ s).ofWithMetric ≤ L := by
    intro s hs
    have hsub : Icc (0 : ℝ) s ⊆ Icc 0 1 := Icc_subset_Icc_right hs.2
    have hγ_sub : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) 1 γ (Icc 0 s) := hγ.mono hsub
    have h1' := cylRad_sub_le_pathELength hk hC hs.1 hγ_sub
    rw [hγ0] at h1'
    simp only [cylRad_zero, sub_zero, abs_of_nonneg (cylRad_nonneg _)] at h1'
    have hlt : ENNReal.ofReal (cylRad (γ s).ofWithMetric) < ENNReal.ofReal L :=
      h1'.trans_lt ((Manifold.pathELength_mono le_rfl hs.2).trans_lt hlen)
    exact ((ENNReal.ofReal_lt_ofReal_iff hL_pos).mp hlt).le
  let g := solitonCartMetric hk hC
  let zCoord : TauCeti.WithMetric g → ℝ := fun x ↦ x.ofWithMetric.2.2
  have hz_smooth : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ) 1 zCoord :=
    (((contDiff_snd.comp contDiff_snd).of_le (WithTop.coe_le_coe.mpr le_top)).contMDiff).comp
      ((TauCeti.WithMetric.contMDiff_ofWithMetric (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (g := g)).of_le
        (WithTop.coe_le_coe.mpr le_top))
  have hψL_pos : 0 < explicitPsi k C L := explicitPsi_pos hC k L
  let cNN : ℝ≥0 := ⟨(explicitPsi k C L)⁻¹, inv_nonneg.mpr hψL_pos.le⟩
  have hbridge := TauCeti.Manifold.enorm_sub_le_mul_pathELength (I := 𝓘(ℝ, ℝ × ℝ × ℝ))
    (f := zCoord) (C := cNN)
    zero_le_one (hγ.mdifferentiableOn one_ne_zero)
    (hz_smooth.comp_contMDiffOn hγ)
    (fun s _ ↦ (hz_smooth (γ s)).mdifferentiableAt one_ne_zero)
    (fun s hs ↦ by
      rw [← ofReal_norm, ← ofReal_norm, ENNReal.coe_nnreal_eq,
        ← ENNReal.ofReal_mul cNN.coe_nonneg]
      refine ENNReal.ofReal_le_ofReal ?_
      have hψ_mono : explicitPsi k C L ≤ explicitPsi k C (cylRad (γ s).ofWithMetric) :=
        (strictAntiOn_explicitPsi hk hC).antitoneOn (cylRad_nonneg _) hL_pos.le (hrad_le_L s hs)
      let w : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) (γ s) :=
        mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) γ (Icc 0 1) s 1
      let v : ℝ × ℝ × ℝ := w
      have hdz : mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ) zCoord (γ s) w = v.2.2 := by
        have hfz : HasFDerivAt (fun p : ℝ × ℝ × ℝ ↦ p.2.2)
            ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
            (γ s).ofWithMetric :=
          hasFDerivAt_snd.comp (γ s).ofWithMetric hasFDerivAt_snd
        have hmf := hfz.hasMFDerivAt.comp (γ s)
          (TauCeti.WithMetric.hasMFDerivAt_ofWithMetric (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (γ s))
        change (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ)
          ((fun p : ℝ × ℝ × ℝ ↦ p.2.2) ∘ TauCeti.WithMetric.ofWithMetric) (γ s)) w = v.2.2
        rw [hmf.mfderiv]
        rfl
      rw [hdz]
      change |v.2.2| ≤ (explicitPsi k C L)⁻¹ * ‖w‖
      have hspeed : explicitPsi k C (cylRad (γ s).ofWithMetric) * |v.2.2| ≤ ‖w‖ :=
        mul_abs_z_le_norm hk hC (γ s) w
      have hspeed' : explicitPsi k C L * |v.2.2| ≤ ‖w‖ :=
        (mul_le_mul_of_nonneg_right hψ_mono (abs_nonneg _)).trans hspeed
      rw [le_inv_mul_iff₀ hψL_pos]
      exact hspeed')
  have hsub_z : zCoord (γ 1) - zCoord (γ 0) = q.ofWithMetric.2.2 := by
    simp [zCoord, hγ0, hγ1]
  rw [hsub_z, Real.eNorm_eq_ofReal_abs _] at hbridge
  have hmul_le : ENNReal.ofReal (explicitPsi k C L * |q.ofWithMetric.2.2|) ≤ ENNReal.ofReal L := by
    rw [ENNReal.ofReal_mul hψL_pos.le]
    have h1 := mul_le_mul_of_nonneg_left (a := ENNReal.ofReal (explicitPsi k C L)) hbridge zero_le
    have hc : (cNN : ℝ≥0∞) = ENNReal.ofReal (explicitPsi k C L)⁻¹ :=
      (ENNReal.ofReal_eq_coe_nnreal (inv_nonneg.mpr hψL_pos.le)).symm
    rw [hc] at h1
    rw [← mul_assoc, ← ENNReal.ofReal_mul (hp := hψL_pos.le) (q := (explicitPsi k C L)⁻¹),
      mul_inv_cancel₀ hψL_pos.ne', ENNReal.ofReal_one, one_mul] at h1
    exact h1.trans hlen.le
  exact (ENNReal.ofReal_le_ofReal_iff hL_pos.le).mp hmul_le

/-- **Axial distance lower bound (`Section 4.2`)**: for `p₀ = (0, 0, 0)`, every point
`q = (x, y, z)` satisfies `ψ(dist p₀ q) |z| ≤ dist p₀ q`, equivalently
`|z| ≤ dist p₀ q / ψ(dist p₀ q)`. -/
theorem mul_abs_z_le_dist {k C : ℝ} (hk : 0 < k) (hC : 0 ≤ C)
    (q : SolitonManifold hk hC) :
    let : MetricSpace (SolitonManifold hk hC) := solitonMetricSpace hk hC
    let p₀ := TauCeti.WithMetric.toWithMetric (solitonCartMetric hk hC) (0, 0, 0)
    explicitPsi k C (dist p₀ q) * |q.ofWithMetric.2.2| ≤ dist p₀ q ∧
      |q.ofWithMetric.2.2| ≤ dist p₀ q / explicitPsi k C (dist p₀ q) := by
  dsimp only
  let _ : MetricSpace (SolitonManifold hk hC) := solitonMetricSpace hk hC
  have _ : IsRiemannianManifold 𝓘(ℝ, ℝ × ℝ × ℝ) (SolitonManifold hk hC) :=
    isRiemannianManifold_soliton hk hC
  let p₀ := TauCeti.WithMetric.toWithMetric (solitonCartMetric hk hC) (0, 0, 0)
  set d := dist p₀ q
  have happrox : ∀ {ε : ℝ}, 0 < ε → explicitPsi k C (d + ε) * |q.ofWithMetric.2.2| ≤ d + ε := by
    intro ε hε
    obtain ⟨γ, hγ0, hγ1, hγ, hlen⟩ :=
      TauCeti.IsRiemannianManifold.exists_pathELength_lt_of_dist_lt 𝓘(ℝ, ℝ × ℝ × ℝ)
        (x := p₀) (y := q) (r := d + ε) (by linarith)
    exact mul_abs_z_le_of_pathELength_lt hk hC hγ0 hγ1 hγ hlen
  have hcont_psi : Continuous (explicitPsi k C) :=
    (contDiff_explicitPsi hC k).continuous
  have hlim_lhs : Tendsto (fun ε : ℝ ↦ explicitPsi k C (d + ε) * |q.ofWithMetric.2.2|)
      (𝓝[>] 0) (𝓝 (explicitPsi k C d * |q.ofWithMetric.2.2|)) := by
    have h0 : Tendsto (fun ε : ℝ ↦ explicitPsi k C (d + ε) * |q.ofWithMetric.2.2|)
        (𝓝 0) (𝓝 (explicitPsi k C (d + 0) * |q.ofWithMetric.2.2|)) :=
      ((hcont_psi.tendsto _).comp (tendsto_const_nhds.add tendsto_id)).mul tendsto_const_nhds
    simpa using h0.mono_left nhdsWithin_le_nhds
  have hlim_rhs : Tendsto (fun ε : ℝ ↦ d + ε) (𝓝[>] 0) (𝓝 d) := by
    have h0 : Tendsto (fun ε : ℝ ↦ d + ε) (𝓝 0) (𝓝 (d + 0)) :=
      tendsto_const_nhds.add tendsto_id
    simpa using h0.mono_left nhdsWithin_le_nhds
  have hmain : explicitPsi k C d * |q.ofWithMetric.2.2| ≤ d := by
    refine le_of_tendsto_of_tendsto hlim_lhs hlim_rhs ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact happrox hε
  refine ⟨hmain, ?_⟩
  rw [le_div_iff₀ (explicitPsi_pos hC k d)]
  linarith [mul_comm (explicitPsi k C d) |q.ofWithMetric.2.2|]

/-- Any point `q ∈ Metric.closedBall p₀ R` (`0 ≤ R`) satisfies `√(x² + y²) ≤ R` and
`|z| ≤ R / ψ(R)` (`Section 4.2`). -/
theorem mem_closedBall_bounds {k C R : ℝ} (hk : 0 < k) (hC : 0 ≤ C) (hR : 0 ≤ R)
    {q : SolitonManifold hk hC}
    (hq : let : MetricSpace (SolitonManifold hk hC) := solitonMetricSpace hk hC
      q ∈ Metric.closedBall
        (TauCeti.WithMetric.toWithMetric (solitonCartMetric hk hC) (0, 0, 0)) R) :
    cylRad q.ofWithMetric ≤ R ∧ |q.ofWithMetric.2.2| ≤ R / explicitPsi k C R := by
  dsimp only at hq
  let _ : MetricSpace (SolitonManifold hk hC) := solitonMetricSpace hk hC
  let p₀ := TauCeti.WithMetric.toWithMetric (solitonCartMetric hk hC) (0, 0, 0)
  have hd : dist p₀ q ≤ R := by
    rw [Metric.mem_closedBall, dist_comm] at hq
    exact hq
  refine ⟨(cylRad_le_dist hk hC q).trans hd, ?_⟩
  exact (mul_abs_z_le_dist hk hC q).2.trans
    ((strictMonoOn_id_div_explicitPsi hk hC).monotoneOn dist_nonneg hR hd)

/-! ### 5. Compactness of Closed Balls, Properness, and Geodesic Completeness (`Theorem 1.1`) -/

/-- Every closed metric ball centered at the origin `p₀ = (0, 0, 0)` in `SolitonManifold hk hC`
is compact (`Section 4.2`). -/
theorem isCompact_closedBall_origin {k C : ℝ} (hk : 0 < k) (hC : 0 ≤ C) (R : ℝ) :
    let : MetricSpace (SolitonManifold hk hC) := solitonMetricSpace hk hC
    IsCompact (Metric.closedBall
      (TauCeti.WithMetric.toWithMetric (solitonCartMetric hk hC) (0, 0, 0)) R) := by
  dsimp only
  let _ : MetricSpace (SolitonManifold hk hC) := solitonMetricSpace hk hC
  by_cases hR : R < 0
  · rw [Metric.closedBall_eq_empty.mpr hR]
    exact isCompact_empty
  · push Not at hR
    let B : Set (ℝ × ℝ × ℝ) :=
      Icc (-R) R ×ˢ (Icc (-R) R ×ˢ Icc (-(R / explicitPsi k C R)) (R / explicitPsi k C R))
    have hB_compact : IsCompact B :=
      isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
    let hom : SolitonManifold hk hC ≃ₜ ℝ × ℝ × ℝ :=
      TauCeti.WithMetric.homeomorph (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (solitonCartMetric hk hC)
    have hpre_compact : IsCompact (hom ⁻¹' B) :=
      hom.isCompact_preimage.mpr hB_compact
    refine hpre_compact.of_isClosed_subset Metric.isClosed_closedBall fun q hq ↦ ?_
    obtain ⟨hrad, hz⟩ := mem_closedBall_bounds hk hC hR hq
    have hx_le : |q.ofWithMetric.1| ≤ R := by
      have hx2 : q.ofWithMetric.1 ^ 2 ≤ R ^ 2 := by
        calc q.ofWithMetric.1 ^ 2 ≤ q.ofWithMetric.1 ^ 2 + q.ofWithMetric.2.1 ^ 2 :=
              le_add_of_nonneg_right (sq_nonneg _)
          _ = cylRad q.ofWithMetric ^ 2 := (cylRad_sq q.ofWithMetric).symm
          _ ≤ R ^ 2 := sq_le_sq' (by linarith [cylRad_nonneg q.ofWithMetric]) hrad
      exact abs_le.mpr (abs_le_of_sq_le_sq' hx2 hR)
    have hy_le : |q.ofWithMetric.2.1| ≤ R := by
      have hy2 : q.ofWithMetric.2.1 ^ 2 ≤ R ^ 2 := by
        calc q.ofWithMetric.2.1 ^ 2 ≤ q.ofWithMetric.1 ^ 2 + q.ofWithMetric.2.1 ^ 2 :=
              le_add_of_nonneg_left (sq_nonneg _)
          _ = cylRad q.ofWithMetric ^ 2 := (cylRad_sq q.ofWithMetric).symm
          _ ≤ R ^ 2 := sq_le_sq' (by linarith [cylRad_nonneg q.ofWithMetric]) hrad
      exact abs_le.mpr (abs_le_of_sq_le_sq' hy2 hR)
    have hhom_eq : hom q = q.ofWithMetric :=
      congrFun (TauCeti.WithMetric.coe_homeomorph (I := 𝓘(ℝ, ℝ × ℝ × ℝ))
        (solitonCartMetric hk hC)) q
    rw [mem_preimage, hhom_eq]
    exact ⟨abs_le.mp hx_le, abs_le.mp hy_le, abs_le.mp hz⟩

/-- `SolitonManifold hk hC` is a proper metric space (`Section 4.2`). -/
theorem properSpace_soliton {k C : ℝ} (hk : 0 < k) (hC : 0 ≤ C) :
    let : MetricSpace (SolitonManifold hk hC) := solitonMetricSpace hk hC
    ProperSpace (SolitonManifold hk hC) := by
  dsimp only
  let _ : MetricSpace (SolitonManifold hk hC) := solitonMetricSpace hk hC
  let p₀ := TauCeti.WithMetric.toWithMetric (solitonCartMetric hk hC) (0, 0, 0)
  refine { isCompact_closedBall := fun q r ↦ ?_ }
  refine (isCompact_closedBall_origin hk hC (dist p₀ q + max r 0)).of_isClosed_subset
    Metric.isClosed_closedBall ?_
  refine Metric.closedBall_subset_closedBall' ?_
  rw [dist_comm q p₀]
  linarith [le_max_left r 0, le_max_right r 0]

/-- `SolitonManifold hk hC` is a complete metric space (`Section 4.2`). -/
theorem completeSpace_soliton {k C : ℝ} (hk : 0 < k) (hC : 0 ≤ C) :
    let : MetricSpace (SolitonManifold hk hC) := solitonMetricSpace hk hC
    CompleteSpace (SolitonManifold hk hC) := by
  dsimp only
  let _ : MetricSpace (SolitonManifold hk hC) := solitonMetricSpace hk hC
  have _ : ProperSpace (SolitonManifold hk hC) := properSpace_soliton hk hC
  exact complete_of_proper

/-- Every maximal geodesic in `SolitonManifold hk hC` is defined for all time (`Theorem 1.1` /
`\label{thm:main}`, via `TauCeti.Manifold.tfae_expDomain_eq_univ`). -/
theorem isGeodesicallyCompleteAt_soliton {k C : ℝ} (hk : 0 < k) (hC : 0 ≤ C) :
    let : MetricSpace (SolitonManifold hk hC) := solitonMetricSpace hk hC
    ∀ q : SolitonManifold hk hC,
      TauCeti.Manifold.IsGeodesicallyCompleteAt 𝓘(ℝ, ℝ × ℝ × ℝ) (SolitonManifold hk hC) q := by
  dsimp only
  let _ : MetricSpace (SolitonManifold hk hC) := solitonMetricSpace hk hC
  have _ : IsRiemannianManifold 𝓘(ℝ, ℝ × ℝ × ℝ) (SolitonManifold hk hC) :=
    isRiemannianManifold_soliton hk hC
  have _ : CompleteSpace (SolitonManifold hk hC) := completeSpace_soliton hk hC
  let p₀ := TauCeti.WithMetric.toWithMetric (solitonCartMetric hk hC) (0, 0, 0)
  exact ((TauCeti.Manifold.tfae_expDomain_eq_univ (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) p₀).out 3 4).mp ‹_›

/-- The Riemannian exponential map at every point `q` of `SolitonManifold hk hC` is defined on the
entire tangent space (`Theorem 1.1` / `\label{thm:main}`). -/
theorem expDomain_eq_univ_soliton {k C : ℝ} (hk : 0 < k) (hC : 0 ≤ C) :
    let : MetricSpace (SolitonManifold hk hC) := solitonMetricSpace hk hC
    ∀ q : SolitonManifold hk hC,
      TauCeti.Manifold.expDomain 𝓘(ℝ, ℝ × ℝ × ℝ) (SolitonManifold hk hC) q = Set.univ := by
  dsimp only
  let _ : MetricSpace (SolitonManifold hk hC) := solitonMetricSpace hk hC
  have _ : IsRiemannianManifold 𝓘(ℝ, ℝ × ℝ × ℝ) (SolitonManifold hk hC) :=
    isRiemannianManifold_soliton hk hC
  have _ : CompleteSpace (SolitonManifold hk hC) := completeSpace_soliton hk hC
  let p₀ := TauCeti.WithMetric.toWithMetric (solitonCartMetric hk hC) (0, 0, 0)
  have hp₀ : TauCeti.Manifold.expDomain 𝓘(ℝ, ℝ × ℝ × ℝ) (SolitonManifold hk hC) p₀ = Set.univ :=
    ((TauCeti.Manifold.tfae_expDomain_eq_univ (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) p₀).out 3 1).mp ‹_›
  exact (TauCeti.Manifold.expDomain_eq_univ_iff_forall (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) p₀).mp hp₀

/-- **Theorem 1.1**: For every `k > 0` and `C ≥ 0`, the explicit profile
`(explicitPhi k C, explicitPsi k C, explicitF k C)` is the unique smooth normalized solution to
the reduced cylindrical steady gradient generalized Ricci soliton system on `[0, ∞)`, extends
smoothly across the `z`-axis to a proper, metrically complete, and geodesically complete
three-dimensional Riemannian manifold `SolitonManifold hk hC`, and converges pointwise as `C → 0⁺`
to the `C = 0` profile `(phiZero k, psiZero k, fZero k)`. -/
theorem theorem_main {k C : ℝ} (hk : 0 < k) (hC : 0 ≤ C) :
    let : MetricSpace (SolitonManifold hk hC) := solitonMetricSpace hk hC
    IsNormalizedCylindricalReducedODE k C
        (explicitPhi k C) (explicitPsi k C) (explicitF k C) ∧
      (∀ {φ ψ f : ℝ → ℝ}, IsNormalizedCylindricalReducedODE k C φ ψ f →
        ∀ {t : ℝ}, 0 ≤ t →
          φ t = explicitPhi k C t ∧ ψ t = explicitPsi k C t ∧ f t = explicitF k C t) ∧
      ProperSpace (SolitonManifold hk hC) ∧
      CompleteSpace (SolitonManifold hk hC) ∧
      (∀ q : SolitonManifold hk hC,
        TauCeti.Manifold.IsGeodesicallyCompleteAt 𝓘(ℝ, ℝ × ℝ × ℝ) (SolitonManifold hk hC) q) ∧
      (∀ t : ℝ, Tendsto (fun C' ↦ (explicitPhi k C' t, explicitPsi k C' t, explicitF k C' t))
        (𝓝[>] 0) (𝓝 (phiZero k t, psiZero k t, fZero k t))) := by
  dsimp only
  let _ : MetricSpace (SolitonManifold hk hC) := solitonMetricSpace hk hC
  exact ⟨isNormalizedCylindricalReducedODE_explicit hk hC,
    fun {φ ψ f} hode {t} ht ↦ eq_explicit_of_isNormalizedCylindricalReducedODE hk hC hode ht,
    properSpace_soliton hk hC,
    completeSpace_soliton hk hC,
    isGeodesicallyCompleteAt_soliton hk hC,
    fun t ↦ tendsto_explicit_nhdsGT_zero hk t⟩

end Papers.arxiv_2606_03983
