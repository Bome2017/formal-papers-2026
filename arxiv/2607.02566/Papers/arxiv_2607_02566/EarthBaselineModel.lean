module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chakshu Baweja, "Earth-baseline VLBI
   restores the observability of a lunar surface station in joint orbit-and-clock
   determination", arXiv:2607.02566 (v1), https://arxiv.org/abs/2607.02566. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Group.Basic
public import Papers.arxiv_2607_02566.InternalDatumDefect

import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Earth-Frame Tie Measurement Models and Fréchet Jacobians

This module defines the two Earth-frame measurement models from Section 3.3
(`sections/02b-theory.tex`) of `arXiv:2607.02566v1`, proves their exact Fréchet derivatives,
and constructs the indirect-tie, direct-VLBI, and combined joint positional Fisher information
matrices:

1. **Surface-station coordinate block** (`stationPosEmbed`): embeds the lunar surface station's
   3-D position coordinates into `PosCoord K`.
2. **Indirect Earth-to-satellite ranging** (`earthSatRangeJacobian`, `hasFDerivAt_earthSatDist`,
   `earthSatRangeFisher`, `indirectTieFisher`): ranges `‖q (satIdx k) - rE e‖` from Earth stations
   `rE : Fin nE → EuclideanSpace ℝ (Fin 3)` to lunar satellites.
3. **Direct Earth-baseline VLBI delay** (`vlbiDelay`, `vlbiJacobian`, `hasFDerivAt_vlbiDelay`,
   `vlbiFisher`, `jointPositionalFisher`): single-epoch range-equivalent geodetic VLBI delays
   `‖q stationIdx - rE b.1.1‖ - ‖q stationIdx - rE b.1.2‖` differenced across Earth baselines.

## Main declarations

* `Papers.«arxiv-2607.02566».stationPosEmbed`: coordinate embedding `Fin 3 → PosCoord K` of the
  lunar surface station's 3-D position block.
* `Papers.«arxiv-2607.02566».EarthSatIdx`, `Papers.«arxiv-2607.02566».earthSatRangeJacobian`,
  `Papers.«arxiv-2607.02566».hasFDerivAt_earthSatDist`,
  `Papers.«arxiv-2607.02566».earthSatRangeFisher`, `Papers.«arxiv-2607.02566».indirectTieFisher`:
  Earth-to-satellite range Jacobian, Fréchet derivative, and indirect-tie Fisher matrix.
* `Papers.«arxiv-2607.02566».EarthPairIdx`, `Papers.«arxiv-2607.02566».vlbiDelay`,
  `Papers.«arxiv-2607.02566».vlbiJacobian`, `Papers.«arxiv-2607.02566».hasFDerivAt_vlbiDelay`,
  `Papers.«arxiv-2607.02566».vlbiFisher`, `Papers.«arxiv-2607.02566».jointPositionalFisher`:
  Earth-baseline VLBI delay observable, Fréchet Jacobian, and full positional Fisher matrix.

## Source correspondence

* `sections/02-methodology.tex`, §2.1 & `sections/02b-theory.tex`, §3.1, §3.3:
  `stationPosEmbed`, `earthSatRangeJacobian`, `hasFDerivAt_earthSatDist`, `indirectTieFisher`,
  `vlbiDelay`, `vlbiJacobian`, `hasFDerivAt_vlbiDelay`, `jointPositionalFisher`.
-/

public section

noncomputable section

open Matrix EuclideanGeometry
open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2607_02566

/-! ### 1. Surface-Station Position Block Embedding -/

/-- Coordinate embedding `a ↦ (stationIdx, a)` of the lunar surface station's 3-D position block
into `PosCoord K`. -/
def stationPosEmbed {K : ℕ} (a : Fin 3) : PosCoord K :=
  (stationIdx, a)

/-- Definitional unfolding of `stationPosEmbed`. -/
theorem stationPosEmbed_def {K : ℕ} :
    (stationPosEmbed (K := K)) = fun a ↦ (stationIdx, a) := by rfl

@[simp, grind =]
theorem stationPosEmbed_apply {K : ℕ} (a : Fin 3) :
    stationPosEmbed (K := K) a = (stationIdx, a) := by rfl

/-- Injectivity of `stationPosEmbed`. -/
theorem injective_stationPosEmbed {K : ℕ} :
    Function.Injective (stationPosEmbed (K := K)) := fun _ _ h ↦ by
  rw [stationPosEmbed_apply, stationPosEmbed_apply] at h
  exact (Prod.mk.inj h).2

/-- Evaluating `posFlatEquiv K u` along `stationPosEmbed` recovers `u stationIdx`. -/
theorem posFlatEquiv_stationPosEmbed {K : ℕ} (u : ClusterPos K) (a : Fin 3) :
    posFlatEquiv K u (stationPosEmbed a) = u stationIdx a := by rfl

/-- Characterization of `IsBlockObservable stationPosEmbed M` in terms of `posFlatEquiv`. -/
theorem isBlockObservable_stationPosEmbed_iff {K : ℕ} (M : Matrix (PosCoord K) (PosCoord K) ℝ) :
    IsBlockObservable stationPosEmbed M ↔
      ∀ u : ClusterPos K, M *ᵥ posFlatEquiv K u = 0 → u stationIdx = 0 := by
  rw [isBlockObservable_iff]
  constructor
  · intro h u hu
    ext a
    simpa only [PiLp.zero_apply, ← posFlatEquiv_stationPosEmbed] using h (posFlatEquiv K u) hu a
  · intro h v hv a
    let u : ClusterPos K := (posFlatEquiv K).symm v
    have hv_eq : posFlatEquiv K u = v := (posFlatEquiv K).apply_symm_apply v
    have hu0 : u stationIdx = 0 := h u (hv_eq.symm ▸ hv)
    calc v (stationPosEmbed a) = posFlatEquiv K u (stationPosEmbed a) := by rw [hv_eq]
      _ = u stationIdx a := by rw [posFlatEquiv_stationPosEmbed]
      _ = 0 := by rw [hu0]; rfl

/-! ### 2. Indirect Tie: Earth-to-Satellite Ranging -/

/-- Index type `(e, k)` of Earth-to-satellite radiometric range observables across `nE` Earth
stations and `K` lunar satellites. -/
abbrev EarthSatIdx (nE K : ℕ) : Type := Fin nE × Fin K

/-- Exact Jacobian `H_ES : Matrix (EarthSatIdx nE K) (PosCoord K) ℝ` of Earth-to-satellite ranges
`q ↦ ‖q (satIdx k) - rE e‖` at cluster configuration `p`. -/
def earthSatRangeJacobian {nE K : ℕ} (p : ClusterPos K)
    (rE : Fin nE → EuclideanSpace ℝ (Fin 3)) : Matrix (EarthSatIdx nE K) (PosCoord K) ℝ :=
  fun ek qa ↦
    if qa.1 = satIdx ek.2 then unitDir (p (satIdx ek.2)) (rE ek.1) qa.2 else 0

/-- Definitional unfolding of `earthSatRangeJacobian`. -/
theorem earthSatRangeJacobian_def {nE K : ℕ} (p : ClusterPos K)
    (rE : Fin nE → EuclideanSpace ℝ (Fin 3)) :
    earthSatRangeJacobian p rE = fun ek qa ↦
      if qa.1 = satIdx ek.2 then unitDir (p (satIdx ek.2)) (rE ek.1) qa.2 else 0 := by rfl

/-- Action of `earthSatRangeJacobian p rE` on a flattened cluster velocity `posFlatEquiv K u`. -/
@[simp, grind =]
theorem earthSatRangeJacobian_mulVec {nE K : ℕ} (p u : ClusterPos K)
    (rE : Fin nE → EuclideanSpace ℝ (Fin 3)) (ek : EarthSatIdx nE K) :
    (earthSatRangeJacobian p rE *ᵥ posFlatEquiv K u) ek =
      ⟪unitDir (p (satIdx ek.2)) (rE ek.1), u (satIdx ek.2)⟫_ℝ := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  have hterm (q : ClusterIdx K) :
      (∑ a : Fin 3, earthSatRangeJacobian p rE ek (q, a) * posFlatEquiv K u (q, a)) =
        if q = satIdx ek.2 then ⟪unitDir (p (satIdx ek.2)) (rE ek.1), u q⟫_ℝ else 0 := by
    simp only [earthSatRangeJacobian_def, posFlatEquiv_apply]
    split_ifs with hq <;>
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Exact Fréchet derivative of the Earth-to-satellite range `q ↦ ‖q (satIdx ek.2) - rE ek.1‖`
at `p` whenever `p (satIdx ek.2) ≠ rE ek.1`. -/
theorem hasFDerivAt_earthSatDist {nE K : ℕ} (p : ClusterPos K)
    (rE : Fin nE → EuclideanSpace ℝ (Fin 3)) (ek : EarthSatIdx nE K)
    (hne : p (satIdx ek.2) ≠ rE ek.1) :
    HasFDerivAt (fun q : ClusterPos K ↦ ‖q (satIdx ek.2) - rE ek.1‖)
      ((LinearMap.toContinuousLinearMap
        ((LinearMap.proj ek).comp
          ((earthSatRangeJacobian p rE).mulVecLin.comp (posFlatEquiv K).toLinearMap))) :
          ClusterPos K →L[ℝ] ℝ) p := by
  let projSat : ClusterPos K →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ClusterIdx K ↦
      EuclideanSpace ℝ (Fin 3)) (satIdx ek.2)
  have hproj : HasFDerivAt (fun q : ClusterPos K ↦ q (satIdx ek.2) - rE ek.1) projSat p :=
    projSat.hasFDerivAt.sub_const (rE ek.1)
  have hnorm : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖)
      (‖p (satIdx ek.2) - rE ek.1‖⁻¹ • innerSL ℝ (p (satIdx ek.2) - rE ek.1))
      (p (satIdx ek.2) - rE ek.1) :=
    TauCeti.hasFDerivAt_norm_of_ne (sub_ne_zero.mpr hne)
  refine (hnorm.comp p hproj).congr_fderiv ?_
  ext u
  have hlhs : ((‖p (satIdx ek.2) - rE ek.1‖⁻¹ • innerSL ℝ (p (satIdx ek.2) - rE ek.1)).comp
      projSat) u =
      ⟪unitDir (p (satIdx ek.2)) (rE ek.1), u (satIdx ek.2)⟫_ℝ := by
    simp only [projSat, ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.proj_apply, innerSL_apply_apply, smul_eq_mul, unitDir_def,
      real_inner_smul_left]
  have hrhs : (LinearMap.toContinuousLinearMap
      ((LinearMap.proj ek).comp
        ((earthSatRangeJacobian p rE).mulVecLin.comp (posFlatEquiv K).toLinearMap))) u =
      (earthSatRangeJacobian p rE *ᵥ posFlatEquiv K u) ek := rfl
  rw [hlhs, hrhs, earthSatRangeJacobian_mulVec]

/-- Fisher information matrix `M_ES = H_ESᵀ W_ES H_ES` of Earth-to-satellite ranging. -/
def earthSatRangeFisher {nE K : ℕ} (p : ClusterPos K)
    (rE : Fin nE → EuclideanSpace ℝ (Fin 3)) (w : EarthSatIdx nE K → ℝ) :
    Matrix (PosCoord K) (PosCoord K) ℝ :=
  fisherMatrix (earthSatRangeJacobian p rE) w

/-- Definitional unfolding of `earthSatRangeFisher`. -/
theorem earthSatRangeFisher_def {nE K : ℕ} (p : ClusterPos K)
    (rE : Fin nE → EuclideanSpace ℝ (Fin 3)) (w : EarthSatIdx nE K → ℝ) :
    earthSatRangeFisher p rE w = fisherMatrix (earthSatRangeJacobian p rE) w := by rfl

/-- Combined range-only (indirect-tie) positional Fisher information matrix
`M_indirect = internalRangeFisher p w_int + earthSatRangeFisher p rE w_es`. -/
def indirectTieFisher {nE K : ℕ} (p : ClusterPos K)
    (rE : Fin nE → EuclideanSpace ℝ (Fin 3)) (w_int : PairIdx K → ℝ)
    (w_es : EarthSatIdx nE K → ℝ) : Matrix (PosCoord K) (PosCoord K) ℝ :=
  internalRangeFisher p w_int + earthSatRangeFisher p rE w_es

/-- Definitional unfolding of `indirectTieFisher`. -/
theorem indirectTieFisher_def {nE K : ℕ} (p : ClusterPos K)
    (rE : Fin nE → EuclideanSpace ℝ (Fin 3)) (w_int : PairIdx K → ℝ)
    (w_es : EarthSatIdx nE K → ℝ) :
    indirectTieFisher p rE w_int w_es =
      internalRangeFisher p w_int + earthSatRangeFisher p rE w_es := by rfl

/-- Positive semidefiniteness of `indirectTieFisher` for nonnegative weights. -/
theorem posSemidef_indirectTieFisher {nE K : ℕ} (p : ClusterPos K)
    (rE : Fin nE → EuclideanSpace ℝ (Fin 3)) {w_int : PairIdx K → ℝ}
    {w_es : EarthSatIdx nE K → ℝ} (hw_int : ∀ e, 0 ≤ w_int e) (hw_es : ∀ ek, 0 ≤ w_es ek) :
    (indirectTieFisher p rE w_int w_es).PosSemidef := by
  rw [indirectTieFisher_def, internalRangeFisher_def, earthSatRangeFisher_def]
  exact (posSemidef_fisherMatrix _ hw_int).add (posSemidef_fisherMatrix _ hw_es)

/-! ### 3. Direct Tie: Earth-Baseline Geodetic VLBI Delay -/

/-- Index type of oriented Earth-station baselines `(e₁, e₂)` with `e₁ < e₂`. -/
abbrev EarthPairIdx (nE : ℕ) : Type := {b : Fin nE × Fin nE // b.1 < b.2}

/-- Exact range-equivalent Earth-baseline geodetic VLBI delay observable
`‖q stationIdx - rE b.1.1‖ - ‖q stationIdx - rE b.1.2‖` to the lunar surface station beacon. -/
def vlbiDelay {nE K : ℕ} (rE : Fin nE → EuclideanSpace ℝ (Fin 3))
    (b : EarthPairIdx nE) (q : ClusterPos K) : ℝ :=
  ‖q stationIdx - rE b.1.1‖ - ‖q stationIdx - rE b.1.2‖

/-- Definitional unfolding of `vlbiDelay`. -/
theorem vlbiDelay_def {nE K : ℕ} (rE : Fin nE → EuclideanSpace ℝ (Fin 3))
    (b : EarthPairIdx nE) (q : ClusterPos K) :
    vlbiDelay rE b q = ‖q stationIdx - rE b.1.1‖ - ‖q stationIdx - rE b.1.2‖ := by rfl

@[simp, grind =]
theorem vlbiDelay_apply {nE K : ℕ} (rE : Fin nE → EuclideanSpace ℝ (Fin 3))
    (b : EarthPairIdx nE) (q : ClusterPos K) :
    vlbiDelay rE b q = ‖q stationIdx - rE b.1.1‖ - ‖q stationIdx - rE b.1.2‖ := by rfl

/-- Exact Jacobian `H_VLBI : Matrix (EarthPairIdx nE) (PosCoord K) ℝ` of Earth-baseline VLBI
delays at `p`, supported purely on the surface station's position coordinates. -/
def vlbiJacobian {nE K : ℕ} (p : ClusterPos K)
    (rE : Fin nE → EuclideanSpace ℝ (Fin 3)) : Matrix (EarthPairIdx nE) (PosCoord K) ℝ :=
  fun b qa ↦
    if qa.1 = stationIdx then
      (unitDir (p stationIdx) (rE b.1.1) - unitDir (p stationIdx) (rE b.1.2)) qa.2
    else 0

/-- Definitional unfolding of `vlbiJacobian`. -/
theorem vlbiJacobian_def {nE K : ℕ} (p : ClusterPos K)
    (rE : Fin nE → EuclideanSpace ℝ (Fin 3)) :
    vlbiJacobian p rE = fun b qa ↦
      if qa.1 = stationIdx then
        (unitDir (p stationIdx) (rE b.1.1) - unitDir (p stationIdx) (rE b.1.2)) qa.2
      else 0 := by rfl

/-- Action of `vlbiJacobian p rE` on a flattened cluster velocity `posFlatEquiv K u`: depends
solely on `u stationIdx`, independent of all satellite velocities. -/
@[simp, grind =]
theorem vlbiJacobian_mulVec {nE K : ℕ} (p u : ClusterPos K)
    (rE : Fin nE → EuclideanSpace ℝ (Fin 3)) (b : EarthPairIdx nE) :
    (vlbiJacobian p rE *ᵥ posFlatEquiv K u) b =
      ⟪unitDir (p stationIdx) (rE b.1.1) - unitDir (p stationIdx) (rE b.1.2),
        u stationIdx⟫_ℝ := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  have hterm (q : ClusterIdx K) :
      (∑ a : Fin 3, vlbiJacobian p rE b (q, a) * posFlatEquiv K u (q, a)) =
        if q = stationIdx then
          ⟪unitDir (p stationIdx) (rE b.1.1) - unitDir (p stationIdx) (rE b.1.2), u q⟫_ℝ
        else 0 := by
    simp only [vlbiJacobian_def, posFlatEquiv_apply]
    split_ifs with hq <;>
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Exact Fréchet derivative of `vlbiDelay rE b` at `p` when the lunar station does not coincide
with either Earth baseline endpoint. -/
theorem hasFDerivAt_vlbiDelay {nE K : ℕ} (p : ClusterPos K)
    (rE : Fin nE → EuclideanSpace ℝ (Fin 3)) (b : EarthPairIdx nE)
    (hne₁ : p stationIdx ≠ rE b.1.1) (hne₂ : p stationIdx ≠ rE b.1.2) :
    HasFDerivAt (vlbiDelay rE b)
      ((LinearMap.toContinuousLinearMap
        ((LinearMap.proj b).comp
          ((vlbiJacobian p rE).mulVecLin.comp (posFlatEquiv K).toLinearMap))) :
          ClusterPos K →L[ℝ] ℝ) p := by
  let projSt : ClusterPos K →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ClusterIdx K ↦
      EuclideanSpace ℝ (Fin 3)) stationIdx
  have hproj (y : EuclideanSpace ℝ (Fin 3)) :
      HasFDerivAt (fun q : ClusterPos K ↦ q stationIdx - y) projSt p :=
    projSt.hasFDerivAt.sub_const y
  let L₁ : ClusterPos K →L[ℝ] ℝ :=
    (‖p stationIdx - rE b.1.1‖⁻¹ • innerSL ℝ (p stationIdx - rE b.1.1)).comp projSt
  let L₂ : ClusterPos K →L[ℝ] ℝ :=
    (‖p stationIdx - rE b.1.2‖⁻¹ • innerSL ℝ (p stationIdx - rE b.1.2)).comp projSt
  have hnorm₁ : HasFDerivAt (fun q : ClusterPos K ↦ ‖q stationIdx - rE b.1.1‖) L₁ p :=
    (TauCeti.hasFDerivAt_norm_of_ne (sub_ne_zero.mpr hne₁)).comp p (hproj (rE b.1.1))
  have hnorm₂ : HasFDerivAt (fun q : ClusterPos K ↦ ‖q stationIdx - rE b.1.2‖) L₂ p :=
    (TauCeti.hasFDerivAt_norm_of_ne (sub_ne_zero.mpr hne₂)).comp p (hproj (rE b.1.2))
  have hsub : HasFDerivAt (vlbiDelay rE b) (L₁ - L₂) p := by
    have heq : vlbiDelay rE b =
        fun q : ClusterPos K ↦ ‖q stationIdx - rE b.1.1‖ - ‖q stationIdx - rE b.1.2‖ := by
      ext q; exact vlbiDelay_def rE b q
    rw [heq]
    exact hnorm₁.sub hnorm₂
  refine hsub.congr_fderiv ?_
  ext u
  have hlhs : (L₁ - L₂) u =
      ⟪unitDir (p stationIdx) (rE b.1.1) - unitDir (p stationIdx) (rE b.1.2),
        u stationIdx⟫_ℝ := by
    simp only [L₁, L₂, projSt, sub_apply, ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.proj_apply, innerSL_apply_apply, smul_eq_mul, unitDir_def,
      inner_sub_left, real_inner_smul_left]
  have hrhs : (LinearMap.toContinuousLinearMap
      ((LinearMap.proj b).comp
        ((vlbiJacobian p rE).mulVecLin.comp (posFlatEquiv K).toLinearMap))) u =
      (vlbiJacobian p rE *ᵥ posFlatEquiv K u) b := rfl
  rw [hlhs, hrhs, vlbiJacobian_mulVec]

/-- Fisher information matrix `M_VLBI = H_VLBIᵀ W_VLBI H_VLBI` of Earth-baseline VLBI delays. -/
def vlbiFisher {nE K : ℕ} (p : ClusterPos K)
    (rE : Fin nE → EuclideanSpace ℝ (Fin 3)) (w : EarthPairIdx nE → ℝ) :
    Matrix (PosCoord K) (PosCoord K) ℝ :=
  fisherMatrix (vlbiJacobian p rE) w

/-- Definitional unfolding of `vlbiFisher`. -/
theorem vlbiFisher_def {nE K : ℕ} (p : ClusterPos K)
    (rE : Fin nE → EuclideanSpace ℝ (Fin 3)) (w : EarthPairIdx nE → ℝ) :
    vlbiFisher p rE w = fisherMatrix (vlbiJacobian p rE) w := by rfl

/-- Positive semidefiniteness of `vlbiFisher` for nonnegative weights. -/
theorem posSemidef_vlbiFisher {nE K : ℕ} (p : ClusterPos K)
    (rE : Fin nE → EuclideanSpace ℝ (Fin 3)) {w : EarthPairIdx nE → ℝ}
    (hw : ∀ b, 0 ≤ w b) : (vlbiFisher p rE w).PosSemidef := by
  rw [vlbiFisher_def]
  exact posSemidef_fisherMatrix _ hw

/-- Full joint positional Fisher information matrix combining lunar-local ranges,
Earth-to-satellite ranges, and Earth-baseline VLBI delays:
`M_joint = indirectTieFisher p rE w_int w_es + vlbiFisher p rE w_vlbi`. -/
def jointPositionalFisher {nE K : ℕ} (p : ClusterPos K)
    (rE : Fin nE → EuclideanSpace ℝ (Fin 3)) (w_int : PairIdx K → ℝ)
    (w_es : EarthSatIdx nE K → ℝ) (w_vlbi : EarthPairIdx nE → ℝ) :
    Matrix (PosCoord K) (PosCoord K) ℝ :=
  indirectTieFisher p rE w_int w_es + vlbiFisher p rE w_vlbi

/-- Definitional unfolding of `jointPositionalFisher`. -/
theorem jointPositionalFisher_def {nE K : ℕ} (p : ClusterPos K)
    (rE : Fin nE → EuclideanSpace ℝ (Fin 3)) (w_int : PairIdx K → ℝ)
    (w_es : EarthSatIdx nE K → ℝ) (w_vlbi : EarthPairIdx nE → ℝ) :
    jointPositionalFisher p rE w_int w_es w_vlbi =
      indirectTieFisher p rE w_int w_es + vlbiFisher p rE w_vlbi := by rfl

/-- Positive semidefiniteness of `jointPositionalFisher` for nonnegative weights. -/
theorem posSemidef_jointPositionalFisher {nE K : ℕ} (p : ClusterPos K)
    (rE : Fin nE → EuclideanSpace ℝ (Fin 3)) {w_int : PairIdx K → ℝ}
    {w_es : EarthSatIdx nE K → ℝ} {w_vlbi : EarthPairIdx nE → ℝ}
    (hw_int : ∀ e, 0 ≤ w_int e) (hw_es : ∀ ek, 0 ≤ w_es ek)
    (hw_vlbi : ∀ b, 0 ≤ w_vlbi b) :
    (jointPositionalFisher p rE w_int w_es w_vlbi).PosSemidef :=
  (posSemidef_indirectTieFisher p rE hw_int hw_es).add (posSemidef_vlbiFisher p rE hw_vlbi)

end Papers.arxiv_2607_02566
