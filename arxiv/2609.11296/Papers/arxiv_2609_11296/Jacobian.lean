module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos Caravaca Gallego, Pini Gurfil,
   Hector Rotstein, "Geometric Analysis of Doppler-Based Navigation with Low Earth Orbit
   Satellites", arXiv:2609.11296 (v1), https://arxiv.org/abs/2609.11296. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.BorderedGram
public import Papers.arxiv_2609_11296.Kinematics

import Mathlib.Tactic

/-!
# Doppler Measurement Jacobians, Permutation Invariance, and Frame Symmetry

Formalization of Sections 2.1, 2.2, and 4.1 (measurement Jacobians, pseudorange GDOP
determinant--adjugate identity, column-reordering invariance, column sign-flip invariance, and
3D orthogonal frame rotation invariance) of Carlos Caravaca Gallego, Pini Gurfil, and Hector
Rotstein, *Geometric Analysis of Doppler-Based Navigation with Low Earth Orbit Satellites*
(`arXiv:2609.11296v1`).

## Main declarations

* `Papers.arxiv_2609_11296.State7`, `Papers.arxiv_2609_11296.State8`,
  `Papers.arxiv_2609_11296.UnpermutedState8`,
  `Papers.arxiv_2609_11296.state8ToUnpermuted`,
  `Papers.arxiv_2609_11296.Constellation`, `Constellation.ofHeading`.
* `Constellation.posBlock`, `Constellation.posBlockRef`, `Constellation.velBlock`,
  `Constellation.clockDriftCol`, `Constellation.clockBiasCol`, `Constellation.clockBiasColRef`,
  `Constellation.jacobian7`, `Constellation.jacobian7Ref`, `Constellation.jacobian8`,
  `Constellation.jacobian8Ref`, `Constellation.unpermutedJacobian8`,
  `Constellation.unpermutedJacobian8Ref`, `Constellation.pseudorangeJacobian`.
* `Constellation.gram7`, `Constellation.gram7Ref`, `Constellation.gram8`,
  `Constellation.gram8Ref`, `Constellation.unpermutedGram8`,
  `Constellation.unpermutedGram8Ref`, `Constellation.pseudorangeGram`, `Constellation.cov7`,
  `Constellation.cov8`, `Constellation.gdopSq7`, `Constellation.gdopSq8`,
  `Constellation.gdop7`, `Constellation.gdop8`, `Constellation.pseudorangeGdopSq`,
  `Constellation.pseudorangeGdop`.
* `Constellation.unpermutedJacobian8_submatrix_eq_jacobian8`,
  `Constellation.trace_inv_unpermutedGram8_eq_gdopSq8`,
  `Constellation.trace_inv_unpermutedGram8Ref_eq_trace_inv_gram8Ref`,
  `Constellation.pseudorangeGdopSq_eq_trace_adjugate_div_det`,
  `Constellation.pseudorangeGdop_eq_sqrt_trace_adjugate_div_det`.

## Source correspondence

All references are to `main.tex` (`arXiv:2609.11296v1`):
* Section 2.1 (`\label{eq:jacobian}`) and Section 3.1 (`\label{eq:psi_app}`,
  `\label{eq:8state_row}`):
  `Constellation`, `Constellation.ofHeading`, `Constellation.unpermutedJacobian8`,
  `Constellation.unpermutedJacobian8Ref`.
* Section 2.2 (`\label{eq:gdop_det}`):
  `Constellation.pseudorangeJacobian`,
  `Constellation.pseudorangeGdopSq_eq_trace_adjugate_div_det`,
  `Constellation.pseudorangeGdop_eq_sqrt_trace_adjugate_div_det`.
* Section 4.1 (`\label{subsec:formulations}`):
  `Constellation.jacobian7`, `Constellation.jacobian8`,
  `Constellation.trace_inv_unpermutedGram8_eq_gdopSq8`,
  `Constellation.trace_inv_unpermutedGram8Ref_eq_trace_inv_gram8Ref`.
-/

public section

noncomputable section

open scoped Matrix

namespace Papers.arxiv_2609_11296

/-! ### 1. State-index partitioning and column-order equivalence -/

/-- Seven-state index type partitioning `(position : Fin 3) ⊕ (velocity : Fin 3) ⊕ (drift : Unit)`.
-/
abbrev State7 : Type := (Fin 3 ⊕ Fin 3) ⊕ Unit

/-- Eight-state index type ordered as `[H_7 | c]` with clock bias in the eighth position. -/
abbrev State8 : Type := State7 ⊕ Unit

/-- Unpermuted eight-state index type ordered as `[A_p | A_b | A_v | A_d]`. -/
abbrev UnpermutedState8 : Type := ((Fin 3 ⊕ Unit) ⊕ Fin 3) ⊕ Unit

/-- Canonical permutation equivalence mapping `State8` (`[A_p | A_v | A_d | A_b]`) to
`UnpermutedState8` (`[A_p | A_b | A_v | A_d]`). -/
def state8ToUnpermuted : State8 ≃ UnpermutedState8 where
  toFun
    | Sum.inl (Sum.inl (Sum.inl p)) => Sum.inl (Sum.inl (Sum.inl p))
    | Sum.inl (Sum.inl (Sum.inr v)) => Sum.inl (Sum.inr v)
    | Sum.inl (Sum.inr ()) => Sum.inr ()
    | Sum.inr () => Sum.inl (Sum.inl (Sum.inr ()))
  invFun
    | Sum.inl (Sum.inl (Sum.inl p)) => Sum.inl (Sum.inl (Sum.inl p))
    | Sum.inl (Sum.inl (Sum.inr ())) => Sum.inr ()
    | Sum.inl (Sum.inr v) => Sum.inl (Sum.inl (Sum.inr v))
    | Sum.inr () => Sum.inl (Sum.inr ())
  left_inv x := by rcases x with ((p | v) | ⟨⟩) | ⟨⟩ <;> rfl
  right_inv x := by rcases x with ((p | ⟨⟩) | v) | ⟨⟩ <;> rfl

@[simp, grind =]
theorem state8ToUnpermuted_pos (p : Fin 3) :
    state8ToUnpermuted (Sum.inl (Sum.inl (Sum.inl p))) =
      Sum.inl (Sum.inl (Sum.inl p)) := by rfl

@[simp, grind =]
theorem state8ToUnpermuted_vel (v : Fin 3) :
    state8ToUnpermuted (Sum.inl (Sum.inl (Sum.inr v))) = Sum.inl (Sum.inr v) := by rfl

@[simp, grind =]
theorem state8ToUnpermuted_drift (u : Unit) :
    state8ToUnpermuted (Sum.inl (Sum.inr u)) = Sum.inr u := by rfl

@[simp, grind =]
theorem state8ToUnpermuted_bias (u : Unit) :
    state8ToUnpermuted (Sum.inr u) = Sum.inl (Sum.inl (Sum.inr u)) := by rfl

@[simp, grind =]
theorem state8ToUnpermuted_symm_pos (p : Fin 3) :
    state8ToUnpermuted.symm (Sum.inl (Sum.inl (Sum.inl p))) =
      Sum.inl (Sum.inl (Sum.inl p)) := by rfl

@[simp, grind =]
theorem state8ToUnpermuted_symm_bias (u : Unit) :
    state8ToUnpermuted.symm (Sum.inl (Sum.inl (Sum.inr u))) = Sum.inr u := by rfl

@[simp, grind =]
theorem state8ToUnpermuted_symm_vel (v : Fin 3) :
    state8ToUnpermuted.symm (Sum.inl (Sum.inr v)) =
      Sum.inl (Sum.inl (Sum.inr v)) := by rfl

@[simp, grind =]
theorem state8ToUnpermuted_symm_drift (u : Unit) :
    state8ToUnpermuted.symm (Sum.inr u) = Sum.inl (Sum.inr u) := by rfl

/-! ### 2. Sky-plane heading projections and circular LEO constellation structure -/

/-- Projection of `skyHeadingUnit elev azim heading` onto the along-track unit vector
`skyAlongTrackUnit` equals `Real.cos heading` whenever `skyHorizScale elev azim ≠ 0`. -/
theorem skyHeadingUnit_dot_skyAlongTrackUnit {elev azim : ℝ}
    (h : skyHorizScale elev azim ≠ 0) (heading : ℝ) :
    skyHeadingUnit elev azim heading ⬝ᵥ skyAlongTrackUnit elev azim = Real.cos heading := by
  rw [skyHeadingUnit_def, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul,
    smul_eq_mul, skyAlongTrackUnit_dot_self h,
    dotProduct_comm (skyCrossTrackUnit elev azim) (skyAlongTrackUnit elev azim),
    skyAlongTrackUnit_dot_skyCrossTrackUnit]
  ring

/-- Projection of `skyHeadingUnit elev azim heading` onto the cross-track unit vector
`skyCrossTrackUnit` equals `Real.sin heading` whenever `skyHorizScale elev azim ≠ 0`. -/
theorem skyHeadingUnit_dot_skyCrossTrackUnit {elev azim : ℝ}
    (h : skyHorizScale elev azim ≠ 0) (heading : ℝ) :
    skyHeadingUnit elev azim heading ⬝ᵥ skyCrossTrackUnit elev azim = Real.sin heading := by
  rw [skyHeadingUnit_def, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul,
    smul_eq_mul, skyAlongTrackUnit_dot_skyCrossTrackUnit, skyCrossTrackUnit_dot_self h]
  ring

/-- An `N`-satellite visible circular LEO constellation over a spherical Earth of radius
`earthRadius > 0`, recording each satellite's circular orbital radius `a_orb^j > R_E`, topocentric
elevation `ε^j`, azimuth `α^j`, velocity--LOS aspect angle `χ^j`, and unit apparent sky-motion
direction `u^j ⊥ ρ̂^j`. -/
@[ext]
structure Constellation (N : ℕ) where
  /-- Spherical Earth radius `R_E > 0`. -/
  earthRadius : ℝ
  /-- Strict positivity of Earth radius `R_E`. -/
  earthRadius_pos : 0 < earthRadius
  /-- Circular orbital radius `a_orb^j` of each visible satellite `j`. -/
  orbitalRadius : Fin N → ℝ
  /-- Each circular orbit lies strictly above Earth's surface: `R_E < a_orb^j`. -/
  earthRadius_lt_orbitalRadius : ∀ j : Fin N, earthRadius < orbitalRadius j
  /-- Topocentric elevation angle `ε^j` of each visible satellite `j`. -/
  elev : Fin N → ℝ
  /-- Topocentric azimuth angle `α^j` of each visible satellite `j`. -/
  azim : Fin N → ℝ
  /-- Velocity--LOS aspect angle `χ^j` of each visible satellite `j`. -/
  aspectAngle : Fin N → ℝ
  /-- Apparent sky-motion unit direction vector `u^j = cos ψ^j n^j + sin ψ^j e^j` for each
  satellite `j`. -/
  losRateUnit : Fin N → Fin 3 → ℝ
  /-- Every satellite in the visible constellation lies on or above the local horizon:
  `0 ≤ sin ε^j`. -/
  sin_elev_nonneg : ∀ j : Fin N, 0 ≤ Real.sin (elev j)
  /-- Each apparent sky-motion vector has unit Euclidean norm. -/
  losRateUnit_dot_self : ∀ j : Fin N, losRateUnit j ⬝ᵥ losRateUnit j = 1
  /-- Each apparent sky-motion vector is orthogonal to the line-of-sight unit vector. -/
  losRateUnit_dot_losUnit : ∀ j : Fin N, losRateUnit j ⬝ᵥ losUnitVec (elev j) (azim j) = 0

namespace Constellation

/-- Construct a `Constellation N` from apparent sky-heading angles `heading : Fin N → ℝ` via
`skyHeadingUnit (elev j) (azim j) (heading j)` away from the due-north/due-south horizon
(`skyHorizScale (elev j) (azim j) ≠ 0`). -/
def ofHeading {N : ℕ} (earthRadius : ℝ) (earthRadius_pos : 0 < earthRadius)
    (orbitalRadius : Fin N → ℝ)
    (earthRadius_lt_orbitalRadius : ∀ j : Fin N, earthRadius < orbitalRadius j)
    (elev azim aspectAngle heading : Fin N → ℝ)
    (sin_elev_nonneg : ∀ j : Fin N, 0 ≤ Real.sin (elev j))
    (hHoriz : ∀ j : Fin N, skyHorizScale (elev j) (azim j) ≠ 0) : Constellation N where
  earthRadius := earthRadius
  earthRadius_pos := earthRadius_pos
  orbitalRadius := orbitalRadius
  earthRadius_lt_orbitalRadius := earthRadius_lt_orbitalRadius
  elev := elev
  azim := azim
  aspectAngle := aspectAngle
  losRateUnit := fun j ↦ skyHeadingUnit (elev j) (azim j) (heading j)
  sin_elev_nonneg := sin_elev_nonneg
  losRateUnit_dot_self j := skyHeadingUnit_dot_self (hHoriz j) (heading j)
  losRateUnit_dot_losUnit j := skyHeadingUnit_dot_losUnit (elev j) (azim j) (heading j)

@[simp, grind =]
theorem ofHeading_losRateUnit {N : ℕ} (earthRadius : ℝ) (earthRadius_pos : 0 < earthRadius)
    (orbitalRadius : Fin N → ℝ)
    (earthRadius_lt_orbitalRadius : ∀ j : Fin N, earthRadius < orbitalRadius j)
    (elev azim aspectAngle heading : Fin N → ℝ)
    (sin_elev_nonneg : ∀ j : Fin N, 0 ≤ Real.sin (elev j))
    (hHoriz : ∀ j : Fin N, skyHorizScale (elev j) (azim j) ≠ 0) (j : Fin N) :
    (ofHeading earthRadius earthRadius_pos orbitalRadius earthRadius_lt_orbitalRadius elev azim
        aspectAngle heading sin_elev_nonneg hHoriz).losRateUnit j =
      skyHeadingUnit (elev j) (azim j) (heading j) := by rfl

variable {N : ℕ} (C : Constellation N)

/-! ### 3. Measurement Jacobian blocks and Gram/covariance matrices -/

/-- Sine of the elevation angle `z^j = sin ε^j ∈ [0, 1]` for satellite `j`. -/
def elevSin (j : Fin N) : ℝ :=
  Real.sin (C.elev j)

/-- Definitional equation for `Constellation.elevSin`. -/
theorem elevSin_def (j : Fin N) : C.elevSin j = Real.sin (C.elev j) := by rfl

/-- Bounds `0 ≤ C.elevSin j ≤ 1` for every visible satellite `j`. -/
theorem elevSin_mem_Icc (j : Fin N) : 0 ≤ C.elevSin j ∧ C.elevSin j ≤ 1 :=
  ⟨C.sin_elev_nonneg j, Real.sin_le_one (C.elev j)⟩

/-- Altitude ratio `β^j = R_E / a_orb^j ∈ (0, 1)` for satellite `j`. -/
def beta (j : Fin N) : ℝ :=
  C.earthRadius / C.orbitalRadius j

/-- Definitional equation for `Constellation.beta`. -/
theorem beta_def (j : Fin N) : C.beta j = C.earthRadius / C.orbitalRadius j := by rfl

/-- Bounds `0 < C.beta j < 1` for every circular LEO satellite `j`. -/
theorem beta_mem_Ioo (j : Fin N) : 0 < C.beta j ∧ C.beta j < 1 :=
  have hR : 0 < C.orbitalRadius j := C.earthRadius_pos.trans (C.earthRadius_lt_orbitalRadius j)
  ⟨div_pos C.earthRadius_pos hR, (div_lt_one hR).mpr (C.earthRadius_lt_orbitalRadius j)⟩

/-- Per-satellite normalized clock-bias sensitivity column `c^j = c(z^j; β^j, χ^j)`. -/
def clockBiasCol (j : Fin N) : ℝ :=
  clockBiasSensitivity (C.elevSin j) (C.beta j) (C.aspectAngle j)

/-- Definitional equation for `Constellation.clockBiasCol`. -/
theorem clockBiasCol_def (j : Fin N) :
    C.clockBiasCol j = clockBiasSensitivity (C.elevSin j) (C.beta j) (C.aspectAngle j) := by rfl

/-- Common-reference-normalized clock-bias column
`c_ref^j = (η(μ, a_orb^j, R_E) / η_ref) * c(z^j; β^j, χ^j)` relative to reference clock scale
`etaRef`. -/
def clockBiasColRef (gravParam etaRef : ℝ) (j : Fin N) : ℝ :=
  (clockScale gravParam (C.orbitalRadius j) C.earthRadius / etaRef) * C.clockBiasCol j

/-- Definitional equation for `Constellation.clockBiasColRef`. -/
theorem clockBiasColRef_def (gravParam etaRef : ℝ) (j : Fin N) :
    C.clockBiasColRef gravParam etaRef j =
      (clockScale gravParam (C.orbitalRadius j) C.earthRadius / etaRef) * C.clockBiasCol j := by
  rfl

/-- `N × 3` position Jacobian block `A_p` whose `j`th row is `S̃^j * (u^j)ᵀ` (per-satellite
normalization). -/
def posBlock : Matrix (Fin N) (Fin 3) ℝ :=
  Matrix.of fun j k ↦
    normLosRate (C.elevSin j) (C.beta j) (C.aspectAngle j) * C.losRateUnit j k

/-- Definitional equation for `Constellation.posBlock`. -/
theorem posBlock_def :
    C.posBlock = Matrix.of fun j k ↦
      normLosRate (C.elevSin j) (C.beta j) (C.aspectAngle j) * C.losRateUnit j k := by rfl

@[simp, grind =]
theorem posBlock_apply (j : Fin N) (k : Fin 3) :
    C.posBlock j k =
      normLosRate (C.elevSin j) (C.beta j) (C.aspectAngle j) * C.losRateUnit j k := by rfl

/-- `N × 3` position Jacobian block `A_p,ref` rescaled by `γ(μ, a_orb^j, R_E) / gammaRef`. -/
def posBlockRef (gravParam gammaRef : ℝ) : Matrix (Fin N) (Fin 3) ℝ :=
  Matrix.of fun j k ↦
    (posScale gravParam (C.orbitalRadius j) C.earthRadius / gammaRef) *
      normLosRate (C.elevSin j) (C.beta j) (C.aspectAngle j) * C.losRateUnit j k

/-- Definitional equation for `Constellation.posBlockRef`. -/
theorem posBlockRef_def (gravParam gammaRef : ℝ) :
    C.posBlockRef gravParam gammaRef = Matrix.of fun j k ↦
      (posScale gravParam (C.orbitalRadius j) C.earthRadius / gammaRef) *
        normLosRate (C.elevSin j) (C.beta j) (C.aspectAngle j) * C.losRateUnit j k := by rfl

@[simp, grind =]
theorem posBlockRef_apply (gravParam gammaRef : ℝ) (j : Fin N) (k : Fin 3) :
    C.posBlockRef gravParam gammaRef j k =
      (posScale gravParam (C.orbitalRadius j) C.earthRadius / gammaRef) *
        normLosRate (C.elevSin j) (C.beta j) (C.aspectAngle j) * C.losRateUnit j k := by rfl

/-- `N × 3` velocity Jacobian block `A_v` whose `j`th row is `(losUnitVec ε^j α^j)ᵀ`. -/
def velBlock : Matrix (Fin N) (Fin 3) ℝ :=
  Matrix.of fun j k ↦ losUnitVec (C.elev j) (C.azim j) k

/-- Definitional equation for `Constellation.velBlock`. -/
theorem velBlock_def :
    C.velBlock = Matrix.of fun j k ↦ losUnitVec (C.elev j) (C.azim j) k := by rfl

@[simp, grind =]
theorem velBlock_apply (j : Fin N) (k : Fin 3) :
    C.velBlock j k = losUnitVec (C.elev j) (C.azim j) k := by rfl

/-- Each row `j` of `C.posBlock` has squared Euclidean norm `normLosRate z^j β^j χ^j ^ 2`. -/
theorem posBlock_row_dot_self (j : Fin N) :
    (fun k ↦ C.posBlock j k) ⬝ᵥ (fun k ↦ C.posBlock j k) =
      normLosRate (C.elevSin j) (C.beta j) (C.aspectAngle j) ^ 2 := by
  set s : ℝ := normLosRate (C.elevSin j) (C.beta j) (C.aspectAngle j)
  have hrow : (fun k ↦ C.posBlock j k) = s • C.losRateUnit j := by
    ext k
    exact C.posBlock_apply j k
  rw [hrow, smul_dotProduct, dotProduct_smul, C.losRateUnit_dot_self j, smul_eq_mul,
    smul_eq_mul, mul_one, sq]

/-- Each row `j` of `C.posBlock` is orthogonal to row `j` of `C.velBlock`. -/
theorem posBlock_row_dot_velBlock_row (j : Fin N) :
    (fun k ↦ C.posBlock j k) ⬝ᵥ (fun k ↦ C.velBlock j k) = 0 := by
  set s : ℝ := normLosRate (C.elevSin j) (C.beta j) (C.aspectAngle j)
  have hrow_p : (fun k ↦ C.posBlock j k) = s • C.losRateUnit j := by
    ext k
    exact C.posBlock_apply j k
  have hrow_v : (fun k ↦ C.velBlock j k) = losUnitVec (C.elev j) (C.azim j) := by
    ext k
    exact C.velBlock_apply j k
  rw [hrow_p, hrow_v, smul_dotProduct, C.losRateUnit_dot_losUnit j, smul_eq_mul, mul_zero]

/-- The third column of `velBlock` equals the elevation-sine vector `z^j = sin ε^j`. -/
theorem velBlock_col_two (j : Fin N) : C.velBlock j 2 = C.elevSin j := by
  rw [velBlock_apply, losUnitVec_two, elevSin_def]

/-- `N`-vector of all ones forming the clock-drift column `A_d = 1`. -/
def clockDriftCol (_C : Constellation N) : Fin N → ℝ := fun _ ↦ 1

/-- Definitional equation for `Constellation.clockDriftCol`. -/
theorem clockDriftCol_def : C.clockDriftCol = fun _ ↦ 1 := by rfl

/-- Entrywise evaluation of `Constellation.clockDriftCol`. -/
@[simp, grind =]
theorem clockDriftCol_apply (j : Fin N) : C.clockDriftCol j = 1 := by rfl

/-- Seven-state Doppler Jacobian matrix `H_7 = [A_p | A_v | A_d] : Matrix (Fin N) State7 ℝ`. -/
def jacobian7 : Matrix (Fin N) State7 ℝ :=
  Matrix.fromCols (Matrix.fromCols C.posBlock C.velBlock)
    (Matrix.replicateCol Unit C.clockDriftCol)

/-- Definitional equation for `Constellation.jacobian7`. -/
theorem jacobian7_def :
    C.jacobian7 = Matrix.fromCols (Matrix.fromCols C.posBlock C.velBlock)
      (Matrix.replicateCol Unit C.clockDriftCol) := by rfl

@[simp, grind =]
theorem jacobian7_inl_inl (j : Fin N) (k : Fin 3) :
    C.jacobian7 j (Sum.inl (Sum.inl k)) = C.posBlock j k := by rfl

@[simp, grind =]
theorem jacobian7_inl_inr (j : Fin N) (k : Fin 3) :
    C.jacobian7 j (Sum.inl (Sum.inr k)) = C.velBlock j k := by rfl

@[simp, grind =]
theorem jacobian7_inr (j : Fin N) (u : Unit) :
    C.jacobian7 j (Sum.inr u) = C.clockDriftCol j := by rfl

/-- Common-reference seven-state Doppler Jacobian matrix `H_7,ref`. -/
def jacobian7Ref (gravParam gammaRef : ℝ) : Matrix (Fin N) State7 ℝ :=
  Matrix.fromCols (Matrix.fromCols (C.posBlockRef gravParam gammaRef) C.velBlock)
    (Matrix.replicateCol Unit C.clockDriftCol)

/-- Definitional equation for `Constellation.jacobian7Ref`. -/
theorem jacobian7Ref_def (gravParam gammaRef : ℝ) :
    C.jacobian7Ref gravParam gammaRef =
      Matrix.fromCols (Matrix.fromCols (C.posBlockRef gravParam gammaRef) C.velBlock)
        (Matrix.replicateCol Unit C.clockDriftCol) := by rfl

@[simp, grind =]
theorem jacobian7Ref_inl_inl (gravParam gammaRef : ℝ) (j : Fin N) (k : Fin 3) :
    C.jacobian7Ref gravParam gammaRef j (Sum.inl (Sum.inl k)) =
      C.posBlockRef gravParam gammaRef j k := by rfl

@[simp, grind =]
theorem jacobian7Ref_inl_inr (gravParam gammaRef : ℝ) (j : Fin N) (k : Fin 3) :
    C.jacobian7Ref gravParam gammaRef j (Sum.inl (Sum.inr k)) = C.velBlock j k := by rfl

@[simp, grind =]
theorem jacobian7Ref_inr (gravParam gammaRef : ℝ) (j : Fin N) (u : Unit) :
    C.jacobian7Ref gravParam gammaRef j (Sum.inr u) = C.clockDriftCol j := by rfl

/-- Eight-state Doppler Jacobian matrix `H_8 = [H_7 | c] : Matrix (Fin N) State8 ℝ`. -/
def jacobian8 : Matrix (Fin N) State8 ℝ :=
  Matrix.fromCols C.jacobian7 (Matrix.replicateCol Unit C.clockBiasCol)

/-- Definitional equation for `Constellation.jacobian8`. -/
theorem jacobian8_def :
    C.jacobian8 = Matrix.fromCols C.jacobian7 (Matrix.replicateCol Unit C.clockBiasCol) := by rfl

@[simp, grind =]
theorem jacobian8_inl (j : Fin N) (s : State7) :
    C.jacobian8 j (Sum.inl s) = C.jacobian7 j s := by rfl

@[simp, grind =]
theorem jacobian8_inr (j : Fin N) (u : Unit) :
    C.jacobian8 j (Sum.inr u) = C.clockBiasCol j := by rfl

/-- Common-reference eight-state Doppler Jacobian matrix
`H_8,ref = [H_7,ref | c_ref] : Matrix (Fin N) State8 ℝ`. -/
def jacobian8Ref (gravParam gammaRef etaRef : ℝ) : Matrix (Fin N) State8 ℝ :=
  Matrix.fromCols (C.jacobian7Ref gravParam gammaRef)
    (Matrix.replicateCol Unit (C.clockBiasColRef gravParam etaRef))

/-- Definitional equation for `Constellation.jacobian8Ref`. -/
theorem jacobian8Ref_def (gravParam gammaRef etaRef : ℝ) :
    C.jacobian8Ref gravParam gammaRef etaRef =
      Matrix.fromCols (C.jacobian7Ref gravParam gammaRef)
        (Matrix.replicateCol Unit (C.clockBiasColRef gravParam etaRef)) := by rfl

@[simp, grind =]
theorem jacobian8Ref_inl (gravParam gammaRef etaRef : ℝ) (j : Fin N) (s : State7) :
    C.jacobian8Ref gravParam gammaRef etaRef j (Sum.inl s) =
      C.jacobian7Ref gravParam gammaRef j s := by rfl

@[simp, grind =]
theorem jacobian8Ref_inr (gravParam gammaRef etaRef : ℝ) (j : Fin N) (u : Unit) :
    C.jacobian8Ref gravParam gammaRef etaRef j (Sum.inr u) =
      C.clockBiasColRef gravParam etaRef j := by rfl

/-- Unpermuted eight-state Doppler Jacobian matrix
`A_GDOP = [A_p | A_b | A_v | A_d] : Matrix (Fin N) UnpermutedState8 ℝ`. -/
def unpermutedJacobian8 : Matrix (Fin N) UnpermutedState8 ℝ :=
  Matrix.fromCols
    (Matrix.fromCols
      (Matrix.fromCols C.posBlock (Matrix.replicateCol Unit C.clockBiasCol))
      C.velBlock)
    (Matrix.replicateCol Unit C.clockDriftCol)

/-- Definitional equation for `Constellation.unpermutedJacobian8`. -/
theorem unpermutedJacobian8_def :
    C.unpermutedJacobian8 =
      Matrix.fromCols
        (Matrix.fromCols
          (Matrix.fromCols C.posBlock (Matrix.replicateCol Unit C.clockBiasCol))
          C.velBlock)
        (Matrix.replicateCol Unit C.clockDriftCol) := by rfl

@[simp, grind =]
theorem unpermutedJacobian8_inl_inl_inl (j : Fin N) (k : Fin 3) :
    C.unpermutedJacobian8 j (Sum.inl (Sum.inl (Sum.inl k))) = C.posBlock j k := by rfl

@[simp, grind =]
theorem unpermutedJacobian8_inl_inl_inr (j : Fin N) (u : Unit) :
    C.unpermutedJacobian8 j (Sum.inl (Sum.inl (Sum.inr u))) = C.clockBiasCol j := by rfl

@[simp, grind =]
theorem unpermutedJacobian8_inl_inr (j : Fin N) (k : Fin 3) :
    C.unpermutedJacobian8 j (Sum.inl (Sum.inr k)) = C.velBlock j k := by rfl

@[simp, grind =]
theorem unpermutedJacobian8_inr (j : Fin N) (u : Unit) :
    C.unpermutedJacobian8 j (Sum.inr u) = C.clockDriftCol j := by rfl

/-- Common-reference unpermuted eight-state Doppler Jacobian matrix
`A_GDOP,ref = [A_p,ref | A_b,ref | A_v | A_d] : Matrix (Fin N) UnpermutedState8 ℝ`. -/
def unpermutedJacobian8Ref (gravParam gammaRef etaRef : ℝ) : Matrix (Fin N) UnpermutedState8 ℝ :=
  Matrix.fromCols
    (Matrix.fromCols
      (Matrix.fromCols (C.posBlockRef gravParam gammaRef)
        (Matrix.replicateCol Unit (C.clockBiasColRef gravParam etaRef)))
      C.velBlock)
    (Matrix.replicateCol Unit C.clockDriftCol)

/-- Definitional equation for `Constellation.unpermutedJacobian8Ref`. -/
theorem unpermutedJacobian8Ref_def (gravParam gammaRef etaRef : ℝ) :
    C.unpermutedJacobian8Ref gravParam gammaRef etaRef =
      Matrix.fromCols
        (Matrix.fromCols
          (Matrix.fromCols (C.posBlockRef gravParam gammaRef)
            (Matrix.replicateCol Unit (C.clockBiasColRef gravParam etaRef)))
          C.velBlock)
        (Matrix.replicateCol Unit C.clockDriftCol) := by rfl

@[simp, grind =]
theorem unpermutedJacobian8Ref_inl_inl_inl (gravParam gammaRef etaRef : ℝ)
    (j : Fin N) (k : Fin 3) :
    C.unpermutedJacobian8Ref gravParam gammaRef etaRef j (Sum.inl (Sum.inl (Sum.inl k))) =
      C.posBlockRef gravParam gammaRef j k := by rfl

@[simp, grind =]
theorem unpermutedJacobian8Ref_inl_inl_inr (gravParam gammaRef etaRef : ℝ)
    (j : Fin N) (u : Unit) :
    C.unpermutedJacobian8Ref gravParam gammaRef etaRef j (Sum.inl (Sum.inl (Sum.inr u))) =
      C.clockBiasColRef gravParam etaRef j := by rfl

@[simp, grind =]
theorem unpermutedJacobian8Ref_inl_inr (gravParam gammaRef etaRef : ℝ)
    (j : Fin N) (k : Fin 3) :
    C.unpermutedJacobian8Ref gravParam gammaRef etaRef j (Sum.inl (Sum.inr k)) =
      C.velBlock j k := by rfl

@[simp, grind =]
theorem unpermutedJacobian8Ref_inr (gravParam gammaRef etaRef : ℝ) (j : Fin N) (u : Unit) :
    C.unpermutedJacobian8Ref gravParam gammaRef etaRef j (Sum.inr u) =
      C.clockDriftCol j := by rfl

/-- Pseudorange measurement Jacobian `A_PR = [A_v | 1] : Matrix (Fin N) (Fin 3 ⊕ Unit) ℝ`. -/
def pseudorangeJacobian : Matrix (Fin N) (Fin 3 ⊕ Unit) ℝ :=
  Matrix.fromCols C.velBlock (Matrix.replicateCol Unit C.clockDriftCol)

/-- Definitional equation for `Constellation.pseudorangeJacobian`. -/
theorem pseudorangeJacobian_def :
    C.pseudorangeJacobian =
      Matrix.fromCols C.velBlock (Matrix.replicateCol Unit C.clockDriftCol) := by rfl

@[simp, grind =]
theorem pseudorangeJacobian_inl (j : Fin N) (k : Fin 3) :
    C.pseudorangeJacobian j (Sum.inl k) = C.velBlock j k := by rfl

@[simp, grind =]
theorem pseudorangeJacobian_inr (j : Fin N) (u : Unit) :
    C.pseudorangeJacobian j (Sum.inr u) = C.clockDriftCol j := by rfl

/-- Column reindexing identity `C.unpermutedJacobian8.submatrix id state8ToUnpermuted =
C.jacobian8`. -/
theorem unpermutedJacobian8_submatrix_eq_jacobian8 :
    C.unpermutedJacobian8.submatrix id state8ToUnpermuted = C.jacobian8 := by
  ext i col
  rcases col with ((p | v) | u) | u <;> simp

/-- Column reindexing identity for the common-reference eight-state Jacobian:
`(C.unpermutedJacobian8Ref gravParam gammaRef etaRef).submatrix id state8ToUnpermuted =
C.jacobian8Ref gravParam gammaRef etaRef`. -/
theorem unpermutedJacobian8Ref_submatrix_eq_jacobian8Ref (gravParam gammaRef etaRef : ℝ) :
    (C.unpermutedJacobian8Ref gravParam gammaRef etaRef).submatrix id state8ToUnpermuted =
      C.jacobian8Ref gravParam gammaRef etaRef := by
  ext i col
  rcases col with ((p | v) | u) | u <;> simp

/-- Column `Sum.inl (Sum.inr 2)` of `C.jacobian7` equals `C.elevSin`. -/
theorem jacobian7_vel_col_two (j : Fin N) :
    C.jacobian7 j (Sum.inl (Sum.inr 2)) = C.elevSin j := by
  rw [jacobian7_inl_inr, velBlock_col_two]

/-- Seven-state information (Gram) matrix `M_7 = H_7ᵀ * H_7`. -/
def gram7 : Matrix State7 State7 ℝ :=
  Matrix.colGram C.jacobian7

/-- Definitional equation for `Constellation.gram7`. -/
theorem gram7_def : C.gram7 = Matrix.colGram C.jacobian7 := by rfl

/-- Common-reference seven-state information matrix `M_7,ref = H_7,refᵀ * H_7,ref`. -/
def gram7Ref (gravParam gammaRef : ℝ) : Matrix State7 State7 ℝ :=
  Matrix.colGram (C.jacobian7Ref gravParam gammaRef)

/-- Definitional equation for `Constellation.gram7Ref`. -/
theorem gram7Ref_def (gravParam gammaRef : ℝ) :
    C.gram7Ref gravParam gammaRef = Matrix.colGram (C.jacobian7Ref gravParam gammaRef) := by rfl

/-- Eight-state information (Gram) matrix `M_8 = H_8ᵀ * H_8 = borderedGram H_7 c`. -/
def gram8 : Matrix State8 State8 ℝ :=
  Matrix.borderedGram C.jacobian7 C.clockBiasCol

/-- Common-reference eight-state information matrix
`M_8,ref = borderedGram H_7,ref c_ref`. -/
def gram8Ref (gravParam gammaRef etaRef : ℝ) : Matrix State8 State8 ℝ :=
  Matrix.borderedGram (C.jacobian7Ref gravParam gammaRef)
    (C.clockBiasColRef gravParam etaRef)

/-- Definitional equation for `Constellation.gram8`. -/
theorem gram8_def :
    C.gram8 = Matrix.borderedGram C.jacobian7 C.clockBiasCol := by rfl

/-- Identification `C.gram8 = Matrix.colGram C.jacobian8`. -/
theorem gram8_eq_colGram :
    C.gram8 = Matrix.colGram C.jacobian8 := by
  rw [gram8_def, Matrix.borderedGram_def, jacobian8_def, Matrix.colGram_def]

/-- Definitional equation for `Constellation.gram8Ref`. -/
theorem gram8Ref_def (gravParam gammaRef etaRef : ℝ) :
    C.gram8Ref gravParam gammaRef etaRef =
      Matrix.borderedGram (C.jacobian7Ref gravParam gammaRef)
        (C.clockBiasColRef gravParam etaRef) := by rfl

/-- Unpermuted eight-state information matrix `A_GDOPᵀ * A_GDOP`. -/
def unpermutedGram8 : Matrix UnpermutedState8 UnpermutedState8 ℝ :=
  Matrix.colGram C.unpermutedJacobian8

/-- Definitional equation for `Constellation.unpermutedGram8`. -/
theorem unpermutedGram8_def :
    C.unpermutedGram8 = Matrix.colGram C.unpermutedJacobian8 := by rfl

/-- Common-reference unpermuted eight-state information matrix `A_GDOP,refᵀ * A_GDOP,ref`. -/
def unpermutedGram8Ref (gravParam gammaRef etaRef : ℝ) :
    Matrix UnpermutedState8 UnpermutedState8 ℝ :=
  Matrix.colGram (C.unpermutedJacobian8Ref gravParam gammaRef etaRef)

/-- Definitional equation for `Constellation.unpermutedGram8Ref`. -/
theorem unpermutedGram8Ref_def (gravParam gammaRef etaRef : ℝ) :
    C.unpermutedGram8Ref gravParam gammaRef etaRef =
      Matrix.colGram (C.unpermutedJacobian8Ref gravParam gammaRef etaRef) := by rfl

/-- Pseudorange Gram matrix `A_PRᵀ * A_PR`. -/
def pseudorangeGram : Matrix (Fin 3 ⊕ Unit) (Fin 3 ⊕ Unit) ℝ :=
  Matrix.colGram C.pseudorangeJacobian

/-- Definitional equation for `Constellation.pseudorangeGram`. -/
theorem pseudorangeGram_def :
    C.pseudorangeGram = Matrix.colGram C.pseudorangeJacobian := by rfl

/-- Exact congruence relation between `unpermutedGram8` and `gram8` via `state8ToUnpermuted`. -/
theorem gram8_eq_submatrix_unpermutedGram8 :
    C.gram8 = C.unpermutedGram8.submatrix state8ToUnpermuted state8ToUnpermuted := by
  rw [gram8_def, Matrix.borderedGram_def, ← Matrix.colGram_def, ← jacobian8_def,
    ← unpermutedJacobian8_submatrix_eq_jacobian8,
    Matrix.colGram_submatrix_equiv C.unpermutedJacobian8 state8ToUnpermuted,
    unpermutedGram8_def]

/-- Exact congruence relation between `unpermutedGram8Ref` and `gram8Ref` via
`state8ToUnpermuted`. -/
theorem gram8Ref_eq_submatrix_unpermutedGram8Ref (gravParam gammaRef etaRef : ℝ) :
    C.gram8Ref gravParam gammaRef etaRef =
      (C.unpermutedGram8Ref gravParam gammaRef etaRef).submatrix
        state8ToUnpermuted state8ToUnpermuted := by
  rw [gram8Ref_def, Matrix.borderedGram_def, ← Matrix.colGram_def, ← jacobian8Ref_def,
    ← unpermutedJacobian8Ref_submatrix_eq_jacobian8Ref,
    Matrix.colGram_submatrix_equiv
      (C.unpermutedJacobian8Ref gravParam gammaRef etaRef) state8ToUnpermuted,
    unpermutedGram8Ref_def]

/-- Seven-state estimation covariance matrix `G_7 = M_7⁻¹`. -/
def cov7 : Matrix State7 State7 ℝ :=
  C.gram7⁻¹

/-- Definitional equation for `Constellation.cov7`. -/
theorem cov7_def : C.cov7 = C.gram7⁻¹ := by rfl

attribute [irreducible] cov7

/-- Eight-state estimation covariance matrix `G_8 = M_8⁻¹`. -/
def cov8 : Matrix State8 State8 ℝ :=
  C.gram8⁻¹

/-- Definitional equation for `Constellation.cov8`. -/
theorem cov8_def : C.cov8 = C.gram8⁻¹ := by rfl

attribute [irreducible] cov8

/-- Squared 7-state GDOP: `GDOP_7 ^ 2 = Tr(G_7)`. -/
def gdopSq7 : ℝ := C.cov7.trace

/-- Definitional equation for `Constellation.gdopSq7`. -/
theorem gdopSq7_def : C.gdopSq7 = C.cov7.trace := by rfl

/-- Squared 8-state GDOP: `GDOP_8 ^ 2 = Tr(G_8)`. -/
def gdopSq8 : ℝ := C.cov8.trace

/-- Definitional equation for `Constellation.gdopSq8`. -/
theorem gdopSq8_def : C.gdopSq8 = C.cov8.trace := by rfl

/-- Seven-state GDOP: `GDOP_7 = √(Tr(G_7))`. -/
def gdop7 : ℝ := Real.sqrt C.gdopSq7

/-- Definitional equation for `Constellation.gdop7`. -/
theorem gdop7_def : C.gdop7 = Real.sqrt C.gdopSq7 := by rfl

/-- Eight-state GDOP: `GDOP_8 = √(Tr(G_8))`. -/
def gdop8 : ℝ := Real.sqrt C.gdopSq8

/-- Definitional equation for `Constellation.gdop8`. -/
theorem gdop8_def : C.gdop8 = Real.sqrt C.gdopSq8 := by rfl

/-- Permutation invariance of `GDOP_8^2`: `Tr(unpermutedGram8⁻¹) = GDOP_8^2` identically. -/
theorem trace_inv_unpermutedGram8_eq_gdopSq8 :
    C.unpermutedGram8⁻¹.trace = C.gdopSq8 := by
  rw [gdopSq8_def, cov8_def, C.gram8_eq_submatrix_unpermutedGram8]
  have hsub :
      (C.unpermutedGram8.submatrix state8ToUnpermuted state8ToUnpermuted)⁻¹ =
        C.unpermutedGram8⁻¹.submatrix state8ToUnpermuted state8ToUnpermuted := by
    simp
  rw [hsub]
  exact (Fintype.sum_equiv state8ToUnpermuted
    (fun x ↦ C.unpermutedGram8⁻¹ (state8ToUnpermuted x) (state8ToUnpermuted x))
    (fun y ↦ C.unpermutedGram8⁻¹ y y) (fun _ ↦ rfl)).symm

/-- Permutation invariance of common-reference `GDOP_8^2`:
`Tr(unpermutedGram8Ref⁻¹) = Tr(gram8Ref⁻¹)` identically. -/
theorem trace_inv_unpermutedGram8Ref_eq_trace_inv_gram8Ref (gravParam gammaRef etaRef : ℝ) :
    (C.unpermutedGram8Ref gravParam gammaRef etaRef)⁻¹.trace =
      (C.gram8Ref gravParam gammaRef etaRef)⁻¹.trace := by
  rw [C.gram8Ref_eq_submatrix_unpermutedGram8Ref]
  have hsub :
      ((C.unpermutedGram8Ref gravParam gammaRef etaRef).submatrix
          state8ToUnpermuted state8ToUnpermuted)⁻¹ =
        (C.unpermutedGram8Ref gravParam gammaRef etaRef)⁻¹.submatrix
          state8ToUnpermuted state8ToUnpermuted := by
    simp
  rw [hsub]
  exact (Fintype.sum_equiv state8ToUnpermuted
    (fun x ↦ (C.unpermutedGram8Ref gravParam gammaRef etaRef)⁻¹
      (state8ToUnpermuted x) (state8ToUnpermuted x))
    (fun y ↦ (C.unpermutedGram8Ref gravParam gammaRef etaRef)⁻¹ y y)
    (fun _ ↦ rfl)).symm

/-- Squared pseudorange GDOP: `Tr((A_PRᵀ * A_PR)⁻¹)`. -/
def pseudorangeGdopSq : ℝ :=
  C.pseudorangeGram⁻¹.trace

/-- Definitional equation for `Constellation.pseudorangeGdopSq`. -/
theorem pseudorangeGdopSq_def : C.pseudorangeGdopSq = C.pseudorangeGram⁻¹.trace := by rfl

/-- Pseudorange GDOP: `√(Tr((A_PRᵀ * A_PR)⁻¹))`. -/
def pseudorangeGdop : ℝ :=
  Real.sqrt C.pseudorangeGdopSq

/-- Definitional equation for `Constellation.pseudorangeGdop`. -/
theorem pseudorangeGdop_def : C.pseudorangeGdop = Real.sqrt C.pseudorangeGdopSq := by rfl

/-- Exact determinant--adjugate formula for squared pseudorange GDOP:
`Tr((A_PRᵀ * A_PR)⁻¹) = (∑ k, adj(A_PRᵀ * A_PR)_{k,k}) / det(A_PRᵀ * A_PR)` whenever
`det(A_PRᵀ * A_PR) ≠ 0`. -/
theorem pseudorangeGdopSq_eq_trace_adjugate_div_det (hdet : C.pseudorangeGram.det ≠ 0) :
    C.pseudorangeGdopSq =
      (∑ k : Fin 3 ⊕ Unit, C.pseudorangeGram.adjugate k k) / C.pseudorangeGram.det := by
  have hunit : IsUnit C.pseudorangeGram.det := Ne.isUnit hdet
  rw [pseudorangeGdopSq_def, Matrix.nonsing_inv_apply C.pseudorangeGram hunit, Matrix.trace_smul,
    smul_eq_mul]
  simp [Matrix.trace, Matrix.diag, div_eq_inv_mul]

/-- Exact determinant--adjugate formula for pseudorange GDOP:
`GDOP_PR = √((∑ k, adj(A_PRᵀ * A_PR)_{k,k}) / det(A_PRᵀ * A_PR))` whenever
`det(A_PRᵀ * A_PR) ≠ 0`. -/
theorem pseudorangeGdop_eq_sqrt_trace_adjugate_div_det (hdet : C.pseudorangeGram.det ≠ 0) :
    C.pseudorangeGdop =
      Real.sqrt
        ((∑ k : Fin 3 ⊕ Unit, C.pseudorangeGram.adjugate k k) / C.pseudorangeGram.det) := by
  rw [pseudorangeGdop_def, C.pseudorangeGdopSq_eq_trace_adjugate_div_det hdet]

end Constellation

end Papers.arxiv_2609_11296
