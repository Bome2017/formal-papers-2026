module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rakesh K Jha, Akhil U Nair, Prasant
   Samantray, Sashideep Gutti, "Generation and purification of excited spacetimes using
   Schwarzian derivative", arXiv:2607.26693 (v1), https://arxiv.org/abs/2607.26693. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Lorentzian.Basic
public import PaperLib.Geometry.Lorentzian.ProductSpacetime
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Restriction
public import PaperLib.Dynamics.Interval.Schwarzian

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Two-Dimensional Minkowski Coordinates and Conformal Wedges

This module constructs the canonical two-dimensional Minkowski metric and future time orientation in
null `(U_M, V_M)` and `(t, x)` coordinates, together with the general conformal-wedge builder
mapping `ℝ × ℝ` diffeomorphically onto open Minkowski rectangles `minkowskiWedgeOpens I_U I_V` via
smooth one-dimensional diffeomorphisms `Φ_U : ℝ ≃ₘ I_U` and `Φ_V : ℝ ≃ₘ I_V`.

## Main definitions and results

* `nullToMinkowski`, `minkowskiNullMetric`, `isLorentzianMetric_minkowskiNullMetric`,
  `minkowskiNullTimeOrientation`: canonical `2D` Minkowski metric `ds² = -dU_M dV_M` and future
  time orientation in null `(U_M, V_M)` coordinates.
* `txToUV`, `minkowskiTXMetric`, `isLorentzianMetric_minkowskiTXMetric`,
  `minkowskiTXTimeOrientation`: canonical `2D` Minkowski metric `ds² = -dt² + dx²` and future
  time orientation `∂_t = (1, 0)` in `(t, x)` coordinates.
* `minkowskiWedgeOpens`, `conformalWedgeDiffeomorphUV`, `conformalWedgeDiffeomorphTX`,
  `conformalWedgeMetricUV`, `conformalWedgeMetricTX`, `isLorentzianMetric_conformalWedgeMetricUV`,
  `isLorentzianMetric_conformalWedgeMetricTX`: open Minkowski wedges, conformal wedge
  diffeomorphisms, Lorentzian pullback metrics, and their explicit conformal factors.
* `minkowskiTimeOrientation2Restrict`, `conformalWedgeTimeOrientationUV`,
  `conformalWedgeTimeOrientationTX`, `conformalWedgeMetricUV_timeOrientation_apply`,
  `conformalWedgeMetricTX_timeOrientation_apply`: restricted Minkowski time orientations, pullback
  future time orientations on conformal wedges, and future-cone inner-product formulas.
-/

public section

open Bundle FiberBundle Filter Manifold Set Topology TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

namespace Papers.arxiv_2607_26693

/-! ### 1. Canonical 2D Minkowski Null and `(t, x)` Coordinates -/

private def nullToMinkowskiEquiv : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) where
  toFun p := ((p.2 - p.1) / 2, (p.2 + p.1) / 2)
  invFun p := (p.2 - p.1, p.2 + p.1)
  map_add' p q := by ext <;> simp <;> ring
  map_smul' c p := by ext <;> simp <;> ring
  left_inv p := by ext <;> simp <;> ring
  right_inv p := by ext <;> simp
  continuous_toFun := ((continuous_snd.sub continuous_fst).div_const 2).prodMk
    ((continuous_snd.add continuous_fst).div_const 2)
  continuous_invFun := (continuous_snd.sub continuous_fst).prodMk
    (continuous_snd.add continuous_fst)

private def txToUVEquiv : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) where
  toFun p := (p.1 - p.2, p.1 + p.2)
  invFun p := ((p.2 + p.1) / 2, (p.2 - p.1) / 2)
  map_add' p q := by ext <;> simp <;> ring
  map_smul' c p := by ext <;> simp <;> ring
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp <;> ring
  continuous_toFun := (continuous_fst.sub continuous_snd).prodMk
    (continuous_fst.add continuous_snd)
  continuous_invFun := ((continuous_snd.add continuous_fst).div_const 2).prodMk
    ((continuous_snd.sub continuous_fst).div_const 2)

private lemma mfderiv_continuousLinearEquiv_toDiffeomorph_apply
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃L[ℝ] F) (p : E) (v : TangentSpace 𝓘(ℝ, E) p) :
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) e.toDiffeomorph p v : F) =
      e (NormedSpace.fromTangentSpace p v) := by
  change mvfderiv 𝓘(ℝ, E) (⇑e.toDiffeomorph) p v = e (NormedSpace.fromTangentSpace p v)
  rw [TauCeti.mvfderiv_eq_fderiv_apply]
  have hf : fderiv ℝ (⇑e.toDiffeomorph) p = (e : E →L[ℝ] F) := by
    change fderiv ℝ (⇑(e : E →L[ℝ] F)) p = (e : E →L[ℝ] F)
    exact (e : E →L[ℝ] F).hasFDerivAt.fderiv
  rw [hf]
  rfl

/-- The canonical diffeomorphism `(U_M, V_M) ↦ (X_M, T_M) = ((V_M - U_M)/2, (V_M + U_M)/2)`
from `2D` Minkowski null coordinates to standard `(X_M, T_M)` coordinates. -/
def nullToMinkowski : (ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ (ℝ × ℝ) :=
  nullToMinkowskiEquiv.toDiffeomorph

/-- Defining map of `nullToMinkowski`. -/
theorem nullToMinkowski_def :
    ⇑nullToMinkowski = fun p : ℝ × ℝ ↦ ((p.2 - p.1) / 2, (p.2 + p.1) / 2) := by rfl

/-- Pointwise evaluation of `nullToMinkowski`. -/
@[simp]
theorem nullToMinkowski_apply (p : ℝ × ℝ) :
    nullToMinkowski p = ((p.2 - p.1) / 2, (p.2 + p.1) / 2) := by rfl

/-- Pointwise evaluation of `nullToMinkowski.symm`. -/
@[simp]
theorem nullToMinkowski_symm_apply (p : ℝ × ℝ) :
    nullToMinkowski.symm p = (p.2 - p.1, p.2 + p.1) := by rfl

/-- Standard `2D` Minkowski space `(ℝ × ℝ, minkowskiMetric2)` has Lorentzian signature `(1, 1)`. -/
theorem isLorentzianMetric_minkowskiMetric2 :
    TauCeti.Manifold.IsLorentzianMetric 1 TauCeti.Manifold.minkowskiMetric2 := by
  rw [TauCeti.Manifold.isLorentzianMetric_iff]
  intro x
  let Q₀ : QuadraticForm ℝ (ℝ × ℝ) :=
    (QuadraticMap.sq (R := ℝ)).prod (-(QuadraticMap.sq (R := ℝ)))
  let e : (TauCeti.Manifold.minkowskiMetric2 x).toBilinForm.toQuadraticMap.IsometryEquiv Q₀ :=
    { toLinearEquiv := LinearEquiv.refl ℝ (ℝ × ℝ)
      map_app' := fun v ↦ by
        change Q₀ v = TauCeti.Manifold.minkowskiMetric2 x v v
        rw [TauCeti.Manifold.minkowskiMetric2_apply]
        change (v : ℝ × ℝ).1 * (v : ℝ × ℝ).1 + -((v : ℝ × ℝ).2 * (v : ℝ × ℝ).2) = _
        ring }
  let Qsq : QuadraticForm ℝ ℝ := QuadraticMap.sq (R := ℝ)
  have hpd : Qsq.PosDef := fun r hr ↦ by change (0 : ℝ) < r * r; exact mul_self_pos.mpr hr
  have hneg1 : sigNeg Qsq = 0 :=
    ((QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot Qsq).mp hpd).1
  have hpos1 : sigPos Qsq = 1 := by
    have hnd : Qsq.Nondegenerate := QuadraticMap.nondegenerate_iff_radical_eq_bot.mpr
      ((QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot Qsq).mp hpd).2
    have hsum := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate Qsq hnd
    rw [hneg1, Module.finrank_self] at hsum
    omega
  refine Prod.ext ?_ ?_
  · rw [TauCeti.Manifold.ContMDiffNondegenerateMetric.signature_fst,
      QuadraticMap.Equivalent.sigPos_eq ⟨e⟩, QuadraticForm.sigPos_prod,
      sigPos_neg, hpos1, hneg1]
  · rw [TauCeti.Manifold.ContMDiffNondegenerateMetric.signature_snd,
      QuadraticMap.Equivalent.sigNeg_eq ⟨e⟩, QuadraticForm.sigNeg_prod,
      sigNeg_neg, hpos1, hneg1]

/-- The `2D` Minkowski metric in null coordinates `(U_M, V_M)`: `ds² = -dU_M dV_M`. -/
def minkowskiNullMetric :
    TauCeti.Manifold.ContMDiffNondegenerateMetric (I := 𝓘(ℝ, ℝ × ℝ)) (M := ℝ × ℝ) :=
  TauCeti.Manifold.minkowskiMetric2.pullbackDiffeomorph nullToMinkowski

/-- Defining expression for `minkowskiNullMetric`. -/
theorem minkowskiNullMetric_def :
    minkowskiNullMetric =
      TauCeti.Manifold.minkowskiMetric2.pullbackDiffeomorph nullToMinkowski := by rfl

/-- Evaluation of `minkowskiNullMetric` on tangent vectors. -/
@[simp]
theorem minkowskiNullMetric_apply (p : ℝ × ℝ)
    (w₁ w₂ : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    minkowskiNullMetric p w₁ w₂ =
      -(1 / 2 : ℝ) * ((w₁ : ℝ × ℝ).1 * (w₂ : ℝ × ℝ).2 +
        (w₁ : ℝ × ℝ).2 * (w₂ : ℝ × ℝ).1) := by
  rw [minkowskiNullMetric_def,
    TauCeti.Manifold.ContMDiffNondegenerateMetric.pullbackDiffeomorph_apply,
    TauCeti.Manifold.minkowskiMetric2_apply]
  have hw₁ : (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) nullToMinkowski p w₁ : ℝ × ℝ) =
      (((w₁ : ℝ × ℝ).2 - (w₁ : ℝ × ℝ).1) / 2,
        ((w₁ : ℝ × ℝ).2 + (w₁ : ℝ × ℝ).1) / 2) :=
    mfderiv_continuousLinearEquiv_toDiffeomorph_apply nullToMinkowskiEquiv p w₁
  have hw₂ : (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) nullToMinkowski p w₂ : ℝ × ℝ) =
      (((w₂ : ℝ × ℝ).2 - (w₂ : ℝ × ℝ).1) / 2,
        ((w₂ : ℝ × ℝ).2 + (w₂ : ℝ × ℝ).1) / 2) :=
    mfderiv_continuousLinearEquiv_toDiffeomorph_apply nullToMinkowskiEquiv p w₂
  rw [hw₁, hw₂]
  ring

/-- Quadratic form of `minkowskiNullMetric`: `ds² = -dU_M dV_M`. -/
theorem minkowskiNullMetric_diag (p : ℝ × ℝ) (w : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    minkowskiNullMetric p w w = -((w : ℝ × ℝ).1 * (w : ℝ × ℝ).2) := by
  rw [minkowskiNullMetric_apply]
  ring

/-- `minkowskiNullMetric` is a Lorentzian metric of signature `(1, 1)`. -/
theorem isLorentzianMetric_minkowskiNullMetric :
    TauCeti.Manifold.IsLorentzianMetric 1 minkowskiNullMetric :=
  TauCeti.Manifold.isLorentzianMetric_pullbackDiffeomorph
    isLorentzianMetric_minkowskiMetric2 nullToMinkowski

/-- The future time orientation on `(ℝ × ℝ, minkowskiNullMetric)` pulled back from
`minkowskiTimeOrientation2`. -/
def minkowskiNullTimeOrientation : TauCeti.Manifold.TimeOrientation minkowskiNullMetric :=
  TauCeti.Manifold.minkowskiTimeOrientation2.pullbackDiffeomorph nullToMinkowski

/-- In null coordinates `(U_M, V_M)`, the standard Minkowski future time orientation is
`∂_{U_M} + ∂_{V_M} = (1, 1)`. -/
@[simp]
theorem minkowskiNullTimeOrientation_apply (p : ℝ × ℝ) :
    (minkowskiNullTimeOrientation p : ℝ × ℝ) = (1, 1) := by
  have h : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) nullToMinkowski p
      (minkowskiNullTimeOrientation p) =
      TauCeti.Manifold.minkowskiTimeOrientation2 (nullToMinkowski p) := by
    dsimp only [minkowskiNullTimeOrientation]
    exact TauCeti.Manifold.mfderiv_pullbackDiffeomorph_timeOrientation
      TauCeti.Manifold.minkowskiTimeOrientation2 nullToMinkowski p
  have hL : (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) nullToMinkowski p
      (minkowskiNullTimeOrientation p) : ℝ × ℝ) =
      (((minkowskiNullTimeOrientation p : ℝ × ℝ).2 -
        (minkowskiNullTimeOrientation p : ℝ × ℝ).1) / 2,
       ((minkowskiNullTimeOrientation p : ℝ × ℝ).2 +
        (minkowskiNullTimeOrientation p : ℝ × ℝ).1) / 2) :=
    mfderiv_continuousLinearEquiv_toDiffeomorph_apply nullToMinkowskiEquiv p
      (minkowskiNullTimeOrientation p)
  have hR : (TauCeti.Manifold.minkowskiTimeOrientation2 (nullToMinkowski p) : ℝ × ℝ) = (0, 1) :=
    TauCeti.Manifold.minkowskiTimeOrientation2_apply _
  have hEq : (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) nullToMinkowski p
      (minkowskiNullTimeOrientation p) : ℝ × ℝ) =
      (TauCeti.Manifold.minkowskiTimeOrientation2 (nullToMinkowski p) : ℝ × ℝ) :=
    congrArg (fun v : TangentSpace 𝓘(ℝ, ℝ × ℝ) (nullToMinkowski p) ↦ (v : ℝ × ℝ)) h
  rw [hL, hR] at hEq
  rcases Prod.ext_iff.mp hEq with ⟨h1, h2⟩
  exact Prod.ext (by linarith) (by linarith)

/-- The canonical diffeomorphism `(t, x) ↦ (u, v) = (t - x, t + x)` between `(t, x)`
coordinates and null `(u, v)` coordinates. -/
def txToUV : (ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ (ℝ × ℝ) :=
  txToUVEquiv.toDiffeomorph

/-- Defining map of `txToUV`. -/
theorem txToUV_def :
    ⇑txToUV = fun p : ℝ × ℝ ↦ (p.1 - p.2, p.1 + p.2) := by rfl

/-- Pointwise evaluation of `txToUV`. -/
@[simp]
theorem txToUV_apply (p : ℝ × ℝ) :
    txToUV p = (p.1 - p.2, p.1 + p.2) := by rfl

/-- Pointwise evaluation of `txToUV.symm`. -/
@[simp]
theorem txToUV_symm_apply (p : ℝ × ℝ) :
    txToUV.symm p = ((p.2 + p.1) / 2, (p.2 - p.1) / 2) := by rfl

/-- The `2D` Minkowski metric in `(t, x)` coordinates: `ds² = -dt² + dx²`. -/
def minkowskiTXMetric :
    TauCeti.Manifold.ContMDiffNondegenerateMetric (I := 𝓘(ℝ, ℝ × ℝ)) (M := ℝ × ℝ) :=
  minkowskiNullMetric.pullbackDiffeomorph txToUV

/-- Defining expression for `minkowskiTXMetric`. -/
theorem minkowskiTXMetric_def :
    minkowskiTXMetric = minkowskiNullMetric.pullbackDiffeomorph txToUV := by rfl

/-- Evaluation of `minkowskiTXMetric` on tangent vectors: `dx₁ dx₂ - dt₁ dt₂`. -/
@[simp]
theorem minkowskiTXMetric_apply (p : ℝ × ℝ)
    (w₁ w₂ : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    minkowskiTXMetric p w₁ w₂ =
      (w₁ : ℝ × ℝ).2 * (w₂ : ℝ × ℝ).2 - (w₁ : ℝ × ℝ).1 * (w₂ : ℝ × ℝ).1 := by
  rw [minkowskiTXMetric_def,
    TauCeti.Manifold.ContMDiffNondegenerateMetric.pullbackDiffeomorph_apply,
    minkowskiNullMetric_apply]
  have hw₁ : (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) txToUV p w₁ : ℝ × ℝ) =
      ((w₁ : ℝ × ℝ).1 - (w₁ : ℝ × ℝ).2, (w₁ : ℝ × ℝ).1 + (w₁ : ℝ × ℝ).2) :=
    mfderiv_continuousLinearEquiv_toDiffeomorph_apply txToUVEquiv p w₁
  have hw₂ : (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) txToUV p w₂ : ℝ × ℝ) =
      ((w₂ : ℝ × ℝ).1 - (w₂ : ℝ × ℝ).2, (w₂ : ℝ × ℝ).1 + (w₂ : ℝ × ℝ).2) :=
    mfderiv_continuousLinearEquiv_toDiffeomorph_apply txToUVEquiv p w₂
  rw [hw₁, hw₂]
  ring

/-- `minkowskiTXMetric` is a Lorentzian metric of signature `(1, 1)`. -/
theorem isLorentzianMetric_minkowskiTXMetric :
    TauCeti.Manifold.IsLorentzianMetric 1 minkowskiTXMetric :=
  TauCeti.Manifold.isLorentzianMetric_pullbackDiffeomorph
    isLorentzianMetric_minkowskiNullMetric txToUV

/-- The future time orientation on `(ℝ × ℝ, minkowskiTXMetric)` pulled back from
`minkowskiNullTimeOrientation`. -/
def minkowskiTXTimeOrientation : TauCeti.Manifold.TimeOrientation minkowskiTXMetric :=
  minkowskiNullTimeOrientation.pullbackDiffeomorph txToUV

/-- In `(t, x)` coordinates, the standard Minkowski future time orientation is `∂_t = (1, 0)`. -/
@[simp]
theorem minkowskiTXTimeOrientation_apply (p : ℝ × ℝ) :
    (minkowskiTXTimeOrientation p : ℝ × ℝ) = (1, 0) := by
  have h : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) txToUV p (minkowskiTXTimeOrientation p) =
      minkowskiNullTimeOrientation (txToUV p) := by
    dsimp only [minkowskiTXTimeOrientation]
    exact TauCeti.Manifold.mfderiv_pullbackDiffeomorph_timeOrientation
      minkowskiNullTimeOrientation txToUV p
  have hL : (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) txToUV p
      (minkowskiTXTimeOrientation p) : ℝ × ℝ) =
      ((minkowskiTXTimeOrientation p : ℝ × ℝ).1 - (minkowskiTXTimeOrientation p : ℝ × ℝ).2,
       (minkowskiTXTimeOrientation p : ℝ × ℝ).1 + (minkowskiTXTimeOrientation p : ℝ × ℝ).2) :=
    mfderiv_continuousLinearEquiv_toDiffeomorph_apply txToUVEquiv p
      (minkowskiTXTimeOrientation p)
  have hR : (minkowskiNullTimeOrientation (txToUV p) : ℝ × ℝ) = (1, 1) :=
    minkowskiNullTimeOrientation_apply _
  have hEq : (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) txToUV p
      (minkowskiTXTimeOrientation p) : ℝ × ℝ) =
      (minkowskiNullTimeOrientation (txToUV p) : ℝ × ℝ) :=
    congrArg (fun v : TangentSpace 𝓘(ℝ, ℝ × ℝ) (txToUV p) ↦ (v : ℝ × ℝ)) h
  rw [hL, hR] at hEq
  rcases Prod.ext_iff.mp hEq with ⟨h1, h2⟩
  exact Prod.ext (by linarith) (by linarith)

/-! ### 2. General 2D Conformal Wedge Builder and 1D Interval Diffeomorphisms -/

/-- Open conformal wedge `{p = (X_M, T_M) | T_M - X_M ∈ I_U ∧ T_M + X_M ∈ I_V}` inside `2D`
Minkowski space associated to open null-coordinate intervals `I_U, I_V`. -/
def minkowskiWedgeOpens (I_U I_V : Opens ℝ) : Opens (ℝ × ℝ) where
  carrier := {p : ℝ × ℝ | p.2 - p.1 ∈ I_U ∧ p.2 + p.1 ∈ I_V}
  is_open' :=
    (I_U.isOpen.preimage (continuous_snd.sub continuous_fst)).inter
      (I_V.isOpen.preimage (continuous_snd.add continuous_fst))

/-- Defining carrier set of `minkowskiWedgeOpens`. -/
theorem minkowskiWedgeOpens_def (I_U I_V : Opens ℝ) :
    (minkowskiWedgeOpens I_U I_V : Set (ℝ × ℝ)) =
      {p : ℝ × ℝ | p.2 - p.1 ∈ I_U ∧ p.2 + p.1 ∈ I_V} := by rfl

/-- Carrier set simplification for `minkowskiWedgeOpens`. -/
@[simp]
theorem coe_minkowskiWedgeOpens (I_U I_V : Opens ℝ) :
    (minkowskiWedgeOpens I_U I_V : Set (ℝ × ℝ)) =
      {p : ℝ × ℝ | p.2 - p.1 ∈ I_U ∧ p.2 + p.1 ∈ I_V} := by rfl

/-- Membership criterion for `minkowskiWedgeOpens`. -/
@[simp]
theorem mem_minkowskiWedgeOpens {I_U I_V : Opens ℝ} {p : ℝ × ℝ} :
    p ∈ minkowskiWedgeOpens I_U I_V ↔ p.2 - p.1 ∈ I_U ∧ p.2 + p.1 ∈ I_V := Iff.rfl

private lemma contMDiff_pair_real {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    {H₀ : Type*} [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀}
    {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace H₀ M₀]
    {f g : M₀ → ℝ} (hf : ContMDiff I₀ 𝓘(ℝ) ∞ f) (hg : ContMDiff I₀ 𝓘(ℝ) ∞ g) :
    ContMDiff I₀ 𝓘(ℝ, ℝ × ℝ) ∞ (fun x ↦ (f x, g x)) := by
  have h1 : ContMDiff I₀ 𝓘(ℝ, ℝ × ℝ) ∞ (fun x ↦ ContinuousLinearMap.inl ℝ ℝ ℝ (f x)) :=
    (ContinuousLinearMap.inl ℝ ℝ ℝ).contDiff.contMDiff.comp hf
  have h2 : ContMDiff I₀ 𝓘(ℝ, ℝ × ℝ) ∞ (fun x ↦ ContinuousLinearMap.inr ℝ ℝ ℝ (g x)) :=
    (ContinuousLinearMap.inr ℝ ℝ ℝ).contDiff.contMDiff.comp hg
  have heq : (fun x ↦ (f x, g x)) =
      (fun x ↦ ContinuousLinearMap.inl ℝ ℝ ℝ (f x) +
        ContinuousLinearMap.inr ℝ ℝ ℝ (g x)) := by
    ext x <;> simp
  rw [heq]
  exact h1.add h2

/-- The smooth diffeomorphism `(u, v) ↦ (X_M, T_M)` from `ℝ × ℝ` onto the open Minkowski wedge
`minkowskiWedgeOpens I_U I_V` induced by `1D` diffeomorphisms `Φ_U : ℝ ≃ₘ I_U` and
`Φ_V : ℝ ≃ₘ I_V`. -/
def conformalWedgeDiffeomorphUV {I_U I_V : Opens ℝ}
    (Φ_U : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ I_U) (Φ_V : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ I_V) :
    (ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ (minkowskiWedgeOpens I_U I_V) where
  toFun p := ⟨(((Φ_V p.2 : ℝ) - (Φ_U p.1 : ℝ)) / 2, ((Φ_V p.2 : ℝ) + (Φ_U p.1 : ℝ)) / 2), by
    refine mem_minkowskiWedgeOpens.mpr ⟨?_, ?_⟩
    · have h : ((Φ_V p.2 : ℝ) + (Φ_U p.1 : ℝ)) / 2 - ((Φ_V p.2 : ℝ) - (Φ_U p.1 : ℝ)) / 2 =
          (Φ_U p.1 : ℝ) := by ring
      rw [h]
      exact (Φ_U p.1).2
    · have h : ((Φ_V p.2 : ℝ) + (Φ_U p.1 : ℝ)) / 2 + ((Φ_V p.2 : ℝ) - (Φ_U p.1 : ℝ)) / 2 =
          (Φ_V p.2 : ℝ) := by ring
      rw [h]
      exact (Φ_V p.2).2⟩
  invFun p :=
    (Φ_U.symm ⟨(p : ℝ × ℝ).2 - (p : ℝ × ℝ).1, (mem_minkowskiWedgeOpens.mp p.2).1⟩,
     Φ_V.symm ⟨(p : ℝ × ℝ).2 + (p : ℝ × ℝ).1, (mem_minkowskiWedgeOpens.mp p.2).2⟩)
  left_inv p := by
    ext
    · dsimp only
      have h : ((Φ_V p.2 : ℝ) + (Φ_U p.1 : ℝ)) / 2 - ((Φ_V p.2 : ℝ) - (Φ_U p.1 : ℝ)) / 2 =
          (Φ_U p.1 : ℝ) := by ring
      have hsub : (⟨((Φ_V p.2 : ℝ) + (Φ_U p.1 : ℝ)) / 2 -
          ((Φ_V p.2 : ℝ) - (Φ_U p.1 : ℝ)) / 2, by rw [h]; exact (Φ_U p.1).2⟩ : I_U) = Φ_U p.1 :=
        Subtype.ext h
      rw [hsub, Φ_U.symm_apply_apply]
    · dsimp only
      have h : ((Φ_V p.2 : ℝ) + (Φ_U p.1 : ℝ)) / 2 + ((Φ_V p.2 : ℝ) - (Φ_U p.1 : ℝ)) / 2 =
          (Φ_V p.2 : ℝ) := by ring
      have hsub : (⟨((Φ_V p.2 : ℝ) + (Φ_U p.1 : ℝ)) / 2 +
          ((Φ_V p.2 : ℝ) - (Φ_U p.1 : ℝ)) / 2, by rw [h]; exact (Φ_V p.2).2⟩ : I_V) = Φ_V p.2 :=
        Subtype.ext h
      rw [hsub, Φ_V.symm_apply_apply]
  right_inv p := by
    refine Subtype.ext ?_
    dsimp only
    have hU : (Φ_U (Φ_U.symm ⟨(p : ℝ × ℝ).2 - (p : ℝ × ℝ).1,
        (mem_minkowskiWedgeOpens.mp p.2).1⟩) : ℝ) = (p : ℝ × ℝ).2 - (p : ℝ × ℝ).1 :=
      congrArg Subtype.val (Φ_U.apply_symm_apply _)
    have hV : (Φ_V (Φ_V.symm ⟨(p : ℝ × ℝ).2 + (p : ℝ × ℝ).1,
        (mem_minkowskiWedgeOpens.mp p.2).2⟩) : ℝ) = (p : ℝ × ℝ).2 + (p : ℝ × ℝ).1 :=
      congrArg Subtype.val (Φ_V.apply_symm_apply _)
    rw [hU, hV]
    ext <;> dsimp only <;> ring
  contMDiff_toFun := by
    rw [← ContMDiff.subtypeVal_comp_iff]
    have hU : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ (fun p : ℝ × ℝ ↦ (Φ_U p.1 : ℝ)) :=
      contMDiff_subtype_val.comp (Φ_U.contMDiff.comp contDiff_fst.contMDiff)
    have hV : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ (fun p : ℝ × ℝ ↦ (Φ_V p.2 : ℝ)) :=
      contMDiff_subtype_val.comp (Φ_V.contMDiff.comp contDiff_snd.contMDiff)
    exact contMDiff_pair_real ((hV.sub hU).div_const 2) ((hV.add hU).div_const 2)
  contMDiff_invFun := by
    have hgU : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞
        (fun p : minkowskiWedgeOpens I_U I_V ↦
          (⟨(p : ℝ × ℝ).2 - (p : ℝ × ℝ).1, (mem_minkowskiWedgeOpens.mp p.2).1⟩ : I_U)) := by
      rw [← ContMDiff.subtypeVal_comp_iff]
      exact (contDiff_snd.sub contDiff_fst).contMDiff.comp contMDiff_subtype_val
    have hgV : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞
        (fun p : minkowskiWedgeOpens I_U I_V ↦
          (⟨(p : ℝ × ℝ).2 + (p : ℝ × ℝ).1, (mem_minkowskiWedgeOpens.mp p.2).2⟩ : I_V)) := by
      rw [← ContMDiff.subtypeVal_comp_iff]
      exact (contDiff_snd.add contDiff_fst).contMDiff.comp contMDiff_subtype_val
    exact contMDiff_pair_real (Φ_U.symm.contMDiff.comp hgU) (Φ_V.symm.contMDiff.comp hgV)

/-- Defining subtype-valued formula for `conformalWedgeDiffeomorphUV`. -/
theorem conformalWedgeDiffeomorphUV_def {I_U I_V : Opens ℝ}
    (Φ_U : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ I_U) (Φ_V : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ I_V) :
    (Subtype.val ∘ conformalWedgeDiffeomorphUV Φ_U Φ_V) =
      fun p : ℝ × ℝ ↦ (((Φ_V p.2 : ℝ) - (Φ_U p.1 : ℝ)) / 2,
        ((Φ_V p.2 : ℝ) + (Φ_U p.1 : ℝ)) / 2) := by rfl

/-- Pointwise evaluation of `conformalWedgeDiffeomorphUV` in ambient `(X_M, T_M)` coordinates. -/
@[simp]
theorem coe_conformalWedgeDiffeomorphUV_apply {I_U I_V : Opens ℝ}
    (Φ_U : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ I_U) (Φ_V : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ I_V) (p : ℝ × ℝ) :
    (conformalWedgeDiffeomorphUV Φ_U Φ_V p : ℝ × ℝ) =
      (((Φ_V p.2 : ℝ) - (Φ_U p.1 : ℝ)) / 2, ((Φ_V p.2 : ℝ) + (Φ_U p.1 : ℝ)) / 2) := by rfl

/-- Pointwise evaluation of `(conformalWedgeDiffeomorphUV Φ_U Φ_V).symm`. -/
@[simp]
theorem conformalWedgeDiffeomorphUV_symm_apply {I_U I_V : Opens ℝ}
    (Φ_U : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ I_U) (Φ_V : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ I_V)
    (p : minkowskiWedgeOpens I_U I_V) :
    (conformalWedgeDiffeomorphUV Φ_U Φ_V).symm p =
      (Φ_U.symm ⟨(p : ℝ × ℝ).2 - (p : ℝ × ℝ).1, (mem_minkowskiWedgeOpens.mp p.2).1⟩,
       Φ_V.symm ⟨(p : ℝ × ℝ).2 + (p : ℝ × ℝ).1, (mem_minkowskiWedgeOpens.mp p.2).2⟩) := by rfl

/-- The smooth diffeomorphism `(t, x) ↦ (X_M, T_M)` from `ℝ × ℝ` onto the open Minkowski wedge
`minkowskiWedgeOpens I_U I_V` induced by `1D` diffeomorphisms `Φ_U, Φ_V` via `txToUV`. -/
def conformalWedgeDiffeomorphTX {I_U I_V : Opens ℝ}
    (Φ_U : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ I_U) (Φ_V : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ I_V) :
    (ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ (minkowskiWedgeOpens I_U I_V) :=
  txToUV.trans (conformalWedgeDiffeomorphUV Φ_U Φ_V)

/-- Defining composition for `conformalWedgeDiffeomorphTX`. -/
theorem conformalWedgeDiffeomorphTX_def {I_U I_V : Opens ℝ}
    (Φ_U : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ I_U) (Φ_V : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ I_V) :
    conformalWedgeDiffeomorphTX Φ_U Φ_V =
      txToUV.trans (conformalWedgeDiffeomorphUV Φ_U Φ_V) := by rfl

/-- Pointwise evaluation of `conformalWedgeDiffeomorphTX` in ambient `(X_M, T_M)` coordinates. -/
@[simp]
theorem coe_conformalWedgeDiffeomorphTX_apply {I_U I_V : Opens ℝ}
    (Φ_U : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ I_U) (Φ_V : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ I_V) (p : ℝ × ℝ) :
    (conformalWedgeDiffeomorphTX Φ_U Φ_V p : ℝ × ℝ) =
      (((Φ_V (p.1 + p.2) : ℝ) - (Φ_U (p.1 - p.2) : ℝ)) / 2,
       ((Φ_V (p.1 + p.2) : ℝ) + (Φ_U (p.1 - p.2) : ℝ)) / 2) := by rfl

/-- Pointwise evaluation of `(conformalWedgeDiffeomorphTX Φ_U Φ_V).symm`. -/
@[simp]
theorem conformalWedgeDiffeomorphTX_symm_apply {I_U I_V : Opens ℝ}
    (Φ_U : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ I_U) (Φ_V : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ I_V)
    (p : minkowskiWedgeOpens I_U I_V) :
    (conformalWedgeDiffeomorphTX Φ_U Φ_V).symm p =
      txToUV.symm ((conformalWedgeDiffeomorphUV Φ_U Φ_V).symm p) := by rfl

private lemma mfderiv_pair_diffeo_apply {I_U I_V : Opens ℝ}
    (Φ_U : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ I_U) (Φ_V : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ I_V)
    (p : ℝ × ℝ) (w : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ)
      (fun q : ℝ × ℝ ↦ ((Φ_U q.1 : ℝ), (Φ_V q.2 : ℝ))) p w : ℝ × ℝ) =
      (deriv (fun s ↦ (Φ_U s : ℝ)) p.1 * (w : ℝ × ℝ).1,
       deriv (fun s ↦ (Φ_V s : ℝ)) p.2 * (w : ℝ × ℝ).2) := by
  have hU_diff : DifferentiableAt ℝ (fun s ↦ (Φ_U s : ℝ)) p.1 :=
    (contMDiff_iff_contDiff.mp (contMDiff_subtype_val.comp Φ_U.contMDiff)).differentiable
      (by simp) p.1
  have hV_diff : DifferentiableAt ℝ (fun s ↦ (Φ_V s : ℝ)) p.2 :=
    (contMDiff_iff_contDiff.mp (contMDiff_subtype_val.comp Φ_V.contMDiff)).differentiable
      (by simp) p.2
  have hF : HasFDerivAt (fun q : ℝ × ℝ ↦ ((Φ_U q.1 : ℝ), (Φ_V q.2 : ℝ)))
      ((deriv (fun s ↦ (Φ_U s : ℝ)) p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (deriv (fun s ↦ (Φ_V s : ℝ)) p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
    (hU_diff.hasDerivAt.comp_hasFDerivAt p hasFDerivAt_fst).prodMk
      (hV_diff.hasDerivAt.comp_hasFDerivAt p hasFDerivAt_snd)
  change mvfderiv 𝓘(ℝ, ℝ × ℝ) (fun q : ℝ × ℝ ↦ ((Φ_U q.1 : ℝ), (Φ_V q.2 : ℝ))) p w = _
  rw [TauCeti.mvfderiv_eq_fderiv_apply, hF.fderiv]
  rfl

private lemma tangentSpaceOpenEquiv_mfderiv_conformalWedgeUV {I_U I_V : Opens ℝ}
    (Φ_U : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ I_U) (Φ_V : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ I_V)
    (p : ℝ × ℝ) (w : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ × ℝ))
      (conformalWedgeDiffeomorphUV Φ_U Φ_V p)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (conformalWedgeDiffeomorphUV Φ_U Φ_V) p w) : ℝ × ℝ) =
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) nullToMinkowski ((Φ_U p.1 : ℝ), (Φ_V p.2 : ℝ))
        (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ)
          (fun q : ℝ × ℝ ↦ ((Φ_U q.1 : ℝ), (Φ_V q.2 : ℝ))) p w) : ℝ × ℝ) := by
  let Φ := conformalWedgeDiffeomorphUV Φ_U Φ_V
  let F : ℝ × ℝ → ℝ × ℝ := fun q ↦ ((Φ_U q.1 : ℝ), (Φ_V q.2 : ℝ))
  have hcomp_eq : (Subtype.val : minkowskiWedgeOpens I_U I_V → ℝ × ℝ) ∘ Φ =
      nullToMinkowski ∘ F := by
    ext q <;> simp [Φ, F]
  have hL := mfderiv_comp_apply p
    (contMDiff_subtype_val.mdifferentiableAt one_ne_zero (x := Φ p))
    (Φ.contMDiff.mdifferentiableAt (by simp)) w
  have hF_diff : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) F p := by
    have hU : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ (fun q : ℝ × ℝ ↦ (Φ_U q.1 : ℝ)) :=
      contMDiff_subtype_val.comp (Φ_U.contMDiff.comp contDiff_fst.contMDiff)
    have hV : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ (fun q : ℝ × ℝ ↦ (Φ_V q.2 : ℝ)) :=
      contMDiff_subtype_val.comp (Φ_V.contMDiff.comp contDiff_snd.contMDiff)
    exact (contMDiff_pair_real hU hV).mdifferentiableAt (by simp)
  have hR := mfderiv_comp_apply p
    (nullToMinkowski.contMDiff.mdifferentiableAt (by simp) (x := F p)) hF_diff w
  rw [TauCeti.Manifold.mfderiv_subtype_val] at hL
  have hL' : (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ × ℝ)) (Φ p)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) Φ p w) : ℝ × ℝ) =
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ)
        ((Subtype.val : minkowskiWedgeOpens I_U I_V → ℝ × ℝ) ∘ Φ) p w : ℝ × ℝ) :=
    congrArg (fun v : TangentSpace 𝓘(ℝ, ℝ × ℝ) (Φ p : ℝ × ℝ) ↦ (v : ℝ × ℝ)) hL.symm
  have hmid : (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ)
        ((Subtype.val : minkowskiWedgeOpens I_U I_V → ℝ × ℝ) ∘ Φ) p w : ℝ × ℝ) =
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (nullToMinkowski ∘ F) p w : ℝ × ℝ) :=
    congrArg (fun fn : (ℝ × ℝ) → (ℝ × ℝ) ↦ (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) fn p w : ℝ × ℝ))
      hcomp_eq
  have hR' : (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (nullToMinkowski ∘ F) p w : ℝ × ℝ) =
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) nullToMinkowski (F p)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) F p w) : ℝ × ℝ) :=
    congrArg (fun v : TangentSpace 𝓘(ℝ, ℝ × ℝ) (nullToMinkowski (F p)) ↦ (v : ℝ × ℝ)) hR
  exact hL'.trans (hmid.trans hR')

/-- Pullback of a Lorentzian metric to an open submanifold preserves signature `(n, 1)`. -/
private theorem isLorentzianMetric_restrictOpenTangentSpace
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)} {n : ℕ}
    (hg : TauCeti.Manifold.IsLorentzianMetric n g) (U : Opens M) :
    TauCeti.Manifold.IsLorentzianMetric n (g.restrictOpenTangentSpace U) := by
  rw [TauCeti.Manifold.isLorentzianMetric_iff] at hg ⊢
  intro x
  let e : ((g.restrictOpenTangentSpace U x).toBilinForm.toQuadraticMap).IsometryEquiv
      ((g (x : M)).toBilinForm.toQuadraticMap) :=
    { toLinearEquiv := (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x).toLinearEquiv
      map_app' := fun v ↦ by
        simp only [LinearMap.BilinMap.toQuadraticMap_apply,
          ContinuousLinearMap.toBilinForm_apply,
          TauCeti.Manifold.ContMDiffNondegenerateMetric.restrictOpenTangentSpace_apply]
        rfl }
  refine Prod.ext ?_ ?_
  · rw [TauCeti.Manifold.ContMDiffNondegenerateMetric.signature_fst,
      QuadraticMap.Equivalent.sigPos_eq ⟨e⟩,
      ← TauCeti.Manifold.ContMDiffNondegenerateMetric.signature_fst, hg (x : M)]
  · rw [TauCeti.Manifold.ContMDiffNondegenerateMetric.signature_snd,
      QuadraticMap.Equivalent.sigNeg_eq ⟨e⟩,
      ← TauCeti.Manifold.ContMDiffNondegenerateMetric.signature_snd, hg (x : M)]

/-- The pulled-back Lorentzian metric in null coordinates `(u, v)` on a conformal wedge
associated to `Φ_U : ℝ ≃ₘ I_U` and `Φ_V : ℝ ≃ₘ I_V`. -/
def conformalWedgeMetricUV {I_U I_V : Opens ℝ}
    (Φ_U : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ I_U) (Φ_V : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ I_V) :
    TauCeti.Manifold.ContMDiffNondegenerateMetric (I := 𝓘(ℝ, ℝ × ℝ)) (M := ℝ × ℝ) :=
  (TauCeti.Manifold.minkowskiMetric2.restrictOpenTangentSpace
    (minkowskiWedgeOpens I_U I_V)).pullbackDiffeomorph
    (conformalWedgeDiffeomorphUV Φ_U Φ_V)

/-- Defining expression for `conformalWedgeMetricUV`. -/
theorem conformalWedgeMetricUV_def {I_U I_V : Opens ℝ}
    (Φ_U : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ I_U) (Φ_V : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ I_V) :
    conformalWedgeMetricUV Φ_U Φ_V =
      (TauCeti.Manifold.minkowskiMetric2.restrictOpenTangentSpace
        (minkowskiWedgeOpens I_U I_V)).pullbackDiffeomorph
        (conformalWedgeDiffeomorphUV Φ_U Φ_V) := by rfl

/-- Exact conformal metric formula in null coordinates `(u, v)`:
`ds² = -U'(u) V'(v) du dv`. -/
@[simp]
theorem conformalWedgeMetricUV_apply {I_U I_V : Opens ℝ}
    (Φ_U : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ I_U) (Φ_V : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ I_V)
    (p : ℝ × ℝ) (w₁ w₂ : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    conformalWedgeMetricUV Φ_U Φ_V p w₁ w₂ =
      -(1 / 2 : ℝ) * (deriv (fun s ↦ (Φ_U s : ℝ)) p.1 *
        deriv (fun s ↦ (Φ_V s : ℝ)) p.2) *
        ((w₁ : ℝ × ℝ).1 * (w₂ : ℝ × ℝ).2 + (w₁ : ℝ × ℝ).2 * (w₂ : ℝ × ℝ).1) := by
  rw [conformalWedgeMetricUV_def,
    TauCeti.Manifold.ContMDiffNondegenerateMetric.pullbackDiffeomorph_apply,
    TauCeti.Manifold.ContMDiffNondegenerateMetric.restrictOpenTangentSpace_apply,
    TauCeti.Manifold.minkowskiMetric2_apply,
    tangentSpaceOpenEquiv_mfderiv_conformalWedgeUV,
    tangentSpaceOpenEquiv_mfderiv_conformalWedgeUV]
  let Fp : ℝ × ℝ := ((Φ_U p.1 : ℝ), (Φ_V p.2 : ℝ))
  let dFw₁ := mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ)
    (fun q : ℝ × ℝ ↦ ((Φ_U q.1 : ℝ), (Φ_V q.2 : ℝ))) p w₁
  let dFw₂ := mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ)
    (fun q : ℝ × ℝ ↦ ((Φ_U q.1 : ℝ), (Φ_V q.2 : ℝ))) p w₂
  have hw₁ : (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) nullToMinkowski Fp dFw₁ : ℝ × ℝ) =
      (((dFw₁ : ℝ × ℝ).2 - (dFw₁ : ℝ × ℝ).1) / 2,
       ((dFw₁ : ℝ × ℝ).2 + (dFw₁ : ℝ × ℝ).1) / 2) :=
    mfderiv_continuousLinearEquiv_toDiffeomorph_apply nullToMinkowskiEquiv Fp dFw₁
  have hw₂ : (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) nullToMinkowski Fp dFw₂ : ℝ × ℝ) =
      (((dFw₂ : ℝ × ℝ).2 - (dFw₂ : ℝ × ℝ).1) / 2,
       ((dFw₂ : ℝ × ℝ).2 + (dFw₂ : ℝ × ℝ).1) / 2) :=
    mfderiv_continuousLinearEquiv_toDiffeomorph_apply nullToMinkowskiEquiv Fp dFw₂
  rw [hw₁, hw₂]
  dsimp only [dFw₁, dFw₂]
  rw [mfderiv_pair_diffeo_apply, mfderiv_pair_diffeo_apply]
  ring

/-- Quadratic form of `conformalWedgeMetricUV`: `ds² = -U'(u) V'(v) du dv`. -/
theorem conformalWedgeMetricUV_diag {I_U I_V : Opens ℝ}
    (Φ_U : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ I_U) (Φ_V : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ I_V)
    (p : ℝ × ℝ) (w : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    conformalWedgeMetricUV Φ_U Φ_V p w w =
      -(deriv (fun s ↦ (Φ_U s : ℝ)) p.1 * deriv (fun s ↦ (Φ_V s : ℝ)) p.2) *
        ((w : ℝ × ℝ).1 * (w : ℝ × ℝ).2) := by
  rw [conformalWedgeMetricUV_apply]
  ring

/-- Every conformal wedge metric in null coordinates `(u, v)` is Lorentzian of signature
`(1, 1)`. -/
theorem isLorentzianMetric_conformalWedgeMetricUV {I_U I_V : Opens ℝ}
    (Φ_U : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ I_U) (Φ_V : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ I_V) :
    TauCeti.Manifold.IsLorentzianMetric 1 (conformalWedgeMetricUV Φ_U Φ_V) :=
  TauCeti.Manifold.isLorentzianMetric_pullbackDiffeomorph
    (isLorentzianMetric_restrictOpenTangentSpace isLorentzianMetric_minkowskiMetric2 _)
    (conformalWedgeDiffeomorphUV Φ_U Φ_V)

/-- The pulled-back Lorentzian metric in `(t, x)` coordinates on a conformal wedge associated
to `Φ_U : ℝ ≃ₘ I_U` and `Φ_V : ℝ ≃ₘ I_V`. -/
def conformalWedgeMetricTX {I_U I_V : Opens ℝ}
    (Φ_U : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ I_U) (Φ_V : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ I_V) :
    TauCeti.Manifold.ContMDiffNondegenerateMetric (I := 𝓘(ℝ, ℝ × ℝ)) (M := ℝ × ℝ) :=
  (TauCeti.Manifold.minkowskiMetric2.restrictOpenTangentSpace
    (minkowskiWedgeOpens I_U I_V)).pullbackDiffeomorph
    (conformalWedgeDiffeomorphTX Φ_U Φ_V)

/-- Defining expression for `conformalWedgeMetricTX`. -/
theorem conformalWedgeMetricTX_def {I_U I_V : Opens ℝ}
    (Φ_U : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ I_U) (Φ_V : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ I_V) :
    conformalWedgeMetricTX Φ_U Φ_V =
      (TauCeti.Manifold.minkowskiMetric2.restrictOpenTangentSpace
        (minkowskiWedgeOpens I_U I_V)).pullbackDiffeomorph
        (conformalWedgeDiffeomorphTX Φ_U Φ_V) := by rfl

/-- `conformalWedgeMetricTX` is the pullback of `conformalWedgeMetricUV` along `txToUV`. -/
theorem conformalWedgeMetricTX_eq_pullbackDiffeomorph {I_U I_V : Opens ℝ}
    (Φ_U : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ I_U) (Φ_V : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ I_V) :
    conformalWedgeMetricTX Φ_U Φ_V =
      (conformalWedgeMetricUV Φ_U Φ_V).pullbackDiffeomorph txToUV := by
  ext p w₁ w₂
  rw [conformalWedgeMetricTX_def,
    TauCeti.Manifold.ContMDiffNondegenerateMetric.pullbackDiffeomorph_apply,
    TauCeti.Manifold.ContMDiffNondegenerateMetric.pullbackDiffeomorph_apply,
    conformalWedgeMetricUV_def,
    TauCeti.Manifold.ContMDiffNondegenerateMetric.pullbackDiffeomorph_apply]
  have hdiff₁ := mfderiv_comp_apply p
    ((conformalWedgeDiffeomorphUV Φ_U Φ_V).contMDiff.mdifferentiableAt (by simp) (x := txToUV p))
    (txToUV.contMDiff.mdifferentiableAt (by simp)) w₁
  have hdiff₂ := mfderiv_comp_apply p
    ((conformalWedgeDiffeomorphUV Φ_U Φ_V).contMDiff.mdifferentiableAt (by simp) (x := txToUV p))
    (txToUV.contMDiff.mdifferentiableAt (by simp)) w₂
  dsimp only [conformalWedgeDiffeomorphTX]
  change (TauCeti.Manifold.minkowskiMetric2.restrictOpenTangentSpace
      (minkowskiWedgeOpens I_U I_V))
      ((conformalWedgeDiffeomorphUV Φ_U Φ_V) (txToUV p))
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ)
        ((conformalWedgeDiffeomorphUV Φ_U Φ_V) ∘ txToUV) p w₁)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ)
        ((conformalWedgeDiffeomorphUV Φ_U Φ_V) ∘ txToUV) p w₂) = _
  rw [hdiff₁, hdiff₂]

/-- Exact conformal metric formula in `(t, x)` coordinates:
`ds² = U'(t - x) V'(t + x) (dx² - dt²)`. -/
@[simp]
theorem conformalWedgeMetricTX_apply {I_U I_V : Opens ℝ}
    (Φ_U : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ I_U) (Φ_V : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ I_V)
    (p : ℝ × ℝ) (w₁ w₂ : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    conformalWedgeMetricTX Φ_U Φ_V p w₁ w₂ =
      (deriv (fun s ↦ (Φ_U s : ℝ)) (p.1 - p.2) *
        deriv (fun s ↦ (Φ_V s : ℝ)) (p.1 + p.2)) *
        ((w₁ : ℝ × ℝ).2 * (w₂ : ℝ × ℝ).2 - (w₁ : ℝ × ℝ).1 * (w₂ : ℝ × ℝ).1) := by
  rw [conformalWedgeMetricTX_eq_pullbackDiffeomorph,
    TauCeti.Manifold.ContMDiffNondegenerateMetric.pullbackDiffeomorph_apply,
    conformalWedgeMetricUV_apply]
  have hw₁ : (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) txToUV p w₁ : ℝ × ℝ) =
      ((w₁ : ℝ × ℝ).1 - (w₁ : ℝ × ℝ).2, (w₁ : ℝ × ℝ).1 + (w₁ : ℝ × ℝ).2) :=
    mfderiv_continuousLinearEquiv_toDiffeomorph_apply txToUVEquiv p w₁
  have hw₂ : (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) txToUV p w₂ : ℝ × ℝ) =
      ((w₂ : ℝ × ℝ).1 - (w₂ : ℝ × ℝ).2, (w₂ : ℝ × ℝ).1 + (w₂ : ℝ × ℝ).2) :=
    mfderiv_continuousLinearEquiv_toDiffeomorph_apply txToUVEquiv p w₂
  rw [hw₁, hw₂, txToUV_apply]
  dsimp only
  ring

/-- Every conformal wedge metric in `(t, x)` coordinates is Lorentzian of signature `(1, 1)`. -/
theorem isLorentzianMetric_conformalWedgeMetricTX {I_U I_V : Opens ℝ}
    (Φ_U : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ I_U) (Φ_V : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ I_V) :
    TauCeti.Manifold.IsLorentzianMetric 1 (conformalWedgeMetricTX Φ_U Φ_V) :=
  TauCeti.Manifold.isLorentzianMetric_pullbackDiffeomorph
    (isLorentzianMetric_restrictOpenTangentSpace isLorentzianMetric_minkowskiMetric2 _)
    (conformalWedgeDiffeomorphTX Φ_U Φ_V)

/-! #### Time Orientation on Open Minkowski Wedges -/

/-- Restrict the standard Minkowski time orientation `∂_{T_M}` to any open subset
`Ω : Opens (ℝ × ℝ)`. -/
def minkowskiTimeOrientation2Restrict (Ω : Opens (ℝ × ℝ)) :
    TauCeti.Manifold.TimeOrientation
      (TauCeti.Manifold.minkowskiMetric2.restrictOpenTangentSpace Ω) where
  timeField :=
    { toFun := fun p : Ω ↦
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ × ℝ)) p).symm
          (TauCeti.Manifold.minkowskiTimeOrientation2 (p : ℝ × ℝ))
      contMDiff_toFun := fun p₀ ↦ by
        rw [contMDiffAt_section_iff]
        let eΩ := trivializationAt (ℝ × ℝ)
          (TangentSpace 𝓘(ℝ, ℝ × ℝ) : Ω → Type _) p₀
        let eM := trivializationAt (ℝ × ℝ)
          (TangentSpace 𝓘(ℝ, ℝ × ℝ) : (ℝ × ℝ) → Type _) (p₀ : ℝ × ℝ)
        have hbase : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞
            (fun y : Ω ↦ (eM ⟨(y : ℝ × ℝ),
              TauCeti.Manifold.minkowskiTimeOrientation2 (y : ℝ × ℝ)⟩).2) p₀ :=
          ((contMDiffAt_section_iff (p₀ : ℝ × ℝ)).1
            (TauCeti.Manifold.minkowskiTimeOrientation2.contMDiff (p₀ : ℝ × ℝ))).comp p₀
            contMDiff_subtype_val.contMDiffAt
        refine hbase.congr_of_eventuallyEq ?_
        filter_upwards [
          eΩ.open_baseSet.mem_nhds (mem_baseSet_trivializationAt _ _ p₀),
          continuousAt_subtype_val.eventually
            (eM.open_baseSet.mem_nhds (mem_baseSet_trivializationAt _ _ (p₀ : ℝ × ℝ))),
          TauCeti.Manifold.eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq
            (I := 𝓘(ℝ, ℝ × ℝ)) p₀] with y hyΩ hyM hsymm
        let z : ℝ × ℝ := (eΩ ⟨y, (TauCeti.Manifold.tangentSpaceOpenEquiv
            (I := 𝓘(ℝ, ℝ × ℝ)) y).symm
          (TauCeti.Manifold.minkowskiTimeOrientation2 (y : ℝ × ℝ))⟩).2
        have hzΩ : eΩ.symmL ℝ y z =
            (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ × ℝ)) y).symm
              (TauCeti.Manifold.minkowskiTimeOrientation2 (y : ℝ × ℝ)) := by
          rw [eΩ.symmL_apply hyΩ]
          exact eΩ.symm_apply_apply_mk hyΩ _
        have hzM : eM.symmL ℝ (y : ℝ × ℝ) z =
            TauCeti.Manifold.minkowskiTimeOrientation2 (y : ℝ × ℝ) := by
          rw [← hsymm z, hzΩ, ContinuousLinearEquiv.apply_symm_apply]
        have hzM' : eM.symm (y : ℝ × ℝ) z =
            TauCeti.Manifold.minkowskiTimeOrientation2 (y : ℝ × ℝ) := by
          rwa [← eM.symmL_apply (R := ℝ) hyM]
        have happly := congrArg (fun v ↦ (eM ⟨(y : ℝ × ℝ), v⟩).2) hzM'
        rw [← happly]
        exact (congrArg Prod.snd
          ((congrArg eM (eM.mk_symm hyM z)).trans (eM.right_inv (eM.mem_target.mpr hyM)))).symm }
  timelike p := by
    rw [TauCeti.Manifold.ContMDiffNondegenerateMetric.restrictOpenTangentSpace_apply]
    change TauCeti.Manifold.minkowskiMetric2 (p : ℝ × ℝ)
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ × ℝ)) p
        ((TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ × ℝ)) p).symm
          (TauCeti.Manifold.minkowskiTimeOrientation2 (p : ℝ × ℝ))))
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ × ℝ)) p
        ((TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ × ℝ)) p).symm
          (TauCeti.Manifold.minkowskiTimeOrientation2 (p : ℝ × ℝ)))) < 0
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact TauCeti.Manifold.minkowskiTimeOrientation2.timelike (p : ℝ × ℝ)

/-- Pointwise coordinates of `minkowskiTimeOrientation2Restrict`. -/
@[simp]
theorem minkowskiTimeOrientation2Restrict_apply (Ω : Opens (ℝ × ℝ)) (p : Ω) :
    (minkowskiTimeOrientation2Restrict Ω p : ℝ × ℝ) = (0, 1) := by
  have h : TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ × ℝ)) p
      (minkowskiTimeOrientation2Restrict Ω p) =
      TauCeti.Manifold.minkowskiTimeOrientation2 (p : ℝ × ℝ) := by
    dsimp only [minkowskiTimeOrientation2Restrict]
    exact ContinuousLinearEquiv.apply_symm_apply _ _
  have h' := congrArg (fun v : TangentSpace 𝓘(ℝ, ℝ × ℝ) (p : ℝ × ℝ) ↦ (v : ℝ × ℝ)) h
  rw [TauCeti.Manifold.tangentSpaceOpenEquiv_apply,
    TauCeti.Manifold.minkowskiTimeOrientation2_apply] at h'
  exact h'

/-- Pullback future time orientation on the conformal wedge in `(u, v)` coordinates. -/
def conformalWedgeTimeOrientationUV {I_U I_V : Opens ℝ}
    (Φ_U : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ I_U) (Φ_V : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ I_V) :
    TauCeti.Manifold.TimeOrientation (conformalWedgeMetricUV Φ_U Φ_V) :=
  (minkowskiTimeOrientation2Restrict (minkowskiWedgeOpens I_U I_V)).pullbackDiffeomorph
    (conformalWedgeDiffeomorphUV Φ_U Φ_V)

/-- Pullback future time orientation on the conformal wedge in `(t, x)` coordinates. -/
def conformalWedgeTimeOrientationTX {I_U I_V : Opens ℝ}
    (Φ_U : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ I_U) (Φ_V : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ I_V) :
    TauCeti.Manifold.TimeOrientation (conformalWedgeMetricTX Φ_U Φ_V) :=
  (minkowskiTimeOrientation2Restrict (minkowskiWedgeOpens I_U I_V)).pullbackDiffeomorph
    (conformalWedgeDiffeomorphTX Φ_U Φ_V)

/-- Pairing a tangent vector `w` with `conformalWedgeTimeOrientationUV` in `(u, v)` coordinates. -/
theorem conformalWedgeMetricUV_timeOrientation_apply {I_U I_V : Opens ℝ}
    (Φ_U : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ I_U) (Φ_V : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ I_V)
    (p : ℝ × ℝ) (w : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    conformalWedgeMetricUV Φ_U Φ_V p (conformalWedgeTimeOrientationUV Φ_U Φ_V p) w =
      -(deriv (fun s ↦ (Φ_U s : ℝ)) p.1 * (w : ℝ × ℝ).1 +
        deriv (fun s ↦ (Φ_V s : ℝ)) p.2 * (w : ℝ × ℝ).2) / 2 := by
  dsimp only [conformalWedgeMetricUV, conformalWedgeTimeOrientationUV]
  rw [TauCeti.Manifold.ContMDiffNondegenerateMetric.pullbackDiffeomorph_apply,
    TauCeti.Manifold.mfderiv_pullbackDiffeomorph_timeOrientation,
    TauCeti.Manifold.ContMDiffNondegenerateMetric.restrictOpenTangentSpace_apply,
    TauCeti.Manifold.minkowskiMetric2_apply,
    tangentSpaceOpenEquiv_mfderiv_conformalWedgeUV]
  have htau : (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ × ℝ))
      (conformalWedgeDiffeomorphUV Φ_U Φ_V p)
      (minkowskiTimeOrientation2Restrict (minkowskiWedgeOpens I_U I_V)
        (conformalWedgeDiffeomorphUV Φ_U Φ_V p)) : ℝ × ℝ) = (0, 1) := by
    rw [TauCeti.Manifold.tangentSpaceOpenEquiv_apply, minkowskiTimeOrientation2Restrict_apply]
  have hw_pair : (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) nullToMinkowski
      ((Φ_U p.1 : ℝ), (Φ_V p.2 : ℝ))
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ)
        (fun q : ℝ × ℝ ↦ ((Φ_U q.1 : ℝ), (Φ_V q.2 : ℝ))) p w) : ℝ × ℝ) =
      ((deriv (fun s ↦ (Φ_V s : ℝ)) p.2 * (w : ℝ × ℝ).2 -
        deriv (fun s ↦ (Φ_U s : ℝ)) p.1 * (w : ℝ × ℝ).1) / 2,
       (deriv (fun s ↦ (Φ_V s : ℝ)) p.2 * (w : ℝ × ℝ).2 +
        deriv (fun s ↦ (Φ_U s : ℝ)) p.1 * (w : ℝ × ℝ).1) / 2) := by
    have h0 := mfderiv_continuousLinearEquiv_toDiffeomorph_apply nullToMinkowskiEquiv
      ((Φ_U p.1 : ℝ), (Φ_V p.2 : ℝ))
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ)
        (fun q : ℝ × ℝ ↦ ((Φ_U q.1 : ℝ), (Φ_V q.2 : ℝ))) p w)
    change (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) nullToMinkowskiEquiv.toDiffeomorph
      ((Φ_U p.1 : ℝ), (Φ_V p.2 : ℝ))
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ)
        (fun q : ℝ × ℝ ↦ ((Φ_U q.1 : ℝ), (Φ_V q.2 : ℝ))) p w) : ℝ × ℝ) = _
    rw [h0, NormedSpace.fromTangentSpace_apply, mfderiv_pair_diffeo_apply]
    rfl
  rw [htau, hw_pair]
  ring

/-- Pairing a tangent vector `w` with `conformalWedgeTimeOrientationTX` in `(t, x)` coordinates. -/
theorem conformalWedgeMetricTX_timeOrientation_apply {I_U I_V : Opens ℝ}
    (Φ_U : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ I_U) (Φ_V : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ I_V)
    (p : ℝ × ℝ) (w : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    conformalWedgeMetricTX Φ_U Φ_V p (conformalWedgeTimeOrientationTX Φ_U Φ_V p) w =
      -(deriv (fun s ↦ (Φ_U s : ℝ)) (p.1 - p.2) * ((w : ℝ × ℝ).1 - (w : ℝ × ℝ).2) +
        deriv (fun s ↦ (Φ_V s : ℝ)) (p.1 + p.2) * ((w : ℝ × ℝ).1 + (w : ℝ × ℝ).2)) / 2 := by
  let ΦUV := conformalWedgeDiffeomorphUV Φ_U Φ_V
  let ΦTX := conformalWedgeDiffeomorphTX Φ_U Φ_V
  let τ := minkowskiTimeOrientation2Restrict (minkowskiWedgeOpens I_U I_V)
  have hcomp :
      mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ΦTX p w =
        mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ΦUV (txToUV p)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) txToUV p w) := by
    change mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (ΦUV ∘ txToUV) p w = _
    exact mfderiv_comp_apply p (ΦUV.contMDiff.mdifferentiableAt (by simp) (x := txToUV p))
      (txToUV.contMDiff.mdifferentiableAt (by simp)) w
  have hred :
      conformalWedgeMetricTX Φ_U Φ_V p (conformalWedgeTimeOrientationTX Φ_U Φ_V p) w =
        conformalWedgeMetricUV Φ_U Φ_V (txToUV p)
          (conformalWedgeTimeOrientationUV Φ_U Φ_V (txToUV p))
          (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) txToUV p w) := by
    dsimp only [conformalWedgeMetricTX, conformalWedgeTimeOrientationTX,
      conformalWedgeMetricUV, conformalWedgeTimeOrientationUV]
    rw [TauCeti.Manifold.ContMDiffNondegenerateMetric.pullbackDiffeomorph_apply,
      TauCeti.Manifold.mfderiv_pullbackDiffeomorph_timeOrientation,
      TauCeti.Manifold.ContMDiffNondegenerateMetric.pullbackDiffeomorph_apply,
      TauCeti.Manifold.mfderiv_pullbackDiffeomorph_timeOrientation]
    change (TauCeti.Manifold.minkowskiMetric2.restrictOpenTangentSpace
        (minkowskiWedgeOpens I_U I_V))
        (ΦTX p) (τ (ΦTX p)) (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ΦTX p w) =
      (TauCeti.Manifold.minkowskiMetric2.restrictOpenTangentSpace
        (minkowskiWedgeOpens I_U I_V))
        (ΦUV (txToUV p)) (τ (ΦUV (txToUV p)))
        (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ΦUV (txToUV p)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) txToUV p w))
    dsimp only [ΦTX, ΦUV, conformalWedgeDiffeomorphTX]
    rw [← hcomp]
    rfl
  have hw : (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) txToUV p w : ℝ × ℝ) =
      ((w : ℝ × ℝ).1 - (w : ℝ × ℝ).2, (w : ℝ × ℝ).1 + (w : ℝ × ℝ).2) :=
    mfderiv_continuousLinearEquiv_toDiffeomorph_apply txToUVEquiv p w
  rw [hred, conformalWedgeMetricUV_timeOrientation_apply, hw, txToUV_apply]

end Papers.arxiv_2607_26693

end
