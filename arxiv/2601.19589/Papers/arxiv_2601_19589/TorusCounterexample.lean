module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Susovan Pal, "Identifiability of the
   Unnormalized Graph Laplace Operators", arXiv:2601.19589, https://arxiv.org/abs/2601.19589.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Riemannian.FlatTorus
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Papers.arxiv_2601_19589.Extrinsic
public import Papers.arxiv_2601_19589.Intrinsic

import TauCeti.Geometry.Manifold.Immersion.Differential

/-!
# Flat Torus Counterexample and Joint Hypothesis Non-Vacuity

This module formalizes Remark 3.4 (`\label{rem:extrinsic_metric_not_identifiable}`) and Example 3.5
(`\label{ex:torus_volume_same_metric_diff}`) of Susovan Pal, *Identifiability of the Unnormalized
Graph Laplace Operators* (`arXiv:2601.19589`), together with an explicit joint non-vacuity witness
on the `2`-torus `UnitAddTorus (Fin 2)` showing that every main identifiability theorem's
hypotheses are simultaneously inhabited on a non-degenerate compact smooth manifold.

## Main declarations

* `Papers.arxiv_2601_19589.cliffordTorusEmbedding`: the smooth Clifford torus embedding
  `𝕋² → ℝ⁴` sending `(x, y)` to `(cos(2πx), sin(2πx), cos(2πy), sin(2πy))` (rescaled from period
  `2π` to the canonical unit-period torus `UnitAddTorus (Fin 2)`).
* `Papers.arxiv_2601_19589.contMDiff_cliffordTorusEmbedding`,
  `Papers.arxiv_2601_19589.injective_cliffordTorusEmbedding`,
  `Papers.arxiv_2601_19589.isEmbedding_cliffordTorusEmbedding`,
  `Papers.arxiv_2601_19589.injective_mfderiv_cliffordTorusEmbedding`,
  `Papers.arxiv_2601_19589.isImmersion_cliffordTorusEmbedding`,
  `Papers.arxiv_2601_19589.isSmoothEmbedding_cliffordTorusEmbedding`: proof that
  `cliffordTorusEmbedding` is a `C^∞` smooth embedding with injective differential everywhere.
* `Papers.arxiv_2601_19589.anisotropicTorusMetric`: the anisotropic flat Riemannian metric
  `g₂ = a² dx² + a⁻² dy²` on `UnitAddTorus (Fin 2)` for `a > 0`.
* `Papers.arxiv_2601_19589.torus_volume_same_metric_diff`: Example 3.5
  (`\label{ex:torus_volume_same_metric_diff}`), proving that for any `a > 0` with `a ≠ 1`, any
  `t : ℝ`, and any continuous sampling density `p ∈ C(𝕋², ℝ)`:
  `g₂ ≠ g₁`, `g₂.volume = g₁.volume`, and
  `extrinsicGraphLaplacian g₁ cliffordTorusEmbedding continuous_cliffordTorusEmbedding t p =
    extrinsicGraphLaplacian g₂ cliffordTorusEmbedding continuous_cliffordTorusEmbedding t p`.
* `Papers.arxiv_2601_19589.extrinsic_metric_not_identifiable_on_torus`: Remark 3.4
  (`\label{rem:extrinsic_metric_not_identifiable}`), exhibiting two distinct flat Riemannian
  metrics `g₁ ≠ g₂` on `UnitAddTorus (Fin 2)` with identical Riemannian volume `g₁.volume =
  g₂.volume` whose extrinsic continuous graph Laplace operators along `cliffordTorusEmbedding`
  coincide for every `t > 0` and every strictly positive density `p ∈ C(𝕋², ℝ)`.
* `Papers.arxiv_2601_19589.joint_hypotheses_inhabited_on_torus`: explicit joint witness
  confirming non-vacuity of all main intrinsic and extrinsic identifiability theorems on
  `UnitAddTorus (Fin 2)`.
-/

public section

noncomputable section

open Bundle Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold Matrix Real Topology

namespace Papers.arxiv_2601_19589

local instance instFactZeroLtOne : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-! ### 1. The Clifford torus embedding `𝕋² → ℝ⁴` -/

section CliffordEmbedding

/-- The Clifford torus embedding `𝕋² → ℝ⁴` on the unit-period `2`-torus `UnitAddTorus (Fin 2)`,
mapping `(x, y)` to `(cos(2πx), sin(2πx), cos(2πy), sin(2πy))`. -/
def cliffordTorusEmbedding (z : UnitAddTorus (Fin 2)) : EuclideanSpace ℝ (Fin 4) :=
  (EuclideanSpace.equiv (Fin 4) ℝ).symm
    ![((AddCircle.toCircle (z 0) : ℂ)).re, ((AddCircle.toCircle (z 0) : ℂ)).im,
      ((AddCircle.toCircle (z 1) : ℂ)).re, ((AddCircle.toCircle (z 1) : ℂ)).im]

private lemma cliffordTorusEmbedding_comp_ofEuclidean (t : EuclideanSpace ℝ (Fin 2)) :
    cliffordTorusEmbedding (UnitAddTorus.ofEuclidean 2 t) =
      (EuclideanSpace.equiv (Fin 4) ℝ).symm
        ![Real.cos (2 * Real.pi * t.ofLp 0), Real.sin (2 * Real.pi * t.ofLp 0),
          Real.cos (2 * Real.pi * t.ofLp 1), Real.sin (2 * Real.pi * t.ofLp 1)] := by
  simp only [cliffordTorusEmbedding, UnitAddTorus.ofEuclidean_apply,
    AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp, Complex.exp_mul_I]
  norm_cast
  congr 1
  ext i
  fin_cases i <;>
    simp [-Complex.ofReal_cos, -Complex.ofReal_sin, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im]

private lemma contDiff_cliffordTorusEmbedding_lift :
    ContDiff ℝ (∞ : ℕ∞ω) (cliffordTorusEmbedding ∘ UnitAddTorus.ofEuclidean 2) := by
  rw [← (EuclideanSpace.equiv (Fin 4) ℝ).comp_contDiff_iff]
  have hfun :
      (EuclideanSpace.equiv (Fin 4) ℝ) ∘ (cliffordTorusEmbedding ∘ UnitAddTorus.ofEuclidean 2) =
        fun t : EuclideanSpace ℝ (Fin 2) ↦
          ![Real.cos (2 * Real.pi * t.ofLp 0), Real.sin (2 * Real.pi * t.ofLp 0),
            Real.cos (2 * Real.pi * t.ofLp 1), Real.sin (2 * Real.pi * t.ofLp 1)] := by
    ext t i
    simp [cliffordTorusEmbedding_comp_ofEuclidean]
  rw [hfun, contDiff_pi]
  intro i
  fin_cases i
  · exact Real.contDiff_cos.comp (contDiff_const.mul
      ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).comp
        (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap).contDiff)
  · exact Real.contDiff_sin.comp (contDiff_const.mul
      ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).comp
        (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap).contDiff)
  · exact Real.contDiff_cos.comp (contDiff_const.mul
      ((ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)).comp
        (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap).contDiff)
  · exact Real.contDiff_sin.comp (contDiff_const.mul
      ((ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)).comp
        (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap).contDiff)

/-- Smoothness (`C^∞`) of the Clifford torus embedding `cliffordTorusEmbedding : 𝕋² → ℝ⁴`. -/
theorem contMDiff_cliffordTorusEmbedding :
    ContMDiff (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (∞ : ℕ∞ω) cliffordTorusEmbedding :=
  (UnitAddTorus.contMDiff_iff_contDiff_comp_ofEuclidean (n := 2)).mpr
    contDiff_cliffordTorusEmbedding_lift

/-- Continuity of the Clifford torus embedding `cliffordTorusEmbedding : 𝕋² → ℝ⁴`. -/
theorem continuous_cliffordTorusEmbedding : Continuous cliffordTorusEmbedding :=
  contMDiff_cliffordTorusEmbedding.continuous

/-- Injectivity of the Clifford torus embedding `cliffordTorusEmbedding : 𝕋² → ℝ⁴`. -/
theorem injective_cliffordTorusEmbedding : Function.Injective cliffordTorusEmbedding := by
  intro x y hxy
  have h0 : (cliffordTorusEmbedding x).ofLp 0 = (cliffordTorusEmbedding y).ofLp 0 :=
    congrArg (fun u : EuclideanSpace ℝ (Fin 4) ↦ u.ofLp 0) hxy
  have h1 : (cliffordTorusEmbedding x).ofLp 1 = (cliffordTorusEmbedding y).ofLp 1 :=
    congrArg (fun u : EuclideanSpace ℝ (Fin 4) ↦ u.ofLp 1) hxy
  have h2 : (cliffordTorusEmbedding x).ofLp 2 = (cliffordTorusEmbedding y).ofLp 2 :=
    congrArg (fun u : EuclideanSpace ℝ (Fin 4) ↦ u.ofLp 2) hxy
  have h3 : (cliffordTorusEmbedding x).ofLp 3 = (cliffordTorusEmbedding y).ofLp 3 :=
    congrArg (fun u : EuclideanSpace ℝ (Fin 4) ↦ u.ofLp 3) hxy
  change ((AddCircle.toCircle (x 0) : ℂ)).re = ((AddCircle.toCircle (y 0) : ℂ)).re at h0
  change ((AddCircle.toCircle (x 0) : ℂ)).im = ((AddCircle.toCircle (y 0) : ℂ)).im at h1
  change ((AddCircle.toCircle (x 1) : ℂ)).re = ((AddCircle.toCircle (y 1) : ℂ)).re at h2
  change ((AddCircle.toCircle (x 1) : ℂ)).im = ((AddCircle.toCircle (y 1) : ℂ)).im at h3
  have hc0 : AddCircle.toCircle (x 0) = AddCircle.toCircle (y 0) :=
    Subtype.ext (Complex.ext h0 h1)
  have hc1 : AddCircle.toCircle (x 1) = AddCircle.toCircle (y 1) :=
    Subtype.ext (Complex.ext h2 h3)
  ext i
  fin_cases i
  · exact AddCircle.injective_toCircle one_ne_zero hc0
  · exact AddCircle.injective_toCircle one_ne_zero hc1

/-- Topological embedding property of `cliffordTorusEmbedding : 𝕋² → ℝ⁴`. -/
theorem isEmbedding_cliffordTorusEmbedding : Topology.IsEmbedding cliffordTorusEmbedding :=
  (continuous_cliffordTorusEmbedding.isClosedEmbedding
    injective_cliffordTorusEmbedding).isEmbedding

/-- At every point `z ∈ 𝕋²`, the differential of `cliffordTorusEmbedding` is injective. -/
theorem injective_mfderiv_cliffordTorusEmbedding (z : UnitAddTorus (Fin 2)) :
    Function.Injective
      (mfderiv (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
        𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) cliffordTorusEmbedding z) := by
  obtain ⟨t, rfl⟩ := UnitAddTorus.surjective_ofEuclidean 2 z
  intro v₁ v₂ hv
  rw [← sub_eq_zero, ← map_sub] at hv
  suffices hzero : ∀ v : Fin 2 → ℝ,
      mfderiv (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
        𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) cliffordTorusEmbedding
        (UnitAddTorus.ofEuclidean 2 t) v = 0 → v = 0 from
    sub_eq_zero.mp (hzero (v₁ - v₂) hv)
  intro v hv0
  let vE : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm v
  have hcomp_deriv :
      HasFDerivAt (cliffordTorusEmbedding ∘ UnitAddTorus.ofEuclidean 2)
        (fderiv ℝ (cliffordTorusEmbedding ∘ UnitAddTorus.ofEuclidean 2) t) t :=
    (contDiff_cliffordTorusEmbedding_lift.differentiable (by simp) t).hasFDerivAt
  have hchain := mfderiv_comp t
    ((contMDiff_cliffordTorusEmbedding.mdifferentiable (by simp)) (UnitAddTorus.ofEuclidean 2 t))
    (((UnitAddTorus.contMDiff_ofEuclidean (n := 2) (∞ : ℕ∞ω)).mdifferentiable (by simp)) t)
  have hmf_eq :
      (mfderiv (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
        𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) cliffordTorusEmbedding
        (UnitAddTorus.ofEuclidean 2 t)) v =
      (fderiv ℝ (cliffordTorusEmbedding ∘ UnitAddTorus.ofEuclidean 2) t) vE := by
    have hvE : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
        (UnitAddTorus.ofEuclidean 2) t vE = v := by
      rw [UnitAddTorus.mfderiv_ofEuclidean_apply]
      rfl
    have happ := DFunLike.congr_fun hchain vE
    change mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
        (cliffordTorusEmbedding ∘ UnitAddTorus.ofEuclidean 2) t vE =
      mfderiv (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
        𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) cliffordTorusEmbedding (UnitAddTorus.ofEuclidean 2 t)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
          (UnitAddTorus.ofEuclidean 2) t vE) at happ
    rw [hvE, mfderiv_eq_fderiv] at happ
    exact happ.symm
  rw [hmf_eq] at hv0
  have hcoord (i : Fin 4) :
      HasDerivAt
        (fun s : ℝ ↦
          (cliffordTorusEmbedding (UnitAddTorus.ofEuclidean 2 (t + s • vE))).ofLp i)
        ((fderiv ℝ (cliffordTorusEmbedding ∘ UnitAddTorus.ofEuclidean 2) t vE).ofLp i) 0 := by
    have hline : HasDerivAt (fun s : ℝ ↦ t + s • vE) vE 0 :=
      (((hasDerivAt_id (0 : ℝ)).smul_const vE).const_add t).congr_deriv (one_smul ℝ vE)
    have ht0 : t + (0 : ℝ) • vE = t := by simp
    have hcomp0 :
        HasFDerivAt (cliffordTorusEmbedding ∘ UnitAddTorus.ofEuclidean 2)
          (fderiv ℝ (cliffordTorusEmbedding ∘ UnitAddTorus.ofEuclidean 2) t)
          (t + (0 : ℝ) • vE) := by
      rwa [ht0]
    have h1 := hcomp0.comp_hasDerivAt 0 hline
    have hproj : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 4) ↦ u.ofLp i)
        ((ContinuousLinearMap.proj (R := ℝ) i).comp
          (EuclideanSpace.equiv (Fin 4) ℝ).toContinuousLinearMap)
        (cliffordTorusEmbedding (UnitAddTorus.ofEuclidean 2 (t + (0 : ℝ) • vE))) :=
      ((ContinuousLinearMap.proj (R := ℝ) i).comp
        (EuclideanSpace.equiv (Fin 4) ℝ).toContinuousLinearMap).hasFDerivAt
    exact hproj.comp_hasDerivAt 0 h1
  have hd0 : HasDerivAt (fun s : ℝ ↦ Real.cos (2 * Real.pi * (t.ofLp 0 + s * v 0)))
      (-(2 * Real.pi * v 0) * Real.sin (2 * Real.pi * t.ofLp 0)) 0 := by
    have ha : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * (t.ofLp 0 + s * v 0))
        (2 * Real.pi * v 0) 0 := by
      have h1 : HasDerivAt (fun s : ℝ ↦ t.ofLp 0 + s * v 0) (v 0) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v 0)).const_add (t.ofLp 0)
      simpa using h1.const_mul (2 * Real.pi)
    have hc := (Real.hasDerivAt_cos (2 * Real.pi * (t.ofLp 0 + (0 : ℝ) * v 0))).comp 0 ha
    refine hc.congr_deriv ?_
    simp [mul_comm]
  have hd1 : HasDerivAt (fun s : ℝ ↦ Real.sin (2 * Real.pi * (t.ofLp 0 + s * v 0)))
      ((2 * Real.pi * v 0) * Real.cos (2 * Real.pi * t.ofLp 0)) 0 := by
    have ha : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * (t.ofLp 0 + s * v 0))
        (2 * Real.pi * v 0) 0 := by
      have h1 : HasDerivAt (fun s : ℝ ↦ t.ofLp 0 + s * v 0) (v 0) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v 0)).const_add (t.ofLp 0)
      simpa using h1.const_mul (2 * Real.pi)
    have hc := (Real.hasDerivAt_sin (2 * Real.pi * (t.ofLp 0 + (0 : ℝ) * v 0))).comp 0 ha
    refine hc.congr_deriv ?_
    simp [mul_comm]
  have hd2 : HasDerivAt (fun s : ℝ ↦ Real.cos (2 * Real.pi * (t.ofLp 1 + s * v 1)))
      (-(2 * Real.pi * v 1) * Real.sin (2 * Real.pi * t.ofLp 1)) 0 := by
    have ha : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * (t.ofLp 1 + s * v 1))
        (2 * Real.pi * v 1) 0 := by
      have h1 : HasDerivAt (fun s : ℝ ↦ t.ofLp 1 + s * v 1) (v 1) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v 1)).const_add (t.ofLp 1)
      simpa using h1.const_mul (2 * Real.pi)
    have hc := (Real.hasDerivAt_cos (2 * Real.pi * (t.ofLp 1 + (0 : ℝ) * v 1))).comp 0 ha
    refine hc.congr_deriv ?_
    simp [mul_comm]
  have hd3 : HasDerivAt (fun s : ℝ ↦ Real.sin (2 * Real.pi * (t.ofLp 1 + s * v 1)))
      ((2 * Real.pi * v 1) * Real.cos (2 * Real.pi * t.ofLp 1)) 0 := by
    have ha : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * (t.ofLp 1 + s * v 1))
        (2 * Real.pi * v 1) 0 := by
      have h1 : HasDerivAt (fun s : ℝ ↦ t.ofLp 1 + s * v 1) (v 1) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v 1)).const_add (t.ofLp 1)
      simpa using h1.const_mul (2 * Real.pi)
    have hc := (Real.hasDerivAt_sin (2 * Real.pi * (t.ofLp 1 + (0 : ℝ) * v 1))).comp 0 ha
    refine hc.congr_deriv ?_
    simp [mul_comm]
  have heq0 : -(2 * Real.pi * v 0) * Real.sin (2 * Real.pi * t.ofLp 0) = 0 := by
    have h0 := hcoord 0
    have hfun0 :
        (fun s : ℝ ↦ (cliffordTorusEmbedding (UnitAddTorus.ofEuclidean 2 (t + s • vE))).ofLp 0) =
          fun s : ℝ ↦ Real.cos (2 * Real.pi * (t.ofLp 0 + s * v 0)) := by
      ext s
      simp only [cliffordTorusEmbedding_comp_ofEuclidean, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, vE]
      rfl
    rw [hfun0, hv0] at h0
    exact (hd0.unique h0).trans rfl
  have heq1 : (2 * Real.pi * v 0) * Real.cos (2 * Real.pi * t.ofLp 0) = 0 := by
    have h1 := hcoord 1
    have hfun1 :
        (fun s : ℝ ↦ (cliffordTorusEmbedding (UnitAddTorus.ofEuclidean 2 (t + s • vE))).ofLp 1) =
          fun s : ℝ ↦ Real.sin (2 * Real.pi * (t.ofLp 0 + s * v 0)) := by
      ext s
      simp only [cliffordTorusEmbedding_comp_ofEuclidean, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, vE]
      rfl
    rw [hfun1, hv0] at h1
    exact (hd1.unique h1).trans rfl
  have heq2 : -(2 * Real.pi * v 1) * Real.sin (2 * Real.pi * t.ofLp 1) = 0 := by
    have h2 := hcoord 2
    have hfun2 :
        (fun s : ℝ ↦ (cliffordTorusEmbedding (UnitAddTorus.ofEuclidean 2 (t + s • vE))).ofLp 2) =
          fun s : ℝ ↦ Real.cos (2 * Real.pi * (t.ofLp 1 + s * v 1)) := by
      ext s
      simp only [cliffordTorusEmbedding_comp_ofEuclidean, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, vE]
      rfl
    rw [hfun2, hv0] at h2
    exact (hd2.unique h2).trans rfl
  have heq3 : (2 * Real.pi * v 1) * Real.cos (2 * Real.pi * t.ofLp 1) = 0 := by
    have h3 := hcoord 3
    have hfun3 :
        (fun s : ℝ ↦ (cliffordTorusEmbedding (UnitAddTorus.ofEuclidean 2 (t + s • vE))).ofLp 3) =
          fun s : ℝ ↦ Real.sin (2 * Real.pi * (t.ofLp 1 + s * v 1)) := by
      ext s
      simp only [cliffordTorusEmbedding_comp_ofEuclidean, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, vE]
      rfl
    rw [hfun3, hv0] at h3
    exact (hd3.unique h3).trans rfl
  have hv0_eq : v 0 = 0 := by
    have hsq : (2 * Real.pi * v 0) ^ 2 = 0 := by
      calc (2 * Real.pi * v 0) ^ 2
          = (-(2 * Real.pi * v 0) * Real.sin (2 * Real.pi * t.ofLp 0)) ^ 2 +
              ((2 * Real.pi * v 0) * Real.cos (2 * Real.pi * t.ofLp 0)) ^ 2 := by
            have hsc := Real.sin_sq_add_cos_sq (2 * Real.pi * t.ofLp 0)
            calc (2 * Real.pi * v 0) ^ 2
                = (2 * Real.pi * v 0) ^ 2 *
                    (Real.sin (2 * Real.pi * t.ofLp 0) ^ 2 +
                      Real.cos (2 * Real.pi * t.ofLp 0) ^ 2) := by rw [hsc, mul_one]
              _ = _ := by ring
        _ = 0 := by rw [heq0, heq1]; norm_num
    have hmul : 2 * Real.pi * v 0 = 0 := sq_eq_zero_iff.mp hsq
    exact (mul_eq_zero.mp hmul).resolve_left (by positivity)
  have hv1_eq : v 1 = 0 := by
    have hsq : (2 * Real.pi * v 1) ^ 2 = 0 := by
      calc (2 * Real.pi * v 1) ^ 2
          = (-(2 * Real.pi * v 1) * Real.sin (2 * Real.pi * t.ofLp 1)) ^ 2 +
              ((2 * Real.pi * v 1) * Real.cos (2 * Real.pi * t.ofLp 1)) ^ 2 := by
            have hsc := Real.sin_sq_add_cos_sq (2 * Real.pi * t.ofLp 1)
            calc (2 * Real.pi * v 1) ^ 2
                = (2 * Real.pi * v 1) ^ 2 *
                    (Real.sin (2 * Real.pi * t.ofLp 1) ^ 2 +
                      Real.cos (2 * Real.pi * t.ofLp 1) ^ 2) := by rw [hsc, mul_one]
              _ = _ := by ring
        _ = 0 := by rw [heq2, heq3]; norm_num
    have hmul : 2 * Real.pi * v 1 = 0 := sq_eq_zero_iff.mp hsq
    exact (mul_eq_zero.mp hmul).resolve_left (by positivity)
  ext i
  fin_cases i
  · exact hv0_eq
  · exact hv1_eq

/-- Smooth immersion property (`C^∞`) of `cliffordTorusEmbedding : 𝕋² → ℝ⁴`. -/
theorem isImmersion_cliffordTorusEmbedding :
    IsImmersion (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (∞ : ℕ∞ω) cliffordTorusEmbedding :=
  contMDiff_cliffordTorusEmbedding.isImmersion_of_injective_mfderiv (by simp)
    injective_mfderiv_cliffordTorusEmbedding

/-- Smooth embedding property (`C^∞`) of `cliffordTorusEmbedding : 𝕋² → ℝ⁴`. -/
theorem isSmoothEmbedding_cliffordTorusEmbedding :
    IsSmoothEmbedding (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (∞ : ℕ∞ω) cliffordTorusEmbedding :=
  ⟨isImmersion_cliffordTorusEmbedding, isEmbedding_cliffordTorusEmbedding⟩

end CliffordEmbedding

/-! ### 2. Anisotropic flat torus metric `g₂ = a² dx² + a⁻² dy²` and Example 3.5 -/

section AnisotropicMetric

private def anisotropicScaleEquiv (a : ℝ) (ha : 0 < a) :
    EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).trans
    ((ContinuousLinearEquiv.piCongrRight fun i : Fin 2 ↦
        ContinuousLinearEquiv.unitsEquivAut ℝ
          (Units.mk0 (if i = 0 then a else a⁻¹)
            (by split_ifs <;> positivity))).trans
      (EuclideanSpace.equiv (Fin 2) ℝ).symm)

private lemma anisotropicScaleEquiv_apply (a : ℝ) (ha : 0 < a)
    (v : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    (anisotropicScaleEquiv a ha v).ofLp i = if i = 0 then a * v.ofLp 0 else a⁻¹ * v.ofLp 1 := by
  fin_cases i <;> simp [anisotropicScaleEquiv, mul_comm]

private def anisotropicEuclidMetric (a : ℝ) (ha : 0 < a) :
    ContMDiffRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (∞ : ℕ∞ω)
      (EuclideanSpace ℝ (Fin 2))
      (fun x : EuclideanSpace ℝ (Fin 2) ↦
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x) :=
  ((riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin 2))).ofLE (m := (∞ : ℕ∞ω)) le_top).pullback
    (f := ⇑(anisotropicScaleEquiv a ha).toContinuousLinearMap)
    (anisotropicScaleEquiv a ha).toContinuousLinearMap.contMDiff
    (fun x ↦ by
      rw [((anisotropicScaleEquiv a ha).toContinuousLinearMap.hasMFDerivAt (x := x)).mfderiv]
      exact (anisotropicScaleEquiv a ha).injective)

private lemma anisotropicEuclidMetric_inner (a : ℝ) (ha : 0 < a)
    (x : EuclideanSpace ℝ (Fin 2))
    (v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x) :
    (anisotropicEuclidMetric a ha).inner x v w =
      a ^ 2 * ((v : EuclideanSpace ℝ (Fin 2)).ofLp 0 * (w : EuclideanSpace ℝ (Fin 2)).ofLp 0) +
        a⁻¹ ^ 2 *
          ((v : EuclideanSpace ℝ (Fin 2)).ofLp 1 * (w : EuclideanSpace ℝ (Fin 2)).ofLp 1) := by
  have hmf := ((anisotropicScaleEquiv a ha).toContinuousLinearMap.hasMFDerivAt (x := x)).mfderiv
  dsimp only [anisotropicEuclidMetric]
  rw [ContMDiffRiemannianMetric.pullback_inner, ContMDiffRiemannianMetric.ofLE_inner]
  change inner ℝ
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (anisotropicScaleEquiv a ha).toContinuousLinearMap x v)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (anisotropicScaleEquiv a ha).toContinuousLinearMap x w) = _
  rw [hmf]
  let vE : EuclideanSpace ℝ (Fin 2) := v
  let wE : EuclideanSpace ℝ (Fin 2) := w
  change inner ℝ (anisotropicScaleEquiv a ha vE) (anisotropicScaleEquiv a ha wE) =
    a ^ 2 * (vE.ofLp 0 * wE.ofLp 0) + a⁻¹ ^ 2 * (vE.ofLp 1 * wE.ofLp 1)
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp only [star_trivial, anisotropicScaleEquiv_apply, ↓reduceIte,
    Fin.one_eq_zero_iff, Nat.succ_ne_self]
  ring

private lemma anisotropicEuclidMetric_compat (a : ℝ) (ha : 0 < a)
    (x x' : EuclideanSpace ℝ (Fin 2))
    (v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x)
    (v' w' : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x') :
    UnitAddTorus.ofEuclidean 2 x = UnitAddTorus.ofEuclidean 2 x' →
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) (UnitAddTorus.ofEuclidean 2) x v =
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) (UnitAddTorus.ofEuclidean 2) x' v' →
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) (UnitAddTorus.ofEuclidean 2) x w =
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) (UnitAddTorus.ofEuclidean 2) x' w' →
    (anisotropicEuclidMetric a ha).inner x v w = (anisotropicEuclidMetric a ha).inner x' v' w' := by
  intro _ hv hw
  have hv' : (v : EuclideanSpace ℝ (Fin 2)) = (v' : EuclideanSpace ℝ (Fin 2)) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).injective <|
      (UnitAddTorus.mfderiv_ofEuclidean_apply x v).symm.trans
        (hv.trans (UnitAddTorus.mfderiv_ofEuclidean_apply x' v'))
  have hw' : (w : EuclideanSpace ℝ (Fin 2)) = (w' : EuclideanSpace ℝ (Fin 2)) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).injective <|
      (UnitAddTorus.mfderiv_ofEuclidean_apply x w).symm.trans
        (hw.trans (UnitAddTorus.mfderiv_ofEuclidean_apply x' w'))
  rw [anisotropicEuclidMetric_inner, anisotropicEuclidMetric_inner, hv', hw']

/-- The anisotropic flat Riemannian metric `g₂ = a² dx² + a⁻² dy²` on the `2`-torus
`UnitAddTorus (Fin 2)` for `a > 0` (Example 3.5, `\label{ex:torus_volume_same_metric_diff}`). -/
def anisotropicTorusMetric (a : ℝ) (ha : 0 < a) :
    ContMDiffRiemannianMetric (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) (∞ : ℕ∞ω) (Fin 2 → ℝ)
      (fun x : UnitAddTorus (Fin 2) ↦
        TangentSpace (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) x) :=
  (anisotropicEuclidMetric a ha).descend
    (UnitAddTorus.isLocalDiffeomorph_ofEuclidean ((∞ : ℕ∞ω) + 1))
    (UnitAddTorus.surjective_ofEuclidean 2)
    (anisotropicEuclidMetric_compat a ha)

/-- Inner product formula for `anisotropicTorusMetric a ha`:
`g₂(x)(v, w) = a² v₀ w₀ + a⁻² v₁ w₁`. -/
@[simp]
theorem anisotropicTorusMetric_inner (a : ℝ) (ha : 0 < a)
    (x : UnitAddTorus (Fin 2)) (v w : Fin 2 → ℝ) :
    (anisotropicTorusMetric a ha).inner x v w =
      a ^ 2 * (v 0 * w 0) + a⁻¹ ^ 2 * (v 1 * w 1) := by
  obtain ⟨y, rfl⟩ := UnitAddTorus.surjective_ofEuclidean 2 x
  let vE : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) y :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm v
  let wE : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) y :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm w
  have hv : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
      (UnitAddTorus.ofEuclidean 2) y vE = v := by
    rw [UnitAddTorus.mfderiv_ofEuclidean_apply]
    rfl
  have hw : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
      (UnitAddTorus.ofEuclidean 2) y wE = w := by
    rw [UnitAddTorus.mfderiv_ofEuclidean_apply]
    rfl
  have hdesc := ContMDiffRiemannianMetric.descend_inner_mfderiv
    (anisotropicEuclidMetric a ha)
    (UnitAddTorus.isLocalDiffeomorph_ofEuclidean ((∞ : ℕ∞ω) + 1))
    (UnitAddTorus.surjective_ofEuclidean 2)
    (anisotropicEuclidMetric_compat a ha) y vE wE
  rw [hv, hw] at hdesc
  rw [anisotropicTorusMetric, hdesc, anisotropicEuclidMetric_inner]
  rfl

/-- For `a > 0` with `a ≠ 1`, `anisotropicTorusMetric a ha` is strictly distinct from the standard
flat metric `UnitAddTorus.flatMetric 2`. -/
theorem anisotropicTorusMetric_ne_flatMetric {a : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) :
    anisotropicTorusMetric a ha ≠ UnitAddTorus.flatMetric 2 := by
  intro heq
  have h0 := congrArg (fun g : ContMDiffRiemannianMetric
      (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) (∞ : ℕ∞ω) (Fin 2 → ℝ)
      (fun x : UnitAddTorus (Fin 2) ↦
        TangentSpace (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) x) ↦
    g.inner 0 ![1, 0] ![1, 0]) heq
  simp only [anisotropicTorusMetric_inner, UnitAddTorus.flatMetric_inner, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero] at h0
  have hfac : (a - 1) * (a + 1) = 0 := by linarith [sq a]
  rcases mul_eq_zero.mp hfac with hsub | hadd
  · exact ha1 (sub_eq_zero.mp hsub)
  · linarith

/-- The Riemannian volume measure on `UnitAddTorus (Fin 2)` for `anisotropicTorusMetric a ha`
coincides with the canonical flat Riemannian volume measure `(UnitAddTorus.flatMetric 2).volume`. -/
theorem volume_anisotropicTorusMetric {a : ℝ} (ha : 0 < a) :
    (anisotropicTorusMetric a ha).volume = (UnitAddTorus.flatMetric 2).volume := by
  let g₁ := UnitAddTorus.flatMetric 2
  let g₂ := anisotropicTorusMetric a ha
  have hratio : ∀ x : UnitAddTorus (Fin 2), g₁.volumeRatio g₂ x = 1 := by
    intro x
    let e0 : Fin 2 → ℝ := Riemannian.Tensor.chartLocalFrame
      (I := ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) x ⟨0, by simp⟩ x
    let e1 : Fin 2 → ℝ := Riemannian.Tensor.chartLocalFrame
      (I := ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) x ⟨1, by simp⟩ x
    let F : Matrix (Fin 2) (Fin 2) ℝ := !![e0 0, e1 0; e0 1, e1 1]
    let D : Matrix (Fin 2) (Fin 2) ℝ := !![a ^ 2, 0; 0, a⁻¹ ^ 2]
    let eFin : Fin (Module.finrank ℝ (Fin 2 → ℝ)) ≃ Fin 2 :=
      finCongr (Module.finrank_fin_fun ℝ)
    let G₁ := (Riemannian.Tensor.chartGramMatrix
      (I := ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
      (WithMetric.toWithMetric g₁ x) (WithMetric.toWithMetric g₁ x)).reindex eFin eFin
    let G₂ := (Riemannian.Tensor.chartGramMatrix
      (I := ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
      (WithMetric.toWithMetric g₂ x) (WithMetric.toWithMetric g₂ x)).reindex eFin eFin
    have hG₁ : G₁ = Fᵀ * F := by
      ext i j
      dsimp only [G₁, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.coe_fn_symm_mk]
      rw [Riemannian.Tensor.chartGramMatrix_apply, WithMetric.inner_def,
        WithMetric.mfderiv_ofWithMetric_chartLocalFrame,
        WithMetric.mfderiv_ofWithMetric_chartLocalFrame]
      change g₁.inner x _ _ = (Fᵀ * F) i j
      fin_cases i <;> fin_cases j <;>
        · simp only [F, e0, e1, eFin, g₁, finCongr_symm_apply, Fin.zero_eta, Fin.mk_one,
            Fin.sum_univ_two, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          dsimp only [Fin.cast]
          exact (UnitAddTorus.flatMetric_inner x
            (Riemannian.Tensor.chartLocalFrame
              (I := ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) x _ x)
            (Riemannian.Tensor.chartLocalFrame
              (I := ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) x _ x)).trans
            (by simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one])
    have hG₂ : G₂ = Fᵀ * (D * F) := by
      ext i j
      dsimp only [G₂, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.coe_fn_symm_mk]
      rw [Riemannian.Tensor.chartGramMatrix_apply, WithMetric.inner_def,
        WithMetric.mfderiv_ofWithMetric_chartLocalFrame,
        WithMetric.mfderiv_ofWithMetric_chartLocalFrame]
      change g₂.inner x _ _ = (Fᵀ * (D * F)) i j
      fin_cases i <;> fin_cases j <;>
        · simp only [F, D, e0, e1, eFin, g₂, finCongr_symm_apply, Fin.zero_eta, Fin.mk_one,
            Fin.sum_univ_two, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          dsimp only [Fin.cast]
          exact (anisotropicTorusMetric_inner a ha x
            (Riemannian.Tensor.chartLocalFrame
              (I := ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) x _ x)
            (Riemannian.Tensor.chartLocalFrame
              (I := ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) x _ x)).trans
            (by simp only [Fin.val_zero, Fin.val_one]; ring)
    have hdetD : D.det = 1 := by
      simp only [D, Matrix.det_fin_two_of, mul_zero, sub_zero]
      have ha_ne : a ≠ 0 := ha.ne'
      field_simp [ha_ne]
    have hdet : G₂.det = G₁.det := by
      rw [hG₁, hG₂, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, hdetD, one_mul]
    rw [ContMDiffRiemannianMetric.volumeRatio_def, TauCeti.chartVolumeDensity_def,
      TauCeti.chartVolumeDensity_def, ← Matrix.det_reindex_self eFin,
      ← Matrix.det_reindex_self eFin]
    change Real.sqrt G₂.det / Real.sqrt G₁.det = 1
    have hdens_eq : Real.sqrt G₂.det = Real.sqrt G₁.det := congrArg Real.sqrt hdet
    have hpos : 0 < Real.sqrt G₁.det := by
      rw [Matrix.det_reindex_self, ← TauCeti.chartVolumeDensity_def]
      exact TauCeti.chartVolumeDensity_pos _ (by
        rw [TangentBundle.trivializationAt_baseSet]
        exact (WithMetric.mem_chartAt_source_iff _ _).mpr (mem_chart_source _ x))
    rw [hdens_eq, div_self hpos.ne']
  rw [g₁.volume_eq_withDensity_volumeRatio g₂]
  simp [g₁, hratio]

/-- **Example 3.5 (`\label{ex:torus_volume_same_metric_diff}`) and Remark 3.4
(`\label{rem:extrinsic_metric_not_identifiable}`)**:
On the `2`-torus `UnitAddTorus (Fin 2)` embedded into `ℝ⁴` via `cliffordTorusEmbedding`, for any
`a > 0` with `a ≠ 1`, any `t : ℝ`, and any continuous sampling density `p ∈ C(𝕋², ℝ)`, the
standard flat metric `g₁ = dx² + dy²` and the anisotropic flat metric `g₂ = a² dx² + a⁻² dy²`
satisfy:
1. `g₂ ≠ g₁`,
2. `g₂.volume = g₁.volume`, and
3. `extrinsicGraphLaplacian g₁ cliffordTorusEmbedding continuous_cliffordTorusEmbedding t p =
      extrinsicGraphLaplacian g₂ cliffordTorusEmbedding continuous_cliffordTorusEmbedding t p`.

Thus, for a fixed embedding `ι`, bandwidth `t`, and density `p`, the extrinsic unnormalized graph
Laplace operator identifies `μ_g` (Corollary 3.2) but cannot identify the Riemannian metric `g`. -/
theorem torus_volume_same_metric_diff {a : ℝ} (ha : 0 < a) (ha1 : a ≠ 1)
    {p : C(UnitAddTorus (Fin 2), ℝ)} {t : ℝ} :
    anisotropicTorusMetric a ha ≠ UnitAddTorus.flatMetric 2 ∧
      (anisotropicTorusMetric a ha).volume = (UnitAddTorus.flatMetric 2).volume ∧
      extrinsicGraphLaplacian (UnitAddTorus.flatMetric 2)
        cliffordTorusEmbedding continuous_cliffordTorusEmbedding t p =
      extrinsicGraphLaplacian (anisotropicTorusMetric a ha)
        cliffordTorusEmbedding continuous_cliffordTorusEmbedding t p := by
  refine ⟨anisotropicTorusMetric_ne_flatMetric ha ha1, volume_anisotropicTorusMetric ha, ?_⟩
  ext f x
  simp only [extrinsicGraphLaplacian_apply, volume_anisotropicTorusMetric ha]

/-- **Remark 3.4 (`\label{rem:extrinsic_metric_not_identifiable}`)**:
There exist two distinct smooth Riemannian metrics `g₁ ≠ g₂` on `UnitAddTorus (Fin 2)` having the
same Riemannian volume measure `g₁.volume = g₂.volume` such that for every bandwidth `t > 0` and
every strictly positive continuous sampling density `p ∈ C(𝕋², ℝ)`, the extrinsic continuous graph
Laplace operators along `cliffordTorusEmbedding` coincide:
`L^{\mathrm{ext}}_{t,p}(g₁; ι) = L^{\mathrm{ext}}_{t,p}(g₂; ι)`. -/
theorem extrinsic_metric_not_identifiable_on_torus :
    ∃ g₁ g₂ : ContMDiffRiemannianMetric (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
        (∞ : ℕ∞ω) (Fin 2 → ℝ)
        (fun x : UnitAddTorus (Fin 2) ↦
          TangentSpace (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) x),
      g₁ ≠ g₂ ∧ g₁.volume = g₂.volume ∧
        ∀ (t : ℝ) (_ : 0 < t) (p : C(UnitAddTorus (Fin 2), ℝ)) (_ : ∀ x, 0 < p x),
          extrinsicGraphLaplacian g₁ cliffordTorusEmbedding
              continuous_cliffordTorusEmbedding t p =
            extrinsicGraphLaplacian g₂ cliffordTorusEmbedding
              continuous_cliffordTorusEmbedding t p :=
  ⟨UnitAddTorus.flatMetric 2, anisotropicTorusMetric 2 zero_lt_two,
    (anisotropicTorusMetric_ne_flatMetric zero_lt_two (by norm_num)).symm,
    (volume_anisotropicTorusMetric zero_lt_two).symm,
    fun _ _ _ _ ↦ (torus_volume_same_metric_diff zero_lt_two (by norm_num)).2.2⟩

end AnisotropicMetric

/-! ### 3. Joint non-vacuity witness on the `2`-torus -/

section NonVacuity

/-- **Joint intended-domain non-vacuity witness**: on the compact smooth `2`-torus
`UnitAddTorus (Fin 2)` equipped with the canonical flat metric `g := UnitAddTorus.flatMetric 2`,
the Clifford torus embedding `ι := cliffordTorusEmbedding : 𝕋² → ℝ⁴`, the uniform density
`p := ContinuousMap.const (UnitAddTorus (Fin 2)) (1 : ℝ)`, and bandwidth `t := 1`, all standing
and local hypotheses of the intrinsic and extrinsic identifiability theorems
(`intrinsic_metric_identifiable`, `intrinsic_density_identifiable`, `intrinsic_joint_identifiable`,
`extrinsic_identifies_measure`, `extrinsic_identifies_volume`, `extrinsic_identifies_density`,
`extrinsic_induced_metric_identifiable`, `extrinsic_fixed_embedding_identifies_density`,
`extrinsic_joint_identifies_metric_and_density`) hold simultaneously and yield identical
self-recovery conclusions. -/
theorem joint_hypotheses_inhabited_on_torus :
    let g := UnitAddTorus.flatMetric 2
    let p : C(UnitAddTorus (Fin 2), ℝ) := ContinuousMap.const (UnitAddTorus (Fin 2)) 1
    let t : ℝ := 1
    let hι := isSmoothEmbedding_cliffordTorusEmbedding
    let g_ind := inducedEuclideanMetric (n := (∞ : ℕ∞ω)) cliffordTorusEmbedding hι.contMDiff
      (hι.isImmersion.mfderiv_injective (by simp))
    (0 < t) ∧
      (∀ x : UnitAddTorus (Fin 2), 0 < p x) ∧
      (∫ x, p x ∂g.volume = 1) ∧
      (∃ x y : UnitAddTorus (Fin 2), x ≠ y) ∧
      IsSmoothEmbedding (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
        𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (∞ : ℕ∞ω) cliffordTorusEmbedding ∧
      (g = g ∧ g.volume = g.volume ∧
        g.volume.withDensity (fun y ↦ ENNReal.ofReal (p y)) =
          g.volume.withDensity (fun y ↦ ENNReal.ofReal (p y)) ∧
        p = p) ∧
      (g_ind = g_ind ∧ g_ind.volume = g_ind.volume ∧ p = p) := by
  intro g p t hι g_ind
  have hp : ∀ x : UnitAddTorus (Fin 2), 0 < p x := fun _ ↦ zero_lt_one
  have hvol_univ : g.volume Set.univ = 1 := by
    let _ := UnitAddTorus.flatRiemannianBundle 2
    let _ := UnitAddTorus.flatIsContMDiffRiemannianBundle 2
    let _ := UnitAddTorus.flatIsContinuousRiemannianBundle 2
    have hmp : MeasurePreserving (WithMetric.homeomorph g)
        (TauCeti.riemannianVolume (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) (WithMetric g))
        (TauCeti.riemannianVolume (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
          (UnitAddTorus (Fin 2))) :=
      Homeomorph.measurePreserving_riemannianVolume (WithMetric.homeomorph g)
        fun x v w ↦ by
          rw [WithMetric.coe_homeomorph, WithMetric.inner_def]
          exact (UnitAddTorus.inner_flatTorus x.ofWithMetric _ _).trans
            (UnitAddTorus.flatMetric_inner x.ofWithMetric _ _).symm
    have hvol : g.volume =
        TauCeti.riemannianVolume (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
          (UnitAddTorus (Fin 2)) := by
      rw [g.volume_def, ← WithMetric.coe_homeomorph]
      exact hmp.map_eq
    rw [hvol, UnitAddTorus.riemannianVolume_flatMetric_univ]
  have hint_p : ∫ x, p x ∂g.volume = 1 := by
    simp only [p, ContinuousMap.const_apply, integral_const, smul_eq_mul, mul_one,
      Measure.real, hvol_univ, ENNReal.toReal_one]
  have hnontriv : ∃ x y : UnitAddTorus (Fin 2), x ≠ y := by
    refine ⟨0, ![(1 / 2 : ℝ), 0], fun h ↦ ?_⟩
    have h0 : ((0 : UnitAddTorus (Fin 2)) 0) = ((![(1 / 2 : ℝ), 0] : UnitAddTorus (Fin 2)) 0) :=
      congrFun h 0
    simp only [Pi.zero_apply, Matrix.cons_val_zero] at h0
    have hne : ((1 / 2 : ℝ) : UnitAddCircle) ≠ 0 := by
      intro hzero
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 ((QuotientAddGroup.eq_zero_iff _).1 hzero)
      have hk_eq : (k : ℝ) = 1 / 2 := by simpa [zsmul_eq_mul] using hk
      have hlt : (k : ℝ) < 1 := by linarith
      have hgt : (0 : ℝ) < k := by linarith
      have hk_lt : k < 1 := by exact_mod_cast hlt
      have hk_gt : 0 < k := by exact_mod_cast hgt
      omega
    exact hne h0.symm
  have him : g = g := intrinsic_metric_identifiable (zero_lt_one : (0 : ℝ) < 1) hp rfl
  have hid : p = p := intrinsic_density_identifiable (zero_lt_one : (0 : ℝ) < 1) g hp hp rfl
  have hij : g = g ∧ p = p :=
    intrinsic_joint_identifiable (zero_lt_one : (0 : ℝ) < 1) hp hp rfl
  have hem : g.volume.withDensity (fun y ↦ ENNReal.ofReal (p y)) =
      g.volume.withDensity (fun y ↦ ENNReal.ofReal (p y)) :=
    extrinsic_identifies_measure (zero_lt_one : (0 : ℝ) < 1) hι hp hp rfl
  have hev : g.volume = g.volume :=
    extrinsic_identifies_volume (zero_lt_one : (0 : ℝ) < 1) hι hp rfl
  have hed : p = p :=
    extrinsic_identifies_density (zero_lt_one : (0 : ℝ) < 1) hι g hp hp rfl
  have hei :
      (∀ x y : UnitAddTorus (Fin 2),
        ‖cliffordTorusEmbedding x - cliffordTorusEmbedding y‖ =
          ‖cliffordTorusEmbedding x - cliffordTorusEmbedding y‖) ∧
        g_ind = g_ind :=
    extrinsic_induced_metric_identifiable (n := (∞ : ℕ∞ω)) (zero_lt_one : (0 : ℝ) < 1) hp hι hι rfl
  have hefd : p = p :=
    extrinsic_fixed_embedding_identifies_density (n := (∞ : ℕ∞ω)) (zero_lt_one : (0 : ℝ) < 1)
      hι hp hp rfl
  have hej :
      (∀ x y : UnitAddTorus (Fin 2),
        ‖cliffordTorusEmbedding x - cliffordTorusEmbedding y‖ =
          ‖cliffordTorusEmbedding x - cliffordTorusEmbedding y‖) ∧
        g_ind = g_ind ∧ g_ind.volume = g_ind.volume ∧ p = p :=
    extrinsic_joint_identifies_metric_and_density (n := (∞ : ℕ∞ω)) (zero_lt_one : (0 : ℝ) < 1)
      hι hι hp hp rfl
  exact ⟨zero_lt_one, hp, hint_p, hnontriv, hι,
    ⟨him.trans hij.1, hev, hem, hid.trans (hij.2.trans (hed.trans hefd))⟩,
    ⟨hei.2.trans hej.2.1, hej.2.2.1, hej.2.2.2⟩⟩

end NonVacuity

end Papers.arxiv_2601_19589
