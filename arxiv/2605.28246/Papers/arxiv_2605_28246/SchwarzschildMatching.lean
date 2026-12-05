module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Aarif A, Soumya Chakrabarti,
   "Conformal Symmetry and Non-Singular Scalar field Collapse", arXiv:2605.28246 (v1),
   https://arxiv.org/abs/2605.28246. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.PseudoRiemannian.EddingtonFinkelstein
public import Papers.arxiv_2605_28246.ScalarCollapseEqns

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.QuadraticForm.Signature
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Schwarzschild Exterior Matching, Misner--Sharp Mass, and Junction ODE

Formalizes FRW reduction (`radialTimeMetric_frw`), west-coast Eddington--Finkelstein metric
(`westCoastEFMetric`) and Schwarzschild exterior (`schwarzschildEFMetric`, signature `(1, 3)`),
general interior metric (`sphericalInteriorMetric`), Misner--Sharp mass (`misnerSharpMass`),
extrinsic junction equivalence (`extrinsic_radialTime_iff`), first integral (`1stint`), `λ₀ = 0`
integration (`exactevoconf`), and vanishing mass `m = 0` for `A₁ = γ₀ ((t - t₀)² - r²)`.
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Function LinearMap.BilinForm Manifold Metric Set
open TauCeti TauCeti.Manifold TauCeti.Manifold.ContMDiffNondegenerateMetric TopologicalSpace
open VectorField
open scoped ContDiff Manifold Matrix Topology

namespace Papers.arxiv_2605_28246

section LocalNotation

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "I4" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
local notation "T4" => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))

private lemma fin4_elim {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (i : Fin 4) : P i := by fin_cases i <;> assumption

private lemma hasDerivAt_fst {f : ℝ → ℝ → ℝ} (hf : ContDiff ℝ ∞ (Function.uncurry f)) (t r : ℝ) :
    HasDerivAt (fun s ↦ f s r) (deriv (fun s ↦ f s r) t) t :=
  ((hf.comp (contDiff_id.prodMk (contDiff_const (c := r)))).differentiable (by simp) t).hasDerivAt

private lemma hasDerivAt_snd {f : ℝ → ℝ → ℝ} (hf : ContDiff ℝ ∞ (Function.uncurry f)) (t r : ℝ) :
    HasDerivAt (fun u ↦ f t u) (deriv (fun u ↦ f t u) r) r :=
  ((hf.comp ((contDiff_const (c := t)).prodMk contDiff_id)).differentiable (by simp) r).hasDerivAt

private lemma eq_of_pairing_openCoordField {U : Opens SphericalDom}
    (g : ContMDiffNondegenerateMetric (I := I4) (M := U)) {x : U} {u v : T4 x}
    (h : ∀ i : Fin 4, g x u (openCoordField U i x) = g x v (openCoordField U i x)) : u = v := by
  refine sub_eq_zero.mp ((g.nondegenerate x).1 (u - v) fun w ↦ ?_)
  rw [← (openCoordBasis U x).sum_equivFun w, ContinuousLinearMap.toBilinForm_apply, map_sum]
  exact Finset.sum_eq_zero fun i _ ↦ by
    simp only [map_smul, smul_eq_mul, map_sub, _root_.sub_apply, openCoordBasis_apply, h i,
      sub_self, mul_zero]

private lemma extChartAt_open_eq (U : Opens SphericalDom) (x : U) :
    (extChartAt I4 x : U → E4) = openPt := by
  ext y; simp [extChartAt, Opens.chartAt_eq, chartAt, openPt_def]

private lemma tangentCoordChange_open_eq_id (U : Opens SphericalDom) (x₀ y : U) (v : E4) :
    tangentCoordChange I4 x₀ y y v = v := by
  have hev : (↑(extChartAt I4 y) ∘ ↑(extChartAt I4 x₀).symm) =ᶠ[𝓝 (openPt y)] id := by
    filter_upwards [(isOpen_extChartAt_target x₀).mem_nhds (extChartAt_open_eq U x₀ ▸
      (extChartAt I4 x₀).map_source (by rw [extChartAt_source]; simp [Opens.chartAt_eq]))]
      with z hz
    rw [Function.comp_apply, id_eq, extChartAt_open_eq U y, ← extChartAt_open_eq U x₀]
    exact (extChartAt I4 x₀).right_inv hz
  rw [tangentCoordChange_def, extChartAt_open_eq U x₀, modelWithCornersSelf_coe, Set.range_id,
    fderivWithin_univ, hev.fderiv_eq, fderiv_id]; rfl

private lemma contMDiff_openPt_coord (U : Opens SphericalDom) (i : Fin 4) :
    ContMDiff I4 𝓘(ℝ) ∞ (fun y : U ↦ openPt y i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contMDiff.comp (contMDiff_openPt U)

private def sphDiagBilin (a00 a01 a11 c θ : ℝ) : E4 →L[ℝ] E4 →L[ℝ] ℝ :=
  let p := EuclideanSpace.proj (𝕜 := ℝ)
  a00 • (p 0).smulRight (p 0) + a01 • ((p 0).smulRight (p 1) + (p 1).smulRight (p 0)) +
    a11 • (p 1).smulRight (p 1) - (c ^ 2) • (p 2).smulRight (p 2) -
    (c * Real.sin θ) ^ 2 • (p 3).smulRight (p 3)

private lemma sphDiagBilin_apply (a00 a01 a11 c θ : ℝ) (u v : E4) :
    sphDiagBilin a00 a01 a11 c θ u v = a00 * (u 0 * v 0) + a01 * (u 0 * v 1 + u 1 * v 0) +
      a11 * (u 1 * v 1) - c ^ 2 * (u 2 * v 2) - (c * Real.sin θ) ^ 2 * (u 3 * v 3) := by
  unfold sphDiagBilin; simp only [_root_.sub_apply, _root_.add_apply, smul_apply, smul_eq_mul,
    ContinuousLinearMap.smulRight_apply, EuclideanSpace.proj, PiLp.proj_apply]

private lemma sphDiagBilin_comm (a00 a01 a11 c θ : ℝ) (u v : E4) :
    sphDiagBilin a00 a01 a11 c θ u v = sphDiagBilin a00 a01 a11 c θ v u := by
  simp only [sphDiagBilin_apply]; ring

private def mkSphDiagMetric (U : Opens SphericalDom) (a00 a01 a11 c : U → ℝ)
    (h00 : ContMDiff I4 𝓘(ℝ) ∞ a00) (h01 : ContMDiff I4 𝓘(ℝ) ∞ a01)
    (h11 : ContMDiff I4 𝓘(ℝ) ∞ a11) (hc : ContMDiff I4 𝓘(ℝ) ∞ c)
    (hnd : ∀ x : U, ∀ u : E4,
      (∀ v : E4, sphDiagBilin (a00 x) (a01 x) (a11 x) (c x) (openPt x 2) u v = 0) → u = 0) :
    ContMDiffNondegenerateMetric (I := I4) (M := U) where
  toContMDiffSection := ⟨fun x ↦ (sphDiagBilin (a00 x) (a01 x) (a11 x) (c x)
      (openPt x 2)).bilinearComp (toOpenVec x).toContinuousLinearMap
      (toOpenVec x).toContinuousLinearMap, fun x₀ ↦ by
    rw [contMDiffAt_section_iff]
    have hb : ContMDiff I4 𝓘(ℝ, E4 →L[ℝ] E4 →L[ℝ] ℝ) ∞
        (fun y : U ↦ sphDiagBilin (a00 y) (a01 y) (a11 y) (c y) (openPt y 2)) :=
      ((((h00.smul contMDiff_const).add (h01.smul contMDiff_const)).add
        (h11.smul contMDiff_const)).sub ((hc.pow 2).smul contMDiff_const)).sub
        (((hc.mul (Real.contDiff_sin.contMDiff.comp (contMDiff_openPt_coord U 2))).pow 2).smul
          contMDiff_const)
    refine (hb x₀).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_); ext v w
    rw [Bundle.trivializationAt_bilinearForm_apply (x₀ := x₀) (x := y)
      (by simp [Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_source]),
      tangentCoordChange_open_eq_id, tangentCoordChange_open_eq_id]
    let u : T4 y := v; let z : T4 y := w
    change (sphDiagBilin _ _ _ _ _).bilinearComp _ _ u z = _
    rw [ContinuousLinearMap.bilinearComp_apply, ContinuousLinearEquiv.coe_coe,
      toOpenVec_eq_coe, toOpenVec_eq_coe]⟩
  symm x := ⟨fun u v ↦ sphDiagBilin_comm _ _ _ _ _ _ _⟩
  nondegenerate x :=
    have hsep : ∀ u : T4 x, (∀ v : T4 x, sphDiagBilin (a00 x) (a01 x) (a11 x) (c x)
        (openPt x 2) (toOpenVec x u) (toOpenVec x v) = 0) → u = 0 := fun u hu ↦
      (toOpenVec x).injective ((map_zero (toOpenVec x)).symm ▸
        hnd x _ fun w ↦ by simpa using hu ((toOpenVec x).symm w))
    ⟨hsep, fun v hv ↦ hsep v fun u ↦ (sphDiagBilin_comm _ _ _ _ _ _ _).trans (hv u)⟩
private lemma mkSphDiagMetric_apply (U : Opens SphericalDom) {a00 a01 a11 c : U → ℝ}
    {h00 h01 h11 hc hnd} (x : U) (u v : T4 x) :
    mkSphDiagMetric U a00 a01 a11 c h00 h01 h11 hc hnd x u v =
      a00 x * (toOpenVec x u 0 * toOpenVec x v 0) +
        a01 x * (toOpenVec x u 0 * toOpenVec x v 1 + toOpenVec x u 1 * toOpenVec x v 0) +
        a11 x * (toOpenVec x u 1 * toOpenVec x v 1) -
        c x ^ 2 * (toOpenVec x u 2 * toOpenVec x v 2) -
        (c x * Real.sin (openPt x 2)) ^ 2 * (toOpenVec x u 3 * toOpenVec x v 3) := by
  change sphDiagBilin (a00 x) (a01 x) (a11 x) (c x) (openPt x 2)
    (toOpenVec x u) (toOpenVec x v) = _; rw [sphDiagBilin_apply]
private lemma signature_eq_one_three_of_orthonormal {U : Opens SphericalDom}
    (g : ContMDiffNondegenerateMetric (I := I4) (M := U)) (x : U) (e : Fin 4 → T4 x)
    (hle : LinearIndependent ℝ e)
    (horth : ∀ i j : Fin 4, g x (e i) (e j) = Matrix.diagonal ![(1 : ℝ), -1, -1, -1] i j) :
    g.signature x = (1, 3) := by
  let bas := basisOfLinearIndependentOfCardEqFinrank hle
    (by rw [Fintype.card_fin, TauCeti.finrank_tangentSpace, finrank_euclideanSpace_fin])
  let w : Fin 4 → ℝ := ![1, -1, -1, -1]
  have heq : QuadraticMap.Equivalent (g x).toBilinForm.toQuadraticMap
      (QuadraticMap.weightedSumSquares ℝ w) :=
    ⟨{ toLinearEquiv := bas.equivFun, map_app' v := by
        have hv : ∑ i, bas.equivFun v i • e i = v := by
          simpa only [bas, coe_basisOfLinearIndependentOfCardEqFinrank] using bas.sum_equivFun v
        change QuadraticMap.weightedSumSquares ℝ w (bas.equivFun v) = (g x).toBilinForm v v
        conv_rhs => rw [← hv]
        simp only [QuadraticMap.weightedSumSquares_apply, map_sum, LinearMap.sum_apply, map_smul,
          LinearMap.smul_apply, smul_eq_mul, ContinuousLinearMap.toBilinForm_apply, horth, w,
          Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte]
        exact Finset.sum_congr rfl fun i _ ↦ by ring }⟩
  exact Prod.ext (by rw [signature_fst, QuadraticForm.sigPos_of_equiv_weightedSumSquares heq,
      show ({i : Fin 4 | 0 < w i} : Set (Fin 4)) = {0} by ext i; fin_cases i <;> simp [w],
      Set.ncard_singleton])
    (by rw [signature_snd, QuadraticForm.sigNeg_of_equiv_weightedSumSquares heq,
      show ({i : Fin 4 | w i < 0} : Set (Fin 4)) = {1, 2, 3} by ext i; fin_cases i <;> simp [w]]
        norm_num)
private lemma mvfderiv_radialTime_openCoordField_of_contMDiff (U : Opens SphericalDom)
    {f : ℝ → ℝ → ℝ} (hf : ContMDiff I4 𝓘(ℝ) ∞ (fun y : U ↦ f (openPt y 0) (openPt y 1)))
    (x : U) (i : Fin 4) :
    mvfderiv I4 (fun y : U ↦ f (openPt y 0) (openPt y 1)) x (openCoordField U i x) =
      match i with
      | 0 => deriv (fun t ↦ f t (openPt x 1)) (openPt x 0)
      | 1 => deriv (fun r ↦ f (openPt x 0) r) (openPt x 1) | 2 => 0 | 3 => 0 := by
  let F : U → ℝ := fun y ↦ f (openPt y 0) (openPt y 1)
  let G : E4 → ℝ := fun z ↦ f (z 0) (z 1); let ec := extChartAt I4 x
  have hec : ec x = openPt x := congrFun (extChartAt_open_eq U x) x
  have hev : G =ᶠ[𝓝 (openPt x)] F ∘ ec.symm := by
    filter_upwards [(isOpen_extChartAt_target x).mem_nhds
      (hec ▸ ec.map_source (by rw [extChartAt_source]; simp))] with z hz
    simp only [Function.comp_apply, F, G]
    rw [show openPt (ec.symm z) = z by rw [← extChartAt_open_eq U x]; exact ec.right_inv hz]
  have hG : DifferentiableAt ℝ G (openPt x) := (hec ▸ ((hf x).mdifferentiableAt
    (by simp)).differentiableAt_comp_extChartAt_symm).congr_of_eventuallyEq hev
  change mvfderiv I4 (fun y : U ↦ G (openPt y)) x (openCoordField U i x) = _
  rw [mvfderiv_ambient_openCoordField hG i]
  let γ : ℝ → E4 := fun s ↦ openPt x + (s - openPt x i) • coordVec i
  have hγ0 : γ (openPt x i) = openPt x := by simp [γ]
  have hd := (hγ0 ▸ hG).hasFDerivAt.comp_hasDerivAt (openPt x i) (by
    simpa [γ] using (((hasDerivAt_id (openPt x i)).sub_const
      (openPt x i)).smul_const (coordVec i)).const_add (openPt x))
  rw [hγ0] at hd; induction i using fin4_elim
  · exact hd.deriv.symm.trans (by congr 1; ext t; simp [G, γ, coordVec_apply])
  · exact hd.deriv.symm.trans (by congr 1; ext r; simp [G, γ, coordVec_apply])
  all_goals exact hd.deriv.symm.trans (by
    rw [show G ∘ γ = fun _ ↦ f (openPt x 0) (openPt x 1) by ext; simp [G, γ, coordVec_apply]]
    simp)
private lemma eq_of_deriv_eq_zero_on_open_convex {f : ℝ → ℝ} {s : Set ℝ} (hs_open : IsOpen s)
    (hs_conv : Convex ℝ s) (hf : ∀ x ∈ s, DifferentiableAt ℝ f x)
    (hzero : ∀ x ∈ s, deriv f x = 0) {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) : f x = f y :=
  hs_conv.is_const_of_fderivWithin_eq_zero (fun z hz ↦ (hf z hz).differentiableWithinAt)
    (fun z hz ↦ by rw [((hf z hz).hasDerivAt.hasFDerivAt.hasFDerivWithinAt).fderivWithin
      (hs_open.uniqueDiffWithinAt hz), hzero z hz]; simp) hx hy
private lemma deriv_eq_div_sq {f g num : ℝ → ℝ} {t a ad nd : ℝ} (ha : a ≠ 0)
    (hev : f =ᶠ[𝓝 t] fun s ↦ num s / g s ^ 2) (hg : g t = a)
    (hdg : HasDerivAt g ad t) (hdn : HasDerivAt num nd t) :
    deriv f t = (nd * a - 2 * num t * ad) / a ^ 3 := by
  rw [hev.deriv_eq]
  exact ((hdn.fun_div (hdg.fun_pow 2) (pow_ne_zero 2 (hg ▸ ha))).congr_deriv
    (by simp [hg]; field_simp [ha])).deriv

/-! ### 1. FRW Special Case -/

lemma contMDiff_invAbsTime (U : Opens SphericalDom) (β : ℝ → ℝ) (hβ : ContDiff ℝ ∞ β)
    (hβne : ∀ x : U, β (openPt x 0) ≠ 0) :
    ContMDiff I4 𝓘(ℝ) ∞ (fun x : U ↦ |β (openPt x 0)|⁻¹) := by
  convert contMDiff_invAbsRadialTime U (fun t _ ↦ β t) (hβ.comp contDiff_fst) hβne using 1
  ext x; exact (invAbsRadialTime_def U (fun t _ ↦ β t) x).symm
/-- For `γ₀ = 0` (`A(t, r) = β(t)`), `radialTimeMetric` reduces to the spatially flat
Friedmann--Robertson--Walker conformal metric. -/
theorem radialTimeMetric_frw (U : Opens SphericalDom) (β : ℝ → ℝ) (hβ : ContDiff ℝ ∞ β)
    (hβne : ∀ x : U, β (openPt x 0) ≠ 0)
    (hΘ : ContMDiff I4 𝓘(ℝ) ∞ (fun x : U ↦ |β (openPt x 0)|⁻¹))
    (hΘ_pos : ∀ x : U, 0 < |β (openPt x 0)|⁻¹) :
    radialTimeMetric U (fun t _ ↦ β t) (hβ.comp contDiff_fst) hβne =
      conformalMetric U (fun x : U ↦ |β (openPt x 0)|⁻¹) hΘ hΘ_pos := by
  ext x u v
  exact (radialTimeMetric_apply U (fun t _ ↦ β t) (hβ.comp contDiff_fst) hβne x u v).trans (by
    rw [conformalMetric_apply U _ hΘ hΘ_pos, inv_pow, inv_pow, sq_abs])
/-- Pointwise evaluation of the FRW reduction `ds² = β(t)⁻² (dt² - dr² - r² dΩ²)`. -/
theorem radialTimeMetric_frw_apply (U : Opens SphericalDom) (β : ℝ → ℝ) (hβ : ContDiff ℝ ∞ β)
    (hβne : ∀ x : U, β (openPt x 0) ≠ 0) (x : U) (u v : T4 x) :
    radialTimeMetric U (fun t _ ↦ β t) (hβ.comp contDiff_fst) hβne x u v =
      (β (openPt x 0))⁻¹ ^ 2 * sphericalMinkowskiSub U x u v :=
  radialTimeMetric_apply U (fun t _ ↦ β t) (hβ.comp contDiff_fst) hβne x u v

/-! ### 2. West-Coast Eddington--Finkelstein and Schwarzschild Exterior Metrics -/

private lemma sphDiagBilin_ef_eq_neg_efBilin {U : Opens SphericalDom} (f : ℝ → ℝ → ℝ)
    (x : U) (u v : E4) :
    sphDiagBilin (f (openPt x 0) (openPt x 1)) 1 0 (openPt x 1) (openPt x 2) u v =
      -Lorentzian.efBilin (-1) f (EuclideanSpace.equiv (Fin 4) ℝ (openPt x))
        (EuclideanSpace.equiv (Fin 4) ℝ u) (EuclideanSpace.equiv (Fin 4) ℝ v) := by
  rw [sphDiagBilin_apply, Lorentzian.efBilin_eq]
  simp only [EuclideanSpace.equiv, PiLp.continuousLinearEquiv_apply]; ring
private lemma openPt_mem_efRegularChart {U : Opens SphericalDom} (x : U) :
    (EuclideanSpace.equiv (Fin 4) ℝ (openPt x)) ∈ Lorentzian.efRegularChart :=
  Lorentzian.mem_efRegularChart_iff.mpr ⟨(openPt_r_pos x).ne', (openPt_sin_pos x).ne'⟩
section WithEF
variable (U : Opens SphericalDom) (f : ℝ → ℝ → ℝ)
  (hf : ContMDiff I4 𝓘(ℝ) ∞ (fun y : U ↦ f (openPt y 0) (openPt y 1)))
/-- West-coast Eddington--Finkelstein metric `ds² = f(v, r) dv² + 2 dv dr - r² dΩ²` on
`U : Opens SphericalDom`, built from `-Lorentzian.efBilin (-1) f`. -/
def westCoastEFMetric : ContMDiffNondegenerateMetric (I := I4) (M := U) :=
  mkSphDiagMetric U (fun y ↦ f (openPt y 0) (openPt y 1)) (fun _ ↦ 1) (fun _ ↦ 0)
    (fun y ↦ openPt y 1) hf contMDiff_const contMDiff_const (contMDiff_openPt_coord U 1)
    fun y u hu ↦ (EuclideanSpace.equiv (Fin 4) ℝ).injective (by
      simpa using Lorentzian.efBilin_eq_zero_of_forall (by norm_num : (-1 : ℝ) ≠ 0) f
        (openPt_mem_efRegularChart y) (u := EuclideanSpace.equiv (Fin 4) ℝ u) fun w ↦ by
          have hw := hu ((EuclideanSpace.equiv (Fin 4) ℝ).symm w)
          rwa [sphDiagBilin_ef_eq_neg_efBilin, ContinuousLinearEquiv.apply_symm_apply,
            neg_eq_zero] at hw)
lemma westCoastEFMetric_def (x : U) (u v : T4 x) : westCoastEFMetric U f hf x u v =
    f (openPt x 0) (openPt x 1) * (toOpenVec x u 0 * toOpenVec x v 0) +
      (toOpenVec x u 0 * toOpenVec x v 1 + toOpenVec x u 1 * toOpenVec x v 0) -
      openPt x 1 ^ 2 * (toOpenVec x u 2 * toOpenVec x v 2) -
      (openPt x 1 * Real.sin (openPt x 2)) ^ 2 * (toOpenVec x u 3 * toOpenVec x v 3) := by
  unfold westCoastEFMetric; rw [mkSphDiagMetric_apply]; ring
@[simp] lemma westCoastEFMetric_apply (x : U) (u v : T4 x) : westCoastEFMetric U f hf x u v =
    f (openPt x 0) (openPt x 1) * (toOpenVec x u 0 * toOpenVec x v 0) +
      (toOpenVec x u 0 * toOpenVec x v 1 + toOpenVec x u 1 * toOpenVec x v 0) -
      openPt x 1 ^ 2 * (toOpenVec x u 2 * toOpenVec x v 2) -
      (openPt x 1 * Real.sin (openPt x 2)) ^ 2 * (toOpenVec x u 3 * toOpenVec x v 3) :=
  westCoastEFMetric_def U f hf x u v
/-- Link `westCoastEFMetric` directly to `-Lorentzian.efBilin (-1) f`. -/
theorem westCoastEFMetric_eq_neg_efBilin (x : U) (u v : T4 x) :
    westCoastEFMetric U f hf x u v = -Lorentzian.efBilin (-1) f
      (EuclideanSpace.equiv (Fin 4) ℝ (openPt x)) (EuclideanSpace.equiv (Fin 4) ℝ (toOpenVec x u))
      (EuclideanSpace.equiv (Fin 4) ℝ (toOpenVec x v)) := by
  rw [← sphDiagBilin_ef_eq_neg_efBilin, sphDiagBilin_apply, westCoastEFMetric_apply]; ring
lemma westCoastEFMetric_openCoordField (x : U) (i j : Fin 4) :
    westCoastEFMetric U f hf x (openCoordField U i x) (openCoordField U j x) =
      match i, j with
      | 0, 0 => f (openPt x 0) (openPt x 1) | 0, 1 => 1 | 1, 0 => 1
      | 2, 2 => -(openPt x 1 ^ 2) | 3, 3 => -((openPt x 1 * Real.sin (openPt x 2)) ^ 2)
      | _, _ => 0 := by
  simp only [westCoastEFMetric_apply, toOpenVec_openCoordField, coordVec_apply]
  fin_cases i <;> fin_cases j <;> simp
/-- `westCoastEFMetric` has west-coast Lorentzian signature `(1, 3)` via `efLorentzFrame`. -/
@[simp] theorem signature_westCoastEFMetric (x : U) :
    (westCoastEFMetric U f hf).signature x = (1, 3) := by
  let xE := EuclideanSpace.equiv (Fin 4) ℝ (openPt x)
  let eqT : (Fin 4 → ℝ) ≃ₗ[ℝ] T4 x :=
    (EuclideanSpace.equiv (Fin 4) ℝ).symm.toLinearEquiv.trans (toOpenVec x).symm.toLinearEquiv
  let e := fun i ↦ eqT (Lorentzian.efLorentzFrame (-1) f xE i)
  have hxE : xE ∈ Lorentzian.efRegularChart := openPt_mem_efRegularChart x
  refine signature_eq_one_three_of_orthonormal _ x e ((Lorentzian.linearIndependent_efLorentzFrame
    (by norm_num : (-1 : ℝ) ≠ 0) f hxE).map' eqT.toLinearMap eqT.ker) fun i j ↦ ?_
  have hel (k) : EuclideanSpace.equiv (Fin 4) ℝ (toOpenVec x (e k)) =
      Lorentzian.efLorentzFrame (-1) f xE k := by simp [e, eqT]; rfl
  rw [westCoastEFMetric_eq_neg_efBilin, hel, hel,
    Lorentzian.efBilin_efLorentzFrame (by norm_num : (-1 : ℝ) ≠ 0) f hxE i j]
  fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]
end WithEF
section SchwarzschildEF
variable (U : Opens SphericalDom) (M : ℝ)
lemma contMDiff_schwarzschildLapse : ContMDiff I4 𝓘(ℝ) ∞ (fun y : U ↦ 1 - 2 * M / openPt y 1) :=
  (contMDiff_const (c := (1 : ℝ))).sub ((contMDiff_const (c := (2 * M : ℝ))).div₀
    (contMDiff_openPt_coord U 1) fun y ↦ (openPt_r_pos y).ne')
/-- Exterior Schwarzschild metric `ds² = (1 - 2M/r) dν² + 2 dν dr - r² dΩ²`. -/
def schwarzschildEFMetric : ContMDiffNondegenerateMetric (I := I4) (M := U) :=
  westCoastEFMetric U (fun _ r ↦ 1 - 2 * M / r) (contMDiff_schwarzschildLapse U M)
lemma schwarzschildEFMetric_def : schwarzschildEFMetric U M =
    westCoastEFMetric U (fun _ r ↦ 1 - 2 * M / r) (contMDiff_schwarzschildLapse U M) := by
  unfold schwarzschildEFMetric; rfl
@[simp] lemma schwarzschildEFMetric_apply (x : U) (u v : T4 x) : schwarzschildEFMetric U M x u v =
    (1 - 2 * M / openPt x 1) * (toOpenVec x u 0 * toOpenVec x v 0) + (toOpenVec x u 0 *
    toOpenVec x v 1 + toOpenVec x u 1 * toOpenVec x v 0) - openPt x 1 ^ 2 * (toOpenVec x u 2 *
    toOpenVec x v 2) - (openPt x 1 * Real.sin (openPt x 2)) ^ 2 * (toOpenVec x u 3 *
    toOpenVec x v 3) := by rw [schwarzschildEFMetric_def, westCoastEFMetric_apply]
@[simp] theorem signature_schwarzschildEFMetric (x : U) :
    (schwarzschildEFMetric U M).signature x = (1, 3) := by
  rw [schwarzschildEFMetric_def, signature_westCoastEFMetric]
end SchwarzschildEF

/-! ### 3. General Spherically Symmetric Interior Metric and Misner--Sharp Mass -/

section WithInterior
variable (U : Opens SphericalDom) (N B C : ℝ → ℝ → ℝ)
  (hN : ContMDiff I4 𝓘(ℝ) ∞ (fun y : U ↦ N (openPt y 0) (openPt y 1)))
  (hB : ContMDiff I4 𝓘(ℝ) ∞ (fun y : U ↦ B (openPt y 0) (openPt y 1)))
  (hC : ContMDiff I4 𝓘(ℝ) ∞ (fun y : U ↦ C (openPt y 0) (openPt y 1)))
  (hNne : ∀ x : U, N (openPt x 0) (openPt x 1) ≠ 0)
  (hBne : ∀ x : U, B (openPt x 0) (openPt x 1) ≠ 0)
  (hCne : ∀ x : U, C (openPt x 0) (openPt x 1) ≠ 0)
/-- General spherically symmetric interior metric
`ds² = N(t, r)² dt² - B(t, r)² dr² - C(t, r)² (dθ² + sin²θ dφ²)`. -/
def sphericalInteriorMetric : ContMDiffNondegenerateMetric (I := I4) (M := U) :=
  mkSphDiagMetric U (fun y ↦ N (openPt y 0) (openPt y 1) ^ 2) (fun _ ↦ 0)
    (fun y ↦ -(B (openPt y 0) (openPt y 1) ^ 2)) (fun y ↦ C (openPt y 0) (openPt y 1))
    (hN.pow 2) contMDiff_const (hB.pow 2).neg hC fun y u hu ↦ by
      ext i; have hi := hu (coordVec i); rw [sphDiagBilin_apply] at hi
      fin_cases i <;> simp only [coordVec_apply, Fin.isValue] at hi <;> norm_num at hi
      exacts [hi.resolve_left (hNne y), hi.resolve_left (hBne y), hi.resolve_left (hCne y),
        hi.resolve_left (not_or.mpr ⟨hCne y, (openPt_sin_pos y).ne'⟩)]
lemma sphericalInteriorMetric_def (x : U) (u v : T4 x) :
    sphericalInteriorMetric U N B C hN hB hC hNne hBne hCne x u v =
      N (openPt x 0) (openPt x 1) ^ 2 * (toOpenVec x u 0 * toOpenVec x v 0) -
        B (openPt x 0) (openPt x 1) ^ 2 * (toOpenVec x u 1 * toOpenVec x v 1) -
        C (openPt x 0) (openPt x 1) ^ 2 * (toOpenVec x u 2 * toOpenVec x v 2) -
        (C (openPt x 0) (openPt x 1) * Real.sin (openPt x 2)) ^ 2 *
          (toOpenVec x u 3 * toOpenVec x v 3) := by
  unfold sphericalInteriorMetric; rw [mkSphDiagMetric_apply]; ring
@[simp] lemma sphericalInteriorMetric_apply (x : U) (u v : T4 x) :
    sphericalInteriorMetric U N B C hN hB hC hNne hBne hCne x u v =
      N (openPt x 0) (openPt x 1) ^ 2 * (toOpenVec x u 0 * toOpenVec x v 0) -
        B (openPt x 0) (openPt x 1) ^ 2 * (toOpenVec x u 1 * toOpenVec x v 1) -
        C (openPt x 0) (openPt x 1) ^ 2 * (toOpenVec x u 2 * toOpenVec x v 2) -
        (C (openPt x 0) (openPt x 1) * Real.sin (openPt x 2)) ^ 2 *
          (toOpenVec x u 3 * toOpenVec x v 3) :=
  sphericalInteriorMetric_def U N B C hN hB hC hNne hBne hCne x u v
lemma sphericalInteriorMetric_openCoordField (x : U) (i j : Fin 4) :
    sphericalInteriorMetric U N B C hN hB hC hNne hBne hCne
        x (openCoordField U i x) (openCoordField U j x) =
      match i, j with
      | 0, 0 => N (openPt x 0) (openPt x 1) ^ 2 | 1, 1 => -(B (openPt x 0) (openPt x 1) ^ 2)
      | 2, 2 => -(C (openPt x 0) (openPt x 1) ^ 2)
      | 3, 3 => -((C (openPt x 0) (openPt x 1) * Real.sin (openPt x 2)) ^ 2) | _, _ => 0 := by
  simp only [sphericalInteriorMetric_apply, toOpenVec_openCoordField, coordVec_apply]
  fin_cases i <;> fin_cases j <;> simp
@[simp] theorem signature_sphericalInteriorMetric (x : U) :
    (sphericalInteriorMetric U N B C hN hB hC hNne hBne hCne).signature x = (1, 3) := by
  have hn := hNne x; have hb := hBne x; have hc := hCne x; have hs := (openPt_sin_pos x).ne'
  let sc : Fin 4 → ℝ := ![(N (openPt x 0) (openPt x 1))⁻¹, (B (openPt x 0) (openPt x 1))⁻¹,
    (C (openPt x 0) (openPt x 1))⁻¹, (C (openPt x 0) (openPt x 1) * Real.sin (openPt x 2))⁻¹]
  let e : Fin 4 → T4 x := fun i ↦ sc i • openCoordField U i x
  have hli : LinearIndependent ℝ e := Fintype.linearIndependent_iff.mpr fun a ha i ↦ by
    have h0 := congrArg (fun v : E4 ↦ v i)
      (by simpa [e, smul_smul, map_sum, map_smul, map_zero] using congrArg (toOpenVec x) ha)
    fin_cases i <;> simp [Fin.sum_univ_four, sc] at h0
    exacts [h0.resolve_right hn, h0.resolve_right hb, h0.resolve_right hc,
      h0.resolve_right (not_or.mpr ⟨hs, hc⟩)]
  refine signature_eq_one_three_of_orthonormal _ x e hli fun i j ↦ ?_
  simp only [e, map_smul, smul_apply, smul_eq_mul]
  induction i using fin4_elim <;> induction j using fin4_elim <;>
    simp only [sc, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      sphericalInteriorMetric_openCoordField, Matrix.diagonal_apply, Fin.isValue] <;>
    norm_num <;> field_simp [hn, hb, hc, hs]
end WithInterior

/-- `radialTimeMetric U A hA hAne` equals `sphericalInteriorMetric` with `(A⁻¹, A⁻¹, r / A)`. -/
theorem radialTimeMetric_eq_sphericalInteriorMetric (U : Opens SphericalDom) (A : ℝ → ℝ → ℝ)
    (hA : ContDiff ℝ ∞ (Function.uncurry A)) (hAne : ∀ x : U, A (openPt x 0) (openPt x 1) ≠ 0)
    (hN : ContMDiff I4 𝓘(ℝ) ∞ (fun y : U ↦ (A (openPt y 0) (openPt y 1))⁻¹))
    (hC : ContMDiff I4 𝓘(ℝ) ∞ (fun y : U ↦ openPt y 1 / A (openPt y 0) (openPt y 1))) :
    radialTimeMetric U A hA hAne = sphericalInteriorMetric U (fun t r ↦ (A t r)⁻¹)
      (fun t r ↦ (A t r)⁻¹) (fun t r ↦ r / A t r) hN hN hC (fun x ↦ inv_ne_zero (hAne x))
      (fun x ↦ inv_ne_zero (hAne x)) (fun x ↦ div_ne_zero (openPt_r_pos x).ne' (hAne x)) := by
  ext x u v; simp only [radialTimeMetric_apply, sphericalMinkowskiSub_apply,
    sphericalInteriorMetric_apply]; ring
section MisnerSharpDef
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
/-- The Misner--Sharp mass `m(x) = (C(x)/2) (1 + g(∇C, ∇C))`. -/
def misnerSharpMass (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (C : M → ℝ) (x : M) :
    ℝ := (C x / 2) * (1 + g x (lorentzGrad g C x) (lorentzGrad g C x))
lemma misnerSharpMass_def (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (C : M → ℝ)
    (x : M) : misnerSharpMass g C x =
      (C x / 2) * (1 + g x (lorentzGrad g C x) (lorentzGrad g C x)) := by
  unfold misnerSharpMass; rfl
end MisnerSharpDef
/-- Lorentzian gradient of a `(t, r)`-function under `sphericalInteriorMetric`. -/
theorem lorentzGrad_sphericalInteriorMetric (U : Opens SphericalDom) (N B C C₂ : ℝ → ℝ → ℝ)
    (hN hB hC hNne hBne hCne)
    (hC₂ : ContMDiff I4 𝓘(ℝ) ∞ (fun y : U ↦ C₂ (openPt y 0) (openPt y 1))) (x : U) :
    let g := sphericalInteriorMetric U N B C hN hB hC hNne hBne hCne
    let n := N (openPt x 0) (openPt x 1); let b := B (openPt x 0) (openPt x 1)
    let c2d := deriv (fun t ↦ C₂ t (openPt x 1)) (openPt x 0)
    let c2p := deriv (fun r ↦ C₂ (openPt x 0) r) (openPt x 1)
    lorentzGrad g (fun y : U ↦ C₂ (openPt y 0) (openPt y 1)) x =
      (c2d / n ^ 2) • openCoordField U 0 x - (c2p / b ^ 2) • openCoordField U 1 x := by
  intro g n b c2d c2p; refine eq_of_pairing_openCoordField g fun i ↦ ?_
  rw [apply_lorentzGrad_apply, mvfderiv_radialTime_openCoordField_of_contMDiff U hC₂ x i]
  simp only [map_sub, _root_.sub_apply, map_smul, smul_apply, smul_eq_mul]
  have hn := hNne x; have hb := hBne x; induction i using fin4_elim <;>
    simp only [g, sphericalInteriorMetric_openCoordField, mul_zero, sub_zero, zero_sub] <;>
    dsimp only [c2d, c2p, n, b] at hn hb ⊢ <;> field_simp [hn, hb]
/-- Misner--Sharp mass `m = (C/2) (1 + (Ċ/N)² - (C'/B)²)` for `sphericalInteriorMetric`. -/
theorem misnerSharpMass_sphericalInteriorMetric (U : Opens SphericalDom) (N B C : ℝ → ℝ → ℝ)
    (hN hB hC hNne hBne hCne) (x : U) :
    let c := C (openPt x 0) (openPt x 1)
    let n := N (openPt x 0) (openPt x 1); let b := B (openPt x 0) (openPt x 1)
    let cd := deriv (fun t ↦ C t (openPt x 1)) (openPt x 0)
    let cp := deriv (fun r ↦ C (openPt x 0) r) (openPt x 1)
    misnerSharpMass (sphericalInteriorMetric U N B C hN hB hC hNne hBne hCne)
        (fun y : U ↦ C (openPt y 0) (openPt y 1)) x =
      (c / 2) * (1 + (cd / n) ^ 2 - (cp / b) ^ 2) := by
  intro c n b cd cp; have hn := hNne x; have hb := hBne x
  rw [misnerSharpMass_def,
    lorentzGrad_sphericalInteriorMetric U N B C C hN hB hC hNne hBne hCne hC]
  simp only [map_sub, _root_.sub_apply, map_smul, smul_apply, smul_eq_mul,
    sphericalInteriorMetric_openCoordField, mul_zero, sub_zero, zero_sub]
  dsimp only [c, n, b, cd, cp] at hn hb ⊢; field_simp [hn, hb]; ring
section WestCoastMass
variable (U : Opens SphericalDom) (f : ℝ → ℝ → ℝ)
  (hf : ContMDiff I4 𝓘(ℝ) ∞ (fun y : U ↦ f (openPt y 0) (openPt y 1)))
/-- Lorentzian gradient of the areal radius `r` under `westCoastEFMetric`. -/
theorem lorentzGrad_westCoastEFMetric_r (x : U) :
    lorentzGrad (westCoastEFMetric U f hf) (fun y : U ↦ openPt y 1) x =
      openCoordField U 0 x - f (openPt x 0) (openPt x 1) • openCoordField U 1 x := by
  refine eq_of_pairing_openCoordField (westCoastEFMetric U f hf) fun i ↦ ?_
  have hfd : mvfderiv I4 (fun y : U ↦ openPt y 1) x (openCoordField U i x) = _ :=
    mvfderiv_radialTime_openCoordField U (f := fun _ r : ℝ ↦ r) contDiff_snd x i
  rw [apply_lorentzGrad_apply, hfd, map_sub, _root_.sub_apply, map_smul, smul_apply, smul_eq_mul]
  induction i using fin4_elim <;> simp only [westCoastEFMetric_openCoordField, deriv_const',
    deriv_id'', mul_zero, mul_one, sub_self, sub_zero]
/-- Misner--Sharp mass of `r` for `westCoastEFMetric`: `m = (r / 2) (1 - f(v, r))`. -/
theorem misnerSharpMass_westCoastEFMetric_r (x : U) :
    misnerSharpMass (westCoastEFMetric U f hf) (fun y : U ↦ openPt y 1) x =
      (openPt x 1 / 2) * (1 - f (openPt x 0) (openPt x 1)) := by
  rw [misnerSharpMass_def, lorentzGrad_westCoastEFMetric_r U f hf x]
  simp only [map_sub, _root_.sub_apply, map_smul, smul_apply, smul_eq_mul,
    westCoastEFMetric_openCoordField, mul_zero, sub_zero]; ring
end WestCoastMass
/-- Misner--Sharp mass of `schwarzschildEFMetric U M` equals `M`. -/
theorem misnerSharpMass_schwarzschildEFMetric (U : Opens SphericalDom) (M : ℝ) (x : U) :
    misnerSharpMass (schwarzschildEFMetric U M) (fun y : U ↦ openPt y 1) x = M := by
  have hr := (openPt_r_pos x).ne'
  rw [schwarzschildEFMetric_def, misnerSharpMass_westCoastEFMetric_r]; field_simp [hr]; ring
/-- Misner--Sharp mass of `radialTimeMetric`:
`m(t, r) = (r² / (2A)) ((r / A²) (Ȧ² - A'²) + 2 A' / A)`. -/
theorem misnerSharpMass_radialTimeMetric (U : Opens SphericalDom) (A : ℝ → ℝ → ℝ)
    (hA : ContDiff ℝ ∞ (Function.uncurry A)) (hAne : ∀ x : U, A (openPt x 0) (openPt x 1) ≠ 0)
    (x : U) :
    let a := A (openPt x 0) (openPt x 1); let r := openPt x 1
    let ad := deriv (fun t ↦ A t (openPt x 1)) (openPt x 0)
    let ap := deriv (fun r ↦ A (openPt x 0) r) (openPt x 1)
    misnerSharpMass (radialTimeMetric U A hA hAne)
        (fun y : U ↦ openPt y 1 / A (openPt y 0) (openPt y 1)) x =
      (r ^ 2 / (2 * a)) * ((r / a ^ 2) * (ad ^ 2 - ap ^ 2) + 2 * ap / a) := by
  intro a r ad ap; have ha := hAne x; have hA_m := contMDiff_radialTime U hA
  rw [radialTimeMetric_eq_sphericalInteriorMetric U A hA hAne (hA_m.inv₀ hAne)
      ((contMDiff_openPt_coord U 1).div₀ hA_m hAne), misnerSharpMass_sphericalInteriorMetric,
    ((hasDerivAt_const (openPt x 0) r).fun_div (hasDerivAt_fst hA (openPt x 0) r) ha).deriv,
    ((hasDerivAt_id' r).fun_div (hasDerivAt_snd hA (openPt x 0) r) ha).deriv]
  dsimp only [a, r, ad, ap] at ha ⊢; field_simp [ha]; ring

/-! ### 4. Extrinsic Junction Equivalence, First Integral, and Exact Solution -/

/-- Extrinsic curvature junction condition (`extrinsic`) at `(t, r)`. -/
def ExtrinsicJunction (N B C : ℝ → ℝ → ℝ) (t r : ℝ) : Prop :=
  let n := N t r; let nd := deriv (fun s ↦ N s r) t; let np := deriv (fun s ↦ N t s) r
  let b := B t r; let bd := deriv (fun s ↦ B s r) t; let c := C t r
  let cd := deriv (fun s ↦ C s r) t; let cp := deriv (fun s ↦ C t s) r
  let cdd := deriv (fun s ↦ deriv (fun u ↦ C u r) s) t
  let cdp := deriv (fun s ↦ deriv (fun u ↦ C s u) r) t
  2 * (cdp / c - cd * np / (c * n) - bd * cp / (b * c)) =
    -(b / n) * (2 * cdd / c - (2 * nd / n - cd / c) * (cd / c)) +
      (n / b) * ((2 * np / n + cp / c) * (cp / c) - (b / c) ^ 2)
lemma extrinsicJunction_def (N B C : ℝ → ℝ → ℝ) (t r : ℝ) : ExtrinsicJunction N B C t r =
    (2 * (deriv (fun s ↦ deriv (fun u ↦ C s u) r) t / C t r - deriv (fun s ↦ C s r) t *
        deriv (fun s ↦ N t s) r / (C t r * N t r) - deriv (fun s ↦ B s r) t *
        deriv (fun s ↦ C t s) r / (B t r * C t r)) =
      -(B t r / N t r) * (2 * deriv (fun s ↦ deriv (fun u ↦ C u r) s) t / C t r -
        (2 * deriv (fun s ↦ N s r) t / N t r - deriv (fun s ↦ C s r) t / C t r) *
          (deriv (fun s ↦ C s r) t / C t r)) +
      (N t r / B t r) * ((2 * deriv (fun s ↦ N t s) r / N t r + deriv (fun s ↦ C t s) r / C t r) *
        (deriv (fun s ↦ C t s) r / C t r) - (B t r / C t r) ^ 2)) := by
  unfold ExtrinsicJunction; rfl
/-- Exact equivalence between `ExtrinsicJunction` for `(A⁻¹, A⁻¹, r/A)` and the conformal
junction ODE. -/
theorem extrinsic_radialTime_iff (A : ℝ → ℝ → ℝ) (hA : ContDiff ℝ ∞ (Function.uncurry A))
    (t r : ℝ) (ha : A t r ≠ 0) (hr : r ≠ 0) :
    let a := A t r; let ad := deriv (fun s ↦ A s r) t; let ap := deriv (fun s ↦ A t s) r
    let addot := deriv (fun s ↦ deriv (fun u ↦ A u r) s) t
    let adp := deriv (fun s ↦ deriv (fun u ↦ A s u) r) t
    ExtrinsicJunction (fun s u ↦ (A s u)⁻¹) (fun s u ↦ (A s u)⁻¹) (fun s u ↦ u / A s u) t r ↔
      2 * addot / a + 2 * adp / a - 3 * ad ^ 2 / a ^ 2 -
        4 * ap / (a * r) + 3 * ap ^ 2 / a ^ 2 = 0 := by
  intro a ad ap addot adp; rw [extrinsicJunction_def]
  have hAt := hasDerivAt_fst hA t r; have hAr := hasDerivAt_snd hA t r
  have hopen : IsOpen {s : ℝ | A s r ≠ 0} :=
    isOpen_ne.preimage (hA.continuous.comp (continuous_id.prodMk continuous_const))
  have h_cdd : deriv (fun s ↦ deriv (fun u ↦ r / A u r) s) t =
      -(r * (addot * a - 2 * ad ^ 2) / a ^ 3) := by
    rw [deriv_eq_div_sq (g := fun s ↦ A s r) (num := fun s ↦ -(r * deriv (fun u ↦ A u r) s)) ha
      (Filter.Eventually.mono (hopen.mem_nhds ha) fun s hs ↦ by
        rw [((hasDerivAt_const s r).fun_div (hasDerivAt_fst hA s r) hs).deriv]; ring)
      rfl hAt ((hasDerivAt_fst (contDiff_deriv_fst hA) t r).const_mul r).neg]
    dsimp only [a, ad, addot]; ring
  have h_cdp : deriv (fun s ↦ deriv (fun u ↦ u / A s u) r) t =
      ((ad - r * adp) * a - 2 * (a - r * ap) * ad) / a ^ 3 :=
    deriv_eq_div_sq (g := fun s ↦ A s r) (num := fun s ↦ A s r - r * deriv (fun u ↦ A s u) r) ha
      (Filter.Eventually.mono (hopen.mem_nhds ha) fun s hs ↦
        ((hasDerivAt_id' r).fun_div (hasDerivAt_snd hA s r) hs).deriv.trans (by ring))
      rfl hAt (hAt.sub ((hasDerivAt_fst (contDiff_deriv_snd hA) t r).const_mul r))
  rw [(hAt.fun_inv ha).deriv, (hAr.fun_inv ha).deriv,
    ((hasDerivAt_const t r).fun_div hAt ha).deriv,
    ((hasDerivAt_id' r).fun_div hAr ha).deriv, h_cdd, h_cdp]
  simp only [zero_mul, zero_sub, one_mul, neg_div]
  dsimp only [a, ad, ap, addot, adp] at ha ⊢
  have hL : 2 * ((((ad - r * adp) * a - 2 * (a - r * ap) * ad) / a ^ 3 / (r / a) -
      -(r * ad / a ^ 2) * -(ap / a ^ 2) / (r / a * a⁻¹) -
      -(ad / a ^ 2) * ((a - r * ap) / a ^ 2) / (a⁻¹ * (r / a)))) = -(2 * adp / a) := by
    field_simp [ha, hr]; rw [← neg_div, div_eq_div_iff (pow_ne_zero 2 ha) ha]; ring
  have hR : -(a⁻¹ / a⁻¹) * (2 * -(r * (addot * a - 2 * ad ^ 2) / a ^ 3) / (r / a) -
        (2 * -(ad / a ^ 2) / a⁻¹ - -(r * ad / a ^ 2 / (r / a))) * -(r * ad / a ^ 2 / (r / a))) +
      (a⁻¹ / a⁻¹) * ((2 * -(ap / a ^ 2) / a⁻¹ + (a - r * ap) / a ^ 2 / (r / a)) *
        ((a - r * ap) / a ^ 2 / (r / a)) - (a⁻¹ / (r / a)) ^ 2) =
      2 * addot / a - 3 * ad ^ 2 / a ^ 2 - 4 * ap / (a * r) + 3 * ap ^ 2 / a ^ 2 := by
    field_simp [ha, hr]; ring
  rw [hL, hR]; constructor <;> intro h <;> linarith
/-- Junction ODE `2 Ä/A + 2 Ȧ'/A - 3 Ȧ²/A² - 4 A'/(A r_b) + 3 A'²/A² = 0`. -/
theorem junctionODE_of_extrinsic (A : ℝ → ℝ → ℝ) (hA : ContDiff ℝ ∞ (Function.uncurry A))
    (t r_b : ℝ) (ha : A t r_b ≠ 0) (hr : 0 < r_b)
    (hext : ExtrinsicJunction (fun s u ↦ (A s u)⁻¹) (fun s u ↦ (A s u)⁻¹)
      (fun s u ↦ u / A s u) t r_b) :
    let a := A t r_b; let ad := deriv (fun s ↦ A s r_b) t; let ap := deriv (fun s ↦ A t s) r_b
    let addot := deriv (fun s ↦ deriv (fun u ↦ A u r_b) s) t
    let adp := deriv (fun s ↦ deriv (fun u ↦ A s u) r_b) t
    2 * addot / a + 2 * adp / a - 3 * ad ^ 2 / a ^ 2 -
      4 * ap / (a * r_b) + 3 * ap ^ 2 / a ^ 2 = 0 :=
  (extrinsic_radialTime_iff A hA t r_b ha hr.ne').mp hext
/-- Equivalence for `A = β(t) - γ₀ r²` between the conformal and reduced `β` junction ODEs. -/
theorem betaJunctionODE_of_evoluf_iff (A : ℝ → ℝ → ℝ) (β : ℝ → ℝ) (γ₀ : ℝ)
    {I_t I_r : Set ℝ} (hIt_open : IsOpen I_t) (hIr_open : IsOpen I_r)
    {t r_b : ℝ} (ht : t ∈ I_t) (hr_mem : r_b ∈ I_r)
    (hA_eq : ∀ s ∈ I_t, ∀ u ∈ I_r, A s u = β s - γ₀ * u ^ 2)
    (hβ : ContDiff ℝ 2 β) (ha : β t - γ₀ * r_b ^ 2 ≠ 0) (hr : r_b ≠ 0) :
    let a := A t r_b; let ad := deriv (fun s ↦ A s r_b) t; let ap := deriv (fun s ↦ A t s) r_b
    let addot := deriv (fun s ↦ deriv (fun u ↦ A u r_b) s) t
    let adp := deriv (fun s ↦ deriv (fun u ↦ A s u) r_b) t
    (2 * addot / a + 2 * adp / a - 3 * ad ^ 2 / a ^ 2 -
        4 * ap / (a * r_b) + 3 * ap ^ 2 / a ^ 2 = 0) ↔
      2 * (β t - γ₀ * r_b ^ 2) * deriv (deriv β) t - 3 * deriv β t ^ 2 +
        8 * γ₀ * β t + 4 * γ₀ ^ 2 * r_b ^ 2 = 0 := by
  have hr_d (c : ℝ) : HasDerivAt (fun u ↦ c - γ₀ * u ^ 2) (-(2 * γ₀ * r_b)) r_b :=
    ((hasDerivAt_const r_b c).sub ((hasDerivAt_pow 2 r_b).const_mul γ₀)).congr_deriv
      (by simp; ring)
  have hap_at (s) (hs : s ∈ I_t) : deriv (fun u ↦ A s u) r_b = -(2 * γ₀ * r_b) :=
    (Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (hIr_open.mem_nhds hr_mem)
      fun u hu ↦ hA_eq s hs u hu)).trans (hr_d (β s)).deriv
  have had_ev : (fun s ↦ deriv (fun u ↦ A u r_b) s) =ᶠ[𝓝 t] deriv β :=
    Filter.eventually_of_mem (hIt_open.mem_nhds ht) fun s hs ↦
      (Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (hIt_open.mem_nhds hs)
        fun u hu ↦ hA_eq u hu r_b hr_mem)).trans
        (((hβ.differentiable (by simp)) s).hasDerivAt.sub_const (γ₀ * r_b ^ 2)).deriv
  have hadp : deriv (fun s ↦ deriv (fun u ↦ A s u) r_b) t = 0 := by
    have hev : (fun s ↦ deriv (fun u ↦ A s u) r_b) =ᶠ[𝓝 t] fun _ ↦ -(2 * γ₀ * r_b) :=
      Filter.Eventually.mono (hIt_open.mem_nhds ht) hap_at
    rw [hev.deriv_eq, deriv_const']
  dsimp only; rw [hA_eq t ht r_b hr_mem, had_ev.eq_of_nhds, hap_at t ht, had_ev.deriv_eq, hadp]
  suffices (2 * (β t - γ₀ * r_b ^ 2) * deriv (deriv β) t - 3 * deriv β t ^ 2 +
      8 * γ₀ * β t + 4 * γ₀ ^ 2 * r_b ^ 2) / (β t - γ₀ * r_b ^ 2) ^ 2 = 0 ↔ _ by
    convert this using 2; field_simp [ha, hr]; ring
  rw [div_eq_zero_iff]; exact ⟨fun h ↦ h.resolve_right (pow_ne_zero 2 ha), Or.inl⟩
/-- Reduced junction ODE for `β(t)` from `evoluf`. -/
theorem betaJunctionODE_of_evoluf (A : ℝ → ℝ → ℝ) (β : ℝ → ℝ) (γ₀ : ℝ)
    {I_t I_r : Set ℝ} (hIt_open : IsOpen I_t) (hIr_open : IsOpen I_r)
    {t r_b : ℝ} (ht : t ∈ I_t) (hr_mem : r_b ∈ I_r)
    (hA_eq : ∀ s ∈ I_t, ∀ u ∈ I_r, A s u = β s - γ₀ * u ^ 2)
    (hβ : ContDiff ℝ 2 β) (ha : β t - γ₀ * r_b ^ 2 ≠ 0) (hr : r_b ≠ 0)
    (hode : let a := A t r_b; let ad := deriv (fun s ↦ A s r_b) t
      let ap := deriv (fun s ↦ A t s) r_b
      let addot := deriv (fun s ↦ deriv (fun u ↦ A u r_b) s) t
      let adp := deriv (fun s ↦ deriv (fun u ↦ A s u) r_b) t
      2 * addot / a + 2 * adp / a - 3 * ad ^ 2 / a ^ 2 -
        4 * ap / (a * r_b) + 3 * ap ^ 2 / a ^ 2 = 0) :
    2 * (β t - γ₀ * r_b ^ 2) * deriv (deriv β) t - 3 * deriv β t ^ 2 +
      8 * γ₀ * β t + 4 * γ₀ ^ 2 * r_b ^ 2 = 0 :=
  (betaJunctionODE_of_evoluf_iff A β γ₀ hIt_open hIr_open ht hr_mem hA_eq hβ ha hr).mp hode
/-- Exact derivative of the first-integral quotient `(β̇² - 4γ₀ β) / (β - γ₀ r_b²)³`. -/
theorem hasDerivAt_firstIntegralQuotient (β : ℝ → ℝ) (γ₀ r_b t : ℝ)
    (hβ : ContDiff ℝ 2 β) (ha : β t - γ₀ * r_b ^ 2 ≠ 0) :
    HasDerivAt (fun s ↦ (deriv β s ^ 2 - 4 * γ₀ * β s) / (β s - γ₀ * r_b ^ 2) ^ 3)
      ((deriv β t * (2 * (β t - γ₀ * r_b ^ 2) * deriv (deriv β) t -
        3 * deriv β t ^ 2 + 8 * γ₀ * β t + 4 * γ₀ ^ 2 * r_b ^ 2)) /
        (β t - γ₀ * r_b ^ 2) ^ 4) t := by
  have h1 := ((hβ.differentiable (by simp)) t).hasDerivAt
  have h2 := (hβ.differentiable_deriv_two t).hasDerivAt
  refine (((h2.fun_pow 2).sub (h1.const_mul (4 * γ₀))).fun_div
    ((h1.sub_const (γ₀ * r_b ^ 2)).fun_pow 3) (pow_ne_zero 3 ha)).congr_deriv ?_
  simp; field_simp [ha]; ring
/-- First integral `β̇² - 4γ₀ β = λ₀ (β - γ₀ r_b²)³` on open convex `I_t`. -/
theorem firstIntegral_of_betaJunctionODE (β : ℝ → ℝ) (γ₀ r_b : ℝ) {I_t : Set ℝ}
    (hIt_open : IsOpen I_t) (hIt_conv : Convex ℝ I_t)
    (hβ : ContDiff ℝ 2 β) (hane : ∀ t ∈ I_t, β t - γ₀ * r_b ^ 2 ≠ 0)
    (hode : ∀ t ∈ I_t, 2 * (β t - γ₀ * r_b ^ 2) * deriv (deriv β) t -
      3 * deriv β t ^ 2 + 8 * γ₀ * β t + 4 * γ₀ ^ 2 * r_b ^ 2 = 0) :
    ∃ lam0 : ℝ, ∀ t ∈ I_t, deriv β t ^ 2 - 4 * γ₀ * β t = lam0 * (β t - γ₀ * r_b ^ 2) ^ 3 := by
  rcases I_t.eq_empty_or_nonempty with rfl | ⟨t₁, ht₁⟩
  · exact ⟨0, fun _ ht ↦ ht.elim⟩
  let Q : ℝ → ℝ := fun s ↦ (deriv β s ^ 2 - 4 * γ₀ * β s) / (β s - γ₀ * r_b ^ 2) ^ 3
  refine ⟨Q t₁, fun t ht ↦ ?_⟩
  have hQ : Q t = Q t₁ := eq_of_deriv_eq_zero_on_open_convex hIt_open hIt_conv
    (fun s hs ↦ (hasDerivAt_firstIntegralQuotient β γ₀ r_b s hβ (hane s hs)).differentiableAt)
    (fun s hs ↦ by
      rw [(hasDerivAt_firstIntegralQuotient β γ₀ r_b s hβ (hane s hs)).deriv, hode s hs]; simp)
    ht ht₁
  rw [← hQ]; exact (div_mul_cancel₀ _ (pow_ne_zero 3 (hane t ht))).symm
/-- Expanded cubic form of the first integral. -/
theorem firstIntegral_cubic_iff (bd b γ₀ r_b lam0 : ℝ) :
    let a₀ := 4 * γ₀ + 3 * lam0 * γ₀ ^ 2 * r_b ^ 4
    let a₁ := -3 * lam0 * γ₀ * r_b ^ 2; let a₂ := lam0; let a₄ := -lam0 * γ₀ ^ 3 * r_b ^ 6
    (bd ^ 2 - 4 * γ₀ * b = lam0 * (b - γ₀ * r_b ^ 2) ^ 3) ↔
      bd ^ 2 - a₀ * b - a₁ * b ^ 2 - a₂ * b ^ 3 - a₄ = 0 := by
  dsimp only; constructor <;> intro h <;> linear_combination h
/-- `β(t) = γ₀ (t - t₀)²` solves the `λ₀ = 0` first integral, reduced ODE, and conformal
junction ODE. -/
theorem exactevoconf_solves (γ₀ t₀ r_b t : ℝ) :
    let β : ℝ → ℝ := fun s ↦ γ₀ * (s - t₀) ^ 2; let A : ℝ → ℝ → ℝ := fun s r ↦ β s - γ₀ * r ^ 2
    deriv β t ^ 2 - 4 * γ₀ * β t = 0 ∧
      (2 * (β t - γ₀ * r_b ^ 2) * deriv (deriv β) t - 3 * deriv β t ^ 2 +
        8 * γ₀ * β t + 4 * γ₀ ^ 2 * r_b ^ 2 = 0) ∧
      (β t - γ₀ * r_b ^ 2 ≠ 0 → r_b ≠ 0 →
        2 * deriv (fun s ↦ deriv (fun u ↦ A u r_b) s) t / A t r_b +
          2 * deriv (fun s ↦ deriv (fun u ↦ A s u) r_b) t / A t r_b -
          3 * deriv (fun s ↦ A s r_b) t ^ 2 / A t r_b ^ 2 -
          4 * deriv (fun s ↦ A t s) r_b / (A t r_b * r_b) +
          3 * deriv (fun s ↦ A t s) r_b ^ 2 / A t r_b ^ 2 = 0) := by
  intro β A
  have hd : deriv β = fun s ↦ 2 * γ₀ * (s - t₀) := funext fun s ↦
    (((((hasDerivAt_id s).sub_const t₀).fun_pow 2).const_mul γ₀).deriv.trans (by simp; ring))
  have hdd : deriv (deriv β) t = 2 * γ₀ := by
    rw [hd]; exact (((hasDerivAt_id t).sub_const t₀).const_mul (2 * γ₀)).deriv.trans (by ring)
  have h2 : 2 * (β t - γ₀ * r_b ^ 2) * deriv (deriv β) t - 3 * deriv β t ^ 2 +
      8 * γ₀ * β t + 4 * γ₀ ^ 2 * r_b ^ 2 = 0 := by rw [hdd, hd]; dsimp only [β]; ring
  exact ⟨by rw [hd]; dsimp only [β]; ring, h2, fun ha hr ↦ (betaJunctionODE_of_evoluf_iff
    A β γ₀ isOpen_univ isOpen_univ (mem_univ t) (mem_univ r_b) (fun _ _ _ _ ↦ rfl)
    (contDiff_const.mul ((contDiff_id.sub contDiff_const).pow 2)) ha hr).mpr h2⟩
/-- Direct integration of `β̇² - 4γ₀ β = 0` on open convex `I_t` where `γ₀ > 0` and
`β(t) > 0`: `β(t) = γ₀ (t - t₀)²`. -/
theorem exactevoconf_of_lambda_zero (β : ℝ → ℝ) (γ₀ : ℝ) (hγ₀ : 0 < γ₀)
    {I_t : Set ℝ} (hIt_open : IsOpen I_t) (hIt_conv : Convex ℝ I_t)
    (hβ : ContDiff ℝ 1 β) (hβ_pos : ∀ t ∈ I_t, 0 < β t)
    (hode : ∀ t ∈ I_t, deriv β t ^ 2 - 4 * γ₀ * β t = 0) :
    ∃ t₀ : ℝ, ∀ t ∈ I_t, β t = γ₀ * (t - t₀) ^ 2 := by
  rcases I_t.eq_empty_or_nonempty with rfl | ⟨t₁, ht₁⟩
  · exact ⟨0, fun _ ht ↦ ht.elim⟩
  let w : ℝ → ℝ := fun s ↦ Real.sqrt (β s / γ₀)
  have hw_d : ∀ t ∈ I_t, HasDerivAt w (deriv β t / (2 * γ₀ * w t)) t := fun t ht ↦
    ((Real.hasDerivAt_sqrt (div_pos (hβ_pos t ht) hγ₀).ne').comp t
      (((hβ.differentiable (by simp)) t).hasDerivAt.div_const γ₀)).congr_deriv
      (by dsimp [w]; ring)
  have hw_sq : ∀ t ∈ I_t, deriv w t ^ 2 = 1 := fun t ht ↦ by
    rw [(hw_d t ht).deriv, div_pow, mul_pow, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num,
      sub_eq_zero.mp (hode t ht), Real.sq_sqrt (div_pos (hβ_pos t ht) hγ₀).le]
    field_simp [hγ₀.ne', (hβ_pos t ht).ne']
  have hw_cont : ContinuousOn (deriv w) I_t := ContinuousOn.congr
    (hβ.continuous_deriv_one.continuousOn.div (continuous_const.mul (Real.continuous_sqrt.comp
      (hβ.continuous.div_const γ₀))).continuousOn fun t ht ↦ mul_ne_zero (mul_ne_zero
      two_ne_zero hγ₀.ne') (Real.sqrt_pos.mpr (div_pos (hβ_pos t ht) hγ₀)).ne')
    fun t ht ↦ (hw_d t ht).deriv
  have hno_flip : ∀ a ∈ I_t, ∀ b ∈ I_t, deriv w a = deriv w b := fun a ha b hb ↦ by
    by_contra hflip; have hsub := hIt_conv.ordConnected.uIcc_subset ha hb
    have h0 : (0 : ℝ) ∈ Set.uIcc (deriv w a) (deriv w b) := by
      rcases sq_eq_one_iff.mp (hw_sq a ha) with ha1 | ha1 <;>
        rcases sq_eq_one_iff.mp (hw_sq b hb) with hb1 | hb1 <;> simp [ha1, hb1] at hflip ⊢
    rcases intermediate_value_uIcc (hw_cont.mono hsub) h0 with ⟨c, hc, hc0⟩
    have hsq0 := hw_sq c (hsub hc); rw [hc0] at hsq0; norm_num at hsq0
  let σ := deriv w t₁; have hσ2 : σ ^ 2 = 1 := hw_sq t₁ ht₁
  refine ⟨t₁ - σ * w t₁, fun t ht ↦ ?_⟩
  have heq : w t - σ * t = w t₁ - σ * t₁ := eq_of_deriv_eq_zero_on_open_convex hIt_open hIt_conv
    (fun s hs ↦ ((hw_d s hs).sub ((hasDerivAt_id s).const_mul σ)).differentiableAt)
    (fun s hs ↦ by rw [((hw_d s hs).sub ((hasDerivAt_id s).const_mul σ)).deriv,
      ← (hw_d s hs).deriv, hno_flip s hs t₁ ht₁]; simp [σ]) ht ht₁
  have hw2 : (σ * (t - (t₁ - σ * w t₁))) ^ 2 = β t / γ₀ := by
    rw [show σ * (t - (t₁ - σ * w t₁)) = σ * (t - t₁) + σ ^ 2 * w t₁ by ring, hσ2, one_mul,
      show σ * (t - t₁) + w t₁ = w t by linarith]
    exact Real.sq_sqrt (div_pos (hβ_pos t ht) hγ₀).le
  rw [mul_pow, hσ2, one_mul] at hw2; field_simp [hγ₀.ne'] at hw2 ⊢; linarith
section ExactEvoMass
variable (U : Opens SphericalDom) (γ₀ t₀ : ℝ)
  (hA₁ : ContDiff ℝ ∞ (Function.uncurry fun t r : ℝ ↦ γ₀ * ((t - t₀) ^ 2 - r ^ 2)))
  (hAne : ∀ x : U, γ₀ * ((openPt x 0 - t₀) ^ 2 - openPt x 1 ^ 2) ≠ 0) (x : U)
/-- Misner--Sharp mass vanishes identically for `A₁(t, r) = γ₀ ((t - t₀)² - r²)`. -/
theorem misnerSharpMass_exactevoconf2 :
    misnerSharpMass (radialTimeMetric U (fun t r ↦ γ₀ * ((t - t₀) ^ 2 - r ^ 2)) hA₁ hAne)
      (fun y : U ↦ openPt y 1 / (γ₀ * ((openPt y 0 - t₀) ^ 2 - openPt y 1 ^ 2))) x = 0 := by
  let A₁ : ℝ → ℝ → ℝ := fun t r ↦ γ₀ * ((t - t₀) ^ 2 - r ^ 2); have ha := hAne x
  rw [misnerSharpMass_radialTimeMetric U A₁ hA₁ hAne x,
    (((((hasDerivAt_id' (openPt x 0)).sub_const t₀).fun_pow 2).sub_const
      (openPt x 1 ^ 2)).const_mul γ₀).deriv,
    (((hasDerivAt_const (openPt x 1) ((openPt x 0 - t₀) ^ 2)).fun_sub
      ((hasDerivAt_id' (openPt x 1)).fun_pow 2)).const_mul γ₀).deriv]
  dsimp only [A₁] at ha ⊢; field_simp [ha]; ring
/-- Boundary mass matching `M = m(t, r_b)` forces `M = 0` for `exactevoconf2`. -/
theorem schwarzschildMass_eq_zero_of_exactevoconf2 (M : ℝ)
    (hmatch : misnerSharpMass (schwarzschildEFMetric U M) (fun y : U ↦ openPt y 1) x =
      misnerSharpMass (radialTimeMetric U (fun t r ↦ γ₀ * ((t - t₀) ^ 2 - r ^ 2)) hA₁ hAne)
        (fun y : U ↦ openPt y 1 / (γ₀ * ((openPt y 0 - t₀) ^ 2 - openPt y 1 ^ 2))) x) :
    M = 0 := by
  rwa [misnerSharpMass_schwarzschildEFMetric, misnerSharpMass_exactevoconf2] at hmatch
end ExactEvoMass
end LocalNotation
end Papers.arxiv_2605_28246
end
