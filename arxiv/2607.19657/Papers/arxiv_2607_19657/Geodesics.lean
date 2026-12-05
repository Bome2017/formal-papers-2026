module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Bosquez, Erick Pastén, Mauricio
   Cataldo, Norman Cruz, "On the geometrical and dynamical distinction between Unimodular and
   General Relativistic wormholes", arXiv:2607.19657 (v2), https://arxiv.org/abs/2607.19657.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
public import PaperLib.Geometry.PseudoRiemannian.Curvature
public import PaperLib.Geometry.PseudoRiemannian.Geodesic
public import Papers.arxiv_2607_19657.EmbeddingAndSlice
public import Papers.arxiv_2607_19657.WormholeCurvature
public import Papers.arxiv_2607_19657.WormholeParameters
public import Papers.arxiv_2607_19657.WormholeSpacetime

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.NondegenerateMetric
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongCurve.Basic

/-!
# Wormhole Geodesics, Conserved Quantities, Radial/Non-Radial Motion, and Orbits

This module formalizes the geodesic theory of `arXiv:2607.19657v2` (Section 2.1,
Appendix A.2–A.5, and Fig. `AllOrbits`):

1. **Killing symmetries and equatorial geodesics**: Killing fields `∂_t` and `∂_φ` on
   `staticSphericalMetric`, conservation of `g(K, γ')` along pseudo-Riemannian geodesics,
   invariance of geodesics under metric sign reversal (`g ↔ -g`), and the equatorial conserved
   quantities `(h, E, L)` with `r'² = (E² - h - L²/r²) f(r)`.
2. **Radial timelike geodesics**: velocity profile `radialGeodesicVel`, proper-time
   hypergeometric formula `radialProperTime`, integral identity, throat limit `0`, and asymptotic
   radial velocity.
3. **Non-radial timelike geodesics**: energy-momentum relations, outward asymptotic speed, turning
   point `reversalRadius`, derivative identity `hasDerivAt_nonRadialSpeedSq`, exclusion of circular
   orbits, and refutation/repair of the sign error in the paper's radial acceleration formula.
4. **Traversability and turning-point proper distance**: `r₀ ≤ r_zero ↔ E² ≤ V(0)²`,
   refutation/repair of the omitted throat constant in `l_zero`, and verification of the
   reflected `E = 6` and crossing `E = 8` regimes in Fig. `AllOrbits`.
5. **Inverse-radius orbit equation and angular integral**: `(du/dφ)²` equation along equatorial
   geodesics and piecewise reflected/crossing orbit integrals `φ(r)` with branch derivatives.
-/

public section

open Bundle CovariantDerivative Filter Manifold TauCeti.Manifold TopologicalSpace VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_2607_19657

/-! ### 1. Killing Fields, Conservation Laws, and Equatorial Geodesics -/

/-- Coordinate vector field `∂_t` on an open chart `U ⊆ E₄`. -/
def timeKillingVec (U : Opens E₄) : Π x : U, TangentSpace 𝓘(ℝ, E₄) x :=
  openChartVecField U (fun _ ↦ basis4 0)

/-- Coordinate vector field `∂_φ` on an open chart `U ⊆ E₄`. -/
def axialKillingVec (U : Opens E₄) : Π x : U, TangentSpace 𝓘(ℝ, E₄) x :=
  openChartVecField U (fun _ ↦ basis4 3)

theorem timeKillingVec_def (U : Opens E₄) :
    timeKillingVec U = openChartVecField U (fun _ ↦ basis4 0) := by rfl

theorem axialKillingVec_def (U : Opens E₄) :
    axialKillingVec U = openChartVecField U (fun _ ↦ basis4 3) := by rfl

@[simp] theorem timeKillingVec_apply (U : Opens E₄) (x : U) :
    timeKillingVec U x = (ts4Equiv x).symm (basis4 0) :=
  openChartVecField_apply U (fun _ ↦ basis4 0) x

@[simp] theorem axialKillingVec_apply (U : Opens E₄) (x : U) :
    axialKillingVec U x = (ts4Equiv x).symm (basis4 3) :=
  openChartVecField_apply U (fun _ ↦ basis4 3) x

theorem contMDiff_timeKillingVec (U : Opens E₄) :
    ContMDiff 𝓘(ℝ, E₄) 𝓘(ℝ, E₄).tangent ∞ (T% (timeKillingVec U)) :=
  contMDiff_openChartVecField fun _ _ ↦ contDiffAt_const

theorem contMDiff_axialKillingVec (U : Opens E₄) :
    ContMDiff 𝓘(ℝ, E₄) 𝓘(ℝ, E₄).tangent ∞ (T% (axialKillingVec U)) :=
  contMDiff_openChartVecField fun _ _ ↦ contDiffAt_const

private lemma isKillingField_coord_zero_three {U : Opens E₄} {f : ℝ → ℝ}
    (hU : ∀ x ∈ U, 0 < x 1 ∧ x 2 ∈ Set.Ioo 0 Real.pi ∧ 0 < f (x 1))
    (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f (x 1)) (k : Fin 4) (hk : k = 0 ∨ k = 3) :
    (staticSphericalMetric U f hU hf).IsKillingField
      (staticSphericalMetric U f hU hf).leviCivitaConnection
      (openChartVecField U (fun _ ↦ basis4 k)) := by
  let g := staticSphericalMetric U f hU hf
  let V : Π x : U, TangentSpace 𝓘(ℝ, E₄) x := openChartVecField U (fun _ ↦ basis4 k)
  rw [g.isKillingField_iff_apply g.leviCivitaConnection]
  intro x u v
  let u₀ : E₄ := ts4Equiv x u
  let v₀ : E₄ := ts4Equiv x v
  let X : Π y : U, TangentSpace 𝓘(ℝ, E₄) y := openChartVecField U (fun _ ↦ u₀)
  let Y : Π y : U, TangentSpace 𝓘(ℝ, E₄) y := openChartVecField U (fun _ ↦ v₀)
  have hconst_diff (w : E₄) :
      MDiffAt (T% (openChartVecField U (fun _ ↦ w))) x :=
    (contMDiff_openChartVecField (n := ∞) fun _ _ ↦ contDiffAt_const).mdifferentiable
      (by simp) x
  have hbr_const (w : E₄) :
      mlieBracket 𝓘(ℝ, E₄) (openChartVecField U (fun _ ↦ basis4 k))
        (openChartVecField U (fun _ ↦ w)) x = 0 := by
    have h : (mlieBracket 𝓘(ℝ, E₄) (openChartVecField U (fun _ ↦ basis4 k))
        (openChartVecField U (fun _ ↦ w)) x : E₄) = 0 := by
      rw [mlieBracket_openChartVecField contDiffAt_const contDiffAt_const]
      simp
      rfl
    exact (ts4Equiv x).injective (h.trans (map_zero (ts4Equiv x)).symm)
  let P : E₄ →L[ℝ] ℝ × ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) 1).prod (EuclideanSpace.proj (𝕜 := ℝ) 2)
  let ψ : ℝ × ℝ → ℝ := fun p ↦
    u₀ 0 * v₀ 0 - (1 / f p.1) * u₀ 1 * v₀ 1 - p.1 ^ 2 * u₀ 2 * v₀ 2 -
      p.1 ^ 2 * Real.sin p.2 ^ 2 * u₀ 3 * v₀ 3
  have hpair_eq : (fun y : U ↦ g y (X y) (Y y)) = fun y : U ↦ ψ (P y.1) := by
    funext y
    dsimp only [g, X, Y, ψ, P]
    rw [staticSphericalMetric_apply, openChartVecField_apply, openChartVecField_apply]
    simp only [ContinuousLinearMap.prod_apply, EuclideanSpace.coe_proj]
    rfl
  have hf_diff : DifferentiableAt ℝ f (P x.1).1 :=
    (hf x.1 x.2).differentiableAt (by simp)
  have hψ_diff : DifferentiableAt ℝ ψ (P x.1) := by
    have hfP : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ f p.1) (P x.1) :=
      hf_diff.comp (P x.1) differentiableAt_fst
    have hinv : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ 1 / f p.1) (P x.1) := by
      rw [show (fun p : ℝ × ℝ ↦ 1 / f p.1) = (fun p ↦ f p.1)⁻¹ from funext fun _ ↦ one_div _]
      exact hfP.inv (hU x.1 x.2).2.2.ne'
    have hsin : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ Real.sin p.2) (P x.1) :=
      Real.differentiableAt_sin.comp (P x.1) differentiableAt_snd
    have hc0 : DifferentiableAt ℝ (fun _ : ℝ × ℝ ↦ u₀ 0 * v₀ 0) (P x.1) :=
      differentiableAt_const _
    exact ((hc0.sub ((hinv.mul_const _).mul_const _)).sub
      (((differentiableAt_fst.pow 2).mul_const _).mul_const _)).sub
      ((((differentiableAt_fst.pow 2).mul (hsin.pow 2)).mul_const _).mul_const _)
  have hcomp : HasFDerivAt (fun z : E₄ ↦ ψ (P z)) ((fderiv ℝ ψ (P x.1)).comp P) x.1 :=
    hψ_diff.hasFDerivAt.comp x.1 P.hasFDerivAt
  have hPk : P (basis4 k) = 0 := by rcases hk with rfl | rfl <;> ext <;> simp [P]
  have hmv : mvfderiv 𝓘(ℝ, E₄) (fun y : U ↦ g y (X y) (Y y)) x (V x) = 0 := by
    rw [hpair_eq, mvfderiv_openChartScalar hcomp.differentiableAt (V x), hcomp.fderiv]
    dsimp only [V]
    rw [openChartVecField_apply]
    change fderiv ℝ ψ (P x.1) (P (basis4 k)) = 0
    rw [hPk, map_zero]
  have hlie := g.isLeviCivitaConnection_leviCivitaConnection.lieDerivMetric_eq_mvfderiv
    (hconst_diff (basis4 k)) (hconst_diff u₀) (hconst_diff v₀)
  rw [hmv, hbr_const u₀, hbr_const v₀] at hlie
  simp only [map_zero, zero_apply, sub_zero] at hlie
  have hXx : openChartVecField U (fun _ ↦ u₀) x = u := by
    rw [openChartVecField_apply, ← ts4Equiv_symm_apply (x := x) u₀]
    exact (ts4Equiv x).symm_apply_apply u
  have hYx : openChartVecField U (fun _ ↦ v₀) x = v := by
    rw [openChartVecField_apply, ← ts4Equiv_symm_apply (x := x) v₀]
    exact (ts4Equiv x).symm_apply_apply v
  rw [hXx, hYx] at hlie
  simpa only [ContMDiffNondegenerateMetric.lieDerivMetric_apply] using hlie

/-- `∂_t` is a Killing vector field of `staticSphericalMetric`. -/
theorem isKillingField_timeKillingVec {U : Opens E₄} {f : ℝ → ℝ}
    (hU : ∀ x ∈ U, 0 < x 1 ∧ x 2 ∈ Set.Ioo 0 Real.pi ∧ 0 < f (x 1))
    (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f (x 1)) :
    (staticSphericalMetric U f hU hf).IsKillingField
      (staticSphericalMetric U f hU hf).leviCivitaConnection (timeKillingVec U) :=
  isKillingField_coord_zero_three hU hf 0 (Or.inl rfl)

/-- `∂_φ` is a Killing vector field of `staticSphericalMetric`. -/
theorem isKillingField_axialKillingVec {U : Opens E₄} {f : ℝ → ℝ}
    (hU : ∀ x ∈ U, 0 < x 1 ∧ x 2 ∈ Set.Ioo 0 Real.pi ∧ 0 < f (x 1))
    (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f (x 1)) :
    (staticSphericalMetric U f hU hf).IsKillingField
      (staticSphericalMetric U f hU hf).leviCivitaConnection (axialKillingVec U) :=
  isKillingField_coord_zero_three hU hf 3 (Or.inr rfl)

/-- **Killing conservation law along pseudo-Riemannian geodesics**: on a preconnected parameter
set `s`, the inner product `g(K, γ')` of any smooth Killing field `K` with the geodesic velocity
is constant along `γ`. -/
theorem IsKillingField.apply_curveVelocityWithin_eq_of_isPseudoGeodesicCurveOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {K : Π x : M, TangentSpace I x}
    (hK_diff : ∀ x : M, MDiffAt (T% K) x)
    (hK : g.IsKillingField g.leviCivitaConnection K)
    {γ : ℝ → M} {s : Set ℝ}
    (hγ : g.IsPseudoGeodesicCurveOn γ s) (hconn : IsPreconnected s)
    {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) :
    g (γ a) (K (γ a)) (curveVelocityWithin I γ s a) =
      g (γ b) (K (γ b)) (curveVelocityWithin I γ s b) := by
  have hder : ∀ t ∈ s,
      HasDerivWithinAt (fun r ↦ g (γ r) (K (γ r)) (curveVelocityWithin I γ s r)) 0 s t := by
    intro t ht
    have hγt : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I γ s t := hγ.mdifferentiableOn t ht
    have hKt_sec : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, E))
        (fun r ↦ TotalSpace.mk' E (γ r) (K (γ r))) s t :=
      (hK_diff (γ t)).comp_mdifferentiableWithinAt t hγt
    have hK_coord : DifferentiableWithinAt ℝ
        (sectionCoord ℝ (F := E) γ (fun r ↦ K (γ r)) (γ t)) s t :=
      differentiableWithinAt_sectionCoord γ (fun r ↦ K (γ r)) hKt_sec
        (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t))
    have hV_coord : DifferentiableWithinAt ℝ
        (sectionCoord ℝ (F := E) γ (curveVelocityWithin I γ s) (γ t)) s t :=
      differentiableWithinAt_sectionCoord_curveVelocityWithin γ hγ.uniqueDiffOn hγ.contMDiffOn ht
        (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t))
    have hprod := g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible
      |>.hasDerivWithinAt_apply_alongCurveWithin hγt hK_coord hV_coord
    have hacc : alongCurveWithin g.leviCivitaConnection γ (curveVelocityWithin I γ s) s t = 0 := by
      rw [← CovariantDerivative.accelerationWithin_def, hγ.accelerationWithin_eq_zero t ht]
    have hpb : alongCurveWithin g.leviCivitaConnection γ (fun r ↦ K (γ r)) s t =
        g.leviCivitaConnection K (γ t) (curveVelocityWithin I γ s t) :=
      CovariantDerivative.alongCurveWithin_pullback_curveVelocityWithin
        g.leviCivitaConnection γ K (hγ.uniqueDiffOn t ht) hγt (hK_diff (γ t))
    have hkill := (g.isKillingField_iff_apply g.leviCivitaConnection K).mp hK (γ t)
      (curveVelocityWithin I γ s t) (curveVelocityWithin I γ s t)
    have hsym : g (γ t) (g.leviCivitaConnection K (γ t) (curveVelocityWithin I γ s t))
        (curveVelocityWithin I γ s t) = 0 := by
      rw [g.apply_comm (γ t) (curveVelocityWithin I γ s t)] at hkill
      linarith
    simpa only [hacc, hpb, map_zero, add_zero, hsym, zero_add] using hprod
  exact IsPreconnected.eq_of_hasDerivWithinAt_zero hconn hder ha hb

private lemma isLeviCivitaConnection_negNondegenerateMetric
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    (negNondegenerateMetric g).IsLeviCivitaConnection g.leviCivitaConnection := by
  have hlc := g.isLeviCivitaConnection_leviCivitaConnection
  refine ⟨(ContMDiffNondegenerateMetric.isMetricCompatible_def _).mpr fun x Y Z hY hZ v ↦ ?_,
    hlc.torsion⟩
  have hneg : (fun y ↦ negNondegenerateMetric g y (Y y) (Z y)) =
      fun y ↦ -(g y (Y y) (Z y)) := funext fun y ↦ negNondegenerateMetric_apply g y (Y y) (Z y)
  have hmv : mvfderiv I (fun y ↦ -(g y (Y y) (Z y))) x v =
      -(mvfderiv I (fun y ↦ g y (Y y) (Z y)) x v) := by
    have h1 := TauCeti.mvfderiv_const_smul (g.mdifferentiableAt_apply hY hZ) (-1 : ℝ)
    simpa only [neg_one_smul, neg_apply] using congrFun (congrArg DFunLike.coe h1) v
  rw [hneg, hmv, hlc.isMetricCompatible.mvfderiv_eq hY hZ v]
  simp only [negNondegenerateMetric_apply]
  ring

/-- **Geodesic invariance under overall metric negation**: a curve is a pseudo-Riemannian
geodesic of `g` if and only if it is a pseudo-Riemannian geodesic of `-g`. In particular,
unimodular and general relativistic wormhole spacetimes with the same metric tensor share
identical geodesics. -/
theorem isPseudoGeodesicCurveOn_negNondegenerateMetric_iff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (γ : ℝ → M) (s : Set ℝ) :
    g.IsPseudoGeodesicCurveOn γ s ↔ (negNondegenerateMetric g).IsPseudoGeodesicCurveOn γ s := by
  have hchris (r : ℝ) :
      christoffelMap (Module.finBasis ℝ E)
          ((negNondegenerateMetric g).leviCivitaConnection.isCovariantDerivativeOn
            (s := (trivializationAt E (TangentSpace I) (γ r)).baseSet)) (γ r) =
        christoffelMap (Module.finBasis ℝ E)
          (g.leviCivitaConnection.isCovariantDerivativeOn
            (s := (trivializationAt E (TangentSpace I) (γ r)).baseSet)) (γ r) := by
    let e := trivializationAt E (TangentSpace I) (γ r)
    have hmem := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ r)
    have hcov1 := (negNondegenerateMetric g).leviCivitaConnection.isCovariantDerivativeOn
      (s := e.baseSet)
    have hcov2 := g.leviCivitaConnection.isCovariantDerivativeOn (s := e.baseSet)
    ext v w
    rw [christoffelMap_apply (Module.finBasis ℝ E) hcov1 v w,
      christoffelMap_apply (Module.finBasis ℝ E) hcov2 v w,
      christoffelForm_apply (Module.finBasis ℝ E) hcov1 hmem (e.symmL ℝ (γ r) v),
      christoffelForm_apply (Module.finBasis ℝ E) hcov2 hmem (e.symmL ℝ (γ r) v)]
    simp only [sum_apply, smul_apply, map_sum, map_smul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 2
    have hloc : MDiffAt (T% (e.localFrame (Module.finBasis ℝ E) i)) (γ r) :=
      ((e.contMDiffOn_localFrame_baseSet ∞ (Module.finBasis ℝ E) i).contMDiffAt
        (e.open_baseSet.mem_nhds hmem)).mdifferentiableAt (by simp)
    exact (isLeviCivitaConnection_negNondegenerateMetric g).uniqueness
      (negNondegenerateMetric g).isLeviCivitaConnection_leviCivitaConnection hloc
      (e.symmL ℝ (γ r) w) |>.symm
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;>
    have h0 := (ContMDiffNondegenerateMetric.isPseudoGeodesicCurveOn_iff_chart h.uniqueDiffOn).mp h
  · exact (ContMDiffNondegenerateMetric.isPseudoGeodesicCurveOn_iff_chart h.uniqueDiffOn).mpr
      ⟨h0.1, fun r hr ↦ by rw [hchris r]; exact h0.2 r hr⟩
  · exact (ContMDiffNondegenerateMetric.isPseudoGeodesicCurveOn_iff_chart h.uniqueDiffOn).mpr
      ⟨h0.1, fun r hr ↦ by rw [← hchris r]; exact h0.2 r hr⟩

private lemma derivWithin_openChart_coord {U : Opens E₄} {γ : ℝ → U} {s : Set ℝ} {τ : ℝ}
    (hs : UniqueDiffOn ℝ s) (hτ : τ ∈ s)
    (hγ : MDifferentiableOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E₄) γ s) (i : Fin 4) :
    derivWithin (fun u ↦ (γ u).1 i) s τ =
      ts4Equiv (γ τ) (curveVelocityWithin 𝓘(ℝ, E₄) γ s τ) i := by
  let p : E₄ →L[ℝ] ℝ := EuclideanSpace.proj i
  have hdiff : MDifferentiableAt 𝓘(ℝ, E₄) 𝓘(ℝ, ℝ) (fun y : U ↦ p y.1) (γ τ) :=
    (contMDiff_openChartScalar (n := ∞) fun _ _ ↦ p.contDiff.contDiffAt).mdifferentiable
      (by simp) (γ τ)
  have hd := TauCeti.Manifold.hasDerivWithinAt_comp_curve hdiff
    (TauCeti.Manifold.hasMFDerivWithinAt_curveVelocityWithin (hγ τ hτ))
  rw [mvfderiv_openChartScalar p.differentiableAt, p.fderiv] at hd
  exact hd.derivWithin (hs τ hτ)

/-- **Equatorial geodesic conserved quantities and radial equation**: along any pseudo-Riemannian
geodesic `γ` of `staticSphericalMetric` lying in `θ = π/2` over a preconnected set `s`, there
exist constants `h, E, L` such that `g(γ', γ') = h`, `t' = E`, `r² φ' = L`, and
`r'² = (E² - h - L²/r²) f(r)`. -/
theorem equatorial_geodesic_conservation_and_radial_eq
    {U : Opens E₄} {f : ℝ → ℝ}
    (hU : ∀ x ∈ U, 0 < x 1 ∧ x 2 ∈ Set.Ioo 0 Real.pi ∧ 0 < f (x 1))
    (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f (x 1))
    {γ : ℝ → U} {s : Set ℝ}
    (hγ : (staticSphericalMetric U f hU hf).IsPseudoGeodesicCurveOn γ s)
    (hconn : IsPreconnected s)
    (heq : ∀ τ ∈ s, (γ τ).1 2 = Real.pi / 2) :
    ∃ h E L : ℝ, ∀ τ ∈ s,
      staticSphericalMetric U f hU hf (γ τ)
          (curveVelocityWithin 𝓘(ℝ, E₄) γ s τ) (curveVelocityWithin 𝓘(ℝ, E₄) γ s τ) = h ∧
        derivWithin (fun u ↦ (γ u).1 0) s τ = E ∧
        (γ τ).1 1 ^ 2 * derivWithin (fun u ↦ (γ u).1 3) s τ = L ∧
        derivWithin (fun u ↦ (γ u).1 1) s τ ^ 2 =
          (E ^ 2 - h - L ^ 2 / (γ τ).1 1 ^ 2) * f ((γ τ).1 1) := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨τ₀, hτ₀⟩
  · exact ⟨0, 0, 0, fun _ hτ ↦ False.elim hτ⟩
  let g := staticSphericalMetric U f hU hf
  let h : ℝ := g (γ τ₀) (curveVelocityWithin 𝓘(ℝ, E₄) γ s τ₀)
    (curveVelocityWithin 𝓘(ℝ, E₄) γ s τ₀)
  let E : ℝ := g (γ τ₀) (timeKillingVec U (γ τ₀)) (curveVelocityWithin 𝓘(ℝ, E₄) γ s τ₀)
  let L : ℝ := -(g (γ τ₀) (axialKillingVec U (γ τ₀)) (curveVelocityWithin 𝓘(ℝ, E₄) γ s τ₀))
  refine ⟨h, E, L, fun τ hτ ↦ ?_⟩
  have hnorm : g (γ τ) (curveVelocityWithin 𝓘(ℝ, E₄) γ s τ)
      (curveVelocityWithin 𝓘(ℝ, E₄) γ s τ) = h :=
    hγ.apply_curveVelocityWithin_eq_of_isPreconnected hconn hτ hτ₀
  have hE : g (γ τ) (timeKillingVec U (γ τ)) (curveVelocityWithin 𝓘(ℝ, E₄) γ s τ) = E :=
    IsKillingField.apply_curveVelocityWithin_eq_of_isPseudoGeodesicCurveOn
      (fun x ↦ (contMDiff_timeKillingVec U).mdifferentiable (by simp) x)
      (isKillingField_timeKillingVec hU hf) hγ hconn hτ hτ₀
  have hL : -(g (γ τ) (axialKillingVec U (γ τ)) (curveVelocityWithin 𝓘(ℝ, E₄) γ s τ)) = L := by
    rw [IsKillingField.apply_curveVelocityWithin_eq_of_isPseudoGeodesicCurveOn
      (fun x ↦ (contMDiff_axialKillingVec U).mdifferentiable (by simp) x)
      (isKillingField_axialKillingVec hU hf) hγ hconn hτ hτ₀]
  have hv (i : Fin 4) := derivWithin_openChart_coord hγ.uniqueDiffOn hτ hγ.mdifferentiableOn i
  have hθ : derivWithin (fun u ↦ (γ u).1 2) s τ = 0 := by
    rw [derivWithin_congr heq (heq τ hτ)]
    simp
  have hsin : Real.sin ((γ τ).1 2) = 1 := by rw [heq τ hτ, Real.sin_pi_div_two]
  have ht_eq : derivWithin (fun u ↦ (γ u).1 0) s τ = E := by
    rw [← hE]
    dsimp only [g]
    rw [staticSphericalMetric_apply, timeKillingVec_apply, ContinuousLinearEquiv.apply_symm_apply]
    simp [hv 0]
  have hφ_eq : (γ τ).1 1 ^ 2 * derivWithin (fun u ↦ (γ u).1 3) s τ = L := by
    rw [← hL]
    dsimp only [g]
    rw [staticSphericalMetric_apply, axialKillingVec_apply, ContinuousLinearEquiv.apply_symm_apply]
    simp [hv 3, hsin]
  have hr_pos := (hU (γ τ).1 (γ τ).2).1
  have hf_pos := (hU (γ τ).1 (γ τ).2).2.2
  have hmetric := hnorm
  dsimp only [g] at hmetric
  rw [staticSphericalMetric_apply, ← hv 0, ← hv 1, ← hv 2, ← hv 3, ht_eq, hθ, hsin] at hmetric
  have hr_sq : derivWithin (fun u ↦ (γ u).1 1) s τ ^ 2 =
      (E ^ 2 - h - L ^ 2 / (γ τ).1 1 ^ 2) * f ((γ τ).1 1) := by
    rw [← hφ_eq]
    field_simp [hr_pos.ne', hf_pos.ne'] at hmetric ⊢
    linear_combination -hmetric
  exact ⟨hnorm, ht_eq, hφ_eq, hr_sq⟩

/-- Unconditional non-vacuity witness for an equatorial timelike geodesic on `wormholeMetric`
(`r₀ = 1, α = 1, β = -1, ξ = -2`): the radial curve `γ(τ) = (√2 τ, √(1 + τ²), π/2, 0)` on
`τ > 0` satisfies `IsPseudoGeodesicCurveOn`, lies in `θ = π/2`, and has `g(γ', γ') = 1`. -/
theorem exists_wormhole_equatorial_timelike_geodesic :
    ∃ (hfl : FlaringOutInequality 1 (-1)) (γ : ℝ → wormholeChart 1),
      (wormholeMetric (zero_lt_one (α := ℝ)) hfl).IsPseudoGeodesicCurveOn γ (Set.Ioi 0) ∧
        (∀ τ ∈ Set.Ioi 0, (γ τ).1 2 = Real.pi / 2) ∧
        wormholeMetric (zero_lt_one (α := ℝ)) hfl (γ 1)
          (curveVelocityWithin 𝓘(ℝ, E₄) γ (Set.Ioi 0) 1)
          (curveVelocityWithin 𝓘(ℝ, E₄) γ (Set.Ioi 0) 1) = 1 := by
  have hfl : FlaringOutInequality 1 (-1) := by rw [flaringOutInequality_def]; norm_num
  have hxi : xi 1 (-1) = -2 := by rw [xi_def]; norm_num
  let f : ℝ → ℝ := radialMetricFactor 1 (xi 1 (-1))
  have hU : ∀ x ∈ wormholeChart 1, 0 < x 1 ∧ x 2 ∈ Set.Ioo 0 Real.pi ∧ 0 < f (x 1) := by
    intro x hx
    rw [mem_wormholeChart] at hx
    refine ⟨zero_lt_one.trans hx.1, hx.2, ?_⟩
    dsimp only [f]
    rw [hxi]
    exact radialMetricFactor_pos zero_lt_one (by norm_num) hx.1
  have hf : ∀ x ∈ wormholeChart 1, ContDiffAt ℝ ∞ f (x 1) := by
    intro x hx
    rw [mem_wormholeChart] at hx
    rw [show f = fun s ↦ 1 - (s / 1) ^ xi 1 (-1) from
      funext (radialMetricFactor_def 1 (xi 1 (-1)))]
    exact contDiffAt_const.sub ((contDiffAt_id.div_const 1).rpow_const_of_ne
      (div_pos (zero_lt_one.trans hx.1) zero_lt_one).ne')
  have hg_eq : wormholeMetric (zero_lt_one (α := ℝ)) hfl =
      staticSphericalMetric (wormholeChart 1) f hU hf := by
    ext x u v
    simp [f]
  let γ₀ : ℝ → E₄ := fun τ ↦
    (Real.sqrt 2 * τ) • basis4 0 + Real.sqrt (1 + τ ^ 2) • basis4 1 + (Real.pi / 2) • basis4 2
  have hmem {τ : ℝ} (hτ : 0 < τ) : γ₀ τ ∈ wormholeChart 1 := by
    rw [mem_wormholeChart]
    have hr : 1 < Real.sqrt (1 + τ ^ 2) := (Real.lt_sqrt zero_le_one).mpr (by nlinarith)
    have hθ : (Real.pi / 2 : ℝ) ∈ Set.Ioo 0 Real.pi := ⟨by positivity, by linarith [Real.pi_pos]⟩
    have h1 : γ₀ τ 1 = Real.sqrt (1 + τ ^ 2) := by simp [γ₀]
    have h2 : γ₀ τ 2 = Real.pi / 2 := by simp [γ₀]
    rw [h1, h2]
    exact ⟨hr, hθ⟩
  let γ : ℝ → wormholeChart 1 := fun τ ↦
    if h : 0 < τ then ⟨γ₀ τ, hmem h⟩ else ⟨γ₀ 1, hmem zero_lt_one⟩
  have hγ_val {τ : ℝ} (hτ : τ ∈ Set.Ioi (0 : ℝ)) : (γ τ).1 = γ₀ τ := by
    simp [γ, Set.mem_Ioi.mp hτ]
  have heq : ∀ τ ∈ Set.Ioi (0 : ℝ), (γ τ).1 2 = Real.pi / 2 := fun τ hτ ↦ by
    rw [hγ_val hτ]
    simp [γ₀]
  have hγ₀_cd : ContDiff ℝ 2 γ₀ := by
    have h0 : ContDiff ℝ 2 (fun τ : ℝ ↦ (Real.sqrt 2 * τ) • basis4 0) :=
      (contDiff_const.mul contDiff_id).smul contDiff_const
    have h1 : ContDiff ℝ 2 (fun τ : ℝ ↦ Real.sqrt (1 + τ ^ 2) • basis4 1) := by
      have hrad : ContDiff ℝ 2 (fun τ : ℝ ↦ 1 + τ ^ 2) :=
        contDiff_const.add (contDiff_id.pow 2)
      have hsq : ContDiff ℝ 2 (fun τ : ℝ ↦ Real.sqrt (1 + τ ^ 2)) :=
        contDiff_iff_contDiffAt.mpr fun τ ↦
          (Real.contDiffAt_sqrt (by positivity)).comp τ hrad.contDiffAt
      exact hsq.smul contDiff_const
    exact (h0.add h1).add contDiff_const
  have hγ_cd : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E₄) 2 γ (Set.Ioi 0) := by
    refine (TauCeti.ContMDiffOn.subtypeVal_comp_iff (wormholeChart 1) γ (Set.Ioi 0)).mp ?_
    exact (contMDiffOn_iff_contDiffOn.mpr hγ₀_cd.contDiffOn).congr fun τ hτ ↦ hγ_val hτ
  have hγ_md : MDifferentiableOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E₄) γ (Set.Ioi 0) :=
    hγ_cd.mdifferentiableOn (by norm_num)
  let E₀ := tetradFrame (wormholeChart 1) f 0
  let E₁ := tetradFrame (wormholeChart 1) f 1
  have hvel : ∀ τ ∈ Set.Ioi (0 : ℝ),
      curveVelocityWithin 𝓘(ℝ, E₄) γ (Set.Ioi 0) τ = Real.sqrt 2 • E₀ (γ τ) + E₁ (γ τ) := by
    intro τ hτ
    have hτ_pos : 0 < τ := hτ
    have hsq_rad : Real.sqrt (f ((γ τ).1 1)) = τ / Real.sqrt (1 + τ ^ 2) := by
      have hf_val : f ((γ τ).1 1) = τ ^ 2 / (1 + τ ^ 2) := by
        rw [hγ_val hτ]
        simp only [γ₀, PiLp.add_apply, PiLp.smul_apply, basis4_apply, smul_eq_mul,
          Fin.reduceEq, ↓reduceIte, mul_zero, mul_one, add_zero, zero_add]
        dsimp only [f]
        rw [hxi, radialMetricFactor_neg_two, div_pow, one_pow, Real.sq_sqrt (by positivity)]
        field_simp
        ring
      rw [hf_val, Real.sqrt_div (sq_nonneg τ), Real.sqrt_sq hτ_pos.le]
    apply (ts4Equiv (γ τ)).injective
    ext i
    rw [← derivWithin_openChart_coord (uniqueDiffOn_Ioi 0) hτ hγ_md i]
    have hcongr : derivWithin (fun u ↦ (γ u).1 i) (Set.Ioi 0) τ =
        deriv (fun u ↦ γ₀ u i) τ := by
      rw [derivWithin_congr (fun u hu ↦ by rw [hγ_val hu]) (by rw [hγ_val hτ]),
        derivWithin_of_mem_nhds (isOpen_Ioi.mem_nhds hτ)]
    rw [hcongr, map_add, map_smul]
    simp only [E₀, E₁, ts4Equiv_tetradFrame, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      tetradVec_zero, tetradVec_one, basis4_apply, hsq_rad]
    fin_cases i
    · have hd : HasDerivAt (fun u ↦ γ₀ u 0) (Real.sqrt 2) τ := by
        simpa [γ₀, basis4_apply] using (hasDerivAt_id τ).const_mul (Real.sqrt 2)
      simp [hd.deriv]
    · have hd : HasDerivAt (fun u ↦ γ₀ u 1) (τ / Real.sqrt (1 + τ ^ 2)) τ := by
        have hrad : HasDerivAt (fun u : ℝ ↦ 1 + u ^ 2) (2 * τ) τ := by
          simpa using (hasDerivAt_pow 2 τ)
        refine ((hrad.sqrt (by positivity)).congr_of_eventuallyEq
          (Eventually.of_forall fun u ↦ by simp [γ₀])).congr_deriv ?_
        field_simp
      simp [hd.deriv]
    · have hd : HasDerivAt (fun u ↦ γ₀ u 2) 0 τ := by
        simpa [γ₀, basis4_apply] using hasDerivAt_const τ (Real.pi / 2)
      simp [hd.deriv]
    · have hd : HasDerivAt (fun u ↦ γ₀ u 3) 0 τ := by
        simpa [γ₀, basis4_apply] using hasDerivAt_const τ (0 : ℝ)
      simp [hd.deriv]
  have hgeo : (wormholeMetric (zero_lt_one (α := ℝ)) hfl).IsPseudoGeodesicCurveOn γ
      (Set.Ioi 0) := by
    refine ⟨uniqueDiffOn_Ioi 0, hγ_cd, fun τ hτ ↦ ?_⟩
    rw [hg_eq, CovariantDerivative.accelerationWithin_def]
    have hE0 := contMDiff_tetradFrame (wormholeChart 1) f hU hf 0
    have hE1 := contMDiff_tetradFrame (wormholeChart 1) f hU hf 1
    have hcoord (X : Π x : wormholeChart 1, TangentSpace 𝓘(ℝ, E₄) x)
        (hX : ContMDiff 𝓘(ℝ, E₄) 𝓘(ℝ, E₄).tangent ∞ (T% X)) :
        DifferentiableWithinAt ℝ
          (sectionCoord ℝ (F := E₄) γ (fun r ↦ X (γ r)) (γ τ)) (Set.Ioi 0) τ := by
      have hsec : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓘(ℝ, E₄).prod 𝓘(ℝ, E₄))
          (fun r ↦ TotalSpace.mk' E₄ (γ r) (X (γ r))) (Set.Ioi 0) τ :=
        ((hX (γ τ)).mdifferentiableAt (by simp)).comp_mdifferentiableWithinAt τ
          (hγ_md τ hτ)
      exact differentiableWithinAt_sectionCoord γ (fun r ↦ X (γ r)) hsec
        (FiberBundle.mem_baseSet_trivializationAt E₄ (TangentSpace 𝓘(ℝ, E₄)) (γ τ))
    have hc0 : DifferentiableWithinAt ℝ
        (sectionCoord ℝ (F := E₄) γ (fun r ↦ Real.sqrt 2 • E₀ (γ r)) (γ τ)) (Set.Ioi 0) τ := by
      rw [sectionCoord_fun_smul]
      exact (differentiableWithinAt_const (Real.sqrt 2)).smul (hcoord E₀ hE0)
    have hcongr : ∀ᶠ r in 𝓝[Set.Ioi (0 : ℝ)] τ,
        curveVelocityWithin 𝓘(ℝ, E₄) γ (Set.Ioi 0) r = Real.sqrt 2 • E₀ (γ r) + E₁ (γ r) := by
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact hvel r hr
    rw [alongCurveWithin_congr _ γ _ hcongr (hvel τ hτ),
      alongCurveWithin_add _ γ _ _ (Set.Ioi 0) hc0 (hcoord E₁ hE1),
      alongCurveWithin_const_smul,
      alongCurveWithin_pullback_curveVelocityWithin _ γ E₀ (uniqueDiffOn_Ioi 0 τ hτ)
        (hγ_md τ hτ) ((hE0 (γ τ)).mdifferentiableAt (by simp)),
      alongCurveWithin_pullback_curveVelocityWithin _ γ E₁ (uniqueDiffOn_Ioi 0 τ hτ)
        (hγ_md τ hτ) ((hE1 (γ τ)).mdifferentiableAt (by simp)),
      hvel τ hτ, map_add, map_add, map_smul, map_smul]
    dsimp only [E₀, E₁]
    rw [leviCivita_tetradFrame_zero_left, leviCivita_tetradFrame_one_left,
      leviCivita_tetradFrame_zero_left, leviCivita_tetradFrame_one_left]
    simp
  have hnorm : wormholeMetric (zero_lt_one (α := ℝ)) hfl (γ 1)
      (curveVelocityWithin 𝓘(ℝ, E₄) γ (Set.Ioi 0) 1)
      (curveVelocityWithin 𝓘(ℝ, E₄) γ (Set.Ioi 0) 1) = 1 := by
    rw [hvel 1 (Set.mem_Ioi.mpr zero_lt_one), hg_eq]
    dsimp only [E₀, E₁]
    simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul,
      staticSphericalMetric_tetradFrame, ↓reduceIte, Fin.reduceEq,
      tetradEps_zero, tetradEps_one, mul_zero, mul_one, add_zero, zero_add]
    linarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  exact ⟨hfl, γ, hgeo, heq, hnorm⟩

/-! ### 2. Radial Timelike Geodesics -/

/-- Radial velocity `v(r) = vᵢ √(f(r) / f(rᵢ))` for radial timelike geodesics (`L = 0, h = 1`). -/
def radialGeodesicVel (r₀ ξ rᵢ vᵢ r : ℝ) : ℝ :=
  vᵢ * Real.sqrt (radialMetricFactor r₀ ξ r / radialMetricFactor r₀ ξ rᵢ)

theorem radialGeodesicVel_def (r₀ ξ rᵢ vᵢ r : ℝ) :
    radialGeodesicVel r₀ ξ rᵢ vᵢ r =
      vᵢ * Real.sqrt (radialMetricFactor r₀ ξ r / radialMetricFactor r₀ ξ rᵢ) := by rfl

@[simp] theorem radialGeodesicVel_zero (r₀ ξ rᵢ r : ℝ) :
    radialGeodesicVel r₀ ξ rᵢ 0 r = 0 := by
  simp [radialGeodesicVel_def]

theorem radialGeodesicVel_throat {r₀ : ℝ} (ξ rᵢ vᵢ : ℝ) (hr₀ : 0 < r₀)
    (hxi : ξ < 0) (hri : r₀ < rᵢ) :
    radialGeodesicVel r₀ ξ rᵢ vᵢ r₀ = 0 := by
  have hfri := radialMetricFactor_pos hr₀ hxi hri
  rw [radialGeodesicVel_def,
    (div_eq_iff hfri.ne').mpr (by rw [radialMetricFactor_throat hr₀, zero_mul]),
    Real.sqrt_zero, mul_zero]

theorem radialGeodesicVel_self {r₀ ξ rᵢ vᵢ : ℝ} (hri : 0 < radialMetricFactor r₀ ξ rᵢ) :
    radialGeodesicVel r₀ ξ rᵢ vᵢ rᵢ = vᵢ := by
  simp [radialGeodesicVel_def, div_self hri.ne']

theorem radialGeodesicVel_sq {r₀ ξ rᵢ vᵢ r : ℝ} (hr₀ : 0 < r₀) (hxi : ξ ≤ 0)
    (hri : 0 < radialMetricFactor r₀ ξ rᵢ) (hr : r₀ ≤ r) :
    radialGeodesicVel r₀ ξ rᵢ vᵢ r ^ 2 =
      (vᵢ ^ 2 / radialMetricFactor r₀ ξ rᵢ) * radialMetricFactor r₀ ξ r := by
  have hnn : 0 ≤ radialMetricFactor r₀ ξ r / radialMetricFactor r₀ ξ rᵢ :=
    div_nonneg (radialMetricFactor_nonneg hr₀ hxi hr) hri.le
  rw [radialGeodesicVel_def, mul_pow, Real.sq_sqrt hnn]
  ring

theorem radialGeodesicVel_pos {r₀ ξ rᵢ vᵢ r : ℝ} (hr₀ : 0 < r₀) (hxi : ξ < 0)
    (hri : r₀ < rᵢ) (hv : 0 < vᵢ) (hr : r₀ < r) :
    0 < radialGeodesicVel r₀ ξ rᵢ vᵢ r :=
  mul_pos hv (Real.sqrt_pos.mpr (div_pos (radialMetricFactor_pos hr₀ hxi hr)
    (radialMetricFactor_pos hr₀ hxi hri)))

theorem radialGeodesicVel_neg {r₀ ξ rᵢ vᵢ r : ℝ} (hr₀ : 0 < r₀) (hxi : ξ < 0)
    (hri : r₀ < rᵢ) (hv : vᵢ < 0) (hr : r₀ < r) :
    radialGeodesicVel r₀ ξ rᵢ vᵢ r < 0 :=
  mul_neg_of_neg_of_pos hv (Real.sqrt_pos.mpr (div_pos (radialMetricFactor_pos hr₀ hxi hr)
    (radialMetricFactor_pos hr₀ hxi hri)))

/-- Hypergeometric proper-time antiderivative
`(r / vᵢ) √f(rᵢ) ₂F₁(1/2, 1/ξ; 1 + 1/ξ; (r / r₀)^ξ)`. -/
def radialProperTimeAntideriv (r₀ ξ rᵢ vᵢ r : ℝ) : ℝ :=
  (r / vᵢ) * Real.sqrt (radialMetricFactor r₀ ξ rᵢ) *
    ordinaryHypergeometric (1 / 2) (1 / ξ) (1 + 1 / ξ) ((r / r₀) ^ ξ)

theorem radialProperTimeAntideriv_def (r₀ ξ rᵢ vᵢ r : ℝ) :
    radialProperTimeAntideriv r₀ ξ rᵢ vᵢ r =
      (r / vᵢ) * Real.sqrt (radialMetricFactor r₀ ξ rᵢ) *
        ordinaryHypergeometric (1 / 2) (1 / ξ) (1 + 1 / ξ) ((r / r₀) ^ ξ) := by rfl

/-- Normalized proper time `τ(r)` vanishing at initial radius `r = rᵢ`. -/
def radialProperTime (r₀ ξ rᵢ vᵢ r : ℝ) : ℝ :=
  radialProperTimeAntideriv r₀ ξ rᵢ vᵢ r - radialProperTimeAntideriv r₀ ξ rᵢ vᵢ rᵢ

theorem radialProperTime_def (r₀ ξ rᵢ vᵢ r : ℝ) :
    radialProperTime r₀ ξ rᵢ vᵢ r =
      radialProperTimeAntideriv r₀ ξ rᵢ vᵢ r - radialProperTimeAntideriv r₀ ξ rᵢ vᵢ rᵢ := by
  rfl

@[simp] theorem radialProperTime_self (r₀ ξ rᵢ vᵢ : ℝ) :
    radialProperTime r₀ ξ rᵢ vᵢ rᵢ = 0 := by
  simp [radialProperTime_def]

private lemma radialProperTimeAntideriv_eq_mul_properDist (r₀ ξ rᵢ vᵢ r : ℝ) :
    radialProperTimeAntideriv r₀ ξ rᵢ vᵢ r =
      (Real.sqrt (radialMetricFactor r₀ ξ rᵢ) / vᵢ) *
        (properDist r₀ ξ r + properDistThroatConst r₀ ξ) := by
  rw [radialProperTimeAntideriv_def, properDist_def]
  ring

theorem hasDerivAt_radialProperTimeAntideriv {r₀ ξ rᵢ vᵢ r : ℝ} (hr₀ : 0 < r₀) (hxi : ξ < 0)
    (hc : ∀ n : ℕ, 1 + 1 / ξ + n ≠ 0) (hri : r₀ < rᵢ) (hv : vᵢ ≠ 0) (hr : r₀ < r) :
    HasDerivAt (radialProperTimeAntideriv r₀ ξ rᵢ vᵢ)
      (1 / radialGeodesicVel r₀ ξ rᵢ vᵢ r) r := by
  have hfun : radialProperTimeAntideriv r₀ ξ rᵢ vᵢ = fun s ↦
      (Real.sqrt (radialMetricFactor r₀ ξ rᵢ) / vᵢ) *
        (properDist r₀ ξ s + properDistThroatConst r₀ ξ) :=
    funext (radialProperTimeAntideriv_eq_mul_properDist r₀ ξ rᵢ vᵢ)
  rw [hfun]
  have hd := ((hasDerivAt_properDist hr₀ hxi hc hr).add_const
    (properDistThroatConst r₀ ξ)).const_mul (Real.sqrt (radialMetricFactor r₀ ξ rᵢ) / vᵢ)
  refine hd.congr_deriv ?_
  have hfr := radialMetricFactor_pos hr₀ hxi hr
  have hfri := radialMetricFactor_pos hr₀ hxi hri
  rw [radialGeodesicVel_def, Real.sqrt_div hfr.le]
  field_simp [hv, (Real.sqrt_pos.mpr hfr).ne', (Real.sqrt_pos.mpr hfri).ne']

theorem hasDerivAt_radialProperTime {r₀ ξ rᵢ vᵢ r : ℝ} (hr₀ : 0 < r₀) (hxi : ξ < 0)
    (hc : ∀ n : ℕ, 1 + 1 / ξ + n ≠ 0) (hri : r₀ < rᵢ) (hv : vᵢ ≠ 0) (hr : r₀ < r) :
    HasDerivAt (radialProperTime r₀ ξ rᵢ vᵢ) (1 / radialGeodesicVel r₀ ξ rᵢ vᵢ r) r := by
  have hfun : radialProperTime r₀ ξ rᵢ vᵢ = fun s ↦
      radialProperTimeAntideriv r₀ ξ rᵢ vᵢ s - radialProperTimeAntideriv r₀ ξ rᵢ vᵢ rᵢ :=
    funext (radialProperTime_def r₀ ξ rᵢ vᵢ)
  rw [hfun]
  exact (hasDerivAt_radialProperTimeAntideriv hr₀ hxi hc hri hv hr).sub_const _

theorem radialProperTime_eq_integral {r₀ ξ rᵢ vᵢ r : ℝ} (hr₀ : 0 < r₀) (hxi : ξ < 0)
    (hc : ∀ n : ℕ, 1 + 1 / ξ + n ≠ 0) (hri : r₀ < rᵢ) (hv : vᵢ ≠ 0) (hr : r₀ ≤ r) :
    radialProperTime r₀ ξ rᵢ vᵢ r = ∫ s in rᵢ..r, 1 / radialGeodesicVel r₀ ξ rᵢ vᵢ s := by
  have hdiff : radialProperTime r₀ ξ rᵢ vᵢ r =
      (Real.sqrt (radialMetricFactor r₀ ξ rᵢ) / vᵢ) *
        (properDist r₀ ξ r - properDist r₀ ξ rᵢ) := by
    rw [radialProperTime_def, radialProperTimeAntideriv_eq_mul_properDist,
      radialProperTimeAntideriv_eq_mul_properDist]
    ring
  rw [hdiff, properDist_eq_integral hr₀ hxi hc hr,
    properDist_eq_integral hr₀ hxi hc hri.le,
    intervalIntegral.integral_interval_sub_left
      (intervalIntegrable_inv_sqrt_radialMetricFactor hr₀ hxi hr)
      (intervalIntegrable_inv_sqrt_radialMetricFactor hr₀ hxi hri.le),
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  have hs_ge : r₀ ≤ s := (le_min hri.le hr).trans hs.1
  have hfri := radialMetricFactor_pos hr₀ hxi hri
  rw [radialGeodesicVel_def, Real.sqrt_div (radialMetricFactor_nonneg hr₀ hxi.le hs_ge)]
  by_cases hs0 : s = r₀
  · simp [hs0, radialMetricFactor_throat hr₀]
  · have hfr := radialMetricFactor_pos hr₀ hxi (lt_of_le_of_ne hs_ge (Ne.symm hs0))
    field_simp [hv, (Real.sqrt_pos.mpr hfr).ne', (Real.sqrt_pos.mpr hfri).ne']

private lemma tendsto_radialMetricFactor_atTop {r₀ ξ : ℝ} (hr₀ : 0 < r₀) (hxi : ξ < 0) :
    Tendsto (radialMetricFactor r₀ ξ) atTop (𝓝 1) := by
  have hpow : Tendsto (fun r : ℝ ↦ (r / r₀) ^ ξ) atTop (𝓝 0) :=
    ((tendsto_rpow_neg_atTop (neg_pos.mpr hxi)).comp
      (tendsto_id.atTop_div_const hr₀)).congr fun r ↦ by simp [neg_neg]
  simpa only [sub_zero] using
    ((tendsto_const_nhds (x := (1 : ℝ))).sub hpow).congr fun r ↦
      (radialMetricFactor_def r₀ ξ r).symm

theorem tendsto_radialGeodesicVel_throat {r₀ : ℝ} (ξ rᵢ vᵢ : ℝ) (hr₀ : 0 < r₀)
    (hxi : ξ < 0) (hri : r₀ < rᵢ) :
    Tendsto (radialGeodesicVel r₀ ξ rᵢ vᵢ) (𝓝[>] r₀) (𝓝 0) := by
  have hfri := radialMetricFactor_pos hr₀ hxi hri
  have hpow : ContinuousAt (fun r : ℝ ↦ (r / r₀) ^ ξ) r₀ :=
    (continuousAt_id.div_const r₀).rpow_const (Or.inl (div_pos hr₀ hr₀).ne')
  have hf : Tendsto (radialMetricFactor r₀ ξ) (𝓝[>] r₀) (𝓝 0) := by
    have hc : ContinuousAt (radialMetricFactor r₀ ξ) r₀ := by
      rw [show radialMetricFactor r₀ ξ = fun r ↦ 1 - (r / r₀) ^ ξ from
        funext (radialMetricFactor_def r₀ ξ)]
      exact continuousAt_const.sub hpow
    simpa [radialMetricFactor_throat hr₀] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hlim0 : vᵢ * Real.sqrt (0 / radialMetricFactor r₀ ξ rᵢ) = 0 := by
    rw [(div_eq_iff hfri.ne').mpr (zero_mul _).symm, Real.sqrt_zero, mul_zero]
  have hlim : Tendsto (fun r ↦ vᵢ * Real.sqrt (radialMetricFactor r₀ ξ r /
      radialMetricFactor r₀ ξ rᵢ)) (𝓝[>] r₀) (𝓝 0) := by
    rw [← hlim0]
    exact ((hf.div_const (radialMetricFactor r₀ ξ rᵢ)).sqrt).const_mul vᵢ
  exact hlim.congr fun r ↦ (radialGeodesicVel_def r₀ ξ rᵢ vᵢ r).symm

theorem tendsto_radialGeodesicVel_atTop {r₀ ξ : ℝ} (rᵢ vᵢ : ℝ) (hr₀ : 0 < r₀) (hxi : ξ < 0)
    (hri : r₀ < rᵢ) (hv : 0 < vᵢ) :
    Tendsto (radialGeodesicVel r₀ ξ rᵢ vᵢ) atTop
      (𝓝 (vᵢ / Real.sqrt (radialMetricFactor r₀ ξ rᵢ))) := by
  have hfri := radialMetricFactor_pos hr₀ hxi hri
  have hf := tendsto_radialMetricFactor_atTop hr₀ hxi
  have hlim := ((hf.div_const (radialMetricFactor r₀ ξ rᵢ)).sqrt).const_mul vᵢ
  have hval : vᵢ * Real.sqrt (1 / radialMetricFactor r₀ ξ rᵢ) =
      vᵢ / Real.sqrt (radialMetricFactor r₀ ξ rᵢ) := by
    have h1 : 0 < Real.sqrt (radialMetricFactor r₀ ξ rᵢ) := Real.sqrt_pos.mpr hfri
    have h2 : 0 < vᵢ * Real.sqrt (1 / radialMetricFactor r₀ ξ rᵢ) :=
      mul_pos hv (Real.sqrt_pos.mpr (one_div_pos.mpr hfri))
    refine (sq_eq_sq₀ h2.le (div_pos hv h1).le).mp ?_
    rw [mul_pow, div_pow, Real.sq_sqrt (one_div_nonneg.mpr hfri.le), Real.sq_sqrt hfri.le,
      mul_one_div]
  rw [hval] at hlim
  exact hlim.congr fun r ↦ (radialGeodesicVel_def r₀ ξ rᵢ vᵢ r).symm

/-! ### 3. Non-Radial Timelike Geodesics & Radial Acceleration Repair -/

/-- Conserved squared energy `E² = 1 + L²/rᵢ² + vᵢ²/f(rᵢ)` for a non-radial timelike geodesic. -/
def nonRadialEnergySq (r₀ ξ rᵢ vᵢ L : ℝ) : ℝ :=
  1 + L ^ 2 / rᵢ ^ 2 + vᵢ ^ 2 / radialMetricFactor r₀ ξ rᵢ

theorem nonRadialEnergySq_def (r₀ ξ rᵢ vᵢ L : ℝ) :
    nonRadialEnergySq r₀ ξ rᵢ vᵢ L =
      1 + L ^ 2 / rᵢ ^ 2 + vᵢ ^ 2 / radialMetricFactor r₀ ξ rᵢ := by rfl

/-- Squared radial speed `r'²(r) = (L²(1/rᵢ² - 1/r²) + vᵢ²/f(rᵢ)) f(r)` along a non-radial
timelike geodesic. -/
def nonRadialSpeedSq (r₀ ξ rᵢ vᵢ L r : ℝ) : ℝ :=
  (L ^ 2 * (1 / rᵢ ^ 2 - 1 / r ^ 2) + vᵢ ^ 2 / radialMetricFactor r₀ ξ rᵢ) *
    radialMetricFactor r₀ ξ r

theorem nonRadialSpeedSq_def (r₀ ξ rᵢ vᵢ L r : ℝ) :
    nonRadialSpeedSq r₀ ξ rᵢ vᵢ L r =
      (L ^ 2 * (1 / rᵢ ^ 2 - 1 / r ^ 2) + vᵢ ^ 2 / radialMetricFactor r₀ ξ rᵢ) *
        radialMetricFactor r₀ ξ r := by rfl

/-- Turning-point radius `r_zero = (1/rᵢ² + vᵢ² / (L² f(rᵢ)))^(-1/2)` from initial data. -/
def reversalRadius (r₀ ξ rᵢ vᵢ L : ℝ) : ℝ :=
  (1 / rᵢ ^ 2 + vᵢ ^ 2 / (L ^ 2 * radialMetricFactor r₀ ξ rᵢ)) ^ (-(1 / 2 : ℝ))

theorem reversalRadius_def (r₀ ξ rᵢ vᵢ L : ℝ) :
    reversalRadius r₀ ξ rᵢ vᵢ L =
      (1 / rᵢ ^ 2 + vᵢ ^ 2 / (L ^ 2 * radialMetricFactor r₀ ξ rᵢ)) ^ (-(1 / 2 : ℝ)) := by rfl

/-- Turning-point radius `r_zero = L / √(E² - 1)` in terms of `(E, L)`. -/
def reversalRadiusOfEL (E L : ℝ) : ℝ :=
  L / Real.sqrt (E ^ 2 - 1)

theorem reversalRadiusOfEL_def (E L : ℝ) :
    reversalRadiusOfEL E L = L / Real.sqrt (E ^ 2 - 1) := by rfl

theorem nonRadialSpeedSq_eq_geodesic (r₀ ξ rᵢ vᵢ L r : ℝ) :
    nonRadialSpeedSq r₀ ξ rᵢ vᵢ L r =
      (nonRadialEnergySq r₀ ξ rᵢ vᵢ L - 1 - L ^ 2 / r ^ 2) * radialMetricFactor r₀ ξ r := by
  rw [nonRadialSpeedSq_def, nonRadialEnergySq_def]
  ring

theorem nonRadialSpeedSq_pos_outward {r₀ ξ rᵢ vᵢ L r : ℝ} (hr₀ : 0 < r₀) (hxi : ξ < 0)
    (hri : r₀ < rᵢ) (hv : 0 < vᵢ) (hr : rᵢ < r) :
    0 < nonRadialSpeedSq r₀ ξ rᵢ vᵢ L r := by
  have hsq : 1 / r ^ 2 < 1 / rᵢ ^ 2 :=
    one_div_lt_one_div_of_lt (sq_pos_of_pos (hr₀.trans hri)) (sq_lt_sq' (by linarith) hr)
  have h1 : 0 ≤ L ^ 2 * (1 / rᵢ ^ 2 - 1 / r ^ 2) := mul_nonneg (sq_nonneg L) (sub_nonneg.mpr hsq.le)
  have h2 : 0 < vᵢ ^ 2 / radialMetricFactor r₀ ξ rᵢ :=
    div_pos (sq_pos_of_pos hv) (radialMetricFactor_pos hr₀ hxi hri)
  rw [nonRadialSpeedSq_def]
  exact mul_pos (add_pos_of_nonneg_of_pos h1 h2) (radialMetricFactor_pos hr₀ hxi (hri.trans hr))

theorem tendsto_sqrt_nonRadialSpeedSq_atTop {r₀ ξ : ℝ} (rᵢ vᵢ L : ℝ) (hr₀ : 0 < r₀)
    (hxi : ξ < 0) (_hri : r₀ < rᵢ) :
    Tendsto (fun r ↦ Real.sqrt (nonRadialSpeedSq r₀ ξ rᵢ vᵢ L r)) atTop
      (𝓝 (Real.sqrt (L ^ 2 / rᵢ ^ 2 + vᵢ ^ 2 / radialMetricFactor r₀ ξ rᵢ))) := by
  have hf := tendsto_radialMetricFactor_atTop hr₀ hxi
  have hinv : Tendsto (fun r : ℝ ↦ 1 / r ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
  have hA : Tendsto (fun r : ℝ ↦ L ^ 2 * (1 / rᵢ ^ 2 - 1 / r ^ 2) +
      vᵢ ^ 2 / radialMetricFactor r₀ ξ rᵢ) atTop
      (𝓝 (L ^ 2 / rᵢ ^ 2 + vᵢ ^ 2 / radialMetricFactor r₀ ξ rᵢ)) := by
    rw [show L ^ 2 / rᵢ ^ 2 = L ^ 2 * (1 / rᵢ ^ 2 - 0) by ring]
    exact (((tendsto_const_nhds (x := 1 / rᵢ ^ 2)).sub hinv).const_mul (L ^ 2)).add_const
      (vᵢ ^ 2 / radialMetricFactor r₀ ξ rᵢ)
  simpa only [mul_one] using
    ((hA.mul hf).sqrt).congr fun r ↦ congrArg Real.sqrt (nonRadialSpeedSq_def r₀ ξ rᵢ vᵢ L r).symm

theorem nonRadialSpeedSq_throat {r₀ : ℝ} (ξ rᵢ vᵢ L : ℝ) (hr₀ : 0 < r₀)
    (_hxi : ξ < 0) (_hri : r₀ < rᵢ) :
    nonRadialSpeedSq r₀ ξ rᵢ vᵢ L r₀ = 0 := by
  simp [nonRadialSpeedSq_def, radialMetricFactor_throat hr₀]

theorem reversalRadius_pos {r₀ ξ rᵢ : ℝ} (vᵢ L : ℝ) (hr₀ : 0 < r₀) (hxi : ξ < 0)
    (hri : r₀ < rᵢ) (hL : L ≠ 0) :
    0 < reversalRadius r₀ ξ rᵢ vᵢ L := by
  have hfri := radialMetricFactor_pos hr₀ hxi hri
  have hden : 0 < L ^ 2 * radialMetricFactor r₀ ξ rᵢ := mul_pos (sq_pos_iff.mpr hL) hfri
  have hsum : 0 < 1 / rᵢ ^ 2 + vᵢ ^ 2 / (L ^ 2 * radialMetricFactor r₀ ξ rᵢ) :=
    add_pos_of_pos_of_nonneg (one_div_pos.mpr (sq_pos_of_pos (hr₀.trans hri)))
      (div_nonneg (sq_nonneg _) hden.le)
  exact Real.rpow_pos_of_pos hsum _

theorem inv_sq_reversalRadius {r₀ ξ rᵢ : ℝ} (vᵢ L : ℝ) (hr₀ : 0 < r₀) (hxi : ξ < 0)
    (hri : r₀ < rᵢ) (hL : L ≠ 0) :
    1 / reversalRadius r₀ ξ rᵢ vᵢ L ^ 2 =
      1 / rᵢ ^ 2 + vᵢ ^ 2 / (L ^ 2 * radialMetricFactor r₀ ξ rᵢ) := by
  have hfri := radialMetricFactor_pos hr₀ hxi hri
  have hden : 0 < L ^ 2 * radialMetricFactor r₀ ξ rᵢ := mul_pos (sq_pos_iff.mpr hL) hfri
  set A : ℝ := 1 / rᵢ ^ 2 + vᵢ ^ 2 / (L ^ 2 * radialMetricFactor r₀ ξ rᵢ)
  have hA : 0 < A := add_pos_of_pos_of_nonneg (one_div_pos.mpr (sq_pos_of_pos (hr₀.trans hri)))
    (div_nonneg (sq_nonneg _) hden.le)
  rw [reversalRadius_def, one_div, ← Real.rpow_neg_one, ← Real.rpow_natCast _ 2,
    ← Real.rpow_mul hA.le, ← Real.rpow_mul hA.le]
  norm_num

theorem nonRadialSpeedSq_reversalRadius {r₀ ξ rᵢ vᵢ L : ℝ} (hr₀ : 0 < r₀) (hxi : ξ < 0)
    (hri : r₀ < rᵢ) (hL : L ≠ 0) :
    nonRadialSpeedSq r₀ ξ rᵢ vᵢ L (reversalRadius r₀ ξ rᵢ vᵢ L) = 0 := by
  have hfri := radialMetricFactor_pos hr₀ hxi hri
  rw [nonRadialSpeedSq_def, inv_sq_reversalRadius vᵢ L hr₀ hxi hri hL]
  have hzero : L ^ 2 * (1 / rᵢ ^ 2 - (1 / rᵢ ^ 2 + vᵢ ^ 2 / (L ^ 2 * radialMetricFactor r₀ ξ rᵢ))) +
      vᵢ ^ 2 / radialMetricFactor r₀ ξ rᵢ = 0 := by
    field_simp [hL, hfri.ne']
    ring
  rw [hzero, zero_mul]

theorem reversalRadius_eq_reversalRadiusOfEL {r₀ ξ rᵢ vᵢ L : ℝ} (hr₀ : 0 < r₀) (hxi : ξ < 0)
    (hri : r₀ < rᵢ) (hL : 0 < L) :
    reversalRadius r₀ ξ rᵢ vᵢ L =
      reversalRadiusOfEL (Real.sqrt (nonRadialEnergySq r₀ ξ rᵢ vᵢ L)) L := by
  have hrᵢ_pos := hr₀.trans hri
  have hfri := radialMetricFactor_pos hr₀ hxi hri
  have hE1 : 0 < nonRadialEnergySq r₀ ξ rᵢ vᵢ L - 1 := by
    rw [nonRadialEnergySq_def]
    have : 0 < L ^ 2 / rᵢ ^ 2 := div_pos (sq_pos_of_pos hL) (sq_pos_of_pos hrᵢ_pos)
    have : 0 ≤ vᵢ ^ 2 / radialMetricFactor r₀ ξ rᵢ := div_nonneg (sq_nonneg _) hfri.le
    linarith
  have hE_nonneg : 0 ≤ nonRadialEnergySq r₀ ξ rᵢ vᵢ L := by linarith
  have hr1 := reversalRadius_pos vᵢ L hr₀ hxi hri hL.ne'
  have hr2 : 0 < reversalRadiusOfEL (Real.sqrt (nonRadialEnergySq r₀ ξ rᵢ vᵢ L)) L := by
    rw [reversalRadiusOfEL_def, Real.sq_sqrt hE_nonneg]
    exact div_pos hL (Real.sqrt_pos.mpr hE1)
  refine (sq_eq_sq₀ hr1.le hr2.le).mp ?_
  have hinv2 : 1 / reversalRadiusOfEL (Real.sqrt (nonRadialEnergySq r₀ ξ rᵢ vᵢ L)) L ^ 2 =
      1 / rᵢ ^ 2 + vᵢ ^ 2 / (L ^ 2 * radialMetricFactor r₀ ξ rᵢ) := by
    rw [reversalRadiusOfEL_def, Real.sq_sqrt hE_nonneg, div_pow, Real.sq_sqrt hE1.le,
      nonRadialEnergySq_def]
    field_simp [hL.ne', hfri.ne', hrᵢ_pos.ne']
    ring
  have heq := (inv_sq_reversalRadius vᵢ L hr₀ hxi hri hL.ne').trans hinv2.symm
  rw [one_div, one_div] at heq
  exact inv_inj.mp heq

/-- Paper's claimed radial acceleration `r''` (erroneous `+ vᵢ² / f(rᵢ)` sign). -/
def claimedRadialAccel (r₀ ξ rᵢ vᵢ L r : ℝ) : ℝ :=
  (ξ / (2 * r)) * (r / r₀) ^ ξ *
      (L ^ 2 * (1 / r ^ 2 - 1 / rᵢ ^ 2) + vᵢ ^ 2 / radialMetricFactor r₀ ξ rᵢ) +
    (L ^ 2 / r ^ 3) * radialMetricFactor r₀ ξ r

/-- Sharp repaired radial acceleration `r''` obtained by differentiating `r'²` (`- vᵢ² / f(rᵢ)`). -/
def radialAccel (r₀ ξ rᵢ vᵢ L r : ℝ) : ℝ :=
  (ξ / (2 * r)) * (r / r₀) ^ ξ *
      (L ^ 2 * (1 / r ^ 2 - 1 / rᵢ ^ 2) - vᵢ ^ 2 / radialMetricFactor r₀ ξ rᵢ) +
    (L ^ 2 / r ^ 3) * radialMetricFactor r₀ ξ r

theorem claimedRadialAccel_def (r₀ ξ rᵢ vᵢ L r : ℝ) :
    claimedRadialAccel r₀ ξ rᵢ vᵢ L r =
      (ξ / (2 * r)) * (r / r₀) ^ ξ *
          (L ^ 2 * (1 / r ^ 2 - 1 / rᵢ ^ 2) + vᵢ ^ 2 / radialMetricFactor r₀ ξ rᵢ) +
        (L ^ 2 / r ^ 3) * radialMetricFactor r₀ ξ r := by rfl

theorem radialAccel_def (r₀ ξ rᵢ vᵢ L r : ℝ) :
    radialAccel r₀ ξ rᵢ vᵢ L r =
      (ξ / (2 * r)) * (r / r₀) ^ ξ *
          (L ^ 2 * (1 / r ^ 2 - 1 / rᵢ ^ 2) - vᵢ ^ 2 / radialMetricFactor r₀ ξ rᵢ) +
        (L ^ 2 / r ^ 3) * radialMetricFactor r₀ ξ r := by rfl

theorem hasDerivAt_nonRadialSpeedSq {r₀ ξ rᵢ vᵢ L r : ℝ} (hr₀ : 0 < r₀) (hr : 0 < r) :
    HasDerivAt (nonRadialSpeedSq r₀ ξ rᵢ vᵢ L) (2 * radialAccel r₀ ξ rᵢ vᵢ L r) r := by
  have hfun : nonRadialSpeedSq r₀ ξ rᵢ vᵢ L = fun s ↦
      (L ^ 2 * (1 / rᵢ ^ 2 - 1 / s ^ 2) + vᵢ ^ 2 / radialMetricFactor r₀ ξ rᵢ) *
        radialMetricFactor r₀ ξ s := funext (nonRadialSpeedSq_def r₀ ξ rᵢ vᵢ L)
  rw [hfun]
  have hsq : HasDerivAt (fun s : ℝ ↦ 1 / s ^ 2) (-(2 * r / (r ^ 2) ^ 2)) r :=
    ((hasDerivAt_const r (1 : ℝ)).div (hasDerivAt_pow 2 r)
      (pow_ne_zero 2 hr.ne')).congr_deriv (by simp; ring)
  have hA : HasDerivAt (fun s : ℝ ↦
      L ^ 2 * (1 / rᵢ ^ 2 - 1 / s ^ 2) + vᵢ ^ 2 / radialMetricFactor r₀ ξ rᵢ)
      (L ^ 2 * (0 - -(2 * r / (r ^ 2) ^ 2))) r :=
    (((hasDerivAt_const r (1 / rᵢ ^ 2)).sub hsq).const_mul (L ^ 2)).add_const _
  refine (hA.mul (hasDerivAt_radialMetricFactor hr₀ hr)).congr_deriv ?_
  rw [radialAccel_def]
  field_simp [hr.ne']
  ring

theorem erratum4_claimedRadialAccel_ne {r₀ ξ rᵢ vᵢ L r : ℝ} (hr₀ : 0 < r₀) (hxi : ξ ≠ 0)
    (hri : radialMetricFactor r₀ ξ rᵢ ≠ 0) (hv : vᵢ ≠ 0) (hr : 0 < r) :
    claimedRadialAccel r₀ ξ rᵢ vᵢ L r ≠ radialAccel r₀ ξ rᵢ vᵢ L r := by
  intro heq
  have hdiff : claimedRadialAccel r₀ ξ rᵢ vᵢ L r - radialAccel r₀ ξ rᵢ vᵢ L r =
      (ξ / r) * (r / r₀) ^ ξ * (vᵢ ^ 2 / radialMetricFactor r₀ ξ rᵢ) := by
    rw [claimedRadialAccel_def, radialAccel_def]
    ring
  rw [heq, sub_self] at hdiff
  have hrpow : (r / r₀) ^ ξ ≠ 0 := (Real.rpow_pos_of_pos (div_pos hr hr₀) ξ).ne'
  exact mul_ne_zero (mul_ne_zero (div_ne_zero hxi hr.ne') hrpow)
    (div_ne_zero (pow_ne_zero 2 hv) hri) hdiff.symm

theorem erratum4_counterexample :
    claimedRadialAccel 1 (-2) 2 1 1 2 < 0 ∧
      0 < radialAccel 1 (-2) 2 1 1 2 ∧
      claimedRadialAccel 1 (-2) 2 1 1 2 ≠ radialAccel 1 (-2) 2 1 1 2 := by
  have hf : radialMetricFactor 1 (-2) 2 = 3 / 4 := by rw [radialMetricFactor_neg_two]; norm_num
  have hp : ((2 : ℝ) / 1) ^ (-2 : ℝ) = 1 / 4 := by
    rw [div_one, show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]; norm_num
  have hc : claimedRadialAccel 1 (-2) 2 1 1 2 = -7 / 96 := by
    rw [claimedRadialAccel_def, hf, hp]; norm_num
  have hr : radialAccel 1 (-2) 2 1 1 2 = 25 / 96 := by
    rw [radialAccel_def, hf, hp]; norm_num
  rw [hc, hr]
  norm_num

theorem radialAccel_pos_at_reversalRadius {r₀ ξ rᵢ vᵢ L : ℝ} (hr₀ : 0 < r₀) (hxi : ξ < 0)
    (hri : r₀ < rᵢ) (hL : L ≠ 0) (hgt : r₀ < reversalRadius r₀ ξ rᵢ vᵢ L) :
    0 < radialAccel r₀ ξ rᵢ vᵢ L (reversalRadius r₀ ξ rᵢ vᵢ L) := by
  have hr_pos := hr₀.trans hgt
  have hfri := radialMetricFactor_pos hr₀ hxi hri
  have hfr := radialMetricFactor_pos hr₀ hxi hgt
  have hcancel : L ^ 2 * (1 / reversalRadius r₀ ξ rᵢ vᵢ L ^ 2 - 1 / rᵢ ^ 2) -
      vᵢ ^ 2 / radialMetricFactor r₀ ξ rᵢ = 0 := by
    rw [inv_sq_reversalRadius vᵢ L hr₀ hxi hri hL]
    field_simp [hL, hfri.ne']
    ring
  rw [radialAccel_def, hcancel, mul_zero, zero_add]
  exact mul_pos (div_pos (sq_pos_iff.mpr hL) (pow_pos hr_pos 3)) hfr

theorem erratum4_reversalRadius_counterexample :
    let rZ := reversalRadius 1 (-2) 2 1 2
    1 < rZ ∧ 0 < radialAccel 1 (-2) 2 1 2 rZ ∧ claimedRadialAccel 1 (-2) 2 1 2 rZ < 0 := by
  intro rZ
  have hrZ_pos : 0 < rZ :=
    reversalRadius_pos 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hf2 : radialMetricFactor 1 (-2) 2 = 3 / 4 := by rw [radialMetricFactor_neg_two]; norm_num
  have hinv : 1 / rZ ^ 2 = 7 / 12 := by
    rw [show rZ = reversalRadius 1 (-2) 2 1 2 from rfl,
      inv_sq_reversalRadius 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num), hf2]
    norm_num
  have hrZ_sq : rZ ^ 2 = 12 / 7 := by
    rw [one_div] at hinv
    rw [← inv_inv (rZ ^ 2), hinv]
    norm_num
  have hrZ_gt : 1 < rZ := by nlinarith
  have hrad_pos : 0 < radialAccel 1 (-2) 2 1 2 rZ :=
    radialAccel_pos_at_reversalRadius (by norm_num) (by norm_num) (by norm_num) (by norm_num) hrZ_gt
  have hfZ : radialMetricFactor 1 (-2) rZ = 5 / 12 := by
    rw [radialMetricFactor_neg_two, one_div_pow, hinv]; norm_num
  have hpZ : (rZ / 1) ^ (-2 : ℝ) = 1 / rZ ^ 2 := by
    rw [div_one, show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg,
      one_div]; norm_cast
  have hclaim : claimedRadialAccel 1 (-2) 2 1 2 rZ = -(1 / rZ ^ 3) := by
    rw [claimedRadialAccel_def, hf2, hfZ, hpZ, hinv]
    field_simp [hrZ_pos.ne']
    rw [hrZ_sq]
    norm_num
  refine ⟨hrZ_gt, hrad_pos, ?_⟩
  rw [hclaim]
  exact neg_lt_zero.mpr (one_div_pos.mpr (pow_pos hrZ_pos 3))

theorem no_circular_orbits {r₀ ξ rᵢ vᵢ L : ℝ} (hr₀ : 0 < r₀) (hxi : ξ < 0) (hL : L ≠ 0)
    {r : ℝ} (hr : r₀ < r) :
    ¬ (nonRadialSpeedSq r₀ ξ rᵢ vᵢ L r = 0 ∧ radialAccel r₀ ξ rᵢ vᵢ L r = 0) := by
  rintro ⟨hs, ha⟩
  have hfr := radialMetricFactor_pos hr₀ hxi hr
  have hbr : L ^ 2 * (1 / rᵢ ^ 2 - 1 / r ^ 2) + vᵢ ^ 2 / radialMetricFactor r₀ ξ rᵢ = 0 := by
    rw [nonRadialSpeedSq_def] at hs
    exact (mul_eq_zero.mp hs).resolve_right hfr.ne'
  have hcancel : L ^ 2 * (1 / r ^ 2 - 1 / rᵢ ^ 2) - vᵢ ^ 2 / radialMetricFactor r₀ ξ rᵢ = 0 := by
    linarith
  rw [radialAccel_def, hcancel, mul_zero, zero_add] at ha
  have hpos : 0 < (L ^ 2 / r ^ 3) * radialMetricFactor r₀ ξ r :=
    mul_pos (div_pos (sq_pos_iff.mpr hL) (pow_pos (hr₀.trans hr) 3)) hfr
  exact hpos.ne' ha

/-! ### 4. Traversability, Turning-Point Proper Distance, and Figure AllOrbits Regimes -/

/-- Squared effective potential `V(l)² = 1 + L² / r²`. -/
def effectivePotentialSq (L r : ℝ) : ℝ :=
  1 + L ^ 2 / r ^ 2

theorem effectivePotentialSq_def (L r : ℝ) :
    effectivePotentialSq L r = 1 + L ^ 2 / r ^ 2 := by rfl

theorem traversable_iff_reversalRadiusOfEL_le {r₀ E L : ℝ} (hr₀ : 0 < r₀) (hL : 0 < L)
    (hE : 1 < E) :
    r₀ ≤ reversalRadiusOfEL E L ↔ E ^ 2 ≤ effectivePotentialSq L r₀ := by
  have hE1 : 0 < E ^ 2 - 1 := by nlinarith
  have hsq : 0 < Real.sqrt (E ^ 2 - 1) := Real.sqrt_pos.mpr hE1
  rw [reversalRadiusOfEL_def, effectivePotentialSq_def, le_div_iff₀ hsq]
  constructor <;> intro h
  · have h2 : (r₀ * Real.sqrt (E ^ 2 - 1)) ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ (mul_pos hr₀ hsq).le h 2
    rw [mul_pow, Real.sq_sqrt hE1.le] at h2
    rw [← sub_le_iff_le_add', le_div_iff₀ (sq_pos_of_pos hr₀)]
    linarith
  · have h2 : (r₀ * Real.sqrt (E ^ 2 - 1)) ^ 2 ≤ L ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hE1.le]
      have h3 := (le_div_iff₀ (sq_pos_of_pos hr₀)).mp (sub_le_iff_le_add'.mpr h)
      linarith
    exact (abs_le_of_sq_le_sq' h2 hL.le).2

theorem traversable_iff_reversalRadiusOfEL_lt {r₀ E L : ℝ} (hr₀ : 0 < r₀) (hL : 0 < L)
    (hE : 1 < E) :
    reversalRadiusOfEL E L < r₀ ↔ effectivePotentialSq L r₀ < E ^ 2 := by
  rw [← not_le, ← not_le, traversable_iff_reversalRadiusOfEL_le hr₀ hL hE]

/-- Paper's claimed turning-point proper distance `l_zero` (omitting `-properDistThroatConst`). -/
def claimedLZero (r₀ ξ E L : ℝ) : ℝ :=
  (L / Real.sqrt (E ^ 2 - 1)) *
    ordinaryHypergeometric (1 / 2) (1 / ξ) (1 + 1 / ξ) ((L / (r₀ * Real.sqrt (E ^ 2 - 1))) ^ ξ)

theorem claimedLZero_def (r₀ ξ E L : ℝ) :
    claimedLZero r₀ ξ E L =
      (L / Real.sqrt (E ^ 2 - 1)) *
        ordinaryHypergeometric (1 / 2) (1 / ξ) (1 + 1 / ξ)
          ((L / (r₀ * Real.sqrt (E ^ 2 - 1))) ^ ξ) := by rfl

theorem properDist_reversalRadiusOfEL (r₀ ξ E L : ℝ) (_hE : 1 < E) (_hL : 0 < L) :
    properDist r₀ ξ (reversalRadiusOfEL E L) =
      claimedLZero r₀ ξ E L - properDistThroatConst r₀ ξ := by
  rw [properDist_def, reversalRadiusOfEL_def, claimedLZero_def, div_div, mul_comm (Real.sqrt _)]

theorem erratum5_claimedLZero_ne_properDist {r₀ ξ E L : ℝ} (hr₀ : 0 < r₀) (_hξ : ξ < 0)
    (hE : 1 < E) (hL : 0 < L)
    (hc1 : ∀ n : ℕ, 1 + 1 / ξ + n ≠ 0) (hc2 : ∀ n : ℕ, 1 / 2 + 1 / ξ + n ≠ 0) :
    claimedLZero r₀ ξ E L ≠ properDist r₀ ξ (reversalRadiusOfEL E L) ∧
      -claimedLZero r₀ ξ E L ≠ -properDist r₀ ξ (reversalRadiusOfEL E L) := by
  have hg1 : Real.Gamma (1 + 1 / ξ) ≠ 0 := Real.Gamma_ne_zero fun m hm ↦ hc1 m (by linarith)
  have hg2 : Real.Gamma (1 / 2 + 1 / ξ) ≠ 0 := Real.Gamma_ne_zero fun m hm ↦ hc2 m (by linarith)
  have hconst : properDistThroatConst r₀ ξ ≠ 0 := by
    rw [properDistThroatConst_def]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero hr₀.ne' (Real.sqrt_pos.mpr Real.pi_pos).ne') hg1)
      hg2
  have hne : claimedLZero r₀ ξ E L ≠ properDist r₀ ξ (reversalRadiusOfEL E L) := by
    intro h
    rw [properDist_reversalRadiusOfEL r₀ ξ E L hE hL] at h
    exact hconst (by linarith)
  exact ⟨hne, fun h ↦ hne (neg_inj.mp h)⟩

theorem erratum5_threshold_counterexample :
    reversalRadiusOfEL 2 (2 * Real.sqrt 3) = 2 ∧
      properDist 2 (-3) (reversalRadiusOfEL 2 (2 * Real.sqrt 3)) = 0 ∧
      0 < claimedLZero 2 (-3) 2 (2 * Real.sqrt 3) := by
  have hrad : reversalRadiusOfEL 2 (2 * Real.sqrt 3) = 2 := by
    rw [reversalRadiusOfEL_def, show (2 : ℝ) ^ 2 - 1 = 3 by norm_num, mul_div_cancel_right₀ _
      (Real.sqrt_pos.mpr (by norm_num)).ne']
  have hc1 : ∀ n : ℕ, 1 + 1 / (-3 : ℝ) + n ≠ 0 := fun n ↦ by positivity
  have hp : properDist 2 (-3) (reversalRadiusOfEL 2 (2 * Real.sqrt 3)) = 0 := by
    rw [hrad, properDist_throat (by norm_num) (by norm_num : (-3 : ℝ) < 0) hc1]
  have hpos : 0 < properDistThroatConst 2 (-3) := by
    rw [properDistThroatConst_def]
    exact div_pos (mul_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr Real.pi_pos))
      (Real.Gamma_pos_of_pos (by norm_num))) (Real.Gamma_pos_of_pos (by norm_num))
  have hcl : claimedLZero 2 (-3) 2 (2 * Real.sqrt 3) = properDistThroatConst 2 (-3) := by
    have h := properDist_reversalRadiusOfEL 2 (-3) 2 (2 * Real.sqrt 3) (by norm_num) (by positivity)
    linarith [hp]
  exact ⟨hrad, hp, hcl ▸ hpos⟩

/-- Verification of Fig. `AllOrbits` (`main.tex:324-333`, `r₀ = 1, L = 6`), where
`V(0)² = 37`: `E = 6` (`E² = 36 < 37`, `1 < r_zero`) is reflected before reaching the throat
while `E = 8` (`E² = 64 > 37`, `r_zero < 1`) crosses the throat. -/
theorem allOrbits_energy_regimes :
    6 ^ 2 < effectivePotentialSq 6 1 ∧ 1 < reversalRadiusOfEL 6 6 ∧
      effectivePotentialSq 6 1 < 8 ^ 2 ∧ reversalRadiusOfEL 8 6 < 1 := by
  have hV : effectivePotentialSq 6 1 = 37 := by rw [effectivePotentialSq_def]; norm_num
  have h6 : 1 < reversalRadiusOfEL 6 6 :=
    (traversable_iff_reversalRadiusOfEL_le (by norm_num) (by norm_num) (by norm_num)).2
      (by rw [hV]; norm_num) |> lt_of_le_of_ne <| by
      intro heq
      have hs : reversalRadiusOfEL 6 6 ^ 2 = 36 / 35 := by
        rw [reversalRadiusOfEL_def, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
      rw [← heq] at hs; norm_num at hs
  have h8 : reversalRadiusOfEL 8 6 < 1 :=
    (traversable_iff_reversalRadiusOfEL_lt (by norm_num) (by norm_num) (by norm_num)).2
      (by rw [hV]; norm_num)
  exact ⟨by rw [hV]; norm_num, h6, by rw [hV]; norm_num, h8⟩

/-! ### 5. `u = 1/r` Orbit Equation & Angular Integral `φ(r)` -/

/-- Radial denominator `ℱ(r) = r² √((1 - (r/r₀)^ξ)(1/r_zero² - 1/r²))` in the orbit integral. -/
def orbitDenominator (r₀ rZero ξ r : ℝ) : ℝ :=
  r ^ 2 * Real.sqrt (radialMetricFactor r₀ ξ r * (1 / rZero ^ 2 - 1 / r ^ 2))

theorem orbitDenominator_def (r₀ rZero ξ r : ℝ) :
    orbitDenominator r₀ rZero ξ r =
      r ^ 2 * Real.sqrt (radialMetricFactor r₀ ξ r * (1 / rZero ^ 2 - 1 / r ^ 2)) := by rfl

theorem orbitDenominator_pos {r₀ rZero ξ r : ℝ} (hr₀ : 0 < r₀) (hxi : ξ < 0)
    (hrZero : 0 < rZero) (hgt_throat : r₀ < r) (hgt_zero : rZero < r) :
    0 < orbitDenominator r₀ rZero ξ r := by
  have hr_pos := hr₀.trans hgt_throat
  have hf := radialMetricFactor_pos hr₀ hxi hgt_throat
  have hu : 0 < 1 / rZero ^ 2 - 1 / r ^ 2 :=
    sub_pos.mpr (one_div_lt_one_div_of_lt (sq_pos_of_pos hrZero) (sq_lt_sq' (by linarith) hgt_zero))
  exact mul_pos (sq_pos_of_pos hr_pos) (Real.sqrt_pos.mpr (mul_pos hf hu))

private lemma continuousOn_orbitDenominator_of_subset {r₀ rZero ξ : ℝ} (hr₀ : 0 < r₀)
    {s : Set ℝ} (hs : ∀ y ∈ s, r₀ < y ∧ rZero < y) :
    ContinuousOn (orbitDenominator r₀ rZero ξ) s := by
  have hfun : orbitDenominator r₀ rZero ξ = fun y ↦
      y ^ 2 * Real.sqrt ((1 - (y / r₀) ^ ξ) * (1 / rZero ^ 2 - 1 / y ^ 2)) :=
    funext fun y ↦ by rw [orbitDenominator_def, radialMetricFactor_def]
  rw [hfun]
  have hf : ContinuousOn (fun y : ℝ ↦ 1 - (y / r₀) ^ ξ) s :=
    continuousOn_const.sub ((continuousOn_id.div_const r₀).rpow_const fun y hy ↦
      Or.inl (div_pos (hr₀.trans (hs y hy).1) hr₀).ne')
  have hu : ContinuousOn (fun y : ℝ ↦ 1 / rZero ^ 2 - 1 / y ^ 2) s :=
    continuousOn_const.sub (continuousOn_const.div (continuousOn_id.pow 2) fun y hy ↦
      pow_ne_zero 2 (hr₀.trans (hs y hy).1).ne')
  exact (continuousOn_id.pow 2).mul (hf.mul hu).sqrt

theorem continuousOn_orbitDenominator {r₀ rZero ξ : ℝ} (hr₀ : 0 < r₀)
    (_hxi : ξ < 0) (_hrZero : 0 < rZero) :
    ContinuousOn (orbitDenominator r₀ rZero ξ) (Set.Ioi (max r₀ rZero)) :=
  continuousOn_orbitDenominator_of_subset hr₀ fun _ hy ↦ max_lt_iff.mp hy

theorem continuousOn_inv_orbitDenominator {r₀ rZero ξ : ℝ} (hr₀ : 0 < r₀) (hxi : ξ < 0)
    (hrZero : 0 < rZero) :
    ContinuousOn (fun y ↦ 1 / orbitDenominator r₀ rZero ξ y) (Set.Ioi (max r₀ rZero)) :=
  continuousOn_const.div (continuousOn_orbitDenominator hr₀ hxi hrZero) fun _ hy ↦
    let ⟨h1, h2⟩ := max_lt_iff.mp hy
    (orbitDenominator_pos hr₀ hxi hrZero h1 h2).ne'

/-- Algebraic/ODE derivation of `(du/dφ)² = (1 - (u₀/u)^ξ)(u_zero² - u²)` with `u = 1/r`. -/
theorem u_phi_ode {r₀ ξ E L r r' φ' : ℝ} (hr₀ : 0 < r₀) (hr : 0 < r) (hL : L ≠ 0)
    (hE : 1 ≤ E ^ 2) (hr_eq : r' ^ 2 = (E ^ 2 - 1 - L ^ 2 / r ^ 2) * radialMetricFactor r₀ ξ r)
    (hphi_eq : r ^ 2 * φ' = L) :
    let u := 1 / r
    let u₀ := 1 / r₀
    let uZero := Real.sqrt ((E ^ 2 - 1) / L ^ 2)
    let u' := -r' / r ^ 2
    (u' / φ') ^ 2 = (1 - (u₀ / u) ^ ξ) * (uZero ^ 2 - u ^ 2) := by
  dsimp only
  have hphi' : φ' = L / r ^ 2 := (eq_div_iff (pow_ne_zero 2 hr.ne')).mpr (by linarith)
  have hudiv : (-r' / r ^ 2) / φ' = -r' / L := by
    rw [hphi']
    field_simp [hr.ne', hL]
  have hu₀ : (1 / r₀) / (1 / r) = r / r₀ := by field_simp [hr₀.ne', hr.ne']
  have huZ : Real.sqrt ((E ^ 2 - 1) / L ^ 2) ^ 2 = (E ^ 2 - 1) / L ^ 2 :=
    Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hE) (sq_nonneg L))
  rw [hudiv, hu₀, huZ, ← radialMetricFactor_def r₀ ξ r, div_pow, neg_sq, hr_eq]
  field_simp [hL, hr.ne']

/-- Equatorial timelike geodesics satisfy the `(du/dφ)²` orbit equation in `u = 1/r`. -/
theorem u_phi_ode_of_equatorial_geodesic
    {U : Opens E₄} {r₀ ξ : ℝ} (hr₀ : 0 < r₀)
    (hU : ∀ x ∈ U, 0 < x 1 ∧ x 2 ∈ Set.Ioo 0 Real.pi ∧ 0 < radialMetricFactor r₀ ξ (x 1))
    (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ (radialMetricFactor r₀ ξ) (x 1))
    {γ : ℝ → U} {s : Set ℝ}
    (hγ : (staticSphericalMetric U (radialMetricFactor r₀ ξ) hU hf).IsPseudoGeodesicCurveOn γ s)
    {E L : ℝ} (hE : 1 ≤ E ^ 2) (hL : L ≠ 0)
    (hcons : ∀ τ ∈ s,
      staticSphericalMetric U (radialMetricFactor r₀ ξ) hU hf (γ τ)
          (curveVelocityWithin 𝓘(ℝ, E₄) γ s τ) (curveVelocityWithin 𝓘(ℝ, E₄) γ s τ) = 1 ∧
        derivWithin (fun u ↦ (γ u).1 0) s τ = E ∧
        (γ τ).1 1 ^ 2 * derivWithin (fun u ↦ (γ u).1 3) s τ = L ∧
        derivWithin (fun u ↦ (γ u).1 1) s τ ^ 2 =
          (E ^ 2 - 1 - L ^ 2 / (γ τ).1 1 ^ 2) * radialMetricFactor r₀ ξ ((γ τ).1 1))
    {τ : ℝ} (hτ : τ ∈ s) :
    let u : ℝ → ℝ := fun q ↦ 1 / (γ q).1 1
    let u₀ : ℝ := 1 / r₀
    let uZero : ℝ := Real.sqrt ((E ^ 2 - 1) / L ^ 2)
    (derivWithin u s τ / derivWithin (fun q ↦ (γ q).1 3) s τ) ^ 2 =
      (1 - (u₀ / u τ) ^ ξ) * (uZero ^ 2 - u τ ^ 2) := by
  obtain ⟨_, _, hphi_eq, hr_eq⟩ := hcons τ hτ
  have hr_pos := (hU (γ τ).1 (γ τ).2).1
  have hr_der : HasDerivWithinAt (fun q ↦ (γ q).1 1)
      (derivWithin (fun q ↦ (γ q).1 1) s τ) s τ := by
    let p : E₄ →L[ℝ] ℝ := EuclideanSpace.proj 1
    have hdiff : MDifferentiableAt 𝓘(ℝ, E₄) 𝓘(ℝ, ℝ) (fun y : U ↦ p y.1) (γ τ) :=
      (contMDiff_openChartScalar (n := ∞) fun _ _ ↦ p.contDiff.contDiffAt).mdifferentiable
        (by simp) (γ τ)
    have hd := TauCeti.Manifold.hasDerivWithinAt_comp_curve hdiff
      (TauCeti.Manifold.hasMFDerivWithinAt_curveVelocityWithin (hγ.mdifferentiableOn τ hτ))
    rw [mvfderiv_openChartScalar p.differentiableAt, p.fderiv] at hd
    rw [derivWithin_openChart_coord hγ.uniqueDiffOn hτ hγ.mdifferentiableOn 1]
    exact hd
  have hu_der : HasDerivWithinAt (fun q ↦ 1 / (γ q).1 1)
      (-(derivWithin (fun q ↦ (γ q).1 1) s τ) / (γ τ).1 1 ^ 2) s τ :=
    ((hasDerivWithinAt_const τ s (1 : ℝ)).div hr_der hr_pos.ne').congr_deriv (by ring)
  dsimp only
  rw [hu_der.derivWithin (hγ.uniqueDiffOn τ hτ)]
  exact u_phi_ode hr₀ hr_pos hL hE hr_eq hphi_eq

/-- End-to-end derivation of conserved `(E, L)` and the `(du/dφ)²` orbit equation for a timelike
equatorial pseudo-Riemannian geodesic on `staticSphericalMetric`. -/
theorem exists_u_phi_ode_of_timelike_equatorial_geodesic
    {U : Opens E₄} {r₀ ξ : ℝ} (hr₀ : 0 < r₀)
    (hU : ∀ x ∈ U, 0 < x 1 ∧ x 2 ∈ Set.Ioo 0 Real.pi ∧ 0 < radialMetricFactor r₀ ξ (x 1))
    (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ (radialMetricFactor r₀ ξ) (x 1))
    {γ : ℝ → U} {s : Set ℝ}
    (hγ : (staticSphericalMetric U (radialMetricFactor r₀ ξ) hU hf).IsPseudoGeodesicCurveOn γ s)
    (hconn : IsPreconnected s) (heq : ∀ τ ∈ s, (γ τ).1 2 = Real.pi / 2)
    (htime : ∃ τ₀ ∈ s, staticSphericalMetric U (radialMetricFactor r₀ ξ) hU hf (γ τ₀)
      (curveVelocityWithin 𝓘(ℝ, E₄) γ s τ₀) (curveVelocityWithin 𝓘(ℝ, E₄) γ s τ₀) = 1) :
    ∃ E L : ℝ, 1 ≤ E ^ 2 ∧
      (∀ τ ∈ s, (γ τ).1 1 ^ 2 * derivWithin (fun q ↦ (γ q).1 3) s τ = L) ∧
      (L ≠ 0 → ∀ τ ∈ s,
        let u : ℝ → ℝ := fun q ↦ 1 / (γ q).1 1
        let u₀ : ℝ := 1 / r₀
        let uZero : ℝ := Real.sqrt ((E ^ 2 - 1) / L ^ 2)
        (derivWithin u s τ / derivWithin (fun q ↦ (γ q).1 3) s τ) ^ 2 =
          (1 - (u₀ / u τ) ^ ξ) * (uZero ^ 2 - u τ ^ 2)) := by
  obtain ⟨h, E, L, hcons⟩ := equatorial_geodesic_conservation_and_radial_eq hU hf hγ hconn heq
  obtain ⟨τ₀, hτ₀, h1⟩ := htime
  have hh : h = 1 := by rw [← (hcons τ₀ hτ₀).1, h1]
  subst hh
  have hr₀_pos := (hU (γ τ₀).1 (γ τ₀).2).1
  have hf₀_pos := (hU (γ τ₀).1 (γ τ₀).2).2.2
  have hE : 1 ≤ E ^ 2 := by
    have hr_sq := (hcons τ₀ hτ₀).2.2.2
    have hnonneg : 0 ≤ (E ^ 2 - 1 - L ^ 2 / (γ τ₀).1 1 ^ 2) *
        radialMetricFactor r₀ ξ ((γ τ₀).1 1) := by
      rw [← hr_sq]
      exact sq_nonneg _
    have hbr := nonneg_of_mul_nonneg_left hnonneg hf₀_pos
    have hLsq : 0 ≤ L ^ 2 / (γ τ₀).1 1 ^ 2 := by positivity
    linarith
  exact ⟨E, L, hE, fun τ hτ ↦ (hcons τ hτ).2.2.1,
    fun hL τ hτ ↦ u_phi_ode_of_equatorial_geodesic hr₀ hU hf hγ hE hL hcons hτ⟩

theorem orbitDenominator_eq_u_form {r₀ rZero ξ r : ℝ} (hr₀ : 0 < r₀) (hr : 0 < r) :
    1 / orbitDenominator r₀ rZero ξ r =
      (1 / r ^ 2) *
        (1 / Real.sqrt ((1 - ((1 / r₀) / (1 / r)) ^ ξ) * ((1 / rZero) ^ 2 - (1 / r) ^ 2))) := by
  have hu₀ : (1 / r₀) / (1 / r) = r / r₀ := by field_simp [hr₀.ne', hr.ne']
  rw [orbitDenominator_def, hu₀, ← radialMetricFactor_def r₀ ξ r, one_div_pow, one_div_pow,
    div_mul_div_comm, mul_one]

/-- Piecewise reflected orbit angle `φ(r)` for `r_zero > r₀`. -/
def orbitPhiReflected (r₀ rZero ξ rᵢ : ℝ) (goingOut : Bool) (r : ℝ) : ℝ :=
  if goingOut then
    -(∫ s in rᵢ..rZero, 1 / orbitDenominator r₀ rZero ξ s) +
      ∫ s in rZero..r, 1 / orbitDenominator r₀ rZero ξ s
  else
    -(∫ s in rᵢ..r, 1 / orbitDenominator r₀ rZero ξ s)

theorem orbitPhiReflected_def (r₀ rZero ξ rᵢ : ℝ) (goingOut : Bool) (r : ℝ) :
    orbitPhiReflected r₀ rZero ξ rᵢ goingOut r =
      if goingOut then
        -(∫ s in rᵢ..rZero, 1 / orbitDenominator r₀ rZero ξ s) +
          ∫ s in rZero..r, 1 / orbitDenominator r₀ rZero ξ s
      else -(∫ s in rᵢ..r, 1 / orbitDenominator r₀ rZero ξ s) := by rfl

/-- Piecewise throat-crossing orbit angle `φ(r)` for `r_zero < r₀`. -/
def orbitPhiCrossing (r₀ rZero ξ rᵢ : ℝ) (goingOut : Bool) (r : ℝ) : ℝ :=
  if goingOut then
    -(∫ s in rᵢ..r₀, 1 / orbitDenominator r₀ rZero ξ s) +
      ∫ s in r₀..r, 1 / orbitDenominator r₀ rZero ξ s
  else
    -(∫ s in rᵢ..r, 1 / orbitDenominator r₀ rZero ξ s)

theorem orbitPhiCrossing_def (r₀ rZero ξ rᵢ : ℝ) (goingOut : Bool) (r : ℝ) :
    orbitPhiCrossing r₀ rZero ξ rᵢ goingOut r =
      if goingOut then
        -(∫ s in rᵢ..r₀, 1 / orbitDenominator r₀ rZero ξ s) +
          ∫ s in r₀..r, 1 / orbitDenominator r₀ rZero ξ s
      else -(∫ s in rᵢ..r, 1 / orbitDenominator r₀ rZero ξ s) := by rfl

@[simp] theorem orbitPhiReflected_init (r₀ rZero ξ rᵢ : ℝ) :
    orbitPhiReflected r₀ rZero ξ rᵢ false rᵢ = 0 := by
  simp [orbitPhiReflected_def]

@[simp] theorem orbitPhiCrossing_init (r₀ rZero ξ rᵢ : ℝ) :
    orbitPhiCrossing r₀ rZero ξ rᵢ false rᵢ = 0 := by
  simp [orbitPhiCrossing_def]

theorem orbitPhiReflected_gluing (r₀ rZero ξ rᵢ : ℝ) :
    orbitPhiReflected r₀ rZero ξ rᵢ true rZero =
      orbitPhiReflected r₀ rZero ξ rᵢ false rZero := by
  simp [orbitPhiReflected_def]

theorem orbitPhiCrossing_gluing (r₀ rZero ξ rᵢ : ℝ) :
    orbitPhiCrossing r₀ rZero ξ rᵢ true r₀ =
      orbitPhiCrossing r₀ rZero ξ rᵢ false r₀ := by
  simp [orbitPhiCrossing_def]

private lemma intervalIntegrable_inv_orbitDenominator_of_gt_throat {r₀ rZero ξ b : ℝ}
    (hr₀ : 0 < r₀) (hxi : ξ < 0) (hrZero : r₀ < rZero) (hb : rZero ≤ b) :
    IntervalIntegrable (fun s ↦ 1 / orbitDenominator r₀ rZero ξ s)
      MeasureTheory.volume rZero b := by
  rcases eq_or_lt_of_le hb with rfl | hb_lt
  · exact IntervalIntegrable.refl
  have hrZ_pos := hr₀.trans hrZero
  have hb_pos : 0 < b := hrZ_pos.trans hb_lt
  have hfz := radialMetricFactor_pos hr₀ hxi hrZero
  let c : ℝ := radialMetricFactor r₀ ξ rZero * (2 * rZero / (rZero ^ 2 * b ^ 2))
  have hc : 0 < c := by positivity
  have hint := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := b - rZero)
    (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))).comp_sub_right rZero
  have hmaj : IntervalIntegrable
      (fun s ↦ (1 / rZero ^ 2) * (c ^ (-(1 / 2 : ℝ)) * (s - rZero) ^ (-(1 / 2 : ℝ))))
      MeasureTheory.volume rZero b := by
    simpa only [sub_zero, add_zero, zero_add, sub_add_cancel] using
      (hint.const_mul (c ^ (-(1 / 2 : ℝ)))).const_mul (1 / rZero ^ 2)
  have hcont : ContinuousOn (fun y ↦ 1 / orbitDenominator r₀ rZero ξ y) (Set.Ioc rZero b) :=
    (continuousOn_inv_orbitDenominator hr₀ hxi hrZ_pos).mono fun _ hs ↦
      max_lt (hrZero.trans hs.1) hs.1
  refine hmaj.mono_fun
    ((hcont.aestronglyMeasurable measurableSet_Ioc).mono_set (by rw [Set.uIoc_of_le hb])) ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with s hs
  have hs' : s ∈ Set.Ioc rZero b := by rwa [Set.uIoc_of_le hb] at hs
  have hs_pos : 0 < s := hrZ_pos.trans hs'.1
  have hs_sub : 0 ≤ s - rZero := (sub_pos.mpr hs'.1).le
  have hrad_low : c * (s - rZero) ≤
      radialMetricFactor r₀ ξ s * (1 / rZero ^ 2 - 1 / s ^ 2) := by
    have hf_le : radialMetricFactor r₀ ξ rZero ≤ radialMetricFactor r₀ ξ s := by
      rw [radialMetricFactor_def, radialMetricFactor_def, sub_le_sub_iff_left]
      exact Real.rpow_le_rpow_of_nonpos (div_pos hrZ_pos hr₀)
        (div_le_div_of_nonneg_right hs'.1.le hr₀.le) hxi.le
    have hu_eq : 1 / rZero ^ 2 - 1 / s ^ 2 = (s - rZero) * (s + rZero) / (rZero ^ 2 * s ^ 2) := by
      field_simp [hrZ_pos.ne', hs_pos.ne']
      ring
    have hu_low : (2 * rZero / (rZero ^ 2 * b ^ 2)) * (s - rZero) ≤ 1 / rZero ^ 2 - 1 / s ^ 2 := by
      rw [hu_eq, div_mul_eq_mul_div, mul_comm (2 * rZero)]
      exact div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_left (by linarith [hs'.1]) hs_sub) (by positivity)
        (mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) hs'.2) (sq_nonneg _))
    dsimp only [c]
    rw [mul_assoc]
    exact mul_le_mul hf_le hu_low (by positivity)
      (radialMetricFactor_pos hr₀ hxi (hrZero.trans hs'.1)).le
  have hden_low : rZero ^ 2 * Real.sqrt (c * (s - rZero)) ≤ orbitDenominator r₀ rZero ξ s := by
    rw [orbitDenominator_def]
    exact mul_le_mul (sq_le_sq' (by linarith) hs'.1.le) (Real.sqrt_le_sqrt hrad_low)
      (Real.sqrt_nonneg _) (sq_nonneg s)
  have hc_pos : 0 < rZero ^ 2 * Real.sqrt (c * (s - rZero)) :=
    mul_pos (sq_pos_of_pos hrZ_pos) (Real.sqrt_pos.mpr (mul_pos hc (sub_pos.mpr hs'.1)))
  rw [Real.norm_of_nonneg (one_div_nonneg.mpr
      (orbitDenominator_pos hr₀ hxi hrZ_pos (hrZero.trans hs'.1) hs'.1).le),
    Real.norm_of_nonneg (by positivity)]
  calc 1 / orbitDenominator r₀ rZero ξ s
      ≤ 1 / (rZero ^ 2 * Real.sqrt (c * (s - rZero))) := one_div_le_one_div_of_le hc_pos hden_low
    _ = (1 / rZero ^ 2) * (c ^ (-(1 / 2 : ℝ)) * (s - rZero) ^ (-(1 / 2 : ℝ))) := by
        rw [← one_div_mul_one_div, one_div (Real.sqrt _), Real.sqrt_eq_rpow,
          ← Real.rpow_neg (mul_pos hc (sub_pos.mpr hs'.1)).le, Real.mul_rpow hc.le hs_sub]

private lemma intervalIntegrable_inv_orbitDenominator_of_lt_throat {r₀ rZero ξ b : ℝ}
    (hr₀ : 0 < r₀) (hxi : ξ < 0) (hrZero : 0 < rZero) (hzero_lt : rZero < r₀) (hb : r₀ ≤ b) :
    IntervalIntegrable (fun s ↦ 1 / orbitDenominator r₀ rZero ξ s)
      MeasureTheory.volume r₀ b := by
  rcases eq_or_lt_of_le hb with rfl | hb_lt
  · exact IntervalIntegrable.refl
  have hu0 : 0 < 1 / rZero ^ 2 - 1 / r₀ ^ 2 :=
    sub_pos.mpr (one_div_lt_one_div_of_lt (sq_pos_of_pos hrZero) (sq_lt_sq' (by linarith) hzero_lt))
  have hint := (intervalIntegrable_inv_sqrt_radialMetricFactor hr₀ hxi hb).const_mul
    (1 / (r₀ ^ 2 * Real.sqrt (1 / rZero ^ 2 - 1 / r₀ ^ 2)))
  have hcont : ContinuousOn (fun y ↦ 1 / orbitDenominator r₀ rZero ξ y) (Set.Ioc r₀ b) :=
    (continuousOn_inv_orbitDenominator hr₀ hxi hrZero).mono fun _ hs ↦
      max_lt hs.1 (hzero_lt.trans hs.1)
  refine hint.mono_fun
    ((hcont.aestronglyMeasurable measurableSet_Ioc).mono_set (by rw [Set.uIoc_of_le hb])) ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with s hs
  have hs' : s ∈ Set.Ioc r₀ b := by rwa [Set.uIoc_of_le hb] at hs
  have hf_pos := radialMetricFactor_pos hr₀ hxi hs'.1
  have hu_le : 1 / rZero ^ 2 - 1 / r₀ ^ 2 ≤ 1 / rZero ^ 2 - 1 / s ^ 2 :=
    sub_le_sub_left (one_div_le_one_div_of_le (sq_pos_of_pos hr₀)
      (sq_le_sq' (by linarith [hs'.1]) hs'.1.le)) _
  have hden : r₀ ^ 2 * Real.sqrt (1 / rZero ^ 2 - 1 / r₀ ^ 2) *
      Real.sqrt (radialMetricFactor r₀ ξ s) ≤ orbitDenominator r₀ rZero ξ s := by
    rw [orbitDenominator_def, mul_assoc, ← Real.sqrt_mul hu0.le,
      mul_comm (1 / rZero ^ 2 - 1 / r₀ ^ 2)]
    exact mul_le_mul (sq_le_sq' (by linarith [hs'.1]) hs'.1.le)
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hu_le hf_pos.le))
      (Real.sqrt_nonneg _) (sq_nonneg s)
  have hpos_low : 0 < r₀ ^ 2 * Real.sqrt (1 / rZero ^ 2 - 1 / r₀ ^ 2) *
      Real.sqrt (radialMetricFactor r₀ ξ s) :=
    mul_pos (mul_pos (sq_pos_of_pos hr₀) (Real.sqrt_pos.mpr hu0)) (Real.sqrt_pos.mpr hf_pos)
  rw [Real.norm_of_nonneg (one_div_nonneg.mpr
      (orbitDenominator_pos hr₀ hxi hrZero hs'.1 (hzero_lt.trans hs'.1)).le),
    Real.norm_of_nonneg (by positivity)]
  calc 1 / orbitDenominator r₀ rZero ξ s
      ≤ 1 / (r₀ ^ 2 * Real.sqrt (1 / rZero ^ 2 - 1 / r₀ ^ 2) *
          Real.sqrt (radialMetricFactor r₀ ξ s)) := one_div_le_one_div_of_le hpos_low hden
    _ = (1 / (r₀ ^ 2 * Real.sqrt (1 / rZero ^ 2 - 1 / r₀ ^ 2))) *
          (1 / Real.sqrt (radialMetricFactor r₀ ξ s)) := by ring

private lemma hasDerivAt_integral_inv_orbitDenominator {r₀ rZero ξ a r : ℝ} (hr₀ : 0 < r₀)
    (hxi : ξ < 0) (hrZero : 0 < rZero) (hr0 : r₀ < r) (hrZ : rZero < r)
    (hint : IntervalIntegrable (fun s ↦ 1 / orbitDenominator r₀ rZero ξ s)
      MeasureTheory.volume a r) :
    HasDerivAt (fun y ↦ ∫ s in a..y, 1 / orbitDenominator r₀ rZero ξ s)
      (1 / orbitDenominator r₀ rZero ξ r) r := by
  have hcont := continuousOn_inv_orbitDenominator (r₀ := r₀) (rZero := rZero) (ξ := ξ) hr₀ hxi
    hrZero
  exact intervalIntegral.integral_hasDerivAt_right hint
    (hcont.stronglyMeasurableAtFilter isOpen_Ioi r (max_lt hr0 hrZ))
    (hcont.continuousAt (Ioi_mem_nhds (max_lt hr0 hrZ)))

theorem hasDerivAt_orbitPhiReflected_infalling {r₀ rZero ξ rᵢ r : ℝ} (hr₀ : 0 < r₀)
    (hxi : ξ < 0) (hrZero : r₀ < rZero) (hri : rZero < rᵢ) (hr : rZero < r) :
    HasDerivAt (orbitPhiReflected r₀ rZero ξ rᵢ false)
      (-(1 / orbitDenominator r₀ rZero ξ r)) r := by
  have hfun : orbitPhiReflected r₀ rZero ξ rᵢ false = fun y ↦
      -(∫ s in rᵢ..y, 1 / orbitDenominator r₀ rZero ξ s) := funext fun _ ↦ rfl
  rw [hfun]
  have hint := (intervalIntegrable_inv_orbitDenominator_of_gt_throat hr₀ hxi hrZero
    hri.le).symm.trans (intervalIntegrable_inv_orbitDenominator_of_gt_throat hr₀ hxi hrZero hr.le)
  exact (hasDerivAt_integral_inv_orbitDenominator hr₀ hxi (hr₀.trans hrZero)
    (hrZero.trans hr) hr hint).neg

theorem hasDerivAt_orbitPhiReflected_outgoing {r₀ rZero ξ rᵢ r : ℝ} (hr₀ : 0 < r₀)
    (hxi : ξ < 0) (hrZero : r₀ < rZero) (hr : rZero < r) :
    HasDerivAt (orbitPhiReflected r₀ rZero ξ rᵢ true)
      (1 / orbitDenominator r₀ rZero ξ r) r := by
  have hfun : orbitPhiReflected r₀ rZero ξ rᵢ true = fun y ↦
      -(∫ s in rᵢ..rZero, 1 / orbitDenominator r₀ rZero ξ s) +
        ∫ s in rZero..y, 1 / orbitDenominator r₀ rZero ξ s := funext fun _ ↦ rfl
  rw [hfun]
  have hint := intervalIntegrable_inv_orbitDenominator_of_gt_throat hr₀ hxi hrZero hr.le
  exact (hasDerivAt_integral_inv_orbitDenominator hr₀ hxi (hr₀.trans hrZero)
    (hrZero.trans hr) hr hint).const_add _

theorem hasDerivAt_orbitPhiCrossing_infalling {r₀ rZero ξ rᵢ r : ℝ} (hr₀ : 0 < r₀)
    (hxi : ξ < 0) (hrZero : 0 < rZero) (hzero_lt : rZero < r₀) (hri : r₀ < rᵢ) (hr : r₀ < r) :
    HasDerivAt (orbitPhiCrossing r₀ rZero ξ rᵢ false)
      (-(1 / orbitDenominator r₀ rZero ξ r)) r := by
  have hfun : orbitPhiCrossing r₀ rZero ξ rᵢ false = fun y ↦
      -(∫ s in rᵢ..y, 1 / orbitDenominator r₀ rZero ξ s) := funext fun _ ↦ rfl
  rw [hfun]
  have hint := (intervalIntegrable_inv_orbitDenominator_of_lt_throat hr₀ hxi hrZero hzero_lt
    hri.le).symm.trans (intervalIntegrable_inv_orbitDenominator_of_lt_throat hr₀ hxi hrZero
      hzero_lt hr.le)
  exact (hasDerivAt_integral_inv_orbitDenominator hr₀ hxi hrZero hr (hzero_lt.trans hr) hint).neg

theorem hasDerivAt_orbitPhiCrossing_outgoing {r₀ rZero ξ rᵢ r : ℝ} (hr₀ : 0 < r₀)
    (hxi : ξ < 0) (hrZero : 0 < rZero) (hzero_lt : rZero < r₀) (hr : r₀ < r) :
    HasDerivAt (orbitPhiCrossing r₀ rZero ξ rᵢ true)
      (1 / orbitDenominator r₀ rZero ξ r) r := by
  have hfun : orbitPhiCrossing r₀ rZero ξ rᵢ true = fun y ↦
      -(∫ s in rᵢ..r₀, 1 / orbitDenominator r₀ rZero ξ s) +
        ∫ s in r₀..y, 1 / orbitDenominator r₀ rZero ξ s := funext fun _ ↦ rfl
  rw [hfun]
  have hint := intervalIntegrable_inv_orbitDenominator_of_lt_throat hr₀ hxi hrZero hzero_lt hr.le
  exact (hasDerivAt_integral_inv_orbitDenominator hr₀ hxi hrZero hr
    (hzero_lt.trans hr) hint).const_add _

end Papers.arxiv_2607_19657
