module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dan Cristofaro-Gardiner, "The symplectic
   Hadamard question", arXiv:2607.12940, https://arxiv.org/abs/2607.12940. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_12940.KeyEstimate
public import TauCeti.Geometry.Manifold.DifferentialForm.HomotopyOperator
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Geometry.Manifold.ContMDiff.FiniteDimension
import TauCeti.Geometry.Manifold.Instances.Icc
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Completeness
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Length
import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Convexity
import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Exponential.Basic
import TauCeti.Geometry.Symplectic.Manifold.Flat

/-!
# Radial contraction homotopy and de Rham primitive estimate

This module formalizes the second half of the proof of Proposition `prop:moser` from Dan
Cristofaro-Gardiner's *The symplectic Hadamard question* (`arXiv:2607.12940`, single staged
version): on a simply connected complete almost Kähler manifold `(M, σ, J, g)` of nonpositive
sectional curvature, radial geodesic contraction to a basepoint `p ∈ M` induces a de Rham
homotopy primitive `λ` of `σ` whose pointwise size is bounded by `(1 / 2) * dist p x * ‖v‖`,
yielding `|(λ - θ)_x(v)| ≤ 4 * dist p x * ‖v‖` (`\eqref{eqn:formbound}`).

## Main declarations

* `Papers.arxiv_2607_12940.radialContraction`: smooth radial contraction homotopy
  `F(x, t) = exp_p(t • exp_p⁻¹(x))` on `M × Icc (0 : ℝ) 1`.
* `Papers.arxiv_2607_12940.contMDiff_radialContraction`: global `C^∞` smoothness of
  `radialContraction`.
* `Papers.arxiv_2607_12940.moserPrimitive`: smooth one-form `λ` on `M` defined by applying
  `TauCeti.homotopyOperator` to the cylinder pullback `F^* σ`.
* `Papers.arxiv_2607_12940.mextDerivₗ_moserPrimitive`: exactness identity `dλ = σ` for closed
  `σ`.
* `Papers.arxiv_2607_12940.norm_mfderiv_riemannianExp_smul_le`: Jacobi-field convexity bound
  `\eqref{eqn:jacobi}`, giving `‖d(exp_p)_{t • u}(t • w)‖ ≤ t * ‖v‖` for `t ∈ [0, 1]`.
* `Papers.arxiv_2607_12940.abs_moserPrimitive_le`: radial primitive bound
  `|λ_x(v)| ≤ (1 / 2) * dist p x * ‖v‖`.
* `Papers.arxiv_2607_12940.abs_moserPrimitive_sub_distSqPrimitive_le`: difference bound
  `\eqref{eqn:formbound}`, `|(λ - θ)_x(v)| ≤ 4 * dist p x * ‖v‖`.

## Source correspondence

* Section 2.3 (L621–650 of `hadamard_arxiv.tex`), `\eqref{eqn:formbound}`, `\eqref{eqn:jacobi}`:
  `radialContraction`, `contMDiff_radialContraction`, `moserPrimitive`,
  `mextDerivₗ_moserPrimitive`, `norm_mfderiv_riemannianExp_smul_le`, `abs_moserPrimitive_le`,
  `abs_moserPrimitive_sub_distSqPrimitive_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Bundle CovariantDerivative Filter Manifold MeasureTheory RiemannianGeometry Set TauCeti
  TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold Topology

namespace Papers.arxiv_2607_12940

section MoserPrimitive

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [SimplyConnectedSpace M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]

private local instance instChartedSpaceTangentSpace (p : M) :
    ChartedSpace (TangentSpace I p) (TangentSpace I p) :=
  chartedSpaceSelf (TangentSpace I p)

/-- The smooth radial contraction homotopy `F : M × [0, 1] → M` to a basepoint `p` on a Hadamard
manifold, sending `(x, t)` to `exp_p ((t : ℝ) • exp_p⁻¹ x)`. -/
def radialContraction
    (hK : ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v ≤ 0)
    (p : M) (q : M × Icc (0 : ℝ) 1) : M :=
  riemannianExp I M p ((q.2 : ℝ) • (cartanHadamardDiffeomorph hK p).symm q.1)

/-- Pointwise evaluation of `radialContraction`. -/
theorem radialContraction_apply
    (hK : ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v ≤ 0)
    (p : M) (x : M) (t : Icc (0 : ℝ) 1) :
    radialContraction hK p (x, t) =
      riemannianExp I M p ((t : ℝ) • (cartanHadamardDiffeomorph hK p).symm x) :=
  (rfl)

/-- At `t = 0`, `radialContraction` maps all of `M` to the basepoint `p`. -/
@[simp]
theorem radialContraction_zero
    (hK : ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v ≤ 0)
    (p x : M) :
    radialContraction hK p (x, 0) = p := by
  simp [radialContraction]

/-- At `t = 1`, `radialContraction` is the identity map on `M`. -/
@[simp]
theorem radialContraction_one
    (hK : ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v ≤ 0)
    (p x : M) :
    radialContraction hK p (x, 1) = x := by
  simp [radialContraction]

/-- Helper: `riemannianExp I M p` is globally `C^∞` on `T_p M` under nonpositive sectional
curvature. -/
private theorem contMDiff_riemannianExp_hadamard
    (hK : ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v ≤ 0)
    (p : M) :
    ContMDiff 𝓘(ℝ, TangentSpace I p) I ∞ (riemannianExp I M p) := by
  have hexp_eq : riemannianExp I M p = ⇑(cartanHadamardDiffeomorph hK p) :=
    funext fun z ↦ (cartanHadamardDiffeomorph_apply hK p z).symm
  rw [hexp_eq]
  exact (cartanHadamardDiffeomorph hK p).contMDiff

/-- The radial contraction homotopy `radialContraction hK p` is globally `C^∞` on the cylinder
`M × Icc (0 : ℝ) 1`. -/
theorem contMDiff_radialContraction
    (hK : ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v ≤ 0)
    (p : M) :
    ContMDiff (I.prod (𝓡∂ 1)) I ∞ (radialContraction hK p) := by
  have ht : ContMDiff (I.prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞ (fun q : M × Icc (0 : ℝ) 1 ↦ (q.2 : ℝ)) :=
    (contMDiff_subtypeVal_Icc (x := (0 : ℝ)) (y := 1) (n := ∞)).comp contMDiff_snd
  have hu : ContMDiff (I.prod (𝓡∂ 1)) 𝓘(ℝ, TangentSpace I p) ∞
      (fun q : M × Icc (0 : ℝ) 1 ↦ (cartanHadamardDiffeomorph hK p).symm q.1) :=
    (cartanHadamardDiffeomorph hK p).symm.contMDiff.comp contMDiff_fst
  have hsmul : ContMDiff (I.prod (𝓡∂ 1)) 𝓘(ℝ, TangentSpace I p) ∞
      (fun q : M × Icc (0 : ℝ) 1 ↦ (q.2 : ℝ) • (cartanHadamardDiffeomorph hK p).symm q.1) :=
    contDiff_smul.contMDiff.comp (ht.prodMk_space hu)
  exact (contMDiff_riemannianExp_hadamard hK p).comp hsmul

/-- The de Rham primitive one-form `λ = A(F^* σ)` of a smooth two-form `σ` constructed from the
radial contraction homotopy `F = radialContraction hK p` via `TauCeti.homotopyOperator`. -/
def moserPrimitive (σ : SmoothTwoForm I M)
    (hK : ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v ≤ 0)
    (p : M) : SmoothForm I M ℝ 1 :=
  have _ : IsManifold I ((⊤ : ℕ∞) + 1) M := IsManifold.of_le (n := ∞) (by simp)
  ⟨homotopyOperator
      (SmoothForm.mpullback (radialContraction hK p) (contMDiff_radialContraction hK p) σ).1,
    ((SmoothForm.mpullback (radialContraction hK p)
      (contMDiff_radialContraction hK p) σ).isSmoothForm.homotopyOperator).mem_smoothBundleForms⟩

/-- Definitional formula for the underlying rough one-form of `moserPrimitive`. -/
theorem moserPrimitive_toRoughForm (σ : SmoothTwoForm I M)
    (hK : ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v ≤ 0)
    (p : M) :
    (moserPrimitive σ hK p).1 =
      homotopyOperator
        (SmoothForm.mpullback (radialContraction hK p) (contMDiff_radialContraction hK p) σ).1 :=
  (rfl)

/-- For any closed two-form `σ`, the radial homotopy one-form `moserPrimitive σ hK p` is a global
primitive of `σ`: `dλ = σ`. -/
theorem mextDerivₗ_moserPrimitive {σ : SmoothTwoForm I M} (hσ : σ.IsClosed)
    (hK : ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v ≤ 0)
    (p : M) :
    mextDerivₗ I 1 (moserPrimitive σ hK p) = σ := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold (I.prod (𝓡∂ 1)) 2 (M × Icc (0 : ℝ) 1) :=
    IsManifold.of_le (n := ∞) (by simp)
  let φ : SmoothForm (I.prod (𝓡∂ 1)) (M × Icc (0 : ℝ) 1) ℝ 2 :=
    SmoothForm.mpullback (radialContraction hK p) (contMDiff_radialContraction hK p) σ
  have hφ_closed : φ.IsClosed := hσ.mpullback _ (contMDiff_radialContraction hK p)
  have hφ_c1 : IsSmoothForm (I.prod (𝓡∂ 1)) 1 φ.1 := φ.isSmoothForm.of_le (by simp)
  apply Subtype.ext
  funext x
  rw [mextDerivₗ_apply, moserPrimitive_toRoughForm,
    mextDeriv_homotopyOperator hφ_c1 ((SmoothForm.isClosed_def φ).mp hφ_closed) x]
  have hι1 : ContMDiff I (I.prod (𝓡∂ 1)) ∞ (fun y : M ↦ (y, (1 : Icc (0 : ℝ) 1))) :=
    contMDiff_id.prodMk contMDiff_const
  have hι0 : ContMDiff I (I.prod (𝓡∂ 1)) ∞ (fun y : M ↦ (y, (0 : Icc (0 : ℝ) 1))) :=
    contMDiff_id.prodMk contMDiff_const
  have hcomp1 : radialContraction hK p ∘ (fun y : M ↦ (y, (1 : Icc (0 : ℝ) 1))) = id :=
    funext (radialContraction_one hK p)
  have hcomp0 : radialContraction hK p ∘ (fun y : M ↦ (y, (0 : Icc (0 : ℝ) 1))) = fun _ ↦ p :=
    funext (radialContraction_zero hK p)
  have h1 : TauCeti.mpullback I (I.prod (𝓡∂ 1)) (fun y ↦ (y, 1)) φ.1 x = σ.1 x := by
    rw [SmoothForm.coe_mpullback,
      ← TauCeti.mpullback_comp (hι1.mdifferentiable (by simp))
        ((contMDiff_radialContraction hK p).mdifferentiable (by simp)),
      hcomp1, TauCeti.mpullback_id]
  have h0 : TauCeti.mpullback I (I.prod (𝓡∂ 1)) (fun y ↦ (y, 0)) φ.1 x = 0 := by
    rw [SmoothForm.coe_mpullback,
      ← TauCeti.mpullback_comp (hι0.mdifferentiable (by simp))
        ((contMDiff_radialContraction hK p).mdifferentiable (by simp)),
      hcomp0]
    ext v
    rw [TauCeti.mpullback_apply]
    simp only [mfderiv_const, zero_apply]
    exact (σ.1 p).map_coord_zero (0 : Fin 2) rfl
  rw [h1, h0, sub_zero]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [SimplyConnectedSpace M] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M] in
/-- Helper: equality of `TangentBundle` pairs implies equality of the fiber Riemannian norms. -/
private theorem norm_eq_of_totalSpace_mk_eq {a b : M} {va : TangentSpace I a}
    {vb : TangentSpace I b} (h : TotalSpace.mk' E a va = TotalSpace.mk' E b vb) :
    ‖va‖ = ‖vb‖ := by
  have hab : a = b := congrArg TotalSpace.proj h
  subst hab
  rw [TotalSpace.mk_inj.mp h]

/-- **Jacobi-field convexity estimate.** On a Hadamard manifold, for any `x ∈ M`, `v ∈ T_x M`,
`u = exp_p⁻¹ x`, and `w = d(exp_p⁻¹)_x v`, the radial Jacobi field
`Q(t) = d(exp_p)_{t • u}(t • w)` satisfies `Q(0) = 0`, `Q(1) = v` (in `TM`), and
`‖Q(t)‖ ≤ t * ‖v‖` for all `t ∈ [0, 1]`. -/
theorem norm_mfderiv_riemannianExp_smul_le
    (hK : ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v ≤ 0)
    (p x : M) (v : TangentSpace I x) :
    let u : TangentSpace I p := (cartanHadamardDiffeomorph hK p).symm x
    let w : TangentSpace I p := mfderiv I 𝓘(ℝ, TangentSpace I p)
      (cartanHadamardDiffeomorph hK p).symm x v
    mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) ((0 : ℝ) • u) ((0 : ℝ) • w) = 0 ∧
      TotalSpace.mk' E (riemannianExp I M p ((1 : ℝ) • u))
        (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) ((1 : ℝ) • u) ((1 : ℝ) • w)) =
        TotalSpace.mk' E x v ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        ‖mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • u) (t • w)‖ ≤ t * ‖v‖ := by
  intro u w
  have hQ0 : mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) ((0 : ℝ) • u) ((0 : ℝ) • w) =
      0 := by
    let L : TangentSpace I p →L[ℝ] TangentSpace I (riemannianExp I M p ((0 : ℝ) • u)) :=
      mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) ((0 : ℝ) • u)
    change L ((0 : ℝ) • w) = 0
    rw [zero_smul ℝ w, map_zero]
  have hQ1 : TotalSpace.mk' E (riemannianExp I M p ((1 : ℝ) • u))
      (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) ((1 : ℝ) • u) ((1 : ℝ) • w)) =
      TotalSpace.mk' E x v := by
    have hexp_eq : riemannianExp I M p = ⇑(cartanHadamardDiffeomorph hK p) :=
      funext fun z ↦ (cartanHadamardDiffeomorph_apply hK p z).symm
    have htan1 : TotalSpace.mk' E (riemannianExp I M p ((1 : ℝ) • u))
        (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) ((1 : ℝ) • u) ((1 : ℝ) • w)) =
        tangentMap 𝓘(ℝ, TangentSpace I p) I (cartanHadamardDiffeomorph hK p)
          (TotalSpace.mk' (TangentSpace I p) ((1 : ℝ) • u)
            (((1 : ℝ) • w : TangentSpace I p) :
              TangentSpace 𝓘(ℝ, TangentSpace I p) ((1 : ℝ) • u))) := by
      rw [← hexp_eq]
      rfl
    have htan2 : TotalSpace.mk' (TangentSpace I p) ((1 : ℝ) • u)
        (((1 : ℝ) • w : TangentSpace I p) :
          TangentSpace 𝓘(ℝ, TangentSpace I p) ((1 : ℝ) • u)) =
        tangentMap I 𝓘(ℝ, TangentSpace I p) (cartanHadamardDiffeomorph hK p).symm
          (TotalSpace.mk' E x v) := by
      rw [one_smul, one_smul]
      rfl
    rw [htan1, htan2]
    exact (cartanHadamardDiffeomorph hK p).tangentMap_apply_symm (by simp) (TotalSpace.mk' E x v)
  refine ⟨hQ0, hQ1, fun t ht ↦ ?_⟩
  have hdom : geodesicInterval I M p u = univ := by
    rw [geodesicInterval_eq_preimage_expDomain, expDomain_eq_univ_of_completeSpace (I := I) p,
      preimage_univ]
  have hJ : IsJacobiFieldOn I (fun s : ℝ ↦ riemannianExp I M p (s • u))
      (fun s ↦ mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (s • u) (s • w)) univ := by
    simpa only [hdom] using isJacobiFieldOn_mfderiv_riemannianExp (I := I) (M := M) p u w
  let N : ℝ → ℝ := fun s ↦
    ‖mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (s • u) (s • w)‖
  have hconv : ConvexOn ℝ univ N :=
    hJ.convexOn_norm_of_sectionalCurvature_nonpos isPreconnected_univ
      (fun _ _ a b hli ↦ hK _ a b hli)
  have ht_eq : (1 - t) • (0 : ℝ) + t • (1 : ℝ) = t := by simp
  have hineq := hconv.2 (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ)) (sub_nonneg.mpr ht.2) ht.1 (by ring)
  rw [ht_eq] at hineq
  have hN0 : N 0 = 0 := by
    dsimp only [N]
    rw [hQ0, norm_zero]
  have hN1 : N 1 = ‖v‖ := norm_eq_of_totalSpace_mk_eq hQ1
  rw [hN0, hN1, smul_eq_mul, mul_zero, zero_add, smul_eq_mul] at hineq
  exact hineq

/-- Helper: constant speed `‖d(exp_p)_{t • u} u‖ = dist p x` along the radial geodesic from `p` to
`x`. -/
private theorem norm_mfderiv_riemannianExp_radial
    (hK : ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v ≤ 0)
    (p x : M) (t : ℝ) :
    let u : TangentSpace I p := (cartanHadamardDiffeomorph hK p).symm x
    ‖mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • u) u‖ = dist p x := by
  intro u
  have hdom : geodesicInterval I M p u = univ := by
    rw [geodesicInterval_eq_preimage_expDomain, expDomain_eq_univ_of_completeSpace (I := I) p,
      preimage_univ]
  have hvel := curveVelocity_riemannianExp_smul (I := I) (M := M) (p := p) (v := u) (t := t)
    ((expDomain_eq_univ_of_completeSpace (I := I) p).symm ▸ mem_univ _)
  have hcurve : (fun s : ℝ ↦ riemannianExp I M p (s • u)) = maximalGeodesic I M p u :=
    funext (riemannianExp_smul p u)
  have hnorm_geo : ‖curveVelocityWithin I (maximalGeodesic I M p u)
      (geodesicInterval I M p u) t‖ = ‖u‖ :=
    norm_curveVelocityWithin_maximalGeodesic (hdom.symm ▸ mem_univ t)
  rw [hdom, curveVelocityWithin_univ, ← hcurve] at hnorm_geo
  have hmk : TotalSpace.mk' E (riemannianExp I M p (t • u))
      (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • u) u) =
      TotalSpace.mk' E (riemannianExp I M p (t • u))
        (curveVelocity I (fun s : ℝ ↦ riemannianExp I M p (s • u)) t) :=
    congrArg (TotalSpace.mk' E (riemannianExp I M p (t • u))) hvel.symm
  rw [norm_eq_of_totalSpace_mk_eq hmk, hnorm_geo,
    dist_eq_norm_cartanHadamardDiffeomorph_symm hK p x]

/-- Helper: differential of `radialContraction hK p` along the unit time vector `(0, 1)`. -/
private theorem mfderiv_radialContraction_time
    (hK : ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v ≤ 0)
    (p x : M) (t : Icc (0 : ℝ) 1) :
    mfderiv (I.prod (𝓡∂ 1)) I (radialContraction hK p) (x, t)
        (ContinuousLinearMap.inr ℝ (TangentSpace I x) (TangentSpace (𝓡∂ 1) t) 1) =
      mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p)
        ((t : ℝ) • (cartanHadamardDiffeomorph hK p).symm x)
        ((cartanHadamardDiffeomorph hK p).symm x) := by
  let u : TangentSpace I p := (cartanHadamardDiffeomorph hK p).symm x
  have hcomp : radialContraction hK p ∘ (fun s : Icc (0 : ℝ) 1 ↦ (x, s)) =
      (fun r : ℝ ↦ riemannianExp I M p (r • u)) ∘ (Subtype.val : Icc (0 : ℝ) 1 → ℝ) := by
    funext s
    rfl
  have hinc : ContMDiff (𝓡∂ 1) (I.prod (𝓡∂ 1)) ∞ (fun s : Icc (0 : ℝ) 1 ↦ (x, s)) :=
    contMDiff_const.prodMk contMDiff_id
  have hexp := contMDiff_riemannianExp_hadamard hK p
  have hray : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, TangentSpace I p) ∞ (fun r : ℝ ↦ r • u) :=
    contMDiff_iff_contDiff.mpr (contDiff_id.smul contDiff_const)
  have hinc_deriv : mfderiv (𝓡∂ 1) (I.prod (𝓡∂ 1)) (fun s : Icc (0 : ℝ) 1 ↦ (x, s)) t 1 =
      ContinuousLinearMap.inr ℝ (TangentSpace I x) (TangentSpace (𝓡∂ 1) t) 1 := by
    rw [mfderiv_prod_right]
    rfl
  have hstep1 : mfderiv (I.prod (𝓡∂ 1)) I (radialContraction hK p) (x, t)
      (ContinuousLinearMap.inr ℝ (TangentSpace I x) (TangentSpace (𝓡∂ 1) t) 1) =
      mfderiv (𝓡∂ 1) I (radialContraction hK p ∘ fun s : Icc (0 : ℝ) 1 ↦ (x, s)) t 1 := by
    rw [mfderiv_comp t ((contMDiff_radialContraction hK p).mdifferentiableAt (by simp))
      (hinc.mdifferentiableAt (by simp)), ContinuousLinearMap.comp_apply, hinc_deriv]
  have hstep2a : mfderiv (𝓡∂ 1) I ((fun r : ℝ ↦ riemannianExp I M p (r • u)) ∘ Subtype.val) t 1 =
      mfderiv 𝓘(ℝ, ℝ) I (fun r : ℝ ↦ riemannianExp I M p (r • u)) (t : ℝ) 1 := by
    rw [mfderiv_comp (I := 𝓡∂ 1) (I' := 𝓘(ℝ, ℝ)) (I'' := I)
      (g := fun r : ℝ ↦ riemannianExp I M p (r • u)) (f := (Subtype.val : Icc (0 : ℝ) 1 → ℝ)) t
      ((hexp.comp hray).mdifferentiableAt (by simp))
      ((contMDiff_subtypeVal_Icc (x := (0 : ℝ)) (y := 1) (n := 1)).mdifferentiable
        one_ne_zero t),
      ContinuousLinearMap.comp_apply, mfderiv_subtypeVal_Icc_one]
  have hvel := curveVelocity_riemannianExp_smul (I := I) (M := M) (p := p) (v := u)
    (t := (t : ℝ)) ((expDomain_eq_univ_of_completeSpace (I := I) p).symm ▸ mem_univ _)
  rw [curveVelocity_apply] at hvel
  refine hstep1.trans ?_
  rw [hcomp]
  exact hstep2a.trans hvel

/-- Helper: differential of `radialContraction hK p` along a spatial tangent vector `(v, 0)`. -/
private theorem mfderiv_radialContraction_space
    (hK : ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v ≤ 0)
    (p x : M) (t : Icc (0 : ℝ) 1) (v : TangentSpace I x) :
    mfderiv (I.prod (𝓡∂ 1)) I (radialContraction hK p) (x, t)
        (ContinuousLinearMap.inl ℝ (TangentSpace I x) (TangentSpace (𝓡∂ 1) t) v) =
      mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p)
        ((t : ℝ) • (cartanHadamardDiffeomorph hK p).symm x)
        ((t : ℝ) • mfderiv I 𝓘(ℝ, TangentSpace I p)
          (cartanHadamardDiffeomorph hK p).symm x v) := by
  have hcomp : radialContraction hK p ∘ (fun y : M ↦ (y, t)) =
      riemannianExp I M p ∘ (fun u : TangentSpace I p ↦ (t : ℝ) • u) ∘
        (cartanHadamardDiffeomorph hK p).symm := by
    funext y
    rfl
  have hinc : ContMDiff I (I.prod (𝓡∂ 1)) ∞ (fun y : M ↦ (y, t)) :=
    contMDiff_id.prodMk contMDiff_const
  have hexp := contMDiff_riemannianExp_hadamard hK p
  have hsmul : ContMDiff 𝓘(ℝ, TangentSpace I p) 𝓘(ℝ, TangentSpace I p) ∞
      (fun u : TangentSpace I p ↦ (t : ℝ) • u) :=
    ((t : ℝ) • ContinuousLinearMap.id ℝ (TangentSpace I p)).contMDiff
  have hinc_deriv : mfderiv I (I.prod (𝓡∂ 1)) (fun y : M ↦ (y, t)) x v =
      ContinuousLinearMap.inl ℝ (TangentSpace I x) (TangentSpace (𝓡∂ 1) t) v := by
    rw [mfderiv_prod_left]
    rfl
  have hstep1 : mfderiv (I.prod (𝓡∂ 1)) I (radialContraction hK p) (x, t)
      (ContinuousLinearMap.inl ℝ (TangentSpace I x) (TangentSpace (𝓡∂ 1) t) v) =
      mfderiv I I (radialContraction hK p ∘ fun y : M ↦ (y, t)) x v := by
    rw [mfderiv_comp x ((contMDiff_radialContraction hK p).mdifferentiableAt (by simp))
      (hinc.mdifferentiableAt (by simp)), ContinuousLinearMap.comp_apply, hinc_deriv]
  have hstep2 : mfderiv I I (riemannianExp I M p ∘ (fun u : TangentSpace I p ↦ (t : ℝ) • u) ∘
        (cartanHadamardDiffeomorph hK p).symm) x v =
      mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p)
        ((t : ℝ) • (cartanHadamardDiffeomorph hK p).symm x)
        ((t : ℝ) • mfderiv I 𝓘(ℝ, TangentSpace I p)
          (cartanHadamardDiffeomorph hK p).symm x v) := by
    rw [mfderiv_comp x (hexp.mdifferentiableAt (by simp))
      ((hsmul.comp
        (cartanHadamardDiffeomorph hK p).symm.contMDiff).mdifferentiableAt (by simp)),
      mfderiv_comp x (hsmul.mdifferentiableAt (by simp))
        ((cartanHadamardDiffeomorph hK p).symm.contMDiff.mdifferentiableAt (by simp))]
    simp only [Function.comp_apply, ContinuousLinearMap.comp_apply]
    have hsmul_d : mfderiv 𝓘(ℝ, TangentSpace I p) 𝓘(ℝ, TangentSpace I p)
        (fun u : TangentSpace I p ↦ (t : ℝ) • u)
        ((cartanHadamardDiffeomorph hK p).symm x) =
        (t : ℝ) • ContinuousLinearMap.id ℝ (TangentSpace I p) := by
      rw [mfderiv_eq_fderiv]
      exact (((t : ℝ) • ContinuousLinearMap.id ℝ (TangentSpace I p)).hasFDerivAt).fderiv
    rw [hsmul_d]
    rfl
  refine hstep1.trans ?_
  rw [hcomp]
  exact hstep2

omit [FiniteDimensional ℝ E] [I.Boundaryless] [SimplyConnectedSpace M] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M] in
/-- Helper: a tangent vector field `(t • u, a + t • b)` on `T_p M` parameterized by `t : ℝ` is
smooth as a map `ℝ → TangentBundle 𝓘(ℝ, T_p M) (T_p M)`. -/
private theorem contMDiff_ray_tangentBundle_mk (p : M) (u a b : TangentSpace I p) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, TangentSpace I p)).tangent ∞
      (fun t : ℝ ↦ TotalSpace.mk' (TangentSpace I p)
        (E := TangentSpace 𝓘(ℝ, TangentSpace I p)) (t • u) (a + t • b)) := by
  have h1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, TangentSpace I p) ∞ (fun t : ℝ ↦ t • u) :=
    contMDiff_iff_contDiff.mpr (contDiff_id.smul contDiff_const)
  have h2 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, TangentSpace I p) ∞ (fun t : ℝ ↦ a + t • b) :=
    contMDiff_iff_contDiff.mpr (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hp := h1.prodMk h2
  rw [chartedSpaceSelf_prod] at hp
  exact contMDiff_tangentBundleModelSpaceHomeomorph_symm.comp hp

/-- **Radial primitive norm bound.** On a simply connected complete almost Kähler manifold
`(M, σ, J, g)` of nonpositive sectional curvature, the homotopy primitive
`λ = moserPrimitive σ hK p` satisfies `|λ_x(v)| ≤ (1 / 2) * dist p x * ‖v‖` for all `x ∈ M` and
`v ∈ T_x M`. -/
theorem abs_moserPrimitive_le {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
    (hcompat : ∀ (x : M) (u v : TangentSpace I x), ⟪u, v⟫_ℝ = σ.eval₂ x u (J x v))
    (hK : ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v ≤ 0)
    (p x : M) (v : TangentSpace I x) :
    |(moserPrimitive σ hK p).1 x ![v]| ≤ (1 / 2) * dist p x * ‖v‖ := by
  let φ : SmoothForm (I.prod (𝓡∂ 1)) (M × Icc (0 : ℝ) 1) ℝ 2 :=
    SmoothForm.mpullback (radialContraction hK p) (contMDiff_radialContraction hK p) σ
  let f : ℝ → E [⋀^Fin 1]→L[ℝ] ℝ := fun t ↦
    (ContinuousAlternatingMap.curryLeft (E := E × EuclideanSpace ℝ (Fin 1))
      (φ.1 (x, projIcc 0 1 zero_le_one t))
      ((0 : E), (1 : TangentSpace (𝓡∂ 1) (projIcc 0 1 zero_le_one t)))).compContinuousLinearMap
        (.inl ℝ E (EuclideanSpace ℝ (Fin 1)))
  let u : TangentSpace I p := (cartanHadamardDiffeomorph hK p).symm x
  -- Express the radial integrand as an explicit `t`-indexed continuous linear functional on
  -- `T_x M`.
  let L_t : ℝ → TangentSpace I x →L[ℝ] ℝ := fun t ↦
    (((SmoothTwoForm.flat σ (riemannianExp I M p (t • u))
      (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • u) u)).comp
      (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • u))).comp
      (t • mfderiv I 𝓘(ℝ, TangentSpace I p) (cartanHadamardDiffeomorph hK p).symm x))
  have hL_apply : ∀ (t : ℝ) (z : TangentSpace I x),
      L_t t z = σ.eval₂ (riemannianExp I M p (t • u))
        (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • u) u)
        (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • u)
          (t • mfderiv I 𝓘(ℝ, TangentSpace I p)
            (cartanHadamardDiffeomorph hK p).symm x z)) := fun t z ↦
    SmoothTwoForm.flat_apply σ _ _ _
  -- For any `z ∈ T_x M` and `t ∈ [0, 1]`, evaluating `f t` on `![z]` gives `L_t t z`.
  have hfL : ∀ (z : TangentSpace I x), ∀ t ∈ Icc (0 : ℝ) 1, f t ![z] = L_t t z := by
    intro z t ht
    let τ : Icc (0 : ℝ) 1 := ⟨t, ht⟩
    have hproj : projIcc 0 1 zero_le_one t = τ := projIcc_of_mem zero_le_one ht
    let v_time : TangentSpace (I.prod (𝓡∂ 1)) (x, τ) :=
      ContinuousLinearMap.inr ℝ (TangentSpace I x) (TangentSpace (𝓡∂ 1) τ) 1
    let v_space : TangentSpace (I.prod (𝓡∂ 1)) (x, τ) :=
      ContinuousLinearMap.inl ℝ (TangentSpace I x) (TangentSpace (𝓡∂ 1) τ) z
    have hraw : f t ![z] = φ.1 (x, τ) ![v_time, v_space] := by
      dsimp only [f]
      rw [hproj]
      refine congrArg (φ.1 (x, τ)) (funext fun i ↦ ?_)
      fin_cases i <;> rfl
    rw [hraw, SmoothForm.coe_mpullback, TauCeti.mpullback_apply_pair,
      show mfderiv (I.prod (𝓡∂ 1)) I (radialContraction hK p) (x, τ) v_time = _ from
        mfderiv_radialContraction_time hK p x τ,
      show mfderiv (I.prod (𝓡∂ 1)) I (radialContraction hK p) (x, τ) v_space = _ from
        mfderiv_radialContraction_space hK p x τ z,
      radialContraction_apply, hL_apply]
    exact (SmoothBundleForm.eval₂_apply σ _ _ _).symm
  -- Each coordinate function `t ↦ L_t t z` is `C^∞` on `ℝ`.
  have hL_smooth : ∀ z : TangentSpace I x, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun t ↦ L_t t z) :=
    fun z ↦ by
      simp only [hL_apply]
      let wz : TangentSpace I p := mfderiv I 𝓘(ℝ, TangentSpace I p)
        (cartanHadamardDiffeomorph hK p).symm x z
      have hexp := contMDiff_riemannianExp_hadamard hK p
      have hV : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
          (fun t : ℝ ↦ TotalSpace.mk' E (riemannianExp I M p (t • u))
            (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • u) u)) := by
        have hsec := (hexp.contMDiff_tangentMap le_rfl).comp
          (contMDiff_ray_tangentBundle_mk (I := I) p u u 0)
        refine hsec.congr fun t ↦ ?_
        have hu0 : u = u + t • (0 : TangentSpace I p) := by simp
        exact congrArg (fun q : TangentSpace I p ↦ TotalSpace.mk' E (riemannianExp I M p (t • u))
          (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • u) q)) hu0
      have hW : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
          (fun t : ℝ ↦ TotalSpace.mk' E (riemannianExp I M p (t • u))
            (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • u) (t • wz))) := by
        have hsec := (hexp.contMDiff_tangentMap le_rfl).comp
          (contMDiff_ray_tangentBundle_mk (I := I) p u 0 wz)
        refine hsec.congr fun t ↦ ?_
        have hw0 : t • wz = (0 : TangentSpace I p) + t • wz := by simp
        exact congrArg (fun q : TangentSpace I p ↦ TotalSpace.mk' E (riemannianExp I M p (t • u))
          (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • u) q)) hw0
      have heval := σ.contMDiff_eval₂ (b := fun t : ℝ ↦ riemannianExp I M p (t • u)) hV hW
      exact fun t ↦ (Bundle.contMDiffAt_totalSpace_iff.mp (heval t)).2
  -- Deduce continuity of `f` on `[0, 1]` via `ContinuousAlternatingMap.ofSubsingletonLIE` and
  -- `continuous_clm_apply`.
  have hf_contOn : ContinuousOn f (Icc (0 : ℝ) 1) := by
    let e := (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ)
      (ι := Fin 1) 0).toContinuousLinearEquiv
    have hL_cont : Continuous (L_t : ℝ → E →L[ℝ] ℝ) :=
      continuous_clm_apply.mpr fun z ↦ (hL_smooth z).continuous
    refine (e.continuous.comp hL_cont).continuousOn.congr fun t ht ↦ ?_
    ext w
    have hw : w = ![w 0] := by funext i; fin_cases i; rfl
    rw [hw, hfL (w 0) t ht]
    rfl
  have hf_int : IntervalIntegrable f volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rwa [uIcc_of_le zero_le_one]
  let ev : (E [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousAlternatingMap.apply ℝ E ℝ ![v]
  have heval_int : (moserPrimitive σ hK p).1 x ![v] = ∫ t in (0 : ℝ)..1, L_t t v := by
    calc (moserPrimitive σ hK p).1 x ![v]
        = ev (∫ t in (0 : ℝ)..1, f t) := congrArg ev (homotopyOperator_apply φ.1 x)
      _ = ∫ t in (0 : ℝ)..1, ev (f t) := (ev.intervalIntegral_comp_comm hf_int).symm
      _ = ∫ t in (0 : ℝ)..1, L_t t v := by
          refine intervalIntegral.integral_congr fun t ht ↦ ?_
          rw [uIcc_of_le zero_le_one] at ht
          exact hfL v t ht
  rw [heval_int]
  have hG_abs_int : IntervalIntegrable (fun t ↦ |L_t t v|) volume 0 1 :=
    (continuous_abs.comp (hL_smooth v).continuous).intervalIntegrable 0 1
  have hlin_int : IntervalIntegrable (fun t : ℝ ↦ dist p x * (t * ‖v‖)) volume 0 1 :=
    (continuous_const.mul (continuous_id.mul continuous_const)).intervalIntegrable 0 1
  have hpointwise : ∀ t ∈ Icc (0 : ℝ) 1, |L_t t v| ≤ dist p x * (t * ‖v‖) := fun t ht ↦ by
    rw [hL_apply]
    have hcs := abs_eval₂_le_norm_mul_norm hcompat (riemannianExp I M p (t • u))
      (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • u) u)
      (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • u)
        (t • mfderiv I 𝓘(ℝ, TangentSpace I p) (cartanHadamardDiffeomorph hK p).symm x v))
    have hrad := norm_mfderiv_riemannianExp_radial hK p x t
    have hjac := (norm_mfderiv_riemannianExp_smul_le hK p x v).2.2 t ht
    calc |σ.eval₂ (riemannianExp I M p (t • u))
            (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • u) u)
            (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • u)
              (t • mfderiv I 𝓘(ℝ, TangentSpace I p)
                (cartanHadamardDiffeomorph hK p).symm x v))|
        ≤ ‖mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • u) u‖ *
            ‖mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • u)
              (t • mfderiv I 𝓘(ℝ, TangentSpace I p)
                (cartanHadamardDiffeomorph hK p).symm x v)‖ := hcs
      _ = dist p x * ‖mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • u)
            (t • mfderiv I 𝓘(ℝ, TangentSpace I p)
              (cartanHadamardDiffeomorph hK p).symm x v)‖ := by rw [hrad]
      _ ≤ dist p x * (t * ‖v‖) := mul_le_mul_of_nonneg_left hjac dist_nonneg
  have hint_val : ∫ t in (0 : ℝ)..1, dist p x * (t * ‖v‖) = (1 / 2) * dist p x * ‖v‖ := by
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ (1 / 2) * dist p x * ‖v‖ * s ^ 2) (dist p x * (t * ‖v‖)) t := by
      intro t _
      convert ((hasDerivAt_pow 2 t).const_mul ((1 / 2) * dist p x * ‖v‖)) using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hlin_int]
    ring
  calc |∫ t in (0 : ℝ)..1, L_t t v|
      ≤ ∫ t in (0 : ℝ)..1, |L_t t v| :=
        intervalIntegral.abs_integral_le_integral_abs zero_le_one
    _ ≤ ∫ t in (0 : ℝ)..1, dist p x * (t * ‖v‖) :=
        intervalIntegral.integral_mono_on zero_le_one hG_abs_int hlin_int hpointwise
    _ = (1 / 2) * dist p x * ‖v‖ := hint_val

/-- **Primitive difference estimate.** On a simply connected complete almost Kähler manifold
`(M, σ, J, g)` of nonpositive sectional curvature, the difference between the homotopy primitive
`λ = moserPrimitive σ hK p` and the Levi primitive `θ = distSqPrimitive J hK p` satisfies
`|(λ - θ)_x(v)| ≤ 4 * dist p x * ‖v‖` for all `x ∈ M` and `v ∈ T_x M`. -/
theorem abs_moserPrimitive_sub_distSqPrimitive_le
    {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
    (hcompat : ∀ (x : M) (u v : TangentSpace I x), ⟪u, v⟫_ℝ = σ.eval₂ x u (J x v))
    (hK : ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v ≤ 0)
    (p x : M) (v : TangentSpace I x) :
    |(moserPrimitive σ hK p - distSqPrimitive J hK p).1 x ![v]| ≤ 4 * dist p x * ‖v‖ := by
  have hsub : (moserPrimitive σ hK p - distSqPrimitive J hK p).1 x ![v] =
      (moserPrimitive σ hK p).1 x ![v] - (distSqPrimitive J hK p).1 x ![v] := rfl
  rw [hsub]
  have h1 := abs_moserPrimitive_le hcompat hK p x v
  have h2 := abs_distSqPrimitive_le hcompat hK p x v
  have h3 := abs_sub ((moserPrimitive σ hK p).1 x ![v]) ((distSqPrimitive J hK p).1 x ![v])
  have hnn : 0 ≤ dist p x * ‖v‖ := mul_nonneg dist_nonneg (norm_nonneg v)
  linarith

end MoserPrimitive

end Papers.arxiv_2607_12940
