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

public import Papers.arxiv_2607_12940.MoserPrimitive
import PaperLib.Geometry.Riemannian.LinearGrowthFlow
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Geometry.Manifold.DifferentialForm.Flow.Family
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.Scalar
import TauCeti.Geometry.Manifold.VectorBundle.Translate
import TauCeti.Geometry.Symplectic.Manifold.Flat

/-!
# Moser deformation from `(M, σ)` to `(M, Ω)`

This module completes the formalization of Proposition `prop:moser` from Dan
Cristofaro-Gardiner's *The symplectic Hadamard question* (`arXiv:2607.12940`, single staged
version): on a simply connected complete almost Kähler manifold `(M, σ, J, g)` of nonpositive
sectional curvature, `(M, σ)` is globally symplectomorphic to `(M, Ω)`, where
`Ω = -d(dr² ∘ J)` is the exact Levi two-form of the squared distance function from a basepoint
`p ∈ M`.

## Mathematical outline

1. **Convex combination path (`moserForm`)**: For `t ∈ [0, 1]`, the smooth two-form
   `ω_t = t • Ω + (1 - t) • σ` is closed and satisfies `ω_t(v, J v) ≥ ‖v‖²` by Lemma `lem:key`
   (`distSqLeviTwoForm_ge_four_mul_norm_sq`, giving `Ω(v, J v) ≥ 4 ‖v‖²`) and compatibility
   `σ(v, J v) = ‖v‖²`. Hence `ω_t` tames `J` and is symplectic for every `t ∈ [0, 1]`.
2. **Moser vector field (`moserVectorField`) and linear growth**: Reflecting the exactness witness
   `λ - θ` (`d(λ - θ) = σ - Ω`, with `|(λ - θ)_x(v)| ≤ 4 * dist p x * ‖v‖` from
   `abs_moserPrimitive_sub_distSqPrimitive_le`) across `ω_t` produces the Moser vector field `v_t`
   satisfying `ι_{v_t} ω_t = λ - θ` and `‖v_t(x)‖ ≤ 4 * dist p x` for all `t ∈ [0, 1]`.
3. **Smooth time-reparametrization on `ℝ × M` and global Moser flow**: Reparametrizing `t` by
   `s = Real.smoothTransition` (`s(t) = 0` for `t ≤ 0`, `s(t) = 1` for `t ≥ 1`, `s(t) ∈ [0, 1]`
   everywhere) extends both `α_t = ω_{s(t)}` and `X_t = s'(t) • v_{s(t)}` smoothly to all of
   `ℝ × M` with global nondegeneracy, global linear growth `‖X_t(x)‖ ≤ C * dist p x`, complete
   suspension (`isCompleteVectorField_timeDependentSuspensionField_of_norm_le_mul_dist`),
   and vanishing Moser rate `ι_t^* L_{∂_t} α + L_{X_t} α_t = 0`. Evaluating
   `TauCeti.mpullback_timeDependentFlowOf_mpullback_prodMk_eq` from `0` to `1` yields the desired
   diffeomorphism `Φ : M ≃ₘ⟮I, I⟯ M` satisfying `Φ^* Ω = σ`.

## Main declarations

* `Papers.arxiv_2607_12940.moserForm`: the interpolating two-form `ω_t = t • Ω + (1 - t) • σ`.
* `Papers.arxiv_2607_12940.moserForm_eval₂_J_ge_norm_sq`: quantitative tameness bound
  `‖v‖ ^ 2 ≤ ω_t(v, J v)` for `t ∈ [0, 1]`.
* `Papers.arxiv_2607_12940.tames_moserForm`, `Papers.arxiv_2607_12940.isClosed_moserForm`,
  `Papers.arxiv_2607_12940.isNondegenerate_moserForm`,
  `Papers.arxiv_2607_12940.isSymplectic_moserForm`: tameness, closedness, nondegeneracy, and
  symplecticity of `ω_t` for `t ∈ [0, 1]`.
* `Papers.arxiv_2607_12940.moserVectorField`,
  `Papers.arxiv_2607_12940.moserForm_eval₂_moserVectorField`,
  `Papers.arxiv_2607_12940.interior_moserVectorField`,
  `Papers.arxiv_2607_12940.norm_moserVectorField_le`: the Moser vector field `v_t` solving
  `ι_{v_t} ω_t = λ - θ` and satisfying `‖v_t(x)‖ ≤ 4 * dist p x` on `t ∈ [0, 1]`.
* `Papers.arxiv_2607_12940.exists_symplectomorphism_distSqLeviTwoForm`: Proposition `prop:moser`,
  producing `Φ : M ≃ₘ⟮I, I⟯ M` with `Φ^* Ω = σ`.

## Source correspondence

* Section 2.3, Proposition `prop:moser` (L611–627 of `hadamard_arxiv.tex`): `moserForm`,
  `moserForm_eval₂_J_ge_norm_sq`, `isSymplectic_moserForm`, `moserVectorField`,
  `norm_moserVectorField_le`, `exists_symplectomorphism_distSqLeviTwoForm`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Bundle CovariantDerivative Filter Manifold RiemannianGeometry Set TauCeti TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold Topology

namespace Papers.arxiv_2607_12940

/-- Helper: `s(t) = Real.smoothTransition t` always lies in `Icc (0 : ℝ) 1`. -/
private theorem smoothTransition_mem_Icc (t : ℝ) :
    Real.smoothTransition t ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩

/-- Helper: `Real.smoothTransition` is `C^∞` as a manifold map `ℝ → ℝ`. -/
private theorem contMDiff_smoothTransition :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ Real.smoothTransition :=
  (contDiff_infty.mpr fun k ↦ Real.smoothTransition.contDiff (n := k)).contMDiff

/-- Helper: `deriv Real.smoothTransition` is `C^∞` as a manifold map `ℝ → ℝ`. -/
private theorem contMDiff_deriv_smoothTransition :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (deriv Real.smoothTransition) :=
  ((contDiff_infty.mpr fun k ↦ Real.smoothTransition.contDiff (n := k)).iterate_deriv 1).contMDiff

section MoserDeformation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [SimplyConnectedSpace M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]

/-! ### 1. Convex combination path `ω_t = t • Ω + (1 - t) • σ` -/

/-- The convex combination path `ω_t = t • Ω + (1 - t) • σ` interpolating between the given
symplectic form `σ` at `t = 0` and the squared-distance Levi form `Ω = distSqLeviTwoForm J hK p`
at `t = 1`. -/
def moserForm (σ : SmoothTwoForm I M) (J : SmoothAlmostComplexStructure I M)
    (hK : ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v ≤ 0)
    (p : M) (t : ℝ) : SmoothTwoForm I M :=
  t • distSqLeviTwoForm J hK p + (1 - t) • σ

/-- At `t = 0`, `moserForm` equals `σ`. -/
@[simp]
theorem moserForm_zero (σ : SmoothTwoForm I M) (J : SmoothAlmostComplexStructure I M)
    (hK : ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v ≤ 0)
    (p : M) :
    moserForm σ J hK p 0 = σ := by
  simp [moserForm]

/-- At `t = 1`, `moserForm` equals `distSqLeviTwoForm J hK p`. -/
@[simp]
theorem moserForm_one (σ : SmoothTwoForm I M) (J : SmoothAlmostComplexStructure I M)
    (hK : ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v ≤ 0)
    (p : M) :
    moserForm σ J hK p 1 = distSqLeviTwoForm J hK p := by
  simp [moserForm]

/-- Pointwise ordered-pair evaluation of `moserForm`. -/
theorem moserForm_eval₂ (σ : SmoothTwoForm I M) (J : SmoothAlmostComplexStructure I M)
    (hK : ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v ≤ 0)
    (p : M) (t : ℝ) (x : M) (u v : TangentSpace I x) :
    (moserForm σ J hK p t).eval₂ x u v =
      t * (distSqLeviTwoForm J hK p).eval₂ x u v + (1 - t) * σ.eval₂ x u v := by
  rw [moserForm, SmoothBundleForm.eval₂_add, SmoothForm.eval₂_smul, SmoothForm.eval₂_smul,
    smul_eq_mul, smul_eq_mul]

/-- **Quantitative tameness along the Moser path.** For every `t ∈ [0, 1]`, `x ∈ M`, and
`v ∈ T_x M`, `‖v‖ ^ 2 ≤ ω_t(v, J v)`. -/
theorem moserForm_eval₂_J_ge_norm_sq {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
    (hσ : σ.IsClosed)
    (hcompat : ∀ (x : M) (u v : TangentSpace I x), ⟪u, v⟫_ℝ = σ.eval₂ x u (J x v))
    (hK : ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v ≤ 0)
    (p : M) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (x : M) (v : TangentSpace I x) :
    ‖v‖ ^ 2 ≤ (moserForm σ J hK p t).eval₂ x v (J x v) := by
  rw [moserForm_eval₂]
  have hΩ := distSqLeviTwoForm_ge_four_mul_norm_sq hσ hcompat hK p x v
  have hσv : σ.eval₂ x v (J x v) = ‖v‖ ^ 2 := by
    rw [← hcompat, real_inner_self_eq_norm_sq]
  rw [hσv]
  nlinarith [ht.1, ht.2, sq_nonneg ‖v‖]

/-- Every form `ω_t` (`t : ℝ`) along `moserForm` is closed when `σ` is closed. -/
theorem isClosed_moserForm {σ : SmoothTwoForm I M} (hσ : σ.IsClosed)
    (J : SmoothAlmostComplexStructure I M)
    (hK : ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v ≤ 0)
    (p : M) (t : ℝ) :
    (moserForm σ J hK p t).IsClosed :=
  ((isClosed_distSqLeviTwoForm J hK p).smul t).add (hσ.smul (1 - t))

/-- For every `t ∈ [0, 1]`, `moserForm σ J hK p t` tames `J`. -/
theorem tames_moserForm {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
    (hσ : σ.IsClosed)
    (hcompat : ∀ (x : M) (u v : TangentSpace I x), ⟪u, v⟫_ℝ = σ.eval₂ x u (J x v))
    (hK : ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v ≤ 0)
    (p : M) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (moserForm σ J hK p t).Tames J := by
  rw [SmoothTwoForm.tames_iff]
  intro x v hv
  have hpos : 0 < ‖v‖ ^ 2 := by positivity
  exact hpos.trans_le (moserForm_eval₂_J_ge_norm_sq hσ hcompat hK p ht x v)

/-- For every `t ∈ [0, 1]`, `moserForm σ J hK p t` is fiberwise nondegenerate. -/
theorem isNondegenerate_moserForm {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
    (hσ : σ.IsClosed)
    (hcompat : ∀ (x : M) (u v : TangentSpace I x), ⟪u, v⟫_ℝ = σ.eval₂ x u (J x v))
    (hK : ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v ≤ 0)
    (p : M) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (moserForm σ J hK p t).IsNondegenerate :=
  (tames_moserForm hσ hcompat hK p ht).isNondegenerate

/-- For every `t ∈ [0, 1]`, `moserForm σ J hK p t` is a symplectic form on `M`. -/
theorem isSymplectic_moserForm {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
    (hσ : σ.IsClosed)
    (hcompat : ∀ (x : M) (u v : TangentSpace I x), ⟪u, v⟫_ℝ = σ.eval₂ x u (J x v))
    (hK : ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v ≤ 0)
    (p : M) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (moserForm σ J hK p t).IsSymplectic :=
  ⟨isClosed_moserForm hσ J hK p t, isNondegenerate_moserForm hσ hcompat hK p ht⟩

/-! ### 2. Pointwise Moser vector field `v_t` and linear-growth estimate -/

/-- The Moser vector field `v_t` obtained by reflecting `λ - θ` across `ω_t`, where
`λ = moserPrimitive σ hK p` and `θ = distSqPrimitive J hK p`. -/
def moserVectorField (σ : SmoothTwoForm I M) (J : SmoothAlmostComplexStructure I M)
    (hK : ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v ≤ 0)
    (p : M) (t : ℝ) (x : M) : TangentSpace I x :=
  (SmoothTwoForm.flat (moserForm σ J hK p t) x).inverse
    (SmoothForm.degreeOneEquiv (moserPrimitive σ hK p - distSqPrimitive J hK p) x)

/-- For `t ∈ [0, 1]`, contracting `ω_t` with `moserVectorField` evaluates to `λ - θ` on every
tangent vector `w`. -/
theorem moserForm_eval₂_moserVectorField {σ : SmoothTwoForm I M}
    {J : SmoothAlmostComplexStructure I M}
    (hσ : σ.IsClosed)
    (hcompat : ∀ (x : M) (u v : TangentSpace I x), ⟪u, v⟫_ℝ = σ.eval₂ x u (J x v))
    (hK : ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v ≤ 0)
    (p : M) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (x : M) (w : TangentSpace I x) :
    (moserForm σ J hK p t).eval₂ x (moserVectorField σ J hK p t x) w =
      (moserPrimitive σ hK p - distSqPrimitive J hK p).1 x ![w] := by
  have hinv := (isNondegenerate_moserForm hσ hcompat hK p ht).isInvertible_flat x
  rw [← SmoothTwoForm.flat_apply, moserVectorField, hinv.self_apply_inverse,
    SmoothForm.degreeOneEquiv_apply_apply_vec]

/-- For `t ∈ [0, 1]`, `moserVectorField σ J hK p t` is a `C^∞` vector field on `M` whose interior
product with `ω_t` is `(λ - θ).1`. -/
theorem interior_moserVectorField {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
    (hσ : σ.IsClosed)
    (hcompat : ∀ (x : M) (u v : TangentSpace I x), ⟪u, v⟫_ℝ = σ.eval₂ x u (J x v))
    (hK : ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v ≤ 0)
    (p : M) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ContMDiff I I.tangent ∞
        (fun x : M ↦ (⟨x, moserVectorField σ J hK p t x⟩ : TangentBundle I M)) ∧
      RoughForm.interior (moserVectorField σ J hK p t) (moserForm σ J hK p t).1 =
        (moserPrimitive σ hK p - distSqPrimitive J hK p).1 := by
  have hnd := isNondegenerate_moserForm hσ hcompat hK p ht
  let V := hnd.interiorEquiv.symm (moserPrimitive σ hK p - distSqPrimitive J hK p)
  have hV_eq : (V : (x : M) → TangentSpace I x) = moserVectorField σ J hK p t :=
    funext fun x ↦ hnd.interiorEquiv_symm_apply _ x
  refine ⟨hV_eq ▸ V.contMDiff, ?_⟩
  rw [← hV_eq, ← SmoothTwoForm.coe_interiorₗ, hnd.interiorₗ_interiorEquiv_symm]

/-- **Moser vector field linear-growth bound.** For all `t ∈ [0, 1]` and `x ∈ M`,
`‖v_t(x)‖ ≤ 4 * dist p x`. -/
theorem norm_moserVectorField_le {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
    (hσ : σ.IsClosed)
    (hcompat : ∀ (x : M) (u v : TangentSpace I x), ⟪u, v⟫_ℝ = σ.eval₂ x u (J x v))
    (hK : ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v ≤ 0)
    (p : M) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (x : M) :
    ‖moserVectorField σ J hK p t x‖ ≤ 4 * dist p x := by
  set vx := moserVectorField σ J hK p t x
  by_cases hvx : vx = 0
  · rw [hvx, norm_zero]
    positivity
  · have hpos : 0 < ‖vx‖ := norm_pos_iff.mpr hvx
    have hlow := moserForm_eval₂_J_ge_norm_sq hσ hcompat hK p ht x vx
    rw [moserForm_eval₂_moserVectorField hσ hcompat hK p ht x (J x vx)] at hlow
    have hupp := abs_moserPrimitive_sub_distSqPrimitive_le hcompat hK p x (J x vx)
    rw [norm_J hcompat x vx] at hupp
    have hle : ‖vx‖ ^ 2 ≤ (4 * dist p x) * ‖vx‖ :=
      calc ‖vx‖ ^ 2
          ≤ (moserPrimitive σ hK p - distSqPrimitive J hK p).1 x ![J x vx] := hlow
        _ ≤ |(moserPrimitive σ hK p - distSqPrimitive J hK p).1 x ![J x vx]| := le_abs_self _
        _ ≤ 4 * dist p x * ‖vx‖ := hupp
    nlinarith

/-! ### 3. Smooth time-reparametrization on `ℝ × M` and Proposition `prop:moser` -/

/-- Helper: the reparametrized two-form on `ℝ × M` whose time-`t` slice is
`moserForm σ J hK p (Real.smoothTransition t)`. -/
private def reparamMoserForm (σ : SmoothTwoForm I M) (J : SmoothAlmostComplexStructure I M)
    (hK : ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v ≤ 0)
    (p : M) : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) ℝ 2 :=
  SmoothForm.funSMulₗ
      (⟨fun q : ℝ × M ↦ Real.smoothTransition q.1,
        contMDiff_smoothTransition.comp contMDiff_fst⟩ : C^∞⟮𝓘(ℝ, ℝ).prod I, ℝ × M; ℝ⟯)
      (SmoothForm.mpullback Prod.snd contMDiff_snd (distSqLeviTwoForm J hK p)) +
    SmoothForm.funSMulₗ
      (⟨fun q : ℝ × M ↦ 1 - Real.smoothTransition q.1,
        contMDiff_const.sub (contMDiff_smoothTransition.comp contMDiff_fst)⟩ :
        C^∞⟮𝓘(ℝ, ℝ).prod I, ℝ × M; ℝ⟯)
      (SmoothForm.mpullback Prod.snd contMDiff_snd σ)

/-- Helper: pulling back `reparamMoserForm` along the slice `Prod.mk t : M → ℝ × M` yields
`moserForm σ J hK p (Real.smoothTransition t)`. -/
private theorem mpullback_prodMk_reparamMoserForm (σ : SmoothTwoForm I M)
    (J : SmoothAlmostComplexStructure I M)
    (hK : ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v ≤ 0)
    (p : M) (t : ℝ) :
    TauCeti.mpullback I (𝓘(ℝ, ℝ).prod I) (Prod.mk t) (reparamMoserForm σ J hK p).1 =
      (moserForm σ J hK p (Real.smoothTransition t)).1 := by
  let g₁ : C^∞⟮𝓘(ℝ, ℝ).prod I, ℝ × M; ℝ⟯ :=
    ⟨fun q : ℝ × M ↦ Real.smoothTransition q.1, contMDiff_smoothTransition.comp contMDiff_fst⟩
  let g₂ : C^∞⟮𝓘(ℝ, ℝ).prod I, ℝ × M; ℝ⟯ :=
    ⟨fun q : ℝ × M ↦ 1 - Real.smoothTransition q.1,
      contMDiff_const.sub (contMDiff_smoothTransition.comp contMDiff_fst)⟩
  let φ₁ : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) ℝ 2 :=
    SmoothForm.mpullback (I := 𝓘(ℝ, ℝ).prod I) (I' := I) Prod.snd contMDiff_snd
      (distSqLeviTwoForm J hK p)
  let φ₂ : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) ℝ 2 :=
    SmoothForm.mpullback (I := 𝓘(ℝ, ℝ).prod I) (I' := I) Prod.snd contMDiff_snd σ
  have hι : MDifferentiable I (𝓘(ℝ, ℝ).prod I) (Prod.mk t : M → ℝ × M) :=
    (contMDiff_const.prodMk contMDiff_id : ContMDiff I (𝓘(ℝ, ℝ).prod I) ∞
      (Prod.mk t : M → ℝ × M)).mdifferentiable (by simp)
  have hcomp : (Prod.snd : ℝ × M → M) ∘ Prod.mk t = id := funext fun _ ↦ rfl
  have hp1 : TauCeti.mpullback I (𝓘(ℝ, ℝ).prod I) (Prod.mk t) φ₁.1 =
      (distSqLeviTwoForm J hK p).1 := by
    rw [SmoothForm.coe_mpullback, ← TauCeti.mpullback_comp hι mdifferentiable_snd, hcomp,
      TauCeti.mpullback_id]
  have hp2 : TauCeti.mpullback I (𝓘(ℝ, ℝ).prod I) (Prod.mk t) φ₂.1 = σ.1 := by
    rw [SmoothForm.coe_mpullback, ← TauCeti.mpullback_comp hι mdifferentiable_snd, hcomp,
      TauCeti.mpullback_id]
  have hs1 : ∀ (x : M) (v : Fin 2 → TangentSpace I x),
      TauCeti.mpullback I (𝓘(ℝ, ℝ).prod I) (Prod.mk t) (SmoothForm.funSMulₗ g₁ φ₁).1 x v =
        Real.smoothTransition t • (distSqLeviTwoForm J hK p).1 x v := fun x v ↦ by
    rw [TauCeti.mpullback_apply, SmoothForm.coe_funSMulₗ, ContinuousAlternatingMap.smul_apply,
      ← TauCeti.mpullback_apply, hp1]
    rfl
  have hs2 : ∀ (x : M) (v : Fin 2 → TangentSpace I x),
      TauCeti.mpullback I (𝓘(ℝ, ℝ).prod I) (Prod.mk t) (SmoothForm.funSMulₗ g₂ φ₂).1 x v =
        (1 - Real.smoothTransition t) • σ.1 x v := fun x v ↦ by
    rw [TauCeti.mpullback_apply, SmoothForm.coe_funSMulₗ, ContinuousAlternatingMap.smul_apply,
      ← TauCeti.mpullback_apply, hp2]
    rfl
  have hsum : (reparamMoserForm σ J hK p).1 =
      (SmoothForm.funSMulₗ g₁ φ₁).1 + (SmoothForm.funSMulₗ g₂ φ₂).1 :=
    SmoothForm.add_toRoughForm _ _
  have hmoser : (moserForm σ J hK p (Real.smoothTransition t)).1 =
      Real.smoothTransition t • (distSqLeviTwoForm J hK p).1 +
        (1 - Real.smoothTransition t) • σ.1 := by
    rw [moserForm, SmoothForm.add_toRoughForm, SmoothForm.smul_toRoughForm,
      SmoothForm.smul_toRoughForm]
  rw [hsum, TauCeti.mpullback_add, hmoser]
  funext x
  refine ContinuousAlternatingMap.ext fun v ↦ ?_
  simp only [Pi.add_apply, Pi.smul_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply, hs1 x v, hs2 x v]

/-- Helper: time derivative of the slices of `reparamMoserForm`. -/
private theorem mpullback_prodMk_timeDeriv_reparamMoserForm (σ : SmoothTwoForm I M)
    (J : SmoothAlmostComplexStructure I M)
    (hK : ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v ≤ 0)
    (p : M) (t : ℝ) (x : M) :
    TauCeti.mpullback I (𝓘(ℝ, ℝ).prod I) (Prod.mk t)
        (mlieDerivForm (fun _ ↦ ((1 : ℝ), (0 : E))) (reparamMoserForm σ J hK p).1) x =
      deriv Real.smoothTransition t • ((distSqLeviTwoForm J hK p).1 x - σ.1 x) := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  have hd1 := SmoothForm.hasDerivAt_mpullback_prodMk_timeDeriv (reparamMoserForm σ J hK p) t x
  simp only [SmoothForm.coe_mpullback, SmoothForm.coe_timeDeriv,
    mpullback_prodMk_reparamMoserForm] at hd1
  have hs_d : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition t) t :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero t).hasDerivAt
  have h1ms_d : HasDerivAt (fun u : ℝ ↦ 1 - Real.smoothTransition u)
      (-deriv Real.smoothTransition t) t := by
    convert (hasDerivAt_const t (1 : ℝ)).sub hs_d using 1
    ring
  have hd2 : HasDerivAt
      (fun u : ℝ ↦ Real.smoothTransition u • (distSqLeviTwoForm J hK p).1 x +
        (1 - Real.smoothTransition u) • σ.1 x)
      (deriv Real.smoothTransition t • (distSqLeviTwoForm J hK p).1 x +
        (-deriv Real.smoothTransition t) • σ.1 x) t :=
    (hs_d.smul_const ((distSqLeviTwoForm J hK p).1 x)).add (h1ms_d.smul_const (σ.1 x))
  have hfun : (fun u : ℝ ↦ (moserForm σ J hK p (Real.smoothTransition u)).1 x) =
      fun u : ℝ ↦ Real.smoothTransition u • (distSqLeviTwoForm J hK p).1 x +
        (1 - Real.smoothTransition u) • σ.1 x := by
    funext u
    rw [moserForm, SmoothForm.add_toRoughForm, SmoothForm.smul_toRoughForm,
      SmoothForm.smul_toRoughForm]
    rfl
  rw [hfun] at hd1
  rw [hd1.unique hd2, neg_smul, ← sub_eq_add_neg, smul_sub]

/-- Helper: the reparametrized time-dependent Moser vector field
`X(t, x) = s'(t) • v_{s(t)}(x)` on `ℝ × M`. -/
private def reparamMoserField (σ : SmoothTwoForm I M) (J : SmoothAlmostComplexStructure I M)
    (hK : ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v ≤ 0)
    (p : M) (t : ℝ) (x : M) : TangentSpace I x :=
  deriv Real.smoothTransition t • moserVectorField σ J hK p (Real.smoothTransition t) x

/-- Helper: joint `C^∞` smoothness of `reparamMoserField` on `ℝ × M`. -/
private theorem contMDiff_reparamMoserField {σ : SmoothTwoForm I M}
    {J : SmoothAlmostComplexStructure I M}
    (hσ : σ.IsClosed)
    (hcompat : ∀ (x : M) (u v : TangentSpace I x), ⟪u, v⟫_ℝ = σ.eval₂ x u (J x v))
    (hK : ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v ≤ 0)
    (p : M) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ∞
      (fun q : ℝ × M ↦ (⟨q.2, reparamMoserField σ J hK p q.1 q.2⟩ : TangentBundle I M)) := by
  let Ω := distSqLeviTwoForm J hK p
  have hs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M ↦ Real.smoothTransition q.1) :=
    contMDiff_smoothTransition.comp contMDiff_fst
  have h1ms : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M ↦ 1 - Real.smoothTransition q.1) :=
    contMDiff_const.sub hs
  have hds : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M ↦ deriv Real.smoothTransition q.1) :=
    contMDiff_deriv_smoothTransition.comp contMDiff_fst
  have hΩ_flat : ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) q.2
        (SmoothTwoForm.flat Ω q.2)) :=
    (SmoothTwoForm.contMDiff_flat Ω).comp contMDiff_snd
  have hσ_flat : ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) q.2
        (SmoothTwoForm.flat σ q.2)) :=
    (SmoothTwoForm.contMDiff_flat σ).comp contMDiff_snd
  have hflat_lin : ∀ q : ℝ × M,
      SmoothTwoForm.flat (moserForm σ J hK p (Real.smoothTransition q.1)) q.2 =
        Real.smoothTransition q.1 • SmoothTwoForm.flat Ω q.2 +
          (1 - Real.smoothTransition q.1) • SmoothTwoForm.flat σ q.2 := fun q ↦ by
    ext u v
    simp only [add_apply, smul_apply, SmoothTwoForm.flat_apply, moserForm_eval₂, smul_eq_mul, Ω]
  have hsΩ_flat : ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) q.2
        (Real.smoothTransition q.1 • SmoothTwoForm.flat Ω q.2)) :=
    hs.smul_totalSpace hΩ_flat
  have hsσ_flat : ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) q.2
        ((1 - Real.smoothTransition q.1) • SmoothTwoForm.flat σ q.2)) :=
    h1ms.smul_totalSpace hσ_flat
  have hflat_along : ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) q.2
        (SmoothTwoForm.flat (moserForm σ J hK p (Real.smoothTransition q.1)) q.2)) :=
    (hsΩ_flat.add_sectionAlong (b := Prod.snd) hsσ_flat).congr fun q ↦
      congrArg (TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) q.2) (hflat_lin q)
  have hinv_along : ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, (E →L[ℝ] ℝ) →L[ℝ] E)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' ((E →L[ℝ] ℝ) →L[ℝ] E)
        (E := fun x : M ↦ (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] TangentSpace I x) q.2
        (SmoothTwoForm.flat (moserForm σ J hK p (Real.smoothTransition q.1)) q.2).inverse) :=
    ContMDiff.clm_bundle_inverse (F₁ := E) (E₁ := TangentSpace I) (F₂ := E →L[ℝ] ℝ)
      (E₂ := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) (b := Prod.snd)
      (ϕ := fun q : ℝ × M ↦
        SmoothTwoForm.flat (moserForm σ J hK p (Real.smoothTransition q.1)) q.2)
      hflat_along fun q ↦
        (isNondegenerate_moserForm hσ hcompat hK p (smoothTransition_mem_Icc q.1)).isInvertible_flat
          q.2
  have hcov_along : ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) q.2
        (SmoothForm.degreeOneEquiv (moserPrimitive σ hK p - distSqPrimitive J hK p) q.2)) :=
    (SmoothForm.degreeOneEquiv (moserPrimitive σ hK p - distSqPrimitive J hK p)).contMDiff.comp
      contMDiff_snd
  have hv_along : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ∞
      (fun q : ℝ × M ↦ (⟨q.2, moserVectorField σ J hK p (Real.smoothTransition q.1) q.2⟩ :
        TangentBundle I M)) :=
    hinv_along.clm_bundle_apply (b := Prod.snd) hcov_along
  exact hds.smul_totalSpace hv_along

/-- **Moser deformation between `(M, σ)` and `(M, Ω)`.** On a simply connected complete almost
Kähler manifold `(M, σ, J, g)` of nonpositive sectional curvature, there exists a global `C^∞`
diffeomorphism `Φ : M ≃ₘ⟮I, I⟯ M` pulling back `Ω = distSqLeviTwoForm J hK p` to `σ`, so
`(M, σ)` is symplectomorphic to `(M, Ω)`. -/
theorem exists_symplectomorphism_distSqLeviTwoForm
    {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
    (hσ : σ.IsClosed)
    (hcompat : ∀ (x : M) (u v : TangentSpace I x), ⟪u, v⟫_ℝ = σ.eval₂ x u (J x v))
    (hK : ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v ≤ 0)
    (p : M) :
    ∃ Φ : M ≃ₘ⟮I, I⟯ M,
      SmoothForm.mpullback Φ Φ.contMDiff (distSqLeviTwoForm J hK p) = σ := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let X := reparamMoserField σ J hK p
  have hX_smooth : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ∞
      (fun q : ℝ × M ↦ (⟨q.2, X q.1 q.2⟩ : TangentBundle I M)) :=
    contMDiff_reparamMoserField hσ hcompat hK p
  -- Global linear growth of `X` and completeness of its suspension.
  obtain ⟨L, hL_deriv⟩ := Real.smoothTransition.exists_forall_norm_deriv_le
  let A : ℝ := max L 0 * 4
  have hA_nonneg : 0 ≤ A := by positivity
  have hX_bound : ∀ (t : ℝ) (x : M), ‖X t x‖ ≤ A * dist p x := fun t x ↦ by
    dsimp only [X, reparamMoserField, A]
    rw [norm_smul]
    have hd : ‖deriv Real.smoothTransition t‖ ≤ max L 0 :=
      (hL_deriv t).trans (le_max_left L 0)
    have hv := norm_moserVectorField_le hσ hcompat hK p (smoothTransition_mem_Icc t) x
    calc ‖deriv Real.smoothTransition t‖ *
            ‖moserVectorField σ J hK p (Real.smoothTransition t) x‖
        ≤ max L 0 * (4 * dist p x) :=
          mul_le_mul hd hv (norm_nonneg _) (le_max_right L 0)
      _ = max L 0 * 4 * dist p x := by ring
  have hc : IsCompleteVectorField (timeDependentSuspensionField X) :=
    isCompleteVectorField_timeDependentSuspensionField_of_norm_le_mul_dist
      (hX_smooth.of_le (by simp)) hA_nonneg hX_bound
  -- Vanishing of the Moser rate `ι_t^* L_{∂_t} α + L_{X_t} α_t = 0` at every `t ∈ ℝ`.
  let α := reparamMoserForm σ J hK p
  have hα_c1 : ContMDiff (𝓘(ℝ, ℝ).prod I) ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, (ℝ × E) [⋀^Fin 2]→L[ℝ] ℝ)) 1
      (fun q ↦ TotalSpace.mk' ((ℝ × E) [⋀^Fin 2]→L[ℝ] ℝ) q (α.1 q)) :=
    α.contMDiff.of_le (by simp)
  have hrate : ∀ t : ℝ,
      TauCeti.mpullback I (𝓘(ℝ, ℝ).prod I) (Prod.mk t)
          (mlieDerivForm (fun _ ↦ ((1 : ℝ), (0 : E))) α.1) +
        mlieDerivForm (X t) (TauCeti.mpullback I (𝓘(ℝ, ℝ).prod I) (Prod.mk t) α.1) = 0 := by
    intro t
    have hslice := mpullback_prodMk_reparamMoserForm σ J hK p t
    obtain ⟨hv_smooth, hv_int⟩ := interior_moserVectorField hσ hcompat hK p
      (smoothTransition_mem_Icc t)
    have hXt_smooth : ContMDiff I I.tangent ∞
        (fun x : M ↦ (⟨x, X t x⟩ : TangentBundle I M)) :=
      (contMDiff_const (c := deriv Real.smoothTransition t)).smul_totalSpace hv_smooth
    have hcartan : mlieDerivForm (X t) (moserForm σ J hK p (Real.smoothTransition t)).1 =
        mextDeriv (RoughForm.interior (X t)
          (moserForm σ J hK p (Real.smoothTransition t)).1) :=
      SmoothForm.mlieDerivForm_eq_mextDeriv_interior (hXt_smooth.mdifferentiable (by simp))
        (isClosed_moserForm hσ J hK p (Real.smoothTransition t))
    have hint_Xt : RoughForm.interior (X t)
        (moserForm σ J hK p (Real.smoothTransition t)).1 =
        deriv Real.smoothTransition t •
          (moserPrimitive σ hK p - distSqPrimitive J hK p).1 := by
      change RoughForm.interior
        (fun x ↦ deriv Real.smoothTransition t •
          moserVectorField σ J hK p (Real.smoothTransition t) x)
        (moserForm σ J hK p (Real.smoothTransition t)).1 = _
      rw [RoughForm.interior_smul_field, hv_int]
      funext x
      rfl
    have hd_diff : mextDeriv (deriv Real.smoothTransition t •
        (moserPrimitive σ hK p - distSqPrimitive J hK p).1) =
        deriv Real.smoothTransition t • (σ.1 - (distSqLeviTwoForm J hK p).1) := by
      have hexact : mextDerivₗ I 1 (moserPrimitive σ hK p - distSqPrimitive J hK p) =
          σ - distSqLeviTwoForm J hK p := by
        rw [map_sub, mextDerivₗ_moserPrimitive hσ hK p, ← distSqLeviTwoForm_def]
      have hexact_val : mextDeriv (moserPrimitive σ hK p - distSqPrimitive J hK p).1 =
          σ.1 - (distSqLeviTwoForm J hK p).1 := by
        have h1 : (mextDerivₗ I 1 (moserPrimitive σ hK p - distSqPrimitive J hK p)).1 =
            (σ - distSqLeviTwoForm J hK p).1 := congrArg Subtype.val hexact
        rw [mextDerivₗ_apply] at h1
        have hsub : (σ - distSqLeviTwoForm J hK p).1 =
            σ.1 - (distSqLeviTwoForm J hK p).1 := by
          rw [sub_eq_add_neg, SmoothForm.add_toRoughForm, SmoothForm.neg_toRoughForm,
            ← sub_eq_add_neg]
        exact h1.trans hsub
      rw [mextDeriv_smul, hexact_val]
    funext x
    rw [Pi.add_apply, mpullback_prodMk_timeDeriv_reparamMoserForm σ J hK p t x, hslice, hcartan,
      hint_Xt, hd_diff]
    simp only [Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, smul_sub]
    abel
  -- Apply Moser's invariance theorem from `s = 0` to `t = 1`.
  have hflow_eq := mpullback_timeDependentFlowOf_mpullback_prodMk_eq
    (hX_smooth.of_le (by simp)) hc hα_c1 hrate 0 1
  rw [mpullback_prodMk_reparamMoserForm σ J hK p 1, Real.smoothTransition.one, moserForm_one,
    mpullback_prodMk_reparamMoserForm σ J hK p 0, Real.smoothTransition.zero,
    moserForm_zero] at hflow_eq
  let _ : IsManifold I (⊤ : ℕ∞) M := ‹IsManifold I ∞ M›
  let Φ : M ≃ₘ⟮I, I⟯ M := timeDependentFlowDiffeomorph hc (le_top : (1 : ℕ∞) ≤ ⊤) hX_smooth 0 1
  have hΦ_coe : (Φ : M → M) = timeDependentFlowOf X 0 1 :=
    funext fun x ↦ timeDependentFlowDiffeomorph_apply hc (le_top : (1 : ℕ∞) ≤ ⊤) hX_smooth 0 1 x
  refine ⟨Φ, Subtype.ext ?_⟩
  rw [SmoothForm.coe_mpullback, hΦ_coe]
  exact hflow_eq

end MoserDeformation

end Papers.arxiv_2607_12940
