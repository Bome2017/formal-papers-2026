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

public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import Papers.arxiv_2607_12940.Defs
public import TauCeti.Geometry.Manifold.DifferentialForm.LieDeriv
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
import TauCeti.Topology.Algebra.Module.Alternating.AlmostComplexType

/-!
# Tensorial Levi–Hessian identity and the Harvey–Lawson dictionary

This module formalizes two results from Dan Cristofaro-Gardiner's *The symplectic Hadamard
question* (`arXiv:2607.12940`, single staged version):

1. The direct tensorial derivation of the Levi–Hessian identity `\eqref{eqn:levi}` from the
   Appendix (`sec:AI`, L665–688): for any smooth real function `f` on an almost Kähler manifold
   `(M, ω, J, g)` with `ω` closed and `g(u, v) = ω(u, J v)`,
   `L_f(v, v) = Hess_g(f)(v, v) + Hess_g(f)(J v, J v)`.
2. The Harvey–Lawson complex Hessian dictionary `\eqref{eqn:language}` from Section 2.1.1
   (L542–562): on any almost complex manifold `(M, J)` and for any smooth real function `f`,
   `H(f)(v, v) = 2i (∂ ∂bar f)(v, J v) = L_f(v, v)`.

## Main declarations

* `Papers.arxiv_2607_12940.twistOneForm_eq_interior_mgradient`: `-(df ∘ J) = ι_{∇f} ω`.
* `Papers.arxiv_2607_12940.leviTwoForm_eq_lieDeriv_mgradient`: `-d(df ∘ J) = ℒ_{∇f} ω` via
  Cartan's magic formula for closed `ω`.
* `Papers.arxiv_2607_12940.inner_leviCivitaConnection_J_eq`: differentiating
  `g(V, V) = g(J V, J V)` along `X` yields `g(∇_X (J V), J V) = g(∇_X V, V)`.
* `Papers.arxiv_2607_12940.lieDeriv_eval₂_J_eq_bracketed_add_hessian`: the bracketed identity
  `\eqref{eqn:bracketed}` expressing `(ℒ_X ω)(V, J V)` via Levi-Civita covariant derivatives.
* `Papers.arxiv_2607_12940.leviForm_self_eq_hessian_add`: the Levi–Hessian identity
  `\eqref{eqn:levi}` for any smooth real function `f`.
* `Papers.arxiv_2607_12940.harveyLawsonRealForm_eq_leviForm`: the Harvey–Lawson complex
  Hessian dictionary `\eqref{eqn:language}` on any smooth almost complex manifold.

## Source correspondence

* Appendix (`sec:AI`, L665–688 of `hadamard_arxiv.tex`), `\eqref{eqn:bracketed}` and
  `\eqref{eqn:levi}` (L514–518): `twistOneForm_eq_interior_mgradient`,
  `leviTwoForm_eq_lieDeriv_mgradient`, `inner_leviCivitaConnection_J_eq`,
  `lieDeriv_eval₂_J_eq_bracketed_add_hessian`, and `leviForm_self_eq_hessian_add`.
* Section 2.1.1 (L542–562), `\eqref{eqn:language}`: `harveyLawsonRealForm_eq_leviForm`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Bundle TauCeti
open scoped ContDiff InnerProductSpace Manifold

namespace Papers.arxiv_2607_12940

/-! ### Appendix: tensorial derivation of the Levi–Hessian identity -/

section TensorialLeviHessian

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}

/-- On a compatible triple `(σ, J, g)` with `g(u, v) = σ(u, J v)`, the twisted one-form
`-(df ∘ J)` equals the interior product `ι_{∇f} σ` of `σ` with the Riemannian gradient `∇f`. -/
theorem twistOneForm_eq_interior_mgradient
    (hcompat : ∀ (x : M) (u v : TangentSpace I x), ⟪u, v⟫_ℝ = σ.eval₂ x u (J x v))
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) :
    (twistOneForm J hf).1 = RoughForm.interior (Manifold.mgradient I f) σ.1 := by
  funext x
  ext v
  rw [twistOneForm_eval, RoughForm.interior_apply]
  have hvec : Matrix.vecCons (Manifold.mgradient I f x) v =
      ![Manifold.mgradient I f x, v 0] := by
    funext i
    fin_cases i <;> rfl
  rw [hvec, ← SmoothBundleForm.eval₂_apply, eval₂_eq_inner_J_left hcompat,
    inner_J_skew hcompat, Manifold.inner_mgradient]

variable [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- When `σ` is closed and `g(u, v) = σ(u, J v)`, Cartan's magic formula identifies the Levi
two-form `-d(df ∘ J)` with the Lie derivative `ℒ_{∇f} σ`. -/
theorem leviTwoForm_eq_lieDeriv_mgradient
    (hσ : σ.IsClosed)
    (hcompat : ∀ (x : M) (u v : TangentSpace I x), ⟪u, v⟫_ℝ = σ.eval₂ x u (J x v))
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) :
    (leviTwoForm J hf).1 = mlieDerivForm (Manifold.mgradient I f) σ.1 := by
  rw [leviTwoForm_toRoughForm, twistOneForm_eq_interior_mgradient hcompat hf]
  exact (SmoothForm.mlieDerivForm_eq_mextDeriv_interior
    (Manifold.mdifferentiable_mgradient (hf.of_le (by simp))) hσ).symm

/-- Differentiating `⟪J V, J V⟫_ℝ = ⟪V, V⟫_ℝ` along a vector field `X` via metric compatibility
of the Levi-Civita connection gives `⟪∇_X (J V), J V⟫_ℝ = ⟪∇_X V, V⟫_ℝ`. -/
theorem inner_leviCivitaConnection_J_eq
    (hcompat : ∀ (y : M) (u w : TangentSpace I y), ⟪u, w⟫_ℝ = σ.eval₂ y u (J y w))
    (X : (y : M) → TangentSpace I y) {V : (y : M) → TangentSpace I y} {x : M}
    (hV : MDifferentiableAt I I.tangent (fun y ↦ (V y : TangentBundle I M)) x) :
    ⟪CovariantDerivative.leviCivitaConnection I M (fun y ↦ J y (V y)) x (X x),
        J x (V x)⟫_ℝ =
      ⟪CovariantDerivative.leviCivitaConnection I M V x (X x), V x⟫_ℝ := by
  have hJV : MDifferentiableAt I I.tangent (fun y ↦ (J y (V y) : TangentBundle I M)) x :=
    J.mdifferentiableAt_apply (b := id) hV
  have hnorm : (fun y ↦ ⟪J y (V y), J y (V y)⟫_ℝ) = fun y ↦ ⟪V y, V y⟫_ℝ :=
    funext fun y ↦ inner_J_J hcompat y (V y) (V y)
  have h1 := (CovariantDerivative.isMetricCompatible_leviCivitaConnection I).mvfderiv_inner_eq
    X hJV hJV
  have h2 := (CovariantDerivative.isMetricCompatible_leviCivitaConnection I).mvfderiv_inner_eq
    X hV hV
  dsimp only [Function.comp_def] at h1 h2
  rw [hnorm] at h1
  rw [real_inner_comm (CovariantDerivative.leviCivitaConnection I M
    (fun y ↦ J y (V y)) x (X x))] at h1
  rw [real_inner_comm (CovariantDerivative.leviCivitaConnection I M V x (X x))] at h2
  linarith

/-- For a compatible triple `(σ, J, g)` and vector fields `X`, `V` differentiable at `x`,
evaluating the Lie derivative `ℒ_X σ` on `(V, J V)` gives
`(⟪∇_X V, V⟫ - ⟪∇_X (J V), J V⟫) + ⟪∇_V X, V⟫ + ⟪∇_{J V} X, J V⟫`. -/
theorem lieDeriv_eval₂_J_eq_bracketed_add_hessian
    (hcompat : ∀ (y : M) (u w : TangentSpace I y), ⟪u, w⟫_ℝ = σ.eval₂ y u (J y w))
    {X V : (y : M) → TangentSpace I y} {x : M}
    (hX : MDifferentiableAt I I.tangent (fun y ↦ (X y : TangentBundle I M)) x)
    (hV : MDifferentiableAt I I.tangent (fun y ↦ (V y : TangentBundle I M)) x) :
    mlieDerivForm X σ.1 x ![V x, J x (V x)] =
      (⟪CovariantDerivative.leviCivitaConnection I M V x (X x), V x⟫_ℝ -
        ⟪CovariantDerivative.leviCivitaConnection I M (fun y ↦ J y (V y)) x (X x),
          J x (V x)⟫_ℝ) +
      ⟪CovariantDerivative.leviCivitaConnection I M X x (V x), V x⟫_ℝ +
      ⟪CovariantDerivative.leviCivitaConnection I M X x (J x (V x)), J x (V x)⟫_ℝ := by
  have hJV : MDifferentiableAt I I.tangent (fun y ↦ (J y (V y) : TangentBundle I M)) x :=
    J.mdifferentiableAt_apply (b := id) hV
  let Y : Fin 2 → (y : M) → TangentSpace I y := ![V, fun y ↦ J y (V y)]
  have hY : ∀ i, MDifferentiableAt I I.tangent (fun y ↦ (Y i y : TangentBundle I M)) x := by
    intro i
    fin_cases i
    · exact hV
    · exact hJV
  have hlie := mlieDerivForm_apply_vectorField (V := X) (φ := σ.1) (X := Y)
    (σ.mdifferentiableAt x) hY
  have htuple (y : M) : (Y · y) = ![V y, J y (V y)] := by
    funext i
    fin_cases i <;> rfl
  have hupd0 : Function.update ![V x, J x (V x)] 0 (VectorField.mlieBracket I X V x) =
      ![VectorField.mlieBracket I X V x, J x (V x)] := by
    funext i
    fin_cases i <;> rfl
  have hupd1 : Function.update ![V x, J x (V x)] 1
      (VectorField.mlieBracket I X (fun y ↦ J y (V y)) x) =
      ![V x, VectorField.mlieBracket I X (fun y ↦ J y (V y)) x] := by
    funext i
    fin_cases i <;> rfl
  have hfun : (fun y ↦ σ.1 y ![V y, J y (V y)]) = fun y ↦ ⟪V y, V y⟫_ℝ :=
    funext fun y ↦ by rw [← SmoothBundleForm.eval₂_apply, ← hcompat]
  simp only [htuple, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Y, hupd0, hupd1, hfun] at hlie
  have hmet := (CovariantDerivative.isMetricCompatible_leviCivitaConnection I).mvfderiv_inner_eq
    X hV hV
  have htorV : VectorField.mlieBracket I X V x =
      CovariantDerivative.leviCivitaConnection I M V x (X x) -
        CovariantDerivative.leviCivitaConnection I M X x (V x) := by
    have h0 := CovariantDerivative.torsion_apply
      (CovariantDerivative.leviCivitaConnection I M) hX hV
    rw [CovariantDerivative.torsion_leviCivitaConnection_eq_zero I] at h0
    exact (sub_eq_zero.mp (by simpa using h0.symm)).symm
  have htorJV : VectorField.mlieBracket I X (fun y ↦ J y (V y)) x =
      CovariantDerivative.leviCivitaConnection I M (fun y ↦ J y (V y)) x (X x) -
        CovariantDerivative.leviCivitaConnection I M X x (J x (V x)) := by
    have h0 := CovariantDerivative.torsion_apply
      (CovariantDerivative.leviCivitaConnection I M) hX hJV
    rw [CovariantDerivative.torsion_leviCivitaConnection_eq_zero I] at h0
    exact (sub_eq_zero.mp (by simpa using h0.symm)).symm
  have hσ0 : σ.1 x ![VectorField.mlieBracket I X V x, J x (V x)] =
      ⟪VectorField.mlieBracket I X V x, V x⟫_ℝ := by
    rw [← SmoothBundleForm.eval₂_apply, ← hcompat]
  have hσ1 : σ.1 x ![V x, VectorField.mlieBracket I X (fun y ↦ J y (V y)) x] =
      ⟪VectorField.mlieBracket I X (fun y ↦ J y (V y)) x, J x (V x)⟫_ℝ := by
    rw [← SmoothBundleForm.eval₂_apply, eval₂_eq_inner_J_left hcompat, real_inner_comm]
  rw [hσ0, hσ1, htorV, htorJV, inner_sub_left, inner_sub_left] at hlie
  dsimp only [Function.comp_def] at hmet hlie ⊢
  rw [real_inner_comm (CovariantDerivative.leviCivitaConnection I M V x (X x))] at hmet
  linarith

/-- **Levi–Hessian identity on an almost Kähler manifold.** For any smooth real function `f`,
closed two-form `σ`, and smooth almost complex structure `J` inducing the Riemannian metric via
`g(u, v) = σ(u, J v)`, the diagonal Levi form equals the `J`-Hermitianized Riemannian Hessian:
`L_f(v, v) = Hess_g(f)(v, v) + Hess_g(f)(J v, J v)`. -/
theorem leviForm_self_eq_hessian_add
    (hσ : σ.IsClosed)
    (hcompat : ∀ (y : M) (u w : TangentSpace I y), ⟪u, w⟫_ℝ = σ.eval₂ y u (J y w))
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (x : M) (v : TangentSpace I x) :
    leviForm J hf x v v =
      Manifold.hessian I f x v v + Manifold.hessian I f x (J x v) (J x v) := by
  rw [leviForm_apply, SmoothBundleForm.eval₂_apply,
    leviTwoForm_eq_lieDeriv_mgradient hσ hcompat hf]
  let V : (y : M) → TangentSpace I y := FiberBundle.extend E v
  have hV : MDifferentiableAt I I.tangent (fun y ↦ (V y : TangentBundle I M)) x :=
    FiberBundle.mdifferentiableAt_extend I E v
  have hX : MDifferentiableAt I I.tangent
      (fun y ↦ (Manifold.mgradient I f y : TangentBundle I M)) x :=
    (Manifold.mdifferentiable_mgradient (hf.of_le (by simp))) x
  have hbr := lieDeriv_eval₂_J_eq_bracketed_add_hessian hcompat hX hV
  have hcancel := inner_leviCivitaConnection_J_eq hcompat (Manifold.mgradient I f) hV
  have hVx : V x = v := FiberBundle.extend_apply_self E v
  rw [hcancel, sub_self, zero_add, hVx] at hbr
  rw [hbr, Manifold.hessian_def, Manifold.hessian_def]

end TensorialLeviHessian

/-! ### Harvey–Lawson complex Hessian dictionary -/

section HarveyLawson

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- On pairs `(v, J v)`, any complex smooth two-form agrees with its `(1, 1)`-type projection
because the anti-invariant `(2, 0) + (0, 2)` part vanishes on `(v, J v)`. -/
private lemma typeProjection_one_one_eval₂_J_self
    (J : SmoothAlmostComplexStructure I M) (η : SmoothForm I M ℂ 2)
    (x : M) (v : TangentSpace I x) :
    (J.typeProjection 1 1 η).eval₂ x v (J x v) = η.eval₂ x v (J x v) := by
  rw [SmoothBundleForm.eval₂_apply, SmoothAlmostComplexStructure.coe_typeProjection,
    ContinuousLinearMap.typeProjection_one_one_apply (J.apply_apply x), smul_eq_mul,
    ← SmoothBundleForm.eval₂_apply, ← SmoothBundleForm.eval₂_apply]
  rw [show J.toEndomorphism x v = J x v from rfl,
    show J.toEndomorphism x (J x v) = J x (J x v) from rfl,
    SmoothAlmostComplexStructure.apply_apply, SmoothBundleForm.eval₂_neg_right,
    ← SmoothBundleForm.eval₂_swap]
  ring

/-- **Harvey–Lawson dictionary.** On any smooth almost complex manifold `(M, J)` and for any
smooth real function `f`, the real form `H(f)(v, v) = 2i (∂ ∂bar f)(v, J v)` of the
Harvey–Lawson complex Hessian agrees with the Levi form `L_f(v, v) = -d(df ∘ J)(v, J v)`. -/
theorem harveyLawsonRealForm_eq_leviForm (J : SmoothAlmostComplexStructure I M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (x : M) (v : TangentSpace I x) :
    harveyLawsonRealForm J hf x v = (leviForm J hf x v v : ℂ) := by
  let gR : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯ := ⟨f, hf⟩
  let gC : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯ :=
    ⟨fun y ↦ (f y : ℂ), Complex.ofRealCLM.contDiff.contMDiff.comp hf⟩
  let fR : SmoothForm I M ℝ 0 := SmoothForm.ofFunction gR
  let fC : SmoothForm I M ℂ 0 := SmoothForm.ofFunction gC
  have hfC_eq : fC = SmoothForm.mapCoeff Complex.ofRealCLM fR := by
    ext y w
    rw [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply]
    dsimp only [fC, fR]
    rw [SmoothForm.coe_ofFunction gC, SmoothForm.coe_ofFunction gR, RoughForm.ofFunction_apply,
      RoughForm.ofFunction_apply]
    rfl
  have hfR_zero : (fun y ↦ fR.1 y 0) = f := SmoothForm.ofFunction_apply_zero gR
  have hdfC_apply (y : M) (w : TangentSpace I y) :
      mvfderiv I (fun z ↦ fC.1 z 0) y w = (mvfderiv I f y w : ℂ) := by
    rw [← mextDerivₗ_zero_apply, hfC_eq, SmoothForm.mextDerivₗ_mapCoeff,
      SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, mextDerivₗ_zero_apply, hfR_zero]
    rfl
  -- First identity: `2i ∂bar f = i df - (df ∘ J)`.
  have h1form : (2 * Complex.I) • J.delBar fC =
      Complex.I • mextDerivₗ I 0 fC +
        SmoothForm.mapCoeff Complex.ofRealCLM (twistOneForm J hf) := by
    ext y w
    have hw : w = ![w 0] := by
      funext i
      fin_cases i
      rfl
    rw [hw, SmoothForm.smul_toRoughForm, SmoothForm.add_toRoughForm, SmoothForm.smul_toRoughForm,
      SmoothForm.coe_mapCoeff, Pi.smul_apply, Pi.add_apply, Pi.smul_apply,
      ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply, RoughForm.mapCoeff_apply,
      J.delBar_apply_apply, mextDerivₗ_zero_apply, hdfC_apply, hdfC_apply, twistOneForm_apply]
    simp only [smul_eq_mul, Complex.ofRealCLM_apply, Complex.ofReal_neg]
    calc
      2 * Complex.I * ((2 : ℂ)⁻¹ * (↑(mvfderiv I f y (w 0)) +
          Complex.I * ↑(mvfderiv I f y (J y (w 0)))))
        = Complex.I * ↑(mvfderiv I f y (w 0)) +
          (Complex.I * Complex.I) * ↑(mvfderiv I f y (J y (w 0))) := by ring
      _ = Complex.I * ↑(mvfderiv I f y (w 0)) + -↑(mvfderiv I f y (J y (w 0))) := by
          rw [Complex.I_mul_I]
          ring
  -- Second identity: `2i d(∂bar f) = -d(df ∘ J)` since `d² f = 0`.
  have h2form : (2 * Complex.I) • mextDerivₗ I 1 (J.delBar fC) =
      SmoothForm.mapCoeff Complex.ofRealCLM (leviTwoForm J hf) := by
    have hd := congrArg (mextDerivₗ I 1) h1form
    rw [SmoothForm.mextDerivₗ_smul, map_add, SmoothForm.mextDerivₗ_smul,
      SmoothForm.mextDerivₗ_mapCoeff, ← LinearMap.comp_apply, mextDerivₗ_comp_mextDerivₗ,
      LinearMap.zero_apply, smul_zero] at hd
    rw [hd, zero_add, leviTwoForm_def]
  -- Project to `(1, 1)`-forms and evaluate on `(v, J v)`.
  have hdel : J.del (J.delBar fC) = J.typeProjection 1 1 (mextDerivₗ I 1 (J.delBar fC)) :=
    ((SmoothForm.isOfType_zero_zero fC J).delBar).del_eq
  rw [harveyLawsonRealForm_def]
  change (2 * Complex.I) * (J.del (J.delBar fC)).eval₂ x v (J x v) = _
  rw [← smul_eq_mul, ← SmoothForm.eval₂_smul, hdel, ← map_smul, h2form,
    typeProjection_one_one_eval₂_J_self, SmoothBundleForm.eval₂_apply, SmoothForm.coe_mapCoeff,
    RoughForm.mapCoeff_apply, leviForm_apply, SmoothBundleForm.eval₂_apply]
  rfl

end HarveyLawson

end Papers.arxiv_2607_12940
