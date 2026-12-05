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

public import Papers.arxiv_2605_28246.ConformalMetric

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import TauCeti.Geometry.Manifold.IsManifold.Basic

/-!
# Einstein Tensor, Ricci Tensor, and Scalar Curvature for Radial-Time Conformal Metrics

Defines `einsteinTensor` on arbitrary smooth nondegenerate 4D manifolds (`tr_g G = -Scal_g`) and
proves the exact coordinate formulas for `scalarCurvature` and `einsteinTensor` of the
conformally flat spherically symmetric metric `radialTimeMetric U A hA hAne`:
`ds² = A(t, r)⁻² (dt² - dr² - r²(dθ² + sin²θ dφ²))`.
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Function LinearMap.BilinForm Manifold Metric Set
open TauCeti TauCeti.Manifold TauCeti.Manifold.ContMDiffNondegenerateMetric TopologicalSpace
open VectorField
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2605_28246

private lemma fin4_elim {P : Fin 4 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (i : Fin 4) : P i := by
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

section EinsteinTensorDef

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

/-- The **Einstein tensor** `G = Ric - (Scal / 2) g` of a smooth nondegenerate metric `g`. -/
def einsteinTensor (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) :
    LinearMap.BilinForm ℝ (TangentSpace I x) :=
  g.leviCivitaConnection.ricciTensor x -
    (g.scalarCurvature g.leviCivitaConnection x / 2) • (g x).toBilinForm

lemma einsteinTensor_def (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) :
    einsteinTensor g x =
      g.leviCivitaConnection.ricciTensor x -
        (g.scalarCurvature g.leviCivitaConnection x / 2) • (g x).toBilinForm := by
  unfold einsteinTensor; rfl

@[simp] lemma einsteinTensor_apply (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M)
    (u v : TangentSpace I x) :
    einsteinTensor g x u v =
      g.leviCivitaConnection.ricciTensor x u v -
        (g.scalarCurvature g.leviCivitaConnection x / 2) * g x u v := by
  rw [einsteinTensor_def]; rfl

/-- In dimension `4`, `tr_g(einsteinTensor) = -scalarCurvature`. -/
theorem metricTrace_einsteinTensor_eq_neg_scalarCurvature
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (hdim : Module.finrank ℝ E = 4) (x : M) :
    (g x).toBilinForm.metricTrace (g.nondegenerate x) (einsteinTensor g x) =
      -g.scalarCurvature g.leviCivitaConnection x := by
  rw [einsteinTensor_def, LinearMap.BilinForm.metricTrace_sub,
    LinearMap.BilinForm.metricTrace_smul, LinearMap.BilinForm.metricTrace_self,
    ← g.scalarCurvature_def, TauCeti.finrank_tangentSpace, hdim]
  ring

/-- Relation between the Einstein tensor of `g` and any Weyl connection `g.weylConnection η`
in dimension `4`. -/
theorem einsteinTensor_weylConnection
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {η : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hη : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) x (η x)))
    (hdim : Module.finrank ℝ E = 4) (x : M) (u v : TangentSpace I x) :
    let _ : ContMDiffCovariantDerivative (g.weylConnection η) ∞ :=
      g.contMDiffCovariantDerivative_weylConnection hη
    einsteinTensor g x u v =
      (g.weylConnection η).ricciTensor x u v + 2 * η x u * η x v -
        2 * g x (g.sharp x (η x)) (g.sharp x (η x)) * g x u v -
        3 * (g.weylConnection η).hom (CovariantDerivative.trivial ℝ) η x u v +
        (g.weylConnection η).hom (CovariantDerivative.trivial ℝ) η x v u -
        (g x).toBilinForm.metricTrace (g.nondegenerate x)
          (ContinuousLinearMap.toLinearMap₁₂
            ((g.weylConnection η).hom (CovariantDerivative.trivial ℝ) η x)) * g x u v -
        (g.scalarCurvature g.leviCivitaConnection x / 2) * g x u v := by
  intro _
  rw [einsteinTensor_apply, g.ricciTensor_weylConnection hη hdim x u v]

private lemma scalarCurvature_conformalScale_of_ricci_zero
    (g₀ : ContMDiffNondegenerateMetric (I := I) (M := M)) (Θ : M → ℝ)
    (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_pos : ∀ x : M, 0 < Θ x)
    (hdim : Module.finrank ℝ E = 4) (x : M) (hR0 : g₀.leviCivitaConnection.ricciTensor x = 0) :
    let g := g₀.conformalScale Θ hΘ hΘ_pos
    let Υ := logDerivForm (I := I) Θ
    g.scalarCurvature g.leviCivitaConnection x =
      -6 * g x (g.sharp x (Υ x)) (g.sharp x (Υ x)) -
        6 * (g x).toBilinForm.metricTrace (g.nondegenerate x)
          (ContinuousLinearMap.toLinearMap₁₂
            ((g.weylConnection Υ).hom (CovariantDerivative.trivial ℝ) Υ x)) := by
  intro g Υ
  have hΥ := contMDiff_logDerivForm (I := I) hΘ (fun y ↦ (hΘ_pos y).ne')
  have hscal := g.scalarCurvature_weylConnection hΥ hdim x
  dsimp only at hscal
  have hW_ric := g₀.ricciTensor_of_conformalScale Θ hΘ hΘ_pos x
  rw [hR0] at hW_ric
  dsimp only at hW_ric
  let _ : ContMDiffCovariantDerivative (g.weylConnection Υ) ∞ :=
    g.contMDiffCovariantDerivative_weylConnection hΥ
  have hW_zero : (g.weylConnection Υ).ricciTensor x = 0 := hW_ric.symm
  rw [g.scalarCurvature_def (cov := g.weylConnection Υ), hW_zero,
    LinearMap.BilinForm.metricTrace_zero] at hscal
  dsimp only [g, Υ] at hscal ⊢
  linarith

private lemma einsteinTensor_conformalScale_of_ricci_zero
    (g₀ : ContMDiffNondegenerateMetric (I := I) (M := M)) (Θ : M → ℝ)
    (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_pos : ∀ x : M, 0 < Θ x)
    (hdim : Module.finrank ℝ E = 4) (x : M) (hR0 : g₀.leviCivitaConnection.ricciTensor x = 0)
    (u v : TangentSpace I x) :
    let g := g₀.conformalScale Θ hΘ hΘ_pos
    let Υ := logDerivForm (I := I) Θ
    einsteinTensor g x u v =
      2 * Υ x u * Υ x v +
        (g x (g.sharp x (Υ x)) (g.sharp x (Υ x)) +
          2 * (g x).toBilinForm.metricTrace (g.nondegenerate x)
            (ContinuousLinearMap.toLinearMap₁₂
              ((g.weylConnection Υ).hom (CovariantDerivative.trivial ℝ) Υ x))) * g x u v -
        3 * (g.weylConnection Υ).hom (CovariantDerivative.trivial ℝ) Υ x u v +
        (g.weylConnection Υ).hom (CovariantDerivative.trivial ℝ) Υ x v u := by
  intro g Υ
  have hΥ := contMDiff_logDerivForm (I := I) hΘ (fun y ↦ (hΘ_pos y).ne')
  have h_ein := einsteinTensor_weylConnection g hΥ hdim x u v
  have hW_ric := g₀.ricciTensor_of_conformalScale Θ hΘ hΘ_pos x
  rw [hR0] at hW_ric
  dsimp only at hW_ric
  let _ : ContMDiffCovariantDerivative (g.weylConnection Υ) ∞ :=
    g.contMDiffCovariantDerivative_weylConnection hΥ
  have hW_zero : (g.weylConnection Υ).ricciTensor x = 0 := hW_ric.symm
  have hscal := scalarCurvature_conformalScale_of_ricci_zero g₀ Θ hΘ hΘ_pos hdim x hR0
  dsimp only at h_ein hscal
  dsimp only [g, Υ] at h_ein hW_zero hscal ⊢
  rw [h_ein, hW_zero, LinearMap.zero_apply, LinearMap.zero_apply, hscal]
  ring

private lemma einsteinTensor_conformalScale_of_ricci_zero_subst
    (g₀ : ContMDiffNondegenerateMetric (I := I) (M := M)) (Θ : M → ℝ)
    (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_pos : ∀ x : M, 0 < Θ x)
    (hdim : Module.finrank ℝ E = 4) (x : M) (hR0 : g₀.leviCivitaConnection.ricciTensor x = 0)
    (u v : TangentSpace I x) {c_norm c_tr c_gij : ℝ}
    (hnorm : let g := g₀.conformalScale Θ hΘ hΘ_pos; let Υ := logDerivForm (I := I) Θ;
      g x (g.sharp x (Υ x)) (g.sharp x (Υ x)) = c_norm)
    (htr : let g := g₀.conformalScale Θ hΘ hΘ_pos; let Υ := logDerivForm (I := I) Θ;
      (g x).toBilinForm.metricTrace (g.nondegenerate x)
        (ContinuousLinearMap.toLinearMap₁₂
          ((g.weylConnection Υ).hom (CovariantDerivative.trivial ℝ) Υ x)) = c_tr)
    (hgij : (g₀.conformalScale Θ hΘ hΘ_pos) x u v = c_gij) :
    let g := g₀.conformalScale Θ hΘ hΘ_pos
    let Υ := logDerivForm (I := I) Θ
    einsteinTensor g x u v =
      2 * Υ x u * Υ x v + (c_norm + 2 * c_tr) * c_gij -
        3 * (g.weylConnection Υ).hom (CovariantDerivative.trivial ℝ) Υ x u v +
        (g.weylConnection Υ).hom (CovariantDerivative.trivial ℝ) Υ x v u := by
  intro g Υ
  have h := einsteinTensor_conformalScale_of_ricci_zero g₀ Θ hΘ hΘ_pos hdim x hR0 u v
  dsimp only [g, Υ] at h hnorm htr ⊢
  rw [h, hnorm, htr, hgij]

end EinsteinTensorDef

section RadialTimeCurvature

private lemma hasFDerivAt_radialTime_neg_div {f A : ℝ → ℝ → ℝ} {y : EuclideanSpace ℝ (Fin 4)}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (hA : ContDiff ℝ ∞ (Function.uncurry A))
    (ha0 : A (y 0) (y 1) ≠ 0) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 4) ↦ -(f (z 0) (z 1)) / A (z 0) (z 1))
      (((-(deriv (fun t ↦ f t (y 1)) (y 0)) * A (y 0) (y 1) +
          f (y 0) (y 1) * deriv (fun t ↦ A t (y 1)) (y 0)) / A (y 0) (y 1) ^ 2) •
          EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4) +
        ((-(deriv (fun r ↦ f (y 0) r) (y 1)) * A (y 0) (y 1) +
          f (y 0) (y 1) * deriv (fun r ↦ A (y 0) r) (y 1)) / A (y 0) (y 1) ^ 2) •
          EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)) y := by
  have hfn : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 4) ↦ -(f (z 0) (z 1)))
      (-(deriv (fun t ↦ f t (y 1)) (y 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4) +
        deriv (fun r ↦ f (y 0) r) (y 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4))) y :=
    (hasFDerivAt_radialTime (y := y) hf).neg
  have hAi := (hasFDerivAt_inv ha0).comp y (hasFDerivAt_radialTime (y := y) hA)
  have heq : (fun z : EuclideanSpace ℝ (Fin 4) ↦ -(f (z 0) (z 1)) / A (z 0) (z 1)) =
      (fun z ↦ -f (z 0) (z 1)) * ((fun x : ℝ ↦ x⁻¹) ∘ fun z ↦ A (z 0) (z 1)) := by
    funext z; exact div_eq_mul_inv _ _
  rw [heq]
  refine (hfn.mul hAi).congr_fderiv ?_
  ext v
  simp only [_root_.add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    _root_.neg_apply, ContinuousLinearMap.toSpanSingleton_apply,
    Function.comp_apply, EuclideanSpace.proj, PiLp.proj_apply, smul_eq_mul]
  field_simp [ha0]; ring

private abbrev rtA (U : Opens SphericalDom) (A : ℝ → ℝ → ℝ) (x : U) : ℝ :=
  A (openPt x 0) (openPt x 1)

private abbrev rtAd (U : Opens SphericalDom) (A : ℝ → ℝ → ℝ) (x : U) : ℝ :=
  deriv (fun t ↦ A t (openPt x 1)) (openPt x 0)

private abbrev rtAp (U : Opens SphericalDom) (A : ℝ → ℝ → ℝ) (x : U) : ℝ :=
  deriv (fun r ↦ A (openPt x 0) r) (openPt x 1)

private abbrev rtAddot (U : Opens SphericalDom) (A : ℝ → ℝ → ℝ) (x : U) : ℝ :=
  deriv (fun t ↦ deriv (fun s ↦ A s (openPt x 1)) t) (openPt x 0)

private abbrev rtAdp (U : Opens SphericalDom) (A : ℝ → ℝ → ℝ) (x : U) : ℝ :=
  deriv (fun t ↦ deriv (fun s ↦ A t s) (openPt x 1)) (openPt x 0)

private abbrev rtApp (U : Opens SphericalDom) (A : ℝ → ℝ → ℝ) (x : U) : ℝ :=
  deriv (fun r ↦ deriv (fun s ↦ A (openPt x 0) s) r) (openPt x 1)

private lemma mvfderiv_logDerivForm_openCoordField (U : Opens SphericalDom) (A : ℝ → ℝ → ℝ)
    (hA : ContDiff ℝ ∞ (Function.uncurry A))
    (hAne : ∀ x : U, A (openPt x 0) (openPt x 1) ≠ 0) (x : U) (k i' : Fin 4) :
    let Υ := logDerivForm (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (invAbsRadialTime U A)
    mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (fun y : U ↦ Υ y (openCoordField U k y)) x
        (openCoordField U i' x) =
      match k, i' with
      | 0, 0 => -rtAddot U A x / rtA U A x + rtAd U A x ^ 2 / rtA U A x ^ 2
      | 0, 1 => -(deriv (fun r ↦ deriv (fun t ↦ A t r) (openPt x 0)) (openPt x 1)) /
          rtA U A x + rtAd U A x * rtAp U A x / rtA U A x ^ 2
      | 1, 0 => -rtAdp U A x / rtA U A x + rtAd U A x * rtAp U A x / rtA U A x ^ 2
      | 1, 1 => -rtApp U A x / rtA U A x + rtAp U A x ^ 2 / rtA U A x ^ 2
      | _, _ => 0 := by
  intro Υ
  have hΥ_eval (m : Fin 4) (y : U) :=
    logDerivForm_invAbsRadialTime_openCoordField U A hA hAne y m
  have ha0' : A ((openPt x).ofLp 0) ((openPt x).ofLp 1) ≠ 0 := hAne x
  have hproj (m n : Fin 4) :
      EuclideanSpace.proj (𝕜 := ℝ) m (coordVec n) = if m = n then 1 else 0 := by
    fin_cases m <;> fin_cases n <;> simp [EuclideanSpace.proj, coordVec_apply]
  have hAd_cd := contDiff_deriv_fst hA
  have hAp_cd := contDiff_deriv_snd hA
  induction k using fin4_elim
  · have heq : (fun y : U ↦ Υ y (openCoordField U 0 y)) =
        fun y : U ↦ -(deriv (fun t ↦ A t (openPt y 1)) (openPt y 0)) /
          A (openPt y 0) (openPt y 1) :=
      funext fun y ↦ hΥ_eval 0 y
    rw [heq]
    have hfd := hasFDerivAt_radialTime_neg_div (y := openPt x) hAd_cd hA (hAne x)
    rw [mvfderiv_ambient_openCoordField hfd.differentiableAt i', hfd.fderiv]
    induction i' using fin4_elim
    · simp only [_root_.add_apply, smul_apply, hproj, smul_eq_mul, Fin.isValue,
        ↓reduceIte, Fin.reduceEq, mul_one, mul_zero, add_zero]
      dsimp only [rtA, rtAd, rtAddot]
      field_simp [ha0']
    · simp only [_root_.add_apply, smul_apply, hproj, smul_eq_mul, Fin.isValue,
        Fin.reduceEq, ↓reduceIte, mul_zero, mul_one, zero_add]
      dsimp only [rtA, rtAd, rtAp]
      field_simp [ha0']
    · simp only [_root_.add_apply, smul_apply, hproj, smul_eq_mul, Fin.isValue,
        Fin.reduceEq, ↓reduceIte, mul_zero, add_zero]
    · simp only [_root_.add_apply, smul_apply, hproj, smul_eq_mul, Fin.isValue,
        Fin.reduceEq, ↓reduceIte, mul_zero, add_zero]
  · have heq : (fun y : U ↦ Υ y (openCoordField U 1 y)) =
        fun y : U ↦ -(deriv (fun r ↦ A (openPt y 0) r) (openPt y 1)) /
          A (openPt y 0) (openPt y 1) :=
      funext fun y ↦ hΥ_eval 1 y
    rw [heq]
    have hfd := hasFDerivAt_radialTime_neg_div (y := openPt x) hAp_cd hA (hAne x)
    rw [mvfderiv_ambient_openCoordField hfd.differentiableAt i', hfd.fderiv]
    induction i' using fin4_elim
    · simp only [_root_.add_apply, smul_apply, hproj, smul_eq_mul, Fin.isValue,
        ↓reduceIte, Fin.reduceEq, mul_one, mul_zero, add_zero]
      dsimp only [rtA, rtAd, rtAp, rtAdp]
      field_simp [ha0']
    · simp only [_root_.add_apply, smul_apply, hproj, smul_eq_mul, Fin.isValue,
        Fin.reduceEq, ↓reduceIte, mul_zero, mul_one, zero_add]
      dsimp only [rtA, rtAp, rtApp]
      field_simp [ha0']
    · simp only [_root_.add_apply, smul_apply, hproj, smul_eq_mul, Fin.isValue,
        Fin.reduceEq, ↓reduceIte, mul_zero, add_zero]
    · simp only [_root_.add_apply, smul_apply, hproj, smul_eq_mul, Fin.isValue,
        Fin.reduceEq, ↓reduceIte, mul_zero, add_zero]
  · have heq : (fun y : U ↦ Υ y (openCoordField U 2 y)) = fun _ ↦ 0 :=
      funext fun y ↦ hΥ_eval 2 y
    rw [heq, mvfderiv_const, _root_.zero_apply]
    induction i' using fin4_elim <;> rfl
  · have heq : (fun y : U ↦ Υ y (openCoordField U 3 y)) = fun _ ↦ 0 :=
      funext fun y ↦ hΥ_eval 3 y
    rw [heq, mvfderiv_const, _root_.zero_apply]
    induction i' using fin4_elim <;> rfl

private lemma hom_trivial_logDerivForm_openCoordField (U : Opens SphericalDom) (A : ℝ → ℝ → ℝ)
    (hA : ContDiff ℝ ∞ (Function.uncurry A))
    (hAne : ∀ x : U, A (openPt x 0) (openPt x 1) ≠ 0) (x : U) (i j : Fin 4) :
    let Θ := invAbsRadialTime U A
    let g := (sphericalMinkowskiSub U).conformalScale Θ
      (contMDiff_invAbsRadialTime U A hA hAne) (invAbsRadialTime_pos U A hAne)
    let Υ := logDerivForm (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) Θ
    (g.weylConnection Υ).hom (CovariantDerivative.trivial ℝ) Υ x
        (openCoordField U i x) (openCoordField U j x) =
      match i, j with
      | 0, 0 => -rtAddot U A x / rtA U A x + rtAd U A x ^ 2 / rtA U A x ^ 2
      | 0, 1 => -rtAdp U A x / rtA U A x + rtAd U A x * rtAp U A x / rtA U A x ^ 2
      | 1, 0 => -rtAdp U A x / rtA U A x + rtAd U A x * rtAp U A x / rtA U A x ^ 2
      | 1, 1 => -rtApp U A x / rtA U A x + rtAp U A x ^ 2 / rtA U A x ^ 2
      | 2, 2 => -(openPt x 1) * rtAp U A x / rtA U A x
      | 3, 3 => -(openPt x 1 * Real.sin (openPt x 2) ^ 2) * rtAp U A x / rtA U A x
      | _, _ => 0 := by
  intro Θ g Υ
  let hΘ := contMDiff_invAbsRadialTime U A hA hAne
  let hΘ_pos := invAbsRadialTime_pos U A hAne
  have hΥ := contMDiff_logDerivForm (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) hΘ
    (fun y ↦ (hΘ_pos y).ne')
  have hΥx := (hΥ x).mdifferentiableAt (by simp)
  have hhom_gen (a' b' : Fin 4) := (g.weylConnection Υ).hom_apply (CovariantDerivative.trivial ℝ)
    hΥx (mdifferentiableAt_openCoordField U b' x) (openCoordField U a' x)
  have hW_eq (a' b' : Fin 4) :
      (g.weylConnection Υ) (openCoordField U b') x (openCoordField U a' x) =
        (sphericalMinkowskiSub U).leviCivitaConnection (openCoordField U b') x
          (openCoordField U a' x) :=
    ((sphericalMinkowskiSub U).leviCivitaConnection_of_conformalScale Θ hΘ hΘ_pos
      (mdifferentiableAt_openCoordField U b' x) (openCoordField U a' x)).symm
  have hΥ_eval (k : Fin 4) (y : U) := logDerivForm_invAbsRadialTime_openCoordField U A hA hAne y k
  have hd_fun := mvfderiv_logDerivForm_openCoordField U A hA hAne x
  have hsym_mix : (g.weylConnection Υ).hom (CovariantDerivative.trivial ℝ) Υ x
      (openCoordField U 0 x) (openCoordField U 1 x) =
      (g.weylConnection Υ).hom (CovariantDerivative.trivial ℝ) Υ x
        (openCoordField U 1 x) (openCoordField U 0 x) :=
    hom_trivial_logDerivForm_comm (g.weylConnection Υ) (g.torsion_weylConnection_eq_zero Υ) hΘ
      (fun y ↦ (hΘ_pos y).ne') x (openCoordField U 0 x) (openCoordField U 1 x)
  have h01 : (g.weylConnection Υ).hom (CovariantDerivative.trivial ℝ) Υ x
      (openCoordField U 0 x) (openCoordField U 1 x) =
      -rtAdp U A x / rtA U A x + rtAd U A x * rtAp U A x / rtA U A x ^ 2 := by
    have hh := hhom_gen 0 1
    rw [CovariantDerivative.trivial_apply, hW_eq 0 1,
      leviCivitaConnection_sphericalMinkowskiSub_openCoordField] at hh
    dsimp only [Υ] at hd_fun
    rw [hh, hd_fun 1 0]; simp [map_zero, sub_zero]
  have h10 : (g.weylConnection Υ).hom (CovariantDerivative.trivial ℝ) Υ x
      (openCoordField U 1 x) (openCoordField U 0 x) =
      -rtAdp U A x / rtA U A x + rtAd U A x * rtAp U A x / rtA U A x ^ 2 :=
    hsym_mix.symm.trans h01
  have heval (a' b' : Fin 4) : (g.weylConnection Υ).hom (CovariantDerivative.trivial ℝ) Υ x
      (openCoordField U a' x) (openCoordField U b' x) =
      mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (fun y : U ↦ Υ y (openCoordField U b' y)) x
        (openCoordField U a' x) -
      Υ x ((sphericalMinkowskiSub U).leviCivitaConnection (openCoordField U b') x
        (openCoordField U a' x)) := by
    have hh := hhom_gen a' b'
    rw [CovariantDerivative.trivial_apply, hW_eq a' b'] at hh
    exact hh
  dsimp only [Υ, Θ] at hd_fun h01 h10 heval
  induction i using fin4_elim <;> induction j using fin4_elim <;>
    simp only [Fin.isValue]
  · rw [heval 0 0, hd_fun 0 0, leviCivitaConnection_sphericalMinkowskiSub_openCoordField]
    simp only [Fin.isValue, map_zero, sub_zero]
  · exact h01
  · rw [heval 0 2, hd_fun 2 0, leviCivitaConnection_sphericalMinkowskiSub_openCoordField]
    simp only [Fin.isValue, map_zero, sub_zero]
  · rw [heval 0 3, hd_fun 3 0, leviCivitaConnection_sphericalMinkowskiSub_openCoordField]
    simp only [Fin.isValue, map_zero, sub_zero]
  · exact h10
  · rw [heval 1 1, hd_fun 1 1, leviCivitaConnection_sphericalMinkowskiSub_openCoordField]
    simp only [Fin.isValue, map_zero, sub_zero]
  · rw [heval 1 2, hd_fun 2 1, leviCivitaConnection_sphericalMinkowskiSub_openCoordField]
    simp only [Fin.isValue, map_smul, hΥ_eval 2 x, smul_zero, sub_zero]
  · rw [heval 1 3, hd_fun 3 1, leviCivitaConnection_sphericalMinkowskiSub_openCoordField]
    simp only [Fin.isValue, map_smul, hΥ_eval 3 x, smul_zero, sub_zero]
  · rw [heval 2 0, hd_fun 0 2, leviCivitaConnection_sphericalMinkowskiSub_openCoordField]
    simp only [Fin.isValue, map_zero, sub_zero]
  · rw [heval 2 1, hd_fun 1 2, leviCivitaConnection_sphericalMinkowskiSub_openCoordField]
    simp only [Fin.isValue, map_smul, hΥ_eval 2 x, smul_zero, sub_zero]
  · rw [heval 2 2, hd_fun 2 2, leviCivitaConnection_sphericalMinkowskiSub_openCoordField]
    simp only [Fin.isValue, map_smul, hΥ_eval 1 x, smul_eq_mul]
    dsimp only [rtA, rtAp]; ring
  · rw [heval 2 3, hd_fun 3 2, leviCivitaConnection_sphericalMinkowskiSub_openCoordField]
    simp only [Fin.isValue, map_smul, hΥ_eval 3 x, smul_zero, sub_zero]
  · rw [heval 3 0, hd_fun 0 3, leviCivitaConnection_sphericalMinkowskiSub_openCoordField]
    simp only [Fin.isValue, map_zero, sub_zero]
  · rw [heval 3 1, hd_fun 1 3, leviCivitaConnection_sphericalMinkowskiSub_openCoordField]
    simp only [Fin.isValue, map_smul, hΥ_eval 3 x, smul_zero, sub_zero]
  · rw [heval 3 2, hd_fun 2 3, leviCivitaConnection_sphericalMinkowskiSub_openCoordField]
    simp only [Fin.isValue, map_smul, hΥ_eval 3 x, smul_zero, sub_zero]
  · rw [heval 3 3, hd_fun 3 3, leviCivitaConnection_sphericalMinkowskiSub_openCoordField]
    simp only [Fin.isValue, map_sub, map_smul, hΥ_eval 1 x, hΥ_eval 2 x, smul_eq_mul]
    dsimp only [rtA, rtAp]; ring

private lemma normSq_logDerivForm_invAbsRadialTime (U : Opens SphericalDom) (A : ℝ → ℝ → ℝ)
    (hA : ContDiff ℝ ∞ (Function.uncurry A))
    (hAne : ∀ x : U, A (openPt x 0) (openPt x 1) ≠ 0) (x : U) :
    let Θ := invAbsRadialTime U A
    let g := (sphericalMinkowskiSub U).conformalScale Θ
      (contMDiff_invAbsRadialTime U A hA hAne) (invAbsRadialTime_pos U A hAne)
    let Υ := logDerivForm (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) Θ
    g x (g.sharp x (Υ x)) (g.sharp x (Υ x)) = rtAd U A x ^ 2 - rtAp U A x ^ 2 := by
  intro Θ g Υ
  rw [g.apply_sharp_apply]
  have hsharp : g.sharp x (Υ x) =
      rtA U A x ^ 2 •
        ((-rtAd U A x / rtA U A x) • openCoordField U 0 x +
          (rtAp U A x / rtA U A x) • openCoordField U 1 x) := by
    dsimp only [g, Υ, Θ]
    rw [sharp_conformalScale, sharp_sphericalMinkowskiSub,
      invAbsRadialTime_sq, inv_pow, inv_inv,
      logDerivForm_invAbsRadialTime_openCoordField U A hA hAne x 0,
      logDerivForm_invAbsRadialTime_openCoordField U A hA hAne x 1,
      logDerivForm_invAbsRadialTime_openCoordField U A hA hAne x 2,
      logDerivForm_invAbsRadialTime_openCoordField U A hA hAne x 3]
    simp only [zero_smul]
    congr 1; module
  have ha0 : rtA U A x ≠ 0 := hAne x
  rw [hsharp, ContinuousLinearMap.coe_coe, map_smul, map_add, map_smul, map_smul, smul_eq_mul,
    smul_eq_mul, smul_eq_mul]
  dsimp only [Υ, Θ]
  rw [logDerivForm_invAbsRadialTime_openCoordField U A hA hAne x 0,
    logDerivForm_invAbsRadialTime_openCoordField U A hA hAne x 1]
  field_simp [ha0]; ring

private lemma metricTrace_weylGrad_invAbsRadialTime (U : Opens SphericalDom) (A : ℝ → ℝ → ℝ)
    (hA : ContDiff ℝ ∞ (Function.uncurry A))
    (hAne : ∀ x : U, A (openPt x 0) (openPt x 1) ≠ 0) (x : U) :
    let Θ := invAbsRadialTime U A
    let g := (sphericalMinkowskiSub U).conformalScale Θ
      (contMDiff_invAbsRadialTime U A hA hAne) (invAbsRadialTime_pos U A hAne)
    let Υ := logDerivForm (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) Θ
    (g x).toBilinForm.metricTrace (g.nondegenerate x)
        (ContinuousLinearMap.toLinearMap₁₂
          ((g.weylConnection Υ).hom (CovariantDerivative.trivial ℝ) Υ x)) =
      rtA U A x * (-rtAddot U A x + rtApp U A x + 2 * rtAp U A x / openPt x 1) +
        (rtAd U A x ^ 2 - rtAp U A x ^ 2) := by
  intro Θ g Υ
  let hΘ := contMDiff_invAbsRadialTime U A hA hAne
  let hΘ_pos := invAbsRadialTime_pos U A hAne
  let B := ContinuousLinearMap.toLinearMap₁₂
    ((g.weylConnection Υ).hom (CovariantDerivative.trivial ℝ) Υ x)
  have htr : (g x).toBilinForm.metricTrace (g.nondegenerate x) B =
      A (openPt x 0) (openPt x 1) ^ 2 * (B (openCoordField U 0 x) (openCoordField U 0 x) -
        B (openCoordField U 1 x) (openCoordField U 1 x) -
        (openPt x 1 ^ 2)⁻¹ * B (openCoordField U 2 x) (openCoordField U 2 x) -
        ((openPt x 1 * Real.sin (openPt x 2)) ^ 2)⁻¹ *
          B (openCoordField U 3 x) (openCoordField U 3 x)) := by
    have hcov : ∀ g', g' = conformalMetric U Θ hΘ hΘ_pos →
        (g' x).toBilinForm.metricTrace (g'.nondegenerate x) B =
          (Θ x ^ 2)⁻¹ * (B (openCoordField U 0 x) (openCoordField U 0 x) -
            B (openCoordField U 1 x) (openCoordField U 1 x) -
            (openPt x 1 ^ 2)⁻¹ * B (openCoordField U 2 x) (openCoordField U 2 x) -
            ((openPt x 1 * Real.sin (openPt x 2)) ^ 2)⁻¹ *
              B (openCoordField U 3 x) (openCoordField U 3 x)) := by
      rintro g' rfl
      exact metricTrace_conformalMetric U Θ hΘ hΘ_pos x B
    have heq := hcov g (conformalMetric_def U Θ hΘ hΘ_pos).symm
    simp only [Θ, invAbsRadialTime_sq, inv_pow, inv_inv] at heq
    exact heq
  change (g x).toBilinForm.metricTrace (g.nondegenerate x) B = _
  rw [htr]
  have h00 := hom_trivial_logDerivForm_openCoordField U A hA hAne x 0 0
  have h11 := hom_trivial_logDerivForm_openCoordField U A hA hAne x 1 1
  have h22 := hom_trivial_logDerivForm_openCoordField U A hA hAne x 2 2
  have h33 := hom_trivial_logDerivForm_openCoordField U A hA hAne x 3 3
  dsimp only at h00 h11 h22 h33
  simp only [Fin.isValue] at h00 h11 h22 h33
  simp only [B, ContinuousLinearMap.toLinearMap₁₂_apply, LinearMap.coe_comp,
    Function.comp_apply, ContinuousLinearMap.coeLMₛₗ_apply, ContinuousLinearMap.coe_coe]
  rw [h00, h11, h22, h33]
  have hr : openPt x 1 ≠ 0 := (openPt_r_pos x).ne'
  have hs : Real.sin (openPt x 2) ≠ 0 := (openPt_sin_pos x).ne'
  have ha0 : rtA U A x ≠ 0 := hAne x
  dsimp only [rtA, rtAd, rtAp, rtAddot, rtApp] at ha0 ⊢
  field_simp [hr, hs, ha0]; ring

private lemma scalarCurvature_conformalScale_radialTime (U : Opens SphericalDom) (A : ℝ → ℝ → ℝ)
    (hA : ContDiff ℝ ∞ (Function.uncurry A))
    (hAne : ∀ x : U, A (openPt x 0) (openPt x 1) ≠ 0) (x : U) :
    let g := (sphericalMinkowskiSub U).conformalScale (invAbsRadialTime U A)
      (contMDiff_invAbsRadialTime U A hA hAne) (invAbsRadialTime_pos U A hAne)
    g.scalarCurvature g.leviCivitaConnection x =
      6 * rtA U A x * (rtAddot U A x - rtApp U A x - 2 * rtAp U A x / openPt x 1) -
        12 * (rtAd U A x ^ 2 - rtAp U A x ^ 2) := by
  intro g
  dsimp only [g]
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := finrank_euclideanSpace_fin
  have hscal := scalarCurvature_conformalScale_of_ricci_zero (sphericalMinkowskiSub U)
    (invAbsRadialTime U A) (contMDiff_invAbsRadialTime U A hA hAne)
    (invAbsRadialTime_pos U A hAne) hdim x (ricciTensor_sphericalMinkowskiSub U x)
  have hnorm := normSq_logDerivForm_invAbsRadialTime U A hA hAne x
  have htr := metricTrace_weylGrad_invAbsRadialTime U A hA hAne x
  dsimp only at hscal hnorm htr
  rw [hscal, hnorm, htr]
  ring

/-- Exact scalar curvature `Scal_g(x)` for `ds² = A(t, r)⁻² (dt² - dr² - r² dΩ²)`:
`R = 6 A (Ä - A'' - 2 A' / r) - 12 (Ȧ² - A'²)`. -/
theorem scalarCurvature_radialTimeMetric (U : Opens SphericalDom) (A : ℝ → ℝ → ℝ)
    (hA : ContDiff ℝ ∞ (Function.uncurry A))
    (hAne : ∀ x : U, A (openPt x 0) (openPt x 1) ≠ 0) (x : U) :
    let a := A (openPt x 0) (openPt x 1)
    let ad := deriv (fun t ↦ A t (openPt x 1)) (openPt x 0)
    let ap := deriv (fun r ↦ A (openPt x 0) r) (openPt x 1)
    let addot := deriv (fun t ↦ deriv (fun s ↦ A s (openPt x 1)) t) (openPt x 0)
    let app := deriv (fun r ↦ deriv (fun s ↦ A (openPt x 0) s) r) (openPt x 1)
    (radialTimeMetric U A hA hAne).scalarCurvature
        (radialTimeMetric U A hA hAne).leviCivitaConnection x =
      6 * a * (addot - app - 2 * ap / openPt x 1) - 12 * (ad ^ 2 - ap ^ 2) := by
  intro a ad ap addot app
  have hcov : ∀ g', g' = (sphericalMinkowskiSub U).conformalScale (invAbsRadialTime U A)
      (contMDiff_invAbsRadialTime U A hA hAne) (invAbsRadialTime_pos U A hAne) →
      g'.scalarCurvature g'.leviCivitaConnection x =
        6 * a * (addot - app - 2 * ap / openPt x 1) - 12 * (ad ^ 2 - ap ^ 2) := by
    rintro g' rfl
    exact scalarCurvature_conformalScale_radialTime U A hA hAne x
  exact hcov (radialTimeMetric U A hA hAne) (radialTimeMetric_eq_conformalScale U A hA hAne)

private lemma einsteinTensor_conformalScale_radialTime_prep (U : Opens SphericalDom)
    (A : ℝ → ℝ → ℝ) (hA : ContDiff ℝ ∞ (Function.uncurry A))
    (hAne : ∀ x : U, A (openPt x 0) (openPt x 1) ≠ 0) (x : U) (i j : Fin 4) :
    let g := (sphericalMinkowskiSub U).conformalScale (invAbsRadialTime U A)
      (contMDiff_invAbsRadialTime U A hA hAne) (invAbsRadialTime_pos U A hAne)
    let Υ := logDerivForm (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (invAbsRadialTime U A)
    einsteinTensor g x (openCoordField U i x) (openCoordField U j x) =
      2 * Υ x (openCoordField U i x) * Υ x (openCoordField U j x) +
        (2 * rtA U A x * (-rtAddot U A x + rtApp U A x + 2 * rtAp U A x / openPt x 1) +
          3 * (rtAd U A x ^ 2 - rtAp U A x ^ 2)) *
          ((rtA U A x)⁻¹ ^ 2 * sphericalMinkowskiSub U x
            (openCoordField U i x) (openCoordField U j x)) -
        3 * (g.weylConnection Υ).hom (CovariantDerivative.trivial ℝ) Υ x
          (openCoordField U i x) (openCoordField U j x) +
        (g.weylConnection Υ).hom (CovariantDerivative.trivial ℝ) Υ x
          (openCoordField U j x) (openCoordField U i x) := by
  intro g Υ
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := finrank_euclideanSpace_fin
  have hgij : ((sphericalMinkowskiSub U).conformalScale (invAbsRadialTime U A)
      (contMDiff_invAbsRadialTime U A hA hAne) (invAbsRadialTime_pos U A hAne)) x
      (openCoordField U i x) (openCoordField U j x) =
      (rtA U A x)⁻¹ ^ 2 * sphericalMinkowskiSub U x (openCoordField U i x)
        (openCoordField U j x) := by
    rw [conformalScale_apply, invAbsRadialTime_sq]
  have h := einsteinTensor_conformalScale_of_ricci_zero_subst (sphericalMinkowskiSub U)
    (invAbsRadialTime U A) (contMDiff_invAbsRadialTime U A hA hAne)
    (invAbsRadialTime_pos U A hAne) hdim x (ricciTensor_sphericalMinkowskiSub U x)
    (openCoordField U i x) (openCoordField U j x)
    (normSq_logDerivForm_invAbsRadialTime U A hA hAne x)
    (metricTrace_weylGrad_invAbsRadialTime U A hA hAne x) hgij
  dsimp only [g, Υ]
  rw [h]
  ring

private lemma einsteinTensor_conformalScale_radialTime_01 (U : Opens SphericalDom)
    (A : ℝ → ℝ → ℝ) (hA : ContDiff ℝ ∞ (Function.uncurry A))
    (hAne : ∀ x : U, A (openPt x 0) (openPt x 1) ≠ 0) (x : U) (b : Bool) (j : Fin 4) :
    let g := (sphericalMinkowskiSub U).conformalScale (invAbsRadialTime U A)
      (contMDiff_invAbsRadialTime U A hA hAne) (invAbsRadialTime_pos U A hAne)
    einsteinTensor g x (openCoordField U (cond b 1 0) x) (openCoordField U j x) =
      match b, j with
      | false, 0 => (rtA U A x)⁻¹ ^ 2 *
          (3 * rtAd U A x ^ 2 - 3 * rtAp U A x ^ 2 + 2 * rtA U A x * rtApp U A x +
            4 * rtA U A x * rtAp U A x / openPt x 1)
      | false, 1 => 2 * rtAdp U A x / rtA U A x
      | true, 0 => 2 * rtAdp U A x / rtA U A x
      | true, 1 => (rtA U A x)⁻¹ ^ 2 *
          (2 * rtA U A x * rtAddot U A x - 3 * rtAd U A x ^ 2 + 3 * rtAp U A x ^ 2 -
            4 * rtA U A x * rtAp U A x / openPt x 1)
      | _, _ => 0 := by
  intro g
  have ha0 : rtA U A x ≠ 0 := hAne x
  have hr0 : openPt x 1 ≠ 0 := (openPt_r_pos x).ne'
  dsimp only [g]
  rw [einsteinTensor_conformalScale_radialTime_prep U A hA hAne x]
  cases b
  · simp only [Bool.cond_false, Fin.isValue]
    rw [logDerivForm_invAbsRadialTime_openCoordField U A hA hAne x 0,
      logDerivForm_invAbsRadialTime_openCoordField U A hA hAne x j,
      sphericalMinkowskiSub_openCoordField]
    have h0j := hom_trivial_logDerivForm_openCoordField U A hA hAne x 0 j
    have hj0 := hom_trivial_logDerivForm_openCoordField U A hA hAne x j 0
    dsimp only at h0j hj0
    rw [h0j, hj0]
    induction j using fin4_elim <;>
      simp only [Fin.isValue, mul_zero, sub_zero, add_zero] <;>
      dsimp only [rtA, rtAd, rtAp, rtAddot, rtAdp, rtApp] at ha0 ⊢ <;>
      field_simp [ha0, hr0] <;> ring
  · simp only [Bool.cond_true, Fin.isValue]
    rw [logDerivForm_invAbsRadialTime_openCoordField U A hA hAne x 1,
      logDerivForm_invAbsRadialTime_openCoordField U A hA hAne x j,
      sphericalMinkowskiSub_openCoordField]
    have h1j := hom_trivial_logDerivForm_openCoordField U A hA hAne x 1 j
    have hj1 := hom_trivial_logDerivForm_openCoordField U A hA hAne x j 1
    dsimp only at h1j hj1
    rw [h1j, hj1]
    induction j using fin4_elim <;>
      simp only [Fin.isValue, mul_zero, sub_zero, add_zero] <;>
      dsimp only [rtA, rtAd, rtAp, rtAddot, rtAdp, rtApp] at ha0 ⊢ <;>
      field_simp [ha0, hr0] <;> ring

private lemma einsteinTensor_conformalScale_radialTime_23 (U : Opens SphericalDom)
    (A : ℝ → ℝ → ℝ) (hA : ContDiff ℝ ∞ (Function.uncurry A))
    (hAne : ∀ x : U, A (openPt x 0) (openPt x 1) ≠ 0) (x : U) (b : Bool) (j : Fin 4) :
    let g := (sphericalMinkowskiSub U).conformalScale (invAbsRadialTime U A)
      (contMDiff_invAbsRadialTime U A hA hAne) (invAbsRadialTime_pos U A hAne)
    einsteinTensor g x (openCoordField U (cond b 3 2) x) (openCoordField U j x) =
      match b, j with
      | false, 2 => openPt x 1 ^ 2 * (rtA U A x)⁻¹ ^ 2 *
          (2 * rtA U A x * rtAddot U A x - 3 * rtAd U A x ^ 2 + 3 * rtAp U A x ^ 2 -
            2 * rtA U A x * rtAp U A x / openPt x 1 - 2 * rtA U A x * rtApp U A x)
      | true, 3 => (openPt x 1 * Real.sin (openPt x 2)) ^ 2 * (rtA U A x)⁻¹ ^ 2 *
          (2 * rtA U A x * rtAddot U A x - 3 * rtAd U A x ^ 2 + 3 * rtAp U A x ^ 2 -
            2 * rtA U A x * rtAp U A x / openPt x 1 - 2 * rtA U A x * rtApp U A x)
      | _, _ => 0 := by
  intro g
  have ha0 : rtA U A x ≠ 0 := hAne x
  have hr0 : openPt x 1 ≠ 0 := (openPt_r_pos x).ne'
  dsimp only [g]
  rw [einsteinTensor_conformalScale_radialTime_prep U A hA hAne x]
  cases b
  · simp only [Bool.cond_false, Fin.isValue]
    rw [logDerivForm_invAbsRadialTime_openCoordField U A hA hAne x 2,
      logDerivForm_invAbsRadialTime_openCoordField U A hA hAne x j,
      sphericalMinkowskiSub_openCoordField]
    have h2j := hom_trivial_logDerivForm_openCoordField U A hA hAne x 2 j
    have hj2 := hom_trivial_logDerivForm_openCoordField U A hA hAne x j 2
    dsimp only at h2j hj2
    rw [h2j, hj2]
    induction j using fin4_elim <;>
      simp only [Fin.isValue, mul_zero, sub_zero, add_zero] <;>
      dsimp only [rtA, rtAd, rtAp, rtAddot, rtAdp, rtApp] at ha0 ⊢ <;>
      field_simp [ha0, hr0] <;> ring
  · simp only [Bool.cond_true, Fin.isValue]
    rw [logDerivForm_invAbsRadialTime_openCoordField U A hA hAne x 3,
      logDerivForm_invAbsRadialTime_openCoordField U A hA hAne x j,
      sphericalMinkowskiSub_openCoordField]
    have h3j := hom_trivial_logDerivForm_openCoordField U A hA hAne x 3 j
    have hj3 := hom_trivial_logDerivForm_openCoordField U A hA hAne x j 3
    dsimp only at h3j hj3
    rw [h3j, hj3]
    induction j using fin4_elim <;>
      simp only [Fin.isValue, mul_zero, sub_zero, add_zero] <;>
      dsimp only [rtA, rtAd, rtAp, rtAddot, rtAdp, rtApp] at ha0 ⊢ <;>
      field_simp [ha0, hr0] <;> ring

/-- Exact Einstein tensor components `G_{ij}(x)` in coordinate frame `openCoordField` for
`ds² = A(t, r)⁻² (dt² - dr² - r² dΩ²)`. -/
theorem einsteinTensor_radialTimeMetric_openCoordField (U : Opens SphericalDom) (A : ℝ → ℝ → ℝ)
    (hA : ContDiff ℝ ∞ (Function.uncurry A))
    (hAne : ∀ x : U, A (openPt x 0) (openPt x 1) ≠ 0) (x : U) (i j : Fin 4) :
    let a := A (openPt x 0) (openPt x 1)
    let ad := deriv (fun t ↦ A t (openPt x 1)) (openPt x 0)
    let ap := deriv (fun r ↦ A (openPt x 0) r) (openPt x 1)
    let addot := deriv (fun t ↦ deriv (fun s ↦ A s (openPt x 1)) t) (openPt x 0)
    let adp := deriv (fun t ↦ deriv (fun s ↦ A t s) (openPt x 1)) (openPt x 0)
    let app := deriv (fun r ↦ deriv (fun s ↦ A (openPt x 0) s) r) (openPt x 1)
    let r := openPt x 1
    let θ := openPt x 2
    einsteinTensor (radialTimeMetric U A hA hAne) x
        (openCoordField U i x) (openCoordField U j x) =
      match i, j with
      | 0, 0 => a⁻¹ ^ 2 * (3 * ad ^ 2 - 3 * ap ^ 2 + 2 * a * app + 4 * a * ap / r)
      | 0, 1 => 2 * adp / a
      | 1, 0 => 2 * adp / a
      | 1, 1 => a⁻¹ ^ 2 * (2 * a * addot - 3 * ad ^ 2 + 3 * ap ^ 2 - 4 * a * ap / r)
      | 2, 2 => r ^ 2 * a⁻¹ ^ 2 *
          (2 * a * addot - 3 * ad ^ 2 + 3 * ap ^ 2 - 2 * a * ap / r - 2 * a * app)
      | 3, 3 => (r * Real.sin θ) ^ 2 * a⁻¹ ^ 2 *
          (2 * a * addot - 3 * ad ^ 2 + 3 * ap ^ 2 - 2 * a * ap / r - 2 * a * app)
      | _, _ => 0 := by
  intro a ad ap addot adp app r θ
  have hcov : ∀ g', g' = (sphericalMinkowskiSub U).conformalScale (invAbsRadialTime U A)
      (contMDiff_invAbsRadialTime U A hA hAne) (invAbsRadialTime_pos U A hAne) →
      einsteinTensor g' x (openCoordField U i x) (openCoordField U j x) =
        match i, j with
        | 0, 0 => a⁻¹ ^ 2 * (3 * ad ^ 2 - 3 * ap ^ 2 + 2 * a * app + 4 * a * ap / r)
        | 0, 1 => 2 * adp / a
        | 1, 0 => 2 * adp / a
        | 1, 1 => a⁻¹ ^ 2 * (2 * a * addot - 3 * ad ^ 2 + 3 * ap ^ 2 - 4 * a * ap / r)
        | 2, 2 => r ^ 2 * a⁻¹ ^ 2 *
            (2 * a * addot - 3 * ad ^ 2 + 3 * ap ^ 2 - 2 * a * ap / r - 2 * a * app)
        | 3, 3 => (r * Real.sin θ) ^ 2 * a⁻¹ ^ 2 *
            (2 * a * addot - 3 * ad ^ 2 + 3 * ap ^ 2 - 2 * a * ap / r - 2 * a * app)
        | _, _ => 0 := by
    rintro g' rfl
    induction i using fin4_elim
    · induction j using fin4_elim <;>
        exact einsteinTensor_conformalScale_radialTime_01 U A hA hAne x false _
    · induction j using fin4_elim <;>
        exact einsteinTensor_conformalScale_radialTime_01 U A hA hAne x true _
    · induction j using fin4_elim <;>
        exact einsteinTensor_conformalScale_radialTime_23 U A hA hAne x false _
    · induction j using fin4_elim <;>
        exact einsteinTensor_conformalScale_radialTime_23 U A hA hAne x true _
  exact hcov (radialTimeMetric U A hA hAne) (radialTimeMetric_eq_conformalScale U A hA hAne)

end RadialTimeCurvature

end Papers.arxiv_2605_28246

end
