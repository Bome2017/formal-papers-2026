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

public import PaperLib.Geometry.PseudoRiemannian.Collineation
public import Papers.arxiv_2605_28246.ScalarCollapseEqns

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Self-Similar Collapse with Dissipative Heat Flux

Formalizes Section 3 (`main.tex:346--410`) for `radialTimeMetric U A hA hAne`: conformal and
homothetic Killing fields (`radialHomotheticField`), dissipative EMT `dissipativeFluidEMT`,
coordinate equivalence `einsteinTensor_eq_dissipativeTotalEMT_iff`, `(0, 1)` discrepancy,
`q = 0` incompatibility, `selfSimilarFactor D k t r := D - k r² / t²`, Ricci scalar, heat flux
pole blowup, fluid vs. scalar NEC, areal radius `Y₂`, and a joint non-vacuity witness.
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Function LinearMap.BilinForm Manifold Metric Set
open TauCeti TauCeti.Manifold TauCeti.Manifold.ContMDiffNondegenerateMetric TopologicalSpace
open VectorField
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2605_28246

private lemma fin4_elim {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (i : Fin 4) : P i := by fin_cases i <;> assumption
private lemma deriv_eq_of_mem {s : Set ℝ} {f g : ℝ → ℝ} {a : ℝ} (hs : IsOpen s) (ha : a ∈ s)
    (h : ∀ x ∈ s, f x = g x) : deriv f a = deriv g a :=
  Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (hs.mem_nhds ha) h)
private lemma eq_of_deriv_eq_zero {f : ℝ → ℝ} {s : Set ℝ} (ho : IsOpen s) (hc : Convex ℝ s)
    (hf : DifferentiableOn ℝ f s) (hz : ∀ x ∈ s, deriv f x = 0) {x y : ℝ} (hx : x ∈ s)
    (hy : y ∈ s) : f x = f y := hc.is_const_of_fderivWithin_eq_zero hf (fun z hz' ↦ by
  rw [((hf.differentiableAt (ho.mem_nhds hz')).hasDerivAt.hasFDerivAt.hasFDerivWithinAt
    ).fderivWithin (ho.uniqueDiffWithinAt hz'), hz z hz']; simp) hx hy
private lemma eq_const_of_t_mul_deriv_eq_zero {f : ℝ → ℝ} {s : Set ℝ} (ho : IsOpen s)
    (hc : Convex ℝ s) (hne : ∀ t ∈ s, t ≠ 0) (hf : ContDiff ℝ ∞ f)
    (hz : ∀ t ∈ s, t * deriv f t = 0) {t₁ t₂ : ℝ} (h1 : t₁ ∈ s) (h2 : t₂ ∈ s) : f t₁ = f t₂ :=
  eq_of_deriv_eq_zero ho hc (hf.differentiable (by simp)).differentiableOn
    (fun t ht ↦ (mul_eq_zero.mp (hz t ht)).resolve_left (hne t ht)) h1 h2
private lemma exists_ne_sq_in_open {s : Set ℝ} (hs : IsOpen s) (hp : ∀ r ∈ s, 0 < r)
    {r₀ : ℝ} (hr₀ : r₀ ∈ s) : ∃ r₁ ∈ s, r₁ ^ 2 - r₀ ^ 2 ≠ 0 := by
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.mp hs r₀ hr₀
  exact ⟨r₀ + δ / 2, hb (by rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left,
    abs_of_pos (half_pos hδ)]; exact half_lt_self hδ), by nlinarith [hp r₀ hr₀, half_pos hδ]⟩
private lemma radialTime_eventuallyEq_box {U : Opens SphericalDom} {A B : ℝ → ℝ → ℝ}
    (hEq : ∀ y : U, A (openPt y 0) (openPt y 1) = B (openPt y 0) (openPt y 1)) (x : U) :
    ∃ Nt Nr : Set ℝ, IsOpen Nt ∧ IsOpen Nr ∧ openPt x 0 ∈ Nt ∧ openPt x 1 ∈ Nr ∧
      ∀ t ∈ Nt, ∀ r ∈ Nr, A t r = B t r := by
  let φ := fun p : ℝ × ℝ ↦ mkSphericalPt p.1 p.2 (openPt x 2) (openPt x 3)
  have hφ : Continuous φ := by simp_rw [φ, mkSphericalPt_def]; exact (EuclideanSpace.equiv
    (Fin 4) ℝ).symm.continuous.comp (continuous_pi (fin4_elim continuous_fst continuous_snd
    continuous_const continuous_const))
  obtain ⟨Nt, Nr, hNt, hNr, hx0, hx1, hsub⟩ := isOpen_prod_iff.mp ((IsOpen.isOpenMap_subtype_val
    SphericalDom.isOpen _ U.isOpen).preimage hφ) (openPt x 0) (openPt x 1)
    ⟨x.1, x.2, by simp only [φ, openPt_def, mkSphericalPt_eta]⟩
  refine ⟨Nt, Nr, hNt, hNr, hx0, hx1, fun t ht r hr ↦ ?_⟩
  obtain ⟨y0, hy0, hy⟩ := hsub (Set.mk_mem_prod ht hr)
  have hc (k : Fin 4) : (φ (t, r)) k = openPt (⟨y0, hy0⟩ : U) k := by
    rw [openPt_def]; exact congrArg (fun z : EuclideanSpace ℝ (Fin 4) ↦ z k) hy.symm
  rw [show t = openPt (⟨y0, hy0⟩ : U) 0 by simpa [φ, mkSphericalPt_zero] using hc 0,
    show r = openPt (⟨y0, hy0⟩ : U) 1 by simpa [φ, mkSphericalPt_one] using hc 1]
  exact hEq ⟨y0, hy0⟩
private lemma derivs_of_quadratic_separable {A : ℝ → ℝ → ℝ} {γ β : ℝ → ℝ} {I_t I_r : Set ℝ}
    (hIt : IsOpen I_t) (hIr : IsOpen I_r) (hγ : ContDiff ℝ ∞ γ) (hβ : ContDiff ℝ ∞ β)
    (hEq : ∀ t ∈ I_t, ∀ r ∈ I_r, A t r = γ t * r ^ 2 + β t) {t r : ℝ} (ht : t ∈ I_t)
    (hr : r ∈ I_r) : deriv (fun s ↦ A s r) t = deriv γ t * r ^ 2 + deriv β t ∧
      deriv (fun u ↦ A t u) r = 2 * γ t * r := by
  rw [deriv_eq_of_mem hIt ht fun s hs ↦ hEq s hs r hr,
    deriv_eq_of_mem hIr hr fun u hu ↦ hEq t ht u hu]
  exact ⟨((((hγ.differentiable (by simp)) t).hasDerivAt.mul_const (r ^ 2)).add
      ((hβ.differentiable (by simp)) t).hasDerivAt).deriv,
    ((((hasDerivAt_pow 2 r).const_mul (γ t)).add_const (β t)).congr_deriv (by ring)).deriv⟩

/-! ### 1. Conformal and Homothetic Killing Fields -/

section ConformalKilling

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))

/-- Conformal Killing field `𝓛_V g = 2 Φ g` (`main.tex:351`), delegating to the canonical
`PaperLib` definition `PseudoRiemannian.IsConformalKillingFieldWith`. -/
abbrev IsConformalKillingField (Φ : M → ℝ) (V : Π x : M, TangentSpace I x) : Prop :=
  PseudoRiemannian.IsConformalKillingFieldWith g Φ V

lemma isConformalKillingField_def (Φ : M → ℝ) (V : Π x : M, TangentSpace I x) :
    IsConformalKillingField g Φ V ↔
      CMDiff ∞ (T% V) ∧ ∀ (x : M) (u v : TangentSpace I x),
        g.lieDerivMetric g.leviCivitaConnection V x u v = 2 * Φ x * g x u v :=
  PseudoRiemannian.isConformalKillingFieldWith_def g Φ V

lemma isConformalKillingField_zero_iff (V : Π x : M, TangentSpace I x) :
    IsConformalKillingField g 0 V ↔
      CMDiff ∞ (T% V) ∧ g.IsKillingField g.leviCivitaConnection V :=
  PseudoRiemannian.isConformalKillingFieldWith_zero_iff

/-- Homothetic Killing field `𝓛_V g = 2 c g` for constant `c` (`main.tex:351`), delegating to
the canonical `PaperLib` definition `PseudoRiemannian.IsHomotheticFieldWith`. -/
abbrev IsHomotheticKillingField (c : ℝ) (V : Π x : M, TangentSpace I x) : Prop :=
  PseudoRiemannian.IsHomotheticFieldWith g c V

lemma isHomotheticKillingField_def (c : ℝ) (V : Π x : M, TangentSpace I x) :
    IsHomotheticKillingField g c V ↔
      CMDiff ∞ (T% V) ∧ ∀ (x : M) (u v : TangentSpace I x),
        g.lieDerivMetric g.leviCivitaConnection V x u v = 2 * c * g x u v :=
  (PseudoRiemannian.isHomotheticFieldWith_iff g c V).trans
    (PseudoRiemannian.isConformalKillingFieldWith_iff g (fun _ ↦ c) V)

lemma isHomotheticKillingField_zero_iff (V : Π x : M, TangentSpace I x) :
    IsHomotheticKillingField g 0 V ↔
      CMDiff ∞ (T% V) ∧ g.IsKillingField g.leviCivitaConnection V :=
  PseudoRiemannian.isHomotheticFieldWith_zero_iff

end ConformalKilling

/-- Radial homothetic field `X = t ∂_t + r ∂_r` on `U : Opens SphericalDom` (`main.tex:351`). -/
def radialHomotheticField (U : Opens SphericalDom) :
    Π x : U, TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x :=
  fun x ↦ openPt x 0 • openCoordField U 0 x + openPt x 1 • openCoordField U 1 x

lemma radialHomotheticField_def (U : Opens SphericalDom) (x : U) : radialHomotheticField U x =
    openPt x 0 • openCoordField U 0 x + openPt x 1 • openCoordField U 1 x := by
  unfold radialHomotheticField; rfl

@[simp] lemma toOpenVec_radialHomotheticField (U : Opens SphericalDom) (x : U) :
    toOpenVec x (radialHomotheticField U x) = openPt x 0 • coordVec 0 + openPt x 1 • coordVec 1 :=
  by rw [radialHomotheticField_def, map_add, map_smul, map_smul, toOpenVec_openCoordField,
    toOpenVec_openCoordField]

lemma contMDiff_radialHomotheticField (U : Opens SphericalDom) :
    CMDiff ∞ (T% (radialHomotheticField U)) := by
  have hc (k : Fin 4) : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ) ∞
      (fun y : U ↦ openPt y k) :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.contMDiff.comp (contMDiff_openPt U)
  rw [funext (radialHomotheticField_def U)]
  exact ((hc 0).smul_section (contMDiff_openCoordField U 0)).add_section
    ((hc 1).smul_section (contMDiff_openCoordField U 1))

lemma mdifferentiableAt_radialHomotheticField (U : Opens SphericalDom) (x : U) :
    MDiffAt (T% (radialHomotheticField U)) x :=
  (contMDiff_radialHomotheticField U x).mdifferentiableAt (by simp)
private lemma mlieBracket_radialHomotheticField_openCoordField (U : Opens SphericalDom)
    (k : Fin 4) (x : U) : mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      (radialHomotheticField U) (openCoordField U k) x =
      (if k = 0 ∨ k = 1 then (-1 : ℝ) else 0) • openCoordField U k x := by
  have hext : extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x = openPt (U := U) := by
    ext y; simp [extChartAt, Opens.chartAt_eq, chartAt, openPt_def]
  refine (eq_mlieBracket_of_mvfderiv_extChartAt (mdifferentiableAt_radialHomotheticField U x)
    (mdifferentiableAt_openCoordField U k x) ?_).symm
  let L : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).smulRight (coordVec 0) +
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).smulRight (coordVec 1)
  simp_rw [hext, mvfderiv_openPt_apply, toOpenVec_openCoordField, toOpenVec_radialHomotheticField]
  rw [show (fun y : U ↦ openPt y 0 • coordVec 0 + openPt y 1 • coordVec 1) =
      fun y ↦ L (openPt y) from funext fun y ↦ by simp [L, EuclideanSpace.proj],
    mvfderiv_const, _root_.zero_apply, zero_sub, show mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      (fun y : U ↦ L (openPt y)) x (openCoordField U k x) = L (coordVec k) from by
      change mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (L ∘ openPt (U := U)) x _ = _
      rw [mvfderiv_comp_apply_of_differentiableAt (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)))
        L.differentiableAt (mdifferentiableAt_openPt U x), L.fderiv, mvfderiv_openPt_apply,
        toOpenVec_openCoordField]]
  fin_cases k <;> simp [L, EuclideanSpace.proj, coordVec_apply, map_neg, map_zero]

section RadialTimeHomothetic
variable (U : Opens SphericalDom) (A : ℝ → ℝ → ℝ) (hA : ContDiff ℝ ∞ (Function.uncurry A))
  (hAne : ∀ x : U, A (openPt x 0) (openPt x 1) ≠ 0)
private lemma mvfderiv_radialTimeMetric_diag (x : U) (i : Fin 4) :
    let a := A (openPt x 0) (openPt x 1); let ad := deriv (fun t ↦ A t (openPt x 1)) (openPt x 0)
    let ap := deriv (fun r ↦ A (openPt x 0) r) (openPt x 1)
    let D := -2 * (openPt x 0 * ad + openPt x 1 * ap) / a ^ 3
    mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (fun y : U ↦ radialTimeMetric U A hA hAne y
        (openCoordField U i y) (openCoordField U i y)) x (radialHomotheticField U x) =
      match i with
      | 0 => D | 1 => -D | 2 => -(2 * openPt x 1 ^ 2 / a ^ 2 + openPt x 1 ^ 2 * D)
      | 3 => -(2 * (openPt x 1 * Real.sin (openPt x 2)) ^ 2 / a ^ 2 +
          (openPt x 1 * Real.sin (openPt x 2)) ^ 2 * D) := by
  intro a ad ap D; have ha0 : a ≠ 0 := hAne x
  have hd : HasDerivAt (fun t : ℝ ↦ t⁻¹ ^ 2) (-2 / a ^ 3) a := by
    rw [show (fun t : ℝ ↦ t⁻¹ ^ 2) = fun t ↦ (t ^ 2)⁻¹ from funext fun t ↦ inv_pow t 2]
    exact ((hasDerivAt_pow 2 a).inv (pow_ne_zero 2 ha0)).congr_deriv (by norm_num; field_simp)
  have hAinv : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 4) ↦ (A (z 0) (z 1))⁻¹ ^ 2)
      ((-2 * ad / a ^ 3) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4) +
        (-2 * ap / a ^ 3) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)) (openPt x) := by
    refine (hd.comp_hasFDerivAt (openPt x) (hasFDerivAt_radialTime hA)).congr_fderiv ?_
    ext v; simp only [_root_.add_apply, smul_apply, smul_eq_mul, EuclideanSpace.proj,
      PiLp.proj_apply]; dsimp only [a, ad, ap]; ring
  have hmul {s : EuclideanSpace ℝ (Fin 4) → ℝ} {s' : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ}
      (hs : HasFDerivAt s s' (openPt x)) (k : Fin 4) (hg : ∀ y : U,
        radialTimeMetric U A hA hAne y (openCoordField U k y) (openCoordField U k y) =
          s (openPt y) * (A (openPt y 0) (openPt y 1))⁻¹ ^ 2) :
      mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (fun y : U ↦ radialTimeMetric U A hA hAne y
          (openCoordField U k y) (openCoordField U k y)) x (radialHomotheticField U x) =
        (openPt x 0 * s' (coordVec 0) + openPt x 1 * s' (coordVec 1)) / a ^ 2 +
          s (openPt x) * D := by
    rw [funext hg, mvfderiv_ambient_apply (hs.fun_mul hAinv).differentiableAt,
      (hs.fun_mul hAinv).fderiv, toOpenVec_radialHomotheticField]
    simp [coordVec_apply, EuclideanSpace.proj, map_add, map_smul, smul_eq_mul]
    dsimp only [a, D]; ring
  let p1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).hasFDerivAt (x := openPt x)
  induction i using fin4_elim
  · rw [hmul (hasFDerivAt_const 1 _) 0 fun y ↦ by rw [radialTimeMetric_openCoordField]; simp]; simp
  · rw [hmul (hasFDerivAt_const (-1) _) 1 fun y ↦ by rw [radialTimeMetric_openCoordField]; simp]
    simp
  · rw [hmul (p1.pow 2).neg 2 fun y ↦ by
      rw [radialTimeMetric_openCoordField]; simp [EuclideanSpace.proj]]
    simp [coordVec_apply, EuclideanSpace.proj]; ring
  · rw [hmul ((p1.mul ((Real.hasDerivAt_sin (openPt x 2)).comp_hasFDerivAt (openPt x)
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).hasFDerivAt (x := openPt x)))).pow 2).neg 3
      fun y ↦ by rw [radialTimeMetric_openCoordField]; simp [EuclideanSpace.proj]]
    simp [coordVec_apply, EuclideanSpace.proj]; ring
private lemma mvfderiv_radialTimeMetric_offDiag (x : U) {i j : Fin 4} (hij : i ≠ j) :
    mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (fun y : U ↦ radialTimeMetric U A hA hAne y
        (openCoordField U i y) (openCoordField U j y)) x (radialHomotheticField U x) = 0 := by
  rw [show (fun y : U ↦ radialTimeMetric U A hA hAne y (openCoordField U i y)
      (openCoordField U j y)) = fun _ ↦ 0 from funext fun y ↦ by
    rw [radialTimeMetric_openCoordField]; induction i using fin4_elim <;>
      induction j using fin4_elim <;> first | exact absurd rfl hij | rfl,
    mvfderiv_const, _root_.zero_apply]
/-- Exact Lie derivative of `radialTimeMetric` along `X = t ∂_t + r ∂_r` (`main.tex:351`):
`𝓛_X g = (2 - 2 (t Ȧ + r A') / A) g`. -/
theorem lieDerivMetric_radialTimeMetric_homothetic (x : U) :
    let a := A (openPt x 0) (openPt x 1); let ad := deriv (fun t ↦ A t (openPt x 1)) (openPt x 0)
    let ap := deriv (fun r ↦ A (openPt x 0) r) (openPt x 1); let g := radialTimeMetric U A hA hAne
    g.lieDerivMetric g.leviCivitaConnection (radialHomotheticField U) x =
      (2 - 2 * (openPt x 0 * ad + openPt x 1 * ap) / a) • (g x).toBilinForm := by
  intro a ad ap g; dsimp only [g]; have ha0 : a ≠ 0 := hAne x
  refine (openCoordBasis U x).ext fun i ↦ (openCoordBasis U x).ext fun j ↦ ?_
  simp only [openCoordBasis_apply, LinearMap.smul_apply, ContinuousLinearMap.toBilinForm_apply,
    smul_eq_mul]
  rw [(radialTimeMetric U A hA hAne).isLeviCivitaConnection_leviCivitaConnection
    |>.lieDerivMetric_eq_mvfderiv (mdifferentiableAt_radialHomotheticField U x)
      (mdifferentiableAt_openCoordField U i x) (mdifferentiableAt_openCoordField U j x)]
  have hbr (k : Fin 4) := mlieBracket_radialHomotheticField_openCoordField U k x
  by_cases hij : i = j
  · subst hij; rw [mvfderiv_radialTimeMetric_diag U A hA hAne x i, hbr i]
    simp only [map_smul, smul_apply, smul_eq_mul, radialTimeMetric_openCoordField]
    induction i using fin4_elim <;> simp only [Fin.isValue, Fin.reduceEq, or_self, or_true,
      or_false, ↓reduceIte] <;> dsimp only [a, ad, ap] at ha0 ⊢ <;> field_simp [ha0] <;> ring
  · rw [mvfderiv_radialTimeMetric_offDiag U A hA hAne x hij, hbr i, hbr j]
    have h0 : radialTimeMetric U A hA hAne x (openCoordField U i x)
        (openCoordField U j x) = 0 := by
      rw [radialTimeMetric_openCoordField]; induction i using fin4_elim <;>
        induction j using fin4_elim <;> first | exact absurd rfl hij | rfl
    simp only [map_smul, smul_apply, smul_eq_mul, h0, mul_zero, sub_self]
/-- `X = t ∂_t + r ∂_r` is a homothetic Killing field (`Φ = 1`) iff `t Ȧ + r A' = 0` on `U`. -/
theorem isHomotheticKillingField_radialHomotheticField_iff :
    IsHomotheticKillingField (radialTimeMetric U A hA hAne) 1 (radialHomotheticField U) ↔
      ∀ x : U, openPt x 0 * deriv (fun t ↦ A t (openPt x 1)) (openPt x 0) +
        openPt x 1 * deriv (fun r ↦ A (openPt x 0) r) (openPt x 1) = 0 := by
  rw [IsHomotheticKillingField, PseudoRiemannian.isHomotheticFieldWith_iff,
    PseudoRiemannian.isConformalKillingFieldWith_iff]
  refine ⟨fun ⟨_, h⟩ x ↦ ?_, fun h ↦ ⟨contMDiff_radialHomotheticField U, fun x u v ↦ ?_⟩⟩
  · have hx := h x (openCoordField U 0 x) (openCoordField U 0 x)
    rw [lieDerivMetric_radialTimeMetric_homothetic U A hA hAne x] at hx
    simp only [LinearMap.smul_apply, ContinuousLinearMap.toBilinForm_apply, smul_eq_mul,
      radialTimeMetric_openCoordField, mul_one] at hx
    have hc := mul_right_cancel₀ (pow_ne_zero 2 (inv_ne_zero (hAne x))) hx
    field_simp [hAne x] at hc; linarith
  · rw [lieDerivMetric_radialTimeMetric_homothetic U A hA hAne x, h x]
    simp [LinearMap.smul_apply, ContinuousLinearMap.toBilinForm_apply, smul_eq_mul]
/-- Every self-similar conformal factor `A(t, r) = f (t / r)` makes `X = t ∂_t + r ∂_r` a
homothetic Killing field with `Φ = 1` (`main.tex:351--352`). -/
theorem isHomotheticKillingField_of_selfSimilar (f : ℝ → ℝ)
    (hf : ∀ x : U, DifferentiableAt ℝ f (openPt x 0 / openPt x 1))
    (hself : ∀ x : U, A (openPt x 0) (openPt x 1) = f (openPt x 0 / openPt x 1)) :
    IsHomotheticKillingField (radialTimeMetric U A hA hAne) 1 (radialHomotheticField U) := by
  rw [isHomotheticKillingField_radialHomotheticField_iff]; intro x
  obtain ⟨Nt, Nr, hNt, hNr, ht_m, hr_m, hbox⟩ :=
    radialTime_eventuallyEq_box (B := fun t r ↦ f (t / r)) hself x
  have hr0 : openPt x 1 ≠ 0 := (openPt_r_pos x).ne'
  have hdt : deriv (fun t ↦ f (t / openPt x 1)) (openPt x 0) =
      deriv f (openPt x 0 / openPt x 1) * (1 / openPt x 1) :=
    ((hf x).hasDerivAt.comp (openPt x 0)
      ((hasDerivAt_id (openPt x 0)).div_const (openPt x 1))).deriv
  have hdr : deriv (fun r ↦ f (openPt x 0 / r)) (openPt x 1) =
      deriv f (openPt x 0 / openPt x 1) * (-(openPt x 0) / openPt x 1 ^ 2) :=
    ((hf x).hasDerivAt.comp (openPt x 1) (((hasDerivAt_const (openPt x 1)
      (openPt x 0)).div (hasDerivAt_id (openPt x 1)) hr0).congr_deriv (by simp))).deriv
  rw [deriv_eq_of_mem hNt ht_m fun t ht ↦ hbox t ht (openPt x 1) hr_m,
    deriv_eq_of_mem hNr hr_m fun r hr ↦ hbox (openPt x 0) ht_m r hr, hdt, hdr]
  field_simp [hr0]; ring
end RadialTimeHomothetic

/-! ### 2. Dissipative EMT, `(0, 1)` Discrepancy, and `q = 0` Incompatibility -/

section GeneralDissipative
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
/-- Dissipative fluid EMT `T_{μν} = (ρ + p) u_μ u_ν - p g_{μν} + q_μ u_ν + q_ν u_μ` (`:355`). -/
def dissipativeFluidEMT (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (u qVec : Π x : M, TangentSpace I x) (ρ p : M → ℝ) (x : M) :
    LinearMap.BilinForm ℝ (TangentSpace I x) :=
  perfectFluidEMT g u ρ p x + (g x (qVec x)).toLinearMap.smulRight (g x (u x)).toLinearMap +
    (g x (u x)).toLinearMap.smulRight (g x (qVec x)).toLinearMap
lemma dissipativeFluidEMT_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (u qVec : Π x : M, TangentSpace I x) (ρ p : M → ℝ) (x : M) :
    dissipativeFluidEMT g u qVec ρ p x = perfectFluidEMT g u ρ p x +
      (g x (qVec x)).toLinearMap.smulRight (g x (u x)).toLinearMap +
      (g x (u x)).toLinearMap.smulRight (g x (qVec x)).toLinearMap := by
  unfold dissipativeFluidEMT; rfl
@[simp] lemma dissipativeFluidEMT_apply (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (u qVec : Π x : M, TangentSpace I x) (ρ p : M → ℝ) (x : M) (v w : TangentSpace I x) :
    dissipativeFluidEMT g u qVec ρ p x v w = (ρ x + p x) * (g x (u x) v * g x (u x) w) -
      p x * g x v w + g x (qVec x) v * g x (u x) w + g x (u x) v * g x (qVec x) w := by
  rw [dissipativeFluidEMT_def]; simp [smul_eq_mul]
end GeneralDissipative

/-- Radial heat-flux vector field `q^μ = (0, q A, 0, 0)` with `g(u, qVec) = 0` and `-q²`. -/
def radialHeatFlux (U : Opens SphericalDom) (A : ℝ → ℝ → ℝ) (q : U → ℝ) (x : U) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x :=
  q x • (A (openPt x 0) (openPt x 1) • openCoordField U 1 x)
lemma radialHeatFlux_def (U : Opens SphericalDom) (A : ℝ → ℝ → ℝ) (q : U → ℝ) (x : U) :
    radialHeatFlux U A q x = q x • (A (openPt x 0) (openPt x 1) • openCoordField U 1 x) := by
  unfold radialHeatFlux; rfl
@[simp] lemma toOpenVec_radialHeatFlux (U : Opens SphericalDom) (A : ℝ → ℝ → ℝ)
    (q : U → ℝ) (x : U) : toOpenVec x (radialHeatFlux U A q x) =
      (q x * A (openPt x 0) (openPt x 1)) • coordVec 1 := by
  rw [radialHeatFlux_def, map_smul, map_smul, toOpenVec_openCoordField, smul_smul]

section RadialTimeDissipative
variable (U : Opens SphericalDom) (A : ℝ → ℝ → ℝ) (hA : ContDiff ℝ ∞ (Function.uncurry A))
  (hAne : ∀ x : U, A (openPt x 0) (openPt x 1) ≠ 0)
/-- Orthogonality `g(u, qVec) = 0` between comoving 4-velocity and radial heat flux. -/
theorem radialTimeMetric_comovingVelocity_radialHeatFlux (q : U → ℝ) (x : U) :
    radialTimeMetric U A hA hAne x (comovingVelocity U A x) (radialHeatFlux U A q x) = 0 := by
  simp [comovingVelocity_def, radialHeatFlux_def]
/-- Normalization `g(qVec, qVec) = -q²` of the spacelike radial heat flux vector. -/
theorem radialTimeMetric_radialHeatFlux_self (q : U → ℝ) (x : U) :
    radialTimeMetric U A hA hAne x (radialHeatFlux U A q x) (radialHeatFlux U A q x) =
      -(q x ^ 2) := by
  simp only [radialHeatFlux_def, map_smul, smul_apply, smul_eq_mul,
    radialTimeMetric_openCoordField, Fin.isValue]; field_simp [hAne x]
/-- Coordinate components of `dissipativeFluidEMT` in the `openCoordField` frame. -/
theorem dissipativeFluidEMT_radialTime_openCoordField (ρ p q : U → ℝ) (x : U) (i j : Fin 4) :
    let a := A (openPt x 0) (openPt x 1); let r := openPt x 1; let θ := openPt x 2
    let g := radialTimeMetric U A hA hAne
    dissipativeFluidEMT g (comovingVelocity U A) (radialHeatFlux U A q) ρ p x
        (openCoordField U i x) (openCoordField U j x) = match i, j with
      | 0, 0 => a⁻¹ ^ 2 * ρ x | 0, 1 => -(q x) * a⁻¹ ^ 2 | 1, 0 => -(q x) * a⁻¹ ^ 2
      | 1, 1 => a⁻¹ ^ 2 * p x | 2, 2 => r ^ 2 * a⁻¹ ^ 2 * p x
      | 3, 3 => (r * Real.sin θ) ^ 2 * a⁻¹ ^ 2 * p x | _, _ => 0 := by
  intro a r θ g; have ha0 : a ≠ 0 := hAne x; dsimp only [a, r, θ, g] at ha0 ⊢
  simp only [dissipativeFluidEMT_apply, comovingVelocity_def, radialHeatFlux_def, map_smul,
    smul_apply, smul_eq_mul]
  induction i using fin4_elim <;> induction j using fin4_elim <;>
    simp only [radialTimeMetric_openCoordField, Fin.isValue, mul_zero, zero_mul, add_zero,
      zero_add, sub_zero, mul_neg, neg_mul, sub_neg_eq_add, neg_zero] <;>
    first | done | (field_simp [ha0]; done) | (field_simp [ha0]; ring)
/-- Equivalence between `G_{μν} = T^{(m,diss)}_{μν} + T^{(φ)}_{μν}` (homogeneous `φ = φ(t)`,
`8π G = 1` units) and Eqs. `main.tex:385, 388, 364` together with `2 Ȧ'/A = -q A⁻²`. -/
theorem einsteinTensor_eq_dissipativeTotalEMT_iff {φt : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φt)
    (ρ p q : U → ℝ) (V : ℝ → ℝ) (x : U) :
    let a := A (openPt x 0) (openPt x 1); let ad := deriv (fun t ↦ A t (openPt x 1)) (openPt x 0)
    let ap := deriv (fun r ↦ A (openPt x 0) r) (openPt x 1)
    let addot := deriv (fun t ↦ deriv (fun s ↦ A s (openPt x 1)) t) (openPt x 0)
    let adp := deriv (fun t ↦ deriv (fun s ↦ A t s) (openPt x 1)) (openPt x 0)
    let app := deriv (fun r ↦ deriv (fun s ↦ A (openPt x 0) s) r) (openPt x 1)
    let phid := deriv φt (openPt x 0); let r := openPt x 1; let g := radialTimeMetric U A hA hAne
    (einsteinTensor g x = dissipativeFluidEMT g (comovingVelocity U A)
        (radialHeatFlux U A q) ρ p x + scalarEMT g (fun y : U ↦ φt (openPt y 0)) V x) ↔
      (ρ x = 3 * ad ^ 2 - 3 * ap ^ 2 + 2 * a * app + 4 * a * ap / r -
          1 / 2 * a ^ 2 * phid ^ 2 - V (φt (openPt x 0))) ∧
        (p x = 2 * a * addot - 3 * ad ^ 2 + 3 * ap ^ 2 - 4 * a * ap / r -
          1 / 2 * a ^ 2 * phid ^ 2 + V (φt (openPt x 0))) ∧
        (app / a - ap / (r * a) = 0) ∧ (2 * adp / a = -(q x) * a⁻¹ ^ 2) := by
  intro a ad ap addot adp app phid r g
  have ha0 : a ≠ 0 := hAne x; have hr0 : r ≠ 0 := (openPt_r_pos x).ne'; constructor
  · intro hE; have hc (i j : Fin 4) := congrArg (fun B : LinearMap.BilinForm ℝ _ ↦
      B (openCoordField U i x) (openCoordField U j x)) hE
    have h00 := hc 0 0; have h11 := hc 1 1; have h22 := hc 2 2; have h01 := hc 0 1
    simp only [g, LinearMap.add_apply, einsteinTensor_radialTimeMetric_openCoordField,
      dissipativeFluidEMT_radialTime_openCoordField,
      scalarEMT_homogeneous_radialTime_openCoordField (hφ := hφ), Fin.isValue, add_zero]
      at h00 h11 h22 h01
    have h00' := congrArg (a ^ 2 * ·) h00; have h11' := congrArg (a ^ 2 * ·) h11
    have h22' := congrArg ((a ^ 2 / r ^ 2) * ·) h22
    dsimp only [a, ad, ap, addot, adp, app, phid, r] at ha0 hr0 h00' h11' h22' h01 ⊢
    field_simp [ha0, hr0] at h00' h11' h22'
    have hlin : r * app - ap = 0 := (mul_eq_zero.mp (show 2 * a * (r * app - ap) = 0 by
      linarith)).resolve_left (mul_ne_zero two_ne_zero ha0)
    exact ⟨by field_simp [hr0]; linarith, by field_simp [hr0]; linarith,
      by field_simp [ha0, hr0]; linarith, h01⟩
  · rintro ⟨hρ, hp, hiso, h01⟩
    refine (openCoordBasis U x).ext fun i ↦ (openCoordBasis U x).ext fun j ↦ ?_
    simp only [openCoordBasis_apply, LinearMap.add_apply]; dsimp only [g]
    rw [einsteinTensor_radialTimeMetric_openCoordField,
      dissipativeFluidEMT_radialTime_openCoordField,
      scalarEMT_homogeneous_radialTime_openCoordField (hφ := hφ)]
    have happ_eq : app = ap / r := by
      dsimp only [a, ap, app, r] at ha0 hr0 hiso ⊢; field_simp [ha0, hr0] at hiso ⊢; linarith
    dsimp only [a, ad, ap, addot, adp, app, phid, r] at ha0 hr0 hρ hp happ_eq h01 ⊢
    induction i using fin4_elim <;> induction j using fin4_elim <;>
      simp only [Fin.isValue, add_zero]
    · rw [hρ]; ring
    · exact h01
    · exact h01
    · rw [hp]; ring
    · rw [hp, happ_eq]; field_simp [ha0, hr0]; ring
    · rw [hp, happ_eq]; field_simp [ha0, hr0]; ring
end RadialTimeDissipative

/-- Algebraic equivalence for the paper's `(0, 1)` Eq. (`main.tex:359`). -/
theorem heatflux_eq_paper_iff {a adp q : ℝ} (ha : a ≠ 0) :
    2 * adp / a = -8 * Real.pi * q * a ^ 2 ↔ q = -adp / (4 * Real.pi * a ^ 3) := by
  have hpi := Real.pi_ne_zero; constructor <;> intro h <;> field_simp [ha, hpi] at h ⊢ <;> linarith
/-- Algebraic equivalence for the consistent `G_01 = T_01` equation (`8π G = 1` units). -/
theorem heatflux_eq_consistent_iff {a adp q : ℝ} (ha : a ≠ 0) :
    2 * adp / a = -q * a⁻¹ ^ 2 ↔ q = -2 * a * adp := by
  constructor <;> intro h <;> field_simp [ha] at h ⊢ <;> linarith
/-- **Discrepancy (`main.tex:359` vs. `:355, :385--388`)**: in `8π G = 1` units, `(0, 1)`
of `T^{(m,diss)} + T^{(φ)}` is `-q A⁻²`, differing from `-8π q A²` (`A ≡ 2, q = 1`). -/
theorem heatflux_eq_discrepancy_counterexample (ρ p : (⊤ : Opens SphericalDom) → ℝ)
    {φt : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φt) (V : ℝ → ℝ) :
    let U : Opens SphericalDom := ⊤; let A : ℝ → ℝ → ℝ := fun _ _ ↦ 2
    let hA : ContDiff ℝ ∞ (Function.uncurry A) := contDiff_const
    let hAne : ∀ x : U, A (openPt x 0) (openPt x 1) ≠ 0 := fun _ ↦ two_ne_zero
    let q : U → ℝ := fun _ ↦ 1; let g := radialTimeMetric U A hA hAne
    let x₀ : U := ⟨mkSphericalDom 1 1 (Real.pi / 2) 0 one_pos
      (Set.mem_Ioo.mpr ⟨by positivity, by linarith [Real.pi_pos]⟩), trivial⟩
    (dissipativeFluidEMT g (comovingVelocity U A) (radialHeatFlux U A q) ρ p x₀ +
        scalarEMT g (fun y : U ↦ φt (openPt y 0)) V x₀)
        (openCoordField U 0 x₀) (openCoordField U 1 x₀) =
      -(q x₀) * (A (openPt x₀ 0) (openPt x₀ 1))⁻¹ ^ 2 ∧
      -(q x₀) * (A (openPt x₀ 0) (openPt x₀ 1))⁻¹ ^ 2 ≠
        -8 * Real.pi * q x₀ * A (openPt x₀ 0) (openPt x₀ 1) ^ 2 := by
  intro U A hA hAne q g x₀; refine ⟨?_, by norm_num [A, q]; linarith [Real.two_le_pi]⟩
  dsimp only [g]; rw [LinearMap.add_apply, LinearMap.add_apply,
    dissipativeFluidEMT_radialTime_openCoordField U A hA hAne ρ p q x₀ 0 1,
    scalarEMT_homogeneous_radialTime_openCoordField U A hA hAne hφ V x₀ 0 1]; simp
/-- **Self-similar `q = 0` incompatibility (`main.tex:362`)**: isotropy (`:364`), `q = 0`
(`Ȧ' = 0`), and `t Ȧ + r A' = 0` on `I_t × I_r` (`0 ∉ I_t, I_r ⊆ (0, ∞)`) force `A` constant. -/
theorem no_nonconstant_selfSimilar_of_zero_heatFlux (A : ℝ → ℝ → ℝ)
    (hA : ContDiff ℝ ∞ (Function.uncurry A)) {I_t I_r : Set ℝ} (hIt_open : IsOpen I_t)
    (hIt_conv : Convex ℝ I_t) (hIt_ne0 : ∀ t ∈ I_t, t ≠ 0) (hIr_open : IsOpen I_r)
    (hIr_conv : Convex ℝ I_r) (hIr_pos : ∀ r ∈ I_r, 0 < r) (hiso : ∀ t ∈ I_t, ∀ r ∈ I_r,
      deriv (fun s ↦ deriv (fun u ↦ A t u) s) r - deriv (fun u ↦ A t u) r / r = 0)
    (hfe4 : ∀ t ∈ I_t, ∀ r ∈ I_r, deriv (fun s ↦ deriv (fun u ↦ A s u) r) t = 0)
    (hss : ∀ t ∈ I_t, ∀ r ∈ I_r,
      t * deriv (fun s ↦ A s r) t + r * deriv (fun u ↦ A t u) r = 0) :
    ∀ t₁ ∈ I_t, ∀ r₁ ∈ I_r, ∀ t₂ ∈ I_t, ∀ r₂ ∈ I_r, A t₁ r₁ = A t₂ r₂ := by
  intro t₁ ht₁ r₁ hr₁ t₂ ht₂ r₂ hr₂
  obtain ⟨hβ_cd, hA_eq⟩ :=
    evoluf_of_isotropy_fe4 A hA hIt_open hIt_conv hIr_open hIr_conv hIr_pos ht₁ hr₁ hiso hfe4
  let γ₀ := -(deriv (fun r ↦ A t₁ r) r₁ / (2 * r₁)); let β := fun t ↦ A t r₁ + γ₀ * r₁ ^ 2
  obtain ⟨r₃, hr₃, hsq_ne⟩ := exists_ne_sq_in_open hIr_open hIr_pos hr₁
  have hhom : ∀ t ∈ I_t, ∀ r ∈ I_r, t * deriv β t - 2 * γ₀ * r ^ 2 = 0 := fun t ht r hr ↦ by
    obtain ⟨hdt, hdr⟩ := derivs_of_quadratic_separable (A := A) hIt_open hIr_open
      (contDiff_const (c := -γ₀)) hβ_cd (fun s hs u hu ↦ by rw [hA_eq s hs u hu]; ring) ht hr
    have hrel := hss t ht r hr; rw [hdt, hdr, deriv_const] at hrel; linear_combination hrel
  have hγ₀ : γ₀ = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp (by
    linear_combination hhom t₁ ht₁ r₁ hr₁ - hhom t₁ ht₁ r₃ hr₃)).resolve_right
    hsq_ne)).resolve_left two_ne_zero
  have hβ_const : β t₁ = β t₂ := eq_const_of_t_mul_deriv_eq_zero hIt_open hIt_conv hIt_ne0 hβ_cd
    (fun t ht ↦ by have h0 := hhom t ht r₁ hr₁; rw [hγ₀] at h0; linear_combination h0) ht₁ ht₂
  have h1 := hA_eq t₁ ht₁ r₁ hr₁; have h2 := hA_eq t₂ ht₂ r₂ hr₂
  dsimp only [β, γ₀] at h1 h2 hβ_const hγ₀; rw [h1, h2, hβ_const, hγ₀]; ring

/-! ### 3. Self-Similar Solution `A₂ = D - k r²/t²`, Curvature, Heat Flux, Energy Conditions -/

/-- Self-similar conformal factor `A₂(t, r) = D - k r² / t²` (`main.tex:370`). -/
def selfSimilarFactor (D k t r : ℝ) : ℝ := D - k * r ^ 2 / t ^ 2
lemma selfSimilarFactor_def (D k t r : ℝ) :
    selfSimilarFactor D k t r = D - k * r ^ 2 / t ^ 2 := by unfold selfSimilarFactor; rfl
@[simp] lemma selfSimilarFactor_apply (D k t r : ℝ) :
    selfSimilarFactor D k t r = D - k * r ^ 2 / t ^ 2 := selfSimilarFactor_def D k t r
/-- Smooth global extension agreeing with `selfSimilarFactor D k` on `[t₀, ∞) × ℝ` (`t₀ > 0`). -/
def selfSimilarCutoff (D k t₀ t r : ℝ) : ℝ :=
  D - k * r ^ 2 * (Real.smoothTransition ((t - t₀ / 2) / (t₀ / 2)) / t ^ 2)
lemma selfSimilarCutoff_def (D k t₀ t r : ℝ) : selfSimilarCutoff D k t₀ t r =
    D - k * r ^ 2 * (Real.smoothTransition ((t - t₀ / 2) / (t₀ / 2)) / t ^ 2) := by
  unfold selfSimilarCutoff; rfl
lemma selfSimilarCutoff_eq {D k t₀ t r : ℝ} (ht₀ : 0 < t₀) (ht : t₀ ≤ t) :
    selfSimilarCutoff D k t₀ t r = selfSimilarFactor D k t r := by
  rw [selfSimilarCutoff_def, Real.smoothTransition.one_of_one_le
    ((one_le_div (half_pos ht₀)).mpr (by linarith)), selfSimilarFactor_def]; ring
/-- Smoothness of the global cutoff extension `selfSimilarCutoff D k t₀` for `t₀ > 0`. -/
theorem contDiff_selfSimilarCutoff {D k t₀ : ℝ} (ht₀ : 0 < t₀) :
    ContDiff ℝ ∞ (Function.uncurry (selfSimilarCutoff D k t₀)) := by
  let g := fun t : ℝ ↦ Real.smoothTransition ((t - t₀ / 2) / (t₀ / 2)) / t ^ 2
  have hg : ContDiff ℝ ∞ g := contDiff_iff_contDiffAt.mpr fun t ↦ by
    by_cases ht : t < t₀ / 2
    · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq (Filter.eventually_of_mem
        (Iio_mem_nhds ht) fun s hs ↦ by simp [g, Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs.le) (half_pos ht₀).le)])
    · exact (Real.smoothTransition.contDiffAt.comp t ((contDiffAt_id.sub
        contDiffAt_const).div_const (t₀ / 2))).div (contDiffAt_id.pow 2)
        (pow_ne_zero 2 (lt_of_lt_of_le (half_pos ht₀) (not_lt.mp ht)).ne')
  rw [show Function.uncurry (selfSimilarCutoff D k t₀) = fun p : ℝ × ℝ ↦
      D - k * p.2 ^ 2 * g p.1 from funext fun p ↦ selfSimilarCutoff_def _ _ _ _ _]
  exact contDiff_const.sub ((contDiff_const.mul (contDiff_snd.pow 2)).mul (hg.comp contDiff_fst))
private lemma derivs_selfSimilarFactor {D k t r : ℝ} (ht : t ≠ 0) :
    deriv (fun s ↦ selfSimilarFactor D k s r) t = 2 * k * r ^ 2 / t ^ 3 ∧
      deriv (fun u ↦ selfSimilarFactor D k t u) r = -(2 * k * r / t ^ 2) ∧
      deriv (fun s ↦ deriv (fun u ↦ selfSimilarFactor D k u r) s) t = -(6 * k * r ^ 2 / t ^ 4) ∧
      deriv (fun s ↦ deriv (fun u ↦ selfSimilarFactor D k s u) r) t = 4 * k * r / t ^ 3 ∧
      deriv (fun u ↦ deriv (fun v ↦ selfSimilarFactor D k t v) u) r = -(2 * k / t ^ 2) := by
  have ht1 : ∀ s ≠ 0, deriv (fun u ↦ selfSimilarFactor D k u r) s = 2 * k * r ^ 2 / s ^ 3 :=
    fun s hs ↦ by simp_rw [selfSimilarFactor_def]; exact (((hasDerivAt_const s D).sub
      ((hasDerivAt_const s (k * r ^ 2)).div (hasDerivAt_pow 2 s) (pow_ne_zero 2 hs))).congr_deriv
      (by field_simp [hs]; ring)).deriv
  have hr1 : ∀ t' u, deriv (fun v ↦ selfSimilarFactor D k t' v) u = -(2 * k * u / t' ^ 2) :=
    fun t' u ↦ by simp_rw [selfSimilarFactor_def]; exact (((hasDerivAt_const u D).sub
      (((hasDerivAt_pow 2 u).const_mul k).div_const (t' ^ 2))).congr_deriv (by ring)).deriv
  refine ⟨ht1 t ht, hr1 t r, ?_, ?_, ?_⟩
  · rw [deriv_eq_of_mem isOpen_ne ht ht1]; exact (((hasDerivAt_const t (2 * k * r ^ 2)).div
      (hasDerivAt_pow 3 t) (pow_ne_zero 3 ht)).congr_deriv (by field_simp [ht]; ring)).deriv
  · rw [show (fun s ↦ deriv (fun u ↦ selfSimilarFactor D k s u) r) =
        fun s ↦ -(2 * k * r) / s ^ 2 from funext fun s ↦ by rw [hr1 s r]; ring]
    exact (((hasDerivAt_const t (-(2 * k * r))).div (hasDerivAt_pow 2 t)
      (pow_ne_zero 2 ht)).congr_deriv (by field_simp [ht]; ring)).deriv
  · rw [show (fun u ↦ deriv (fun v ↦ selfSimilarFactor D k t v) u) =
      fun u ↦ -(2 * k / t ^ 2) * u from funext fun u ↦ by rw [hr1 t u]; ring]; simp
/-- `A₂(t, r) = D - k r² / t²` satisfies both pressure isotropy (`:364`) and homothetic
self-similarity `t Ȧ + r A' = 0` for `t ≠ 0, r ≠ 0`. -/
theorem selfSimilarFactor_solves_isotropy_homothetic {D k t r : ℝ} (ht : t ≠ 0) (hr : r ≠ 0) :
    (deriv (fun u ↦ deriv (fun v ↦ selfSimilarFactor D k t v) u) r -
        deriv (fun v ↦ selfSimilarFactor D k t v) r / r = 0) ∧
      (t * deriv (fun s ↦ selfSimilarFactor D k s r) t +
        r * deriv (fun v ↦ selfSimilarFactor D k t v) r = 0) := by
  obtain ⟨h1, h2, _, _, h5⟩ := derivs_selfSimilarFactor (D := D) (k := k) (r := r) ht
  rw [h1, h2, h5]; constructor <;> field_simp [ht, hr] <;> ring
/-- Any smooth `A(t, r)` solving pressure isotropy (`:364`) and homothetic self-similarity
`t Ȧ + r A' = 0` on `I_t × I_r` (`0 ∉ I_t, I_r ⊆ (0, ∞)`) has the form `D - k r² / t²`. -/
theorem selfSimilar_of_isotropy_homothetic (A : ℝ → ℝ → ℝ)
    (hA : ContDiff ℝ ∞ (Function.uncurry A)) {I_t I_r : Set ℝ} (hIt_open : IsOpen I_t)
    (hIt_conv : Convex ℝ I_t) (hIt_ne0 : ∀ t ∈ I_t, t ≠ 0) (hIr_open : IsOpen I_r)
    (hIr_conv : Convex ℝ I_r) (hIr_pos : ∀ r ∈ I_r, 0 < r) (hiso : ∀ t ∈ I_t, ∀ r ∈ I_r,
      deriv (fun s ↦ deriv (fun u ↦ A t u) s) r - deriv (fun u ↦ A t u) r / r = 0)
    (hss : ∀ t ∈ I_t, ∀ r ∈ I_r,
      t * deriv (fun s ↦ A s r) t + r * deriv (fun u ↦ A t u) r = 0) :
    ∃ D k : ℝ, ∀ t ∈ I_t, ∀ r ∈ I_r, A t r = selfSimilarFactor D k t r := by
  rcases I_t.eq_empty_or_nonempty with rfl | ⟨t₀, ht₀⟩; · exact ⟨0, 0, fun _ h ↦ False.elim h⟩
  rcases I_r.eq_empty_or_nonempty with rfl | ⟨r₀, hr₀⟩; · exact ⟨0, 0, fun _ _ _ h ↦ False.elim h⟩
  obtain ⟨hγ_cd, hβ_cd, hA_eq⟩ := evolution_of_isotropy A hA hIr_open hIr_conv hIr_pos hr₀ hiso
  let γ := fun t ↦ deriv (fun r ↦ A t r) r₀ / (2 * r₀); let β := fun t ↦ A t r₀ - γ t * r₀ ^ 2
  obtain ⟨r₁, hr₁, hsq_ne⟩ := exists_ne_sq_in_open hIr_open hIr_pos hr₀
  have hode : ∀ t ∈ I_t, ∀ r ∈ I_r, (t * deriv γ t + 2 * γ t) * r ^ 2 + t * deriv β t = 0 :=
    fun t ht r hr ↦ by
      obtain ⟨hdt, hdr⟩ :=
        derivs_of_quadratic_separable hIt_open hIr_open hγ_cd hβ_cd hA_eq ht hr
      have h := hss t ht r hr; rw [hdt, hdr] at h; linear_combination h
  have hγ_ode : ∀ t ∈ I_t, t * deriv γ t + 2 * γ t = 0 := fun t ht ↦ (mul_eq_zero.mp (by
    linear_combination hode t ht r₁ hr₁ - hode t ht r₀ hr₀)).resolve_right hsq_ne
  have hβ_const : ∀ t ∈ I_t, β t = β t₀ := fun t ht ↦ eq_const_of_t_mul_deriv_eq_zero hIt_open
    hIt_conv hIt_ne0 hβ_cd (fun s hs ↦ by
      have h0 := hode s hs r₀ hr₀; rw [hγ_ode s hs] at h0; linear_combination h0) ht ht₀
  let k := -(t₀ ^ 2 * γ t₀)
  have hγ_eq : ∀ t ∈ I_t, t ^ 2 * γ t = -k := fun t ht ↦ by
    simpa [k] using eq_of_deriv_eq_zero hIt_open hIt_conv
      ((differentiable_pow 2).mul (hγ_cd.differentiable (by simp))).differentiableOn
      (fun s hs ↦ by rw [(((hasDerivAt_pow 2 s).mul ((hγ_cd.differentiable
        (by simp)) s).hasDerivAt).congr_deriv (show _ = s * (s * deriv γ s + 2 * γ s)
          by ring)).deriv, hγ_ode s hs, mul_zero]) ht ht₀
  refine ⟨β t₀, k, fun t ht r hr ↦ ?_⟩
  have hγt : γ t = -k / t ^ 2 := by field_simp [hIt_ne0 t ht]; linarith [hγ_eq t ht]
  have hAt := hA_eq t ht r hr; have hBt := hβ_const t ht
  dsimp only [γ, β] at hAt hBt hγt; rw [hAt, hBt, hγt, selfSimilarFactor_def]; ring
/-- Classification of smooth ratio-dependent solutions `A(t, r) = f (r / t)` of pressure
isotropy `A'' - A' / r = 0` (`main.tex:368--370`). -/
theorem selfSimilar_classification_of_ratio (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    {I_t I_r : Set ℝ} (hIt_conv : Convex ℝ I_t) (hIt_ne0 : ∀ t ∈ I_t, t ≠ 0)
    (hIr_open : IsOpen I_r) (hIr_conv : Convex ℝ I_r) (hIr_pos : ∀ r ∈ I_r, 0 < r)
    (hiso : ∀ t ∈ I_t, ∀ r ∈ I_r,
      deriv (fun s ↦ deriv (fun u ↦ f (u / t)) s) r - deriv (fun u ↦ f (u / t)) r / r = 0) :
    ∃ D k : ℝ, ∀ t ∈ I_t, ∀ r ∈ I_r, f (r / t) = selfSimilarFactor D k t r := by
  rcases I_t.eq_empty_or_nonempty with rfl | ⟨t₀, ht₀⟩; · exact ⟨0, 0, fun _ h ↦ False.elim h⟩
  rcases I_r.eq_empty_or_nonempty with rfl | ⟨r₀, hr₀⟩; · exact ⟨0, 0, fun _ _ _ h ↦ False.elim h⟩
  let I_u := (fun p : ℝ × ℝ ↦ p.2 / p.1) '' (I_t ×ˢ I_r)
  have hIu_ne0 : ∀ u ∈ I_u, u ≠ 0 := by
    rintro u ⟨⟨t, r⟩, ⟨ht, hr⟩, rfl⟩; exact div_ne_zero (hIr_pos r hr).ne' (hIt_ne0 t ht)
  have hIu_open : IsOpen I_u := by
    rw [show I_u = ⋃ t ∈ I_t, (fun r ↦ r / t) '' I_r by
      ext u; simp only [I_u, Set.mem_image, Set.mem_prod, Prod.exists, Set.mem_iUnion]
      exact ⟨fun ⟨t, r, ⟨h1, h2⟩, h3⟩ ↦ ⟨t, h1, r, h2, h3⟩,
        fun ⟨t, h1, r, h2, h3⟩ ↦ ⟨t, r, ⟨h1, h2⟩, h3⟩⟩]
    exact isOpen_biUnion fun t ht ↦ by simpa [div_eq_mul_inv] using
      (Homeomorph.mulRight₀ t⁻¹ (inv_ne_zero (hIt_ne0 t ht))).isOpenMap _ hIr_open
  have hIu_conv : Convex ℝ I_u := ((hIt_conv.isPreconnected.prod hIr_conv.isPreconnected).image _
    (continuousOn_snd.div continuousOn_fst fun p hp ↦ hIt_ne0 p.1 hp.1)).convex
  have hf1 : ContDiff ℝ ∞ (deriv f) := (contDiff_deriv_fst (f := fun t _ : ℝ ↦ f t)
    (hf.comp contDiff_fst)).comp (contDiff_id.prodMk (contDiff_const (c := (0 : ℝ))))
  have hf_iso : ∀ u ∈ I_u, deriv (deriv f) u - deriv f u / u = 0 := by
    rintro u ⟨⟨t, r⟩, ⟨ht, hr⟩, rfl⟩; have ht0 := hIt_ne0 t ht; have hr0 := (hIr_pos r hr).ne'
    have h1 (s : ℝ) : deriv (fun v ↦ f (v / t)) s = deriv f (s / t) / t := by
      simpa [Function.comp_def, div_eq_mul_inv] using (((hf.differentiable (by simp))
        (s / t)).hasDerivAt.comp s ((hasDerivAt_id s).div_const t)).deriv
    have h2 : deriv (fun s ↦ deriv (fun v ↦ f (v / t)) s) r = deriv (deriv f) (r / t) / t ^ 2 := by
      simp_rw [h1]; simpa [Function.comp_def, div_eq_mul_inv, sq, mul_assoc] using
        ((((hf1.differentiable (by simp)) (r / t)).hasDerivAt.comp r
          ((hasDerivAt_id r).div_const t)).div_const t).deriv
    have hh := hiso t ht r hr; rw [h2, h1 r] at hh
    exact (div_eq_zero_iff.mp (by convert hh using 1; field_simp [ht0, hr0])).resolve_right
      (pow_ne_zero 2 ht0)
  let u₀ := r₀ / t₀; have hu₀ : u₀ ∈ I_u := ⟨(t₀, r₀), ⟨ht₀, hr₀⟩, rfl⟩
  let k := -(deriv f u₀ / (2 * u₀)); let D := f u₀ + k * u₀ ^ 2
  have hq_const : ∀ u ∈ I_u, deriv f u / u = -2 * k := fun u hu ↦ by
    have hq_diff : DifferentiableOn ℝ (fun w ↦ deriv f w / w) I_u := fun w hw ↦
      (((hf1.differentiable (by simp)) w).div differentiableAt_id
        (hIu_ne0 w hw)).differentiableWithinAt
    have hc := eq_of_deriv_eq_zero hIu_open hIu_conv hq_diff (fun w hw ↦ by
      have hw0 := hIu_ne0 w hw; have hi := hf_iso w hw
      have hd : HasDerivAt (fun x ↦ deriv f x / x)
          ((deriv (deriv f) w * w - deriv f w * 1) / w ^ 2) w :=
        ((hf1.differentiable (by simp)) w).hasDerivAt.fun_div (hasDerivAt_id w) hw0
      rw [hd.deriv]; field_simp [hw0] at hi ⊢; linarith) hu hu₀
    rw [hc, show k = -(deriv f u₀ / (2 * u₀)) from rfl]; field_simp [hIu_ne0 u₀ hu₀]
  have hf_eq : ∀ u ∈ I_u, f u = D - k * u ^ 2 := fun u hu ↦ by
    have hd : Differentiable ℝ (fun w ↦ f w - (D - k * w ^ 2)) := (hf.differentiable
      (by simp)).sub ((differentiable_const _).sub ((differentiable_const _).mul
      (differentiable_pow 2)))
    have hc := eq_of_deriv_eq_zero hIu_open hIu_conv hd.differentiableOn (fun w hw ↦ by
      have hsub : HasDerivAt (fun x ↦ f x - (D - k * x ^ 2)) (deriv f w - -(2 * k * w)) w :=
        ((hf.differentiable (by simp)) w).hasDerivAt.fun_sub
          ((((hasDerivAt_pow 2 w).const_mul k).const_sub D).congr_deriv (by ring))
      have hq := hq_const w hw; rw [hsub.deriv]; field_simp [hIu_ne0 w hw] at hq; linarith)
      hu hu₀
    linarith [hc, show f u₀ - (D - k * u₀ ^ 2) = 0 by simp [D]]
  exact ⟨D, k, fun t ht r hr ↦ by
    rw [hf_eq (r / t) ⟨(t, r), ⟨ht, hr⟩, rfl⟩, selfSimilarFactor_def]; ring⟩
private lemma radialTime_derivs_of_eq_selfSimilar {U : Opens SphericalDom} {A : ℝ → ℝ → ℝ}
    {D k : ℝ} (ht : ∀ x : U, openPt x 0 ≠ 0) (hAgree : ∀ x : U,
      A (openPt x 0) (openPt x 1) = selfSimilarFactor D k (openPt x 0) (openPt x 1)) (x : U) :
    A (openPt x 0) (openPt x 1) = selfSimilarFactor D k (openPt x 0) (openPt x 1) ∧
    deriv (fun t ↦ A t (openPt x 1)) (openPt x 0) = 2 * k * openPt x 1 ^ 2 / openPt x 0 ^ 3 ∧
    deriv (fun r ↦ A (openPt x 0) r) (openPt x 1) = -(2 * k * openPt x 1 / openPt x 0 ^ 2) ∧
    deriv (fun t ↦ deriv (fun s ↦ A s (openPt x 1)) t) (openPt x 0) =
      -(6 * k * openPt x 1 ^ 2 / openPt x 0 ^ 4) ∧
    deriv (fun t ↦ deriv (fun s ↦ A t s) (openPt x 1)) (openPt x 0) =
      4 * k * openPt x 1 / openPt x 0 ^ 3 ∧
    deriv (fun r ↦ deriv (fun s ↦ A (openPt x 0) s) r) (openPt x 1) =
      -(2 * k / openPt x 0 ^ 2) := by
  obtain ⟨Nt, Nr, hNt, hNr, ht_m, hr_m, hbox⟩ := radialTime_eventuallyEq_box hAgree x
  obtain ⟨d1, d2, d3, d4, d5⟩ :=
    derivs_selfSimilarFactor (D := D) (k := k) (r := openPt x 1) (ht x)
  exact ⟨hAgree x, (deriv_eq_of_mem hNt ht_m fun s hs ↦ hbox s hs _ hr_m).trans d1,
    (deriv_eq_of_mem hNr hr_m fun u hu ↦ hbox _ ht_m u hu).trans d2,
    (deriv_eq_of_mem hNt ht_m fun t ht' ↦
      deriv_eq_of_mem hNt ht' fun s hs ↦ hbox s hs _ hr_m).trans d3,
    (deriv_eq_of_mem hNt ht_m fun t ht' ↦
      deriv_eq_of_mem hNr hr_m fun s hs ↦ hbox t ht' s hs).trans d4,
    (deriv_eq_of_mem hNr hr_m fun r hr' ↦
      deriv_eq_of_mem hNr hr' fun s hs ↦ hbox _ ht_m s hs).trans d5⟩

section RadialTimeSelfSimilar
variable (U : Opens SphericalDom) (A : ℝ → ℝ → ℝ) (hA : ContDiff ℝ ∞ (Function.uncurry A))
  (hAne : ∀ x : U, A (openPt x 0) (openPt x 1) ≠ 0)
/-- Exact Ricci scalar for `A₂(t, r) = D - k r² / t²` (`ricci1`, `main.tex:375`):
`R = 12 k (-r² + t²) (k r² + 3 D t²) / t⁶`. -/
theorem scalarCurvature_selfSimilarFactor {D k : ℝ} (ht : ∀ x : U, openPt x 0 ≠ 0)
    (hAgree : ∀ x : U,
      A (openPt x 0) (openPt x 1) = selfSimilarFactor D k (openPt x 0) (openPt x 1)) (x : U) :
    (radialTimeMetric U A hA hAne).scalarCurvature
        (radialTimeMetric U A hA hAne).leviCivitaConnection x =
      12 * k * (-(openPt x 1 ^ 2) + openPt x 0 ^ 2) *
        (k * openPt x 1 ^ 2 + 3 * D * openPt x 0 ^ 2) / openPt x 0 ^ 6 := by
  obtain ⟨ha, had, hap, haddot, _, happ⟩ := radialTime_derivs_of_eq_selfSimilar ht hAgree x
  rw [scalarCurvature_radialTimeMetric U A hA hAne x, ha, had, hap, haddot, happ,
    selfSimilarFactor_def]; field_simp [ht x, (openPt_r_pos x).ne']; ring
/-- Exact `ρ + p` identity for `A₂(t, r) = D - k r² / t²` (`main.tex:385, 388`):
`ρ + p = -4 k A₂ (3 r² + t²) / t⁴ - A₂² φ̇²`. -/
theorem rho_add_p_selfSimilarFactor {φt : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φt)
    (ρ p q : U → ℝ) (V : ℝ → ℝ) {D k : ℝ} (ht : ∀ x : U, openPt x 0 ≠ 0)
    (hAgree : ∀ x : U,
      A (openPt x 0) (openPt x 1) = selfSimilarFactor D k (openPt x 0) (openPt x 1)) (x : U)
    (hE : einsteinTensor (radialTimeMetric U A hA hAne) x =
      dissipativeFluidEMT (radialTimeMetric U A hA hAne)
        (comovingVelocity U A) (radialHeatFlux U A q) ρ p x +
        scalarEMT (radialTimeMetric U A hA hAne) (fun y : U ↦ φt (openPt y 0)) V x) :
    let t := openPt x 0; let r := openPt x 1; let a₂ := selfSimilarFactor D k t r
    ρ x + p x = -4 * k * a₂ * (3 * r ^ 2 + t ^ 2) / t ^ 4 - a₂ ^ 2 * deriv φt t ^ 2 := by
  intro t r a₂; obtain ⟨hρ, hp, _, _⟩ :=
    (einsteinTensor_eq_dissipativeTotalEMT_iff U A hA hAne hφ ρ p q V x).mp hE
  obtain ⟨ha, _, _, haddot, _, happ⟩ := radialTime_derivs_of_eq_selfSimilar ht hAgree x
  have ht0 : t ≠ 0 := ht x; rw [hρ, hp, ha, haddot, happ]; dsimp only [t, r, a₂] at ht0 ⊢
  field_simp [ht0]; ring
/-- Unconditional violation of the fluid NEC (`ρ + p < 0`) whenever `k > 0` and `A₂ > 0`
(`main.tex:409`). -/
theorem fluid_NEC_violated_selfSimilar {φt : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φt)
    (ρ p q : U → ℝ) (V : ℝ → ℝ) {D k : ℝ} (ht : ∀ x : U, openPt x 0 ≠ 0)
    (hAgree : ∀ x : U,
      A (openPt x 0) (openPt x 1) = selfSimilarFactor D k (openPt x 0) (openPt x 1))
    (x : U) (hk : 0 < k) (ha_pos : 0 < selfSimilarFactor D k (openPt x 0) (openPt x 1))
    (hE : einsteinTensor (radialTimeMetric U A hA hAne) x =
      dissipativeFluidEMT (radialTimeMetric U A hA hAne)
        (comovingVelocity U A) (radialHeatFlux U A q) ρ p x +
        scalarEMT (radialTimeMetric U A hA hAne) (fun y : U ↦ φt (openPt y 0)) V x) :
    ρ x + p x < 0 := by
  rw [rho_add_p_selfSimilarFactor U A hA hAne hφ ρ p q V ht hAgree x hE]
  set t := openPt x 0; set r := openPt x 1; set a₂ := selfSimilarFactor D k t r
  have ht0 := ht x; rw [show -4 * k * a₂ * (3 * r ^ 2 + t ^ 2) / t ^ 4 =
    -(4 * k * a₂ * (3 * r ^ 2 + t ^ 2) / t ^ 4) by ring]
  linarith [show 0 < 4 * k * a₂ * (3 * r ^ 2 + t ^ 2) / t ^ 4 by positivity,
    show 0 ≤ a₂ ^ 2 * deriv φt t ^ 2 by positivity]
/-- Non-negativity of the scalar-field NEC (`main.tex:409`): `T^φ(k, k) ≥ 0` on null `k` and
`ρ_φ + p_φ = A² φ̇² ≥ 0`. -/
theorem scalar_NEC_nonneg {φt : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φt) (V : ℝ → ℝ) (x : U) :
    let g := radialTimeMetric U A hA hAne; let u := comovingVelocity U A x
    let n := A (openPt x 0) (openPt x 1) • openCoordField U 1 x
    let Tφ := scalarEMT g (fun y : U ↦ φt (openPt y 0)) V x
    (∀ v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x, g x v v = 0 → 0 ≤ Tφ v v) ∧
      Tφ u u + Tφ n n = A (openPt x 0) (openPt x 1) ^ 2 * deriv φt (openPt x 0) ^ 2 ∧
      0 ≤ Tφ u u + Tφ n n := by
  intro g u n Tφ
  have hsum : Tφ u u + Tφ n n =
      A (openPt x 0) (openPt x 1) ^ 2 * deriv φt (openPt x 0) ^ 2 := by
    dsimp only [Tφ, g, u, n]; simp only [comovingVelocity_def, map_smul, LinearMap.smul_apply,
      smul_eq_mul, scalarEMT_homogeneous_radialTime_openCoordField (hφ := hφ), Fin.isValue]
    field_simp [hAne x]; ring
  refine ⟨fun v hv ↦ ?_, hsum, hsum ▸ by positivity⟩
  dsimp only [Tφ]; rw [scalarEMT_apply, hv, mul_zero, sub_zero]; exact mul_self_nonneg _
end RadialTimeSelfSimilar

/-- Heat-flux solutions for `A₂`: paper (`:379`, `-k r / (π t³ A₂³)`) vs. `8π G = 1`
consistent formula (`-8 k r A₂ / t³`). -/
theorem heatFlux_selfSimilarFactor_eq {D k t r q : ℝ} (ht : t ≠ 0)
    (ha : selfSimilarFactor D k t r ≠ 0) :
    let a := selfSimilarFactor D k t r; let adp := 4 * k * r / t ^ 3
    (2 * adp / a = -8 * Real.pi * q * a ^ 2 ↔ q = -(k * r) / (Real.pi * t ^ 3 * a ^ 3)) ∧
      (2 * adp / a = -q * a⁻¹ ^ 2 ↔ q = -8 * k * r * a / t ^ 3) := by
  intro a adp; refine ⟨?_, ?_⟩
  · rw [heatflux_eq_paper_iff ha]; constructor <;> intro h <;> rw [h] <;> dsimp only [a, adp] <;>
      field_simp [ht, ha, Real.pi_ne_zero]
  · rw [heatflux_eq_consistent_iff ha]; constructor <;> intro h <;> rw [h] <;>
      dsimp only [a, adp] <;> ring
private lemma selfSimilar_pole_tendsto {D k r c : ℝ} (hD : 0 < D) (hk : 0 < k) (hr : 0 < r)
    (hc : 0 < c) (n : ℕ) {m : ℕ} (hm : 0 < m) :
    let t_p := r * Real.sqrt (k / D)
    0 < t_p ∧ selfSimilarFactor D k t_p r = 0 ∧
      (∀ᶠ t in 𝓝[≠] t_p, 0 < t ∧ D * t ^ 2 - k * r ^ 2 ≠ 0) ∧
      Filter.Tendsto (fun t ↦ c * t ^ n * |D * t ^ 2 - k * r ^ 2|⁻¹ ^ m)
        (𝓝[≠] t_p) Filter.atTop := by
  intro t_p; have htp_pos : 0 < t_p := mul_pos hr (Real.sqrt_pos.mpr (div_pos hk hD))
  have htp_sq : t_p ^ 2 = r ^ 2 * (k / D) := by simp [t_p, mul_pow, (div_pos hk hD).le]
  have hvan : D * t_p ^ 2 - k * r ^ 2 = 0 := by rw [htp_sq]; field_simp [hD.ne']; ring
  have hev_ne : ∀ᶠ t in 𝓝[≠] t_p, 0 < t ∧ D * t ^ 2 - k * r ^ 2 ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds htp_pos)]
      with t ht_ne ht_pos
    exact ⟨ht_pos, fun h0 ↦ ht_ne ((sq_eq_sq₀ ht_pos.le htp_pos.le).mp
      (by rw [htp_sq]; field_simp [hD.ne']; linarith))⟩
  have hpoly : Filter.Tendsto (fun t : ℝ ↦ D * t ^ 2 - k * r ^ 2) (𝓝[≠] t_p) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa [hvan] using (by fun_prop : Continuous fun t : ℝ ↦
      D * t ^ 2 - k * r ^ 2).continuousAt (x := t_p) |>.mono_left nhdsWithin_le_nhds,
      hev_ne.mono fun _ h ↦ h.2⟩
  refine ⟨htp_pos, by rw [selfSimilarFactor_def, htp_sq]; field_simp [hD.ne']; ring, hev_ne, ?_⟩
  exact (by fun_prop : Continuous fun t : ℝ ↦ c * t ^ n).continuousWithinAt.pos_mul_atTop
    (mul_pos hc (pow_pos htp_pos n)) ((Filter.tendsto_pow_atTop hm.ne').comp
      (tendsto_inv_nhdsGT_zero.comp (tendsto_abs_nhdsNE_zero.comp hpoly)))
/-- Pole of the paper's heat flux (`:379`) at `t_p = r √(k / D)` when `D > 0, k > 0, r > 0`
(`qrt.pdf` at `D = 100, k = 0.01, r = 1, t = 0.01`). -/
theorem selfSimilarFactor_pole_and_blowup {D k r : ℝ} (hD : 0 < D) (hk : 0 < k) (hr : 0 < r) :
    let t_p := r * Real.sqrt (k / D)
    0 < t_p ∧ selfSimilarFactor D k t_p r = 0 ∧
      Filter.Tendsto (fun t ↦ |-(k * r) / (Real.pi * t ^ 3 * selfSimilarFactor D k t r ^ 3)|)
        (𝓝[≠] t_p) Filter.atTop := by
  intro t_p; obtain ⟨htp_pos, hvan, hev_ne, hten⟩ := selfSimilar_pole_tendsto hD hk hr
    (div_pos (mul_pos hk hr) Real.pi_pos) 3 (m := 3) (by norm_num)
  refine ⟨htp_pos, hvan, hten.congr' (by filter_upwards [hev_ne] with t ⟨ht, hu⟩; rw [show
    -(k * r) / (Real.pi * t ^ 3 * selfSimilarFactor D k t r ^ 3) = -(k * r / Real.pi * t ^ 3) *
      (D * t ^ 2 - k * r ^ 2)⁻¹ ^ 3 by rw [selfSimilarFactor_def]; field_simp [ht.ne',
        Real.pi_pos.ne', hu], abs_mul, abs_neg, abs_pow, abs_inv, abs_of_pos (mul_pos (div_pos
          (mul_pos hk hr) Real.pi_pos) (pow_pos ht 3))])⟩
/-- Concrete vanishing of `A₂(0.01, 1)` for `D = 100, k = 0.01` (`qrt.pdf`). -/
lemma qrt_pole_concrete : selfSimilarFactor 100 0.01 0.01 1 = 0 := by
  norm_num [selfSimilarFactor_def]
/-- Areal radius `Y(t, r) = r / A(t, r)` (`main.tex:373`). -/
def arealRadius (A : ℝ → ℝ → ℝ) (t r : ℝ) : ℝ := r / A t r
lemma arealRadius_def (A : ℝ → ℝ → ℝ) (t r : ℝ) : arealRadius A t r = r / A t r := by
  unfold arealRadius; rfl
@[simp] lemma arealRadius_apply (A : ℝ → ℝ → ℝ) (t r : ℝ) : arealRadius A t r = r / A t r :=
  arealRadius_def A t r
/-- Away from `A₂(t, r) = 0`, `Y₂ = r / A₂` never vanishes for `r > 0` (`main.tex:373`). -/
theorem arealRadius_selfSimilarFactor_ne_zero {D k t r : ℝ} (hr : 0 < r)
    (ha : selfSimilarFactor D k t r ≠ 0) :
    arealRadius (selfSimilarFactor D k) t r ≠ 0 := div_ne_zero hr.ne' ha
/-- For `D > 0, k > 0`, `Y₂` has a pole at `t_p = r √(k / D)`, whereas for `D > 0, k < 0` we have
`A₂ ≥ D > 0` and `Y₂ > 0` everywhere on `t ≠ 0, r > 0`. -/
theorem arealRadius_selfSimilarFactor_pole_vs_neg_k :
    (∀ {D k r : ℝ}, 0 < D → 0 < k → 0 < r →
      let t_p := r * Real.sqrt (k / D)
      selfSimilarFactor D k t_p r = 0 ∧
        Filter.Tendsto (fun t ↦ |arealRadius (selfSimilarFactor D k) t r|) (𝓝[≠] t_p)
          Filter.atTop) ∧
      (∀ {D k t r : ℝ}, 0 < D → k < 0 → t ≠ 0 → 0 < r →
        D ≤ selfSimilarFactor D k t r ∧ 0 < arealRadius (selfSimilarFactor D k) t r) := by
  refine ⟨fun {D k r} hD hk hr ↦ ?_, fun {D k t r} hD hk ht hr ↦ ?_⟩
  · intro t_p; obtain ⟨_, hvan, hev_ne, hten⟩ :=
      selfSimilar_pole_tendsto hD hk hr hr 2 (m := 1) one_pos
    refine ⟨hvan, hten.congr' (by filter_upwards [hev_ne] with t ⟨ht_pos, hu⟩; rw [show
      arealRadius (selfSimilarFactor D k) t r = (r * t ^ 2) * (D * t ^ 2 - k * r ^ 2)⁻¹ by
        rw [arealRadius_apply, selfSimilarFactor_def]; field_simp [ht_pos.ne', hu], pow_one,
      abs_mul, abs_inv, abs_of_pos (mul_pos hr (sq_pos_of_pos ht_pos))])⟩
  · have hge : D ≤ selfSimilarFactor D k t r := by
      rw [selfSimilarFactor_def]; nlinarith [div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg hk.le (sq_nonneg r)) (sq_nonneg t)]
    exact ⟨hge, div_pos hr (lt_of_lt_of_le hD hge)⟩

private lemma three_sub_sq_div_pos {t r : ℝ} (hr0 : 0 < r) (ht : 1 / 2 < t) (hr : r < 3 / 2 * t) :
    0 < selfSimilarFactor 3 1 t r := by
  have hsq : r ^ 2 < 9 / 4 * t ^ 2 := by nlinarith
  have ht2 : 0 < t ^ 2 := by nlinarith
  rw [selfSimilarFactor_def, sub_pos, div_lt_iff₀ ht2]; linarith
/-- **Joint non-vacuity and self-similar discrepancy witness**: on
`U = {1/2 < t, r < 3/2 t}`, `A = selfSimilarCutoff 3 1 (1/2)` instantiates `radialTimeMetric`,
homothetic Killing symmetry, `G = T^{(m,diss)} + T^{(φ)}`, `ρ + p < 0`, `Y₂ ≠ 0`, and at
`(1, 1, π/2, 0)` shows `A = 2, q = -16`, and `2 Ȧ'/A = -q A⁻² ≠ -8π q A²`. -/
theorem selfSimilar_joint_witness :
    let c : ∀ i : Fin 4, Continuous (fun x : SphericalDom ↦ x.1 i) :=
      fun i ↦ (PiLp.continuous_apply 2 _ i).comp continuous_subtype_val
    let U : Opens SphericalDom := ⟨{x : SphericalDom | 1 / 2 < x.1 0 ∧ x.1 1 < 3 / 2 * x.1 0},
      (isOpen_lt continuous_const (c 0)).inter (isOpen_lt (c 1) (continuous_const.mul (c 0)))⟩
    let A := selfSimilarCutoff 3 1 (1 / 2)
    have hA : ContDiff ℝ ∞ (Function.uncurry A) := contDiff_selfSimilarCutoff (by norm_num)
    have hAne : ∀ x : U, A (openPt x 0) (openPt x 1) ≠ 0 := fun x ↦ by
      have hx : 1 / 2 < openPt x 0 ∧ openPt x 1 < 3 / 2 * openPt x 0 := by
        rw [openPt_def]; exact x.2
      rw [show A = selfSimilarCutoff 3 1 (1 / 2) from rfl, selfSimilarCutoff_eq (by norm_num)
        hx.1.le]; exact (three_sub_sq_div_pos (openPt_r_pos x) hx.1 hx.2).ne'
    let g := radialTimeMetric U A hA hAne
    let q (x : U) := -8 * openPt x 1 * A (openPt x 0) (openPt x 1) / openPt x 0 ^ 3
    let ρ (x : U) := let t := openPt x 0; let r := openPt x 1; let a := A t r
      3 * (2 * r ^ 2 / t ^ 3) ^ 2 - 3 * (-(2 * r / t ^ 2)) ^ 2 + 2 * a * (-(2 / t ^ 2)) +
        4 * a * (-(2 * r / t ^ 2)) / r
    let p (x : U) := let t := openPt x 0; let r := openPt x 1; let a := A t r
      2 * a * (-(6 * r ^ 2 / t ^ 4)) - 3 * (2 * r ^ 2 / t ^ 3) ^ 2 +
        3 * (-(2 * r / t ^ 2)) ^ 2 - 4 * a * (-(2 * r / t ^ 2)) / r
    let x₀ : U := ⟨mkSphericalDom 1 1 (Real.pi / 2) 0 one_pos
      (Set.mem_Ioo.mpr ⟨by positivity, by linarith [Real.pi_pos]⟩),
      ⟨by simp [mkSphericalDom_coe, mkSphericalPt_zero]; norm_num,
        by simp [mkSphericalDom_coe, mkSphericalPt_one, mkSphericalPt_zero]; norm_num⟩⟩
    IsHomotheticKillingField g 1 (radialHomotheticField U) ∧
      (∀ x : U, einsteinTensor g x = dissipativeFluidEMT g (comovingVelocity U A)
        (radialHeatFlux U A q) ρ p x + scalarEMT g (fun _ : U ↦ (0 : ℝ)) (fun _ ↦ 0) x) ∧
      (∀ x : U, ρ x + p x < 0 ∧ arealRadius A (openPt x 0) (openPt x 1) ≠ 0) ∧
      (A (openPt x₀ 0) (openPt x₀ 1) = 2 ∧ q x₀ = -16 ∧
        2 * deriv (fun t ↦ deriv (fun s ↦ A t s) (openPt x₀ 1)) (openPt x₀ 0) /
          A (openPt x₀ 0) (openPt x₀ 1) ≠
            -8 * Real.pi * q x₀ * A (openPt x₀ 0) (openPt x₀ 1) ^ 2) := by
  intro c U A hA hAne g q ρ p x₀
  have hAgree : ∀ x : U, A (openPt x 0) (openPt x 1) =
      selfSimilarFactor 3 1 (openPt x 0) (openPt x 1) :=
    fun x ↦ selfSimilarCutoff_eq (by norm_num) (by rw [openPt_def]; exact x.2.1.le)
  have ht : ∀ x : U, openPt x 0 ≠ 0 := fun x ↦ by rw [openPt_def]; linarith [x.2.1]
  have hHom : IsHomotheticKillingField g 1 (radialHomotheticField U) :=
    (isHomotheticKillingField_radialHomotheticField_iff U A hA hAne).mpr fun x ↦ by
      obtain ⟨_, had, hap, _, _, _⟩ := radialTime_derivs_of_eq_selfSimilar ht hAgree x
      rw [had, hap]; field_simp [ht x]; ring
  have hEin : ∀ x : U, einsteinTensor g x = dissipativeFluidEMT g (comovingVelocity U A)
      (radialHeatFlux U A q) ρ p x + scalarEMT g (fun _ : U ↦ (0 : ℝ)) (fun _ ↦ 0) x :=
    fun x ↦ (einsteinTensor_eq_dissipativeTotalEMT_iff U A hA hAne (φt := fun _ ↦ (0 : ℝ))
      contDiff_const ρ p q (fun _ ↦ 0) x).mpr (by
      obtain ⟨ha, had, hap, haddot, hadp, happ⟩ :=
        radialTime_derivs_of_eq_selfSimilar ht hAgree x
      dsimp only [ρ, p, q]; rw [ha, had, hap, haddot, hadp, happ, deriv_const']
      refine ⟨by ring, by ring, by field_simp [hAne x, (openPt_r_pos x).ne']; ring, ?_⟩
      rw [← ha]; field_simp [ht x, hAne x]; ring)
  have hx0 : openPt x₀ 0 = 1 := by simp [x₀, openPt_def, mkSphericalDom_coe, mkSphericalPt_zero]
  have hx1 : openPt x₀ 1 = 1 := by simp [x₀, openPt_def, mkSphericalDom_coe, mkSphericalPt_one]
  have ha2 : A (openPt x₀ 0) (openPt x₀ 1) = 2 := by
    rw [hAgree x₀, selfSimilarFactor_def, hx0, hx1]; norm_num
  have hq16 : q x₀ = -16 := by dsimp only [q]; rw [ha2, hx0, hx1]; norm_num
  obtain ⟨_, _, _, _, hadp, _⟩ := radialTime_derivs_of_eq_selfSimilar ht hAgree x₀
  refine ⟨hHom, hEin, fun x ↦ ?_, ha2, hq16, ?_⟩
  · have hpos := three_sub_sq_div_pos (t := openPt x 0) (r := openPt x 1) (openPt_r_pos x)
      (by rw [openPt_def]; exact x.2.1) (by rw [openPt_def]; exact x.2.2)
    exact ⟨fluid_NEC_violated_selfSimilar U A hA hAne contDiff_const ρ p q _ ht hAgree x
      one_pos hpos (hEin x), by rw [arealRadius_apply, hAgree x]; exact
        arealRadius_selfSimilarFactor_ne_zero (openPt_r_pos x) hpos.ne'⟩
  · rw [hadp, ha2, hq16, hx0, hx1]; norm_num; linarith [Real.two_le_pi]

end Papers.arxiv_2605_28246

end
