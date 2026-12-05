module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. S. de Castro, "From gauge-covariant
   Noether invariants to electromagnetic velocity-dependent mechanics", arXiv:2610.38128 (v1),
   https://arxiv.org/abs/2610.38128. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Lorentzian.Basic
public import PaperLib.Geometry.Manifold.CartanCalculus
public import PaperLib.Geometry.PseudoRiemannian.Soliton
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.CrossProduct
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Acceleration
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Existence

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.LinearAlgebra.QuadraticForm.Signature
import TauCeti.Analysis.Calculus.Gradient

/-!
# Core Definitions for `arXiv:2610.38128v1`

Shared canonical carriers and domain definitions for A. S. de Castro's
*"From gauge-covariant Noether invariants to electromagnetic velocity-dependent mechanics"*:

* Euclidean 3-space `Vec3`, `N`-particle configuration space `Config N`, flattening equivalences
  `flattenConfig` / `coordConfig`, and particle-wise gradients `gradAt`.
* Three-dimensional cross product `cross3` wrapping `Mathlib.LinearAlgebra.CrossProduct` on `Vec3`.
* Mostly-minus Lorentzian signature `(+, -, -, -)` predicate `IsMostlyMinusLorentzian`, flat 4D
  Minkowski metric `minkowski13Metric4`, spacetime coordinate map `spacetimePoint`, and the inertial
  electromagnetic 1-form `minkowskiEMForm`.
* Relativistic Lorentz factor `lorentzGamma`, coordinate-time Lagrangian `relLagrangian`, EM
  velocity-dependent potential `emPotentialU`, and trajectory predicates (`IsProperTimeParam`,
  `IsWorldlineLorentzTrajectory`, `IsCoordEulerLagrange`).
-/

public section

noncomputable section

open Bundle CovariantDerivative Filter Function Manifold Module Set TauCeti TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold Topology

namespace Papers.arxiv_2610_38128

/-! ### 1. Euclidean 3-Space, `N`-Particle Configurations, and Cross Product -/

/-- Three-dimensional Euclidean space `ℝ³`. -/
abbrev Vec3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Four-dimensional spacetime coordinate space `ℝ⁴`. -/
abbrev Euc4 : Type := EuclideanSpace ℝ (Fin 4)

/-- Configuration space `(ℝ³)^N` for an `N`-particle system. -/
abbrev Config (N : ℕ) : Type := Fin N → Vec3

/-- Continuous linear equivalence flattening `Config N` onto `Fin (N * 3) → ℝ`, used for
`Manifold.PointVectorField` and `Manifold.noetherCurrent` bridges. -/
def coordConfig (N : ℕ) : Config N ≃L[ℝ] (Fin (N * 3) → ℝ) :=
  let toFun : Config N → (Fin (N * 3) → ℝ) :=
    fun r k ↦ r (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  let invFun : (Fin (N * 3) → ℝ) → Config N :=
    fun x i ↦ (EuclideanSpace.equiv (Fin 3) ℝ).symm fun j ↦ x (finProdFinEquiv (i, j))
  LinearEquiv.toContinuousLinearEquiv
    { toFun := toFun
      invFun := invFun
      left_inv := fun r ↦ by
        ext i j
        simp only [toFun, invFun, Equiv.symm_apply_apply]
        rfl
      right_inv := fun x ↦ by
        ext k
        dsimp only [toFun, invFun]
        exact congrArg x (Equiv.apply_symm_apply finProdFinEquiv k)
      map_add' := fun r s ↦ by
        ext k
        simp [toFun]
      map_smul' := fun c r ↦ by
        ext k
        simp [toFun] }

/-- Continuous linear equivalence between `(ℝ³)^N` and `EuclideanSpace ℝ (Fin (N * 3))`. -/
def flattenConfig (N : ℕ) : Config N ≃L[ℝ] EuclideanSpace ℝ (Fin (N * 3)) :=
  (coordConfig N).trans (EuclideanSpace.equiv (Fin (N * 3)) ℝ).symm.toContinuousLinearEquiv

@[simp, grind =]
theorem coordConfig_apply {N : ℕ} (r : Config N) (k : Fin (N * 3)) :
    coordConfig N r k = r (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := by rfl

@[simp, grind =]
theorem coordConfig_symm_apply {N : ℕ} (x : Fin (N * 3) → ℝ) (i : Fin N) (j : Fin 3) :
    (coordConfig N).symm x i j = x (finProdFinEquiv (i, j)) := by rfl

@[simp, grind =]
theorem flattenConfig_apply {N : ℕ} (r : Config N) (k : Fin (N * 3)) :
    flattenConfig N r k = r (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := by rfl

@[simp, grind =]
theorem flattenConfig_symm_apply {N : ℕ} (x : EuclideanSpace ℝ (Fin (N * 3)))
    (i : Fin N) (j : Fin 3) :
    (flattenConfig N).symm x i j = x (finProdFinEquiv (i, j)) := by rfl

/-- Inner product invariance under `flattenConfig`. -/
theorem inner_flattenConfig {N : ℕ} (r s : Config N) :
    ⟪flattenConfig N r, flattenConfig N s⟫_ℝ = ∑ i : Fin N, ⟪r i, s i⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, flattenConfig_apply]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Equiv.symm_apply_apply]

/-- Partial gradient `∂f/∂x_i ∈ ℝ³` of a scalar function `f : Config N → ℝ` with respect to
particle `i : Fin N`. -/
def gradAt {N : ℕ} (i : Fin N) (f : Config N → ℝ) (x : Config N) : Vec3 :=
  gradient (fun u : Vec3 ↦ f (Function.update x i u)) (x i)

theorem gradAt_def {N : ℕ} (i : Fin N) (f : Config N → ℝ) (x : Config N) :
    gradAt i f x = gradient (fun u : Vec3 ↦ f (Function.update x i u)) (x i) := by rfl

/-- Decomposition of the Fréchet derivative on `Config N` into particle-wise gradients `gradAt`. -/
theorem fderiv_config_eq_sum_inner_gradAt {N : ℕ} {f : Config N → ℝ} {x : Config N}
    (hf : DifferentiableAt ℝ f x) (δx : Config N) :
    fderiv ℝ f x δx = ∑ i : Fin N, ⟪gradAt i f x, δx i⟫_ℝ := by
  let singleCLM (i : Fin N) : Vec3 →L[ℝ] Config N :=
    ContinuousLinearMap.pi fun j ↦ if j = i then ContinuousLinearMap.id ℝ Vec3 else 0
  have hsingleCLM_apply (i j : Fin N) (u : Vec3) :
      singleCLM i u j = if j = i then u else 0 := by
    simp only [singleCLM, ContinuousLinearMap.pi_apply]
    split_ifs <;> rfl
  have hupd_eq (i : Fin N) : (fun u : Vec3 ↦ Function.update x i u) =
      fun u ↦ (x - singleCLM i (x i)) + singleCLM i u := by
    funext u; ext j
    simp only [Function.update_apply, Pi.add_apply, Pi.sub_apply, hsingleCLM_apply]
    split_ifs with h
    · subst h; abel
    · abel
  have hupd_deriv (i : Fin N) :
      HasFDerivAt (fun u : Vec3 ↦ Function.update x i u) (singleCLM i) (x i) := by
    rw [hupd_eq i]
    simpa using (hasFDerivAt_const (x - singleCLM i (x i)) (x i)).add (singleCLM i).hasFDerivAt
  have hf_comp (i : Fin N) :
      HasFDerivAt (fun u : Vec3 ↦ f (Function.update x i u))
        ((fderiv ℝ f x).comp (singleCLM i)) (x i) := by
    have hf' : HasFDerivAt f (fderiv ℝ f x) (Function.update x i (x i)) := by
      simpa only [Function.update_eq_self] using hf.hasFDerivAt
    exact hf'.comp (x i) (hupd_deriv i)
  have hgrad (i : Fin N) : ⟪gradAt i f x, δx i⟫_ℝ = fderiv ℝ f x (singleCLM i (δx i)) := by
    rw [gradAt_def, ← InnerProductSpace.toDual_apply_apply, toDual_gradient,
      (hf_comp i).fderiv, ContinuousLinearMap.comp_apply]
  have hsum_vec : (∑ i : Fin N, singleCLM i (δx i)) = δx := by
    ext j
    simp only [Finset.sum_apply, hsingleCLM_apply, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  simp_rw [hgrad, ← map_sum, hsum_vec]

/-- Bilinear cross product on `Vec3 := EuclideanSpace ℝ (Fin 3)` wrapping Mathlib's
`crossProduct`. -/
def cross3 : Vec3 →ₗ[ℝ] Vec3 →ₗ[ℝ] Vec3 where
  toFun a :=
    { toFun := fun b ↦
        (EuclideanSpace.equiv (Fin 3) ℝ).symm
          (crossProduct (EuclideanSpace.equiv (Fin 3) ℝ a)
            (EuclideanSpace.equiv (Fin 3) ℝ b))
      map_add' := fun b₁ b₂ ↦ by simp [map_add]
      map_smul' := fun c b ↦ by simp [map_smul] }
  map_add' a₁ a₂ := by ext b j; simp [map_add]
  map_smul' c a := by ext b j; simp [map_smul]

theorem cross3_def (a b : Vec3) :
    cross3 a b =
      (EuclideanSpace.equiv (Fin 3) ℝ).symm
        (crossProduct (EuclideanSpace.equiv (Fin 3) ℝ a)
          (EuclideanSpace.equiv (Fin 3) ℝ b)) := by rfl

@[simp, grind =]
theorem cross3_apply (a b : Vec3) :
    cross3 a b =
      (EuclideanSpace.equiv (Fin 3) ℝ).symm
        ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0] := by
  rw [cross3_def, cross_apply]; rfl

theorem cross3_anticomm (a b : Vec3) : -(cross3 a b) = cross3 b a := by
  ext i; fin_cases i <;> simp [WithLp.ofLp_toLp] <;> ring

theorem cross3_self (a : Vec3) : cross3 a a = 0 := by
  ext i; fin_cases i <;> simp [WithLp.ofLp_toLp] <;> ring

theorem inner_cross3_left (a b : Vec3) : ⟪a, cross3 a b⟫_ℝ = 0 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, cross3_apply,
    PiLp.coe_symm_continuousLinearEquiv, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  ring

theorem inner_cross3_right (a b : Vec3) : ⟪b, cross3 a b⟫_ℝ = 0 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, cross3_apply,
    PiLp.coe_symm_continuousLinearEquiv, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  ring

theorem cross3_triple_perm (a b c : Vec3) : ⟪a, cross3 b c⟫_ℝ = ⟪b, cross3 c a⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, cross3_apply,
    PiLp.coe_symm_continuousLinearEquiv, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  ring

theorem cross3_triple_swap (a b c : Vec3) : ⟪a, cross3 b c⟫_ℝ = -⟪b, cross3 a c⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, cross3_apply,
    PiLp.coe_symm_continuousLinearEquiv, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  ring

theorem cross3_cross3_eq_smul_sub_smul (a b c : Vec3) :
    cross3 (cross3 a b) c = ⟪a, c⟫_ℝ • b - ⟪b, c⟫_ℝ • a := by
  ext i; fin_cases i <;>
    simp [PiLp.inner_apply, cross3_apply, Fin.sum_univ_three] <;>
    ring

/-! ### 2. Mostly-Minus `(+, -, -, -)` Lorentzian Geometry & Flat EM Potential -/

/-- A smooth symmetric nondegenerate metric `g` has **mostly-minus Lorentzian signature**
`(+, -, ..., -)` in `n` spatial dimensions if its pointwise signature is `(1, n)` everywhere. -/
def IsMostlyMinusLorentzian {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (n : ℕ) (g : ContMDiffNondegenerateMetric (I := I) (M := M)) : Prop :=
  ∀ x : M, g.signature x = (1, n)

theorem isMostlyMinusLorentzian_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (n : ℕ) (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    IsMostlyMinusLorentzian n g ↔ ∀ x : M, g.signature x = (1, n) := Iff.rfl

@[simp, grind =]
theorem isMostlyMinusLorentzian_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (n : ℕ) (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    IsMostlyMinusLorentzian n g ↔ ∀ x : M, g.signature x = (1, n) := Iff.rfl

/-- Negating a `(n, 1)` Lorentzian metric yields a `(1, n)` mostly-minus Lorentzian metric. -/
theorem isMostlyMinusLorentzian_iff_isLorentzianMetric_of_neg
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (n : ℕ) {g h : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (hneg : ∀ x u v, g x u v = -(h x u v)) :
    IsMostlyMinusLorentzian n g ↔ IsLorentzianMetric n h := by
  have hsig (x : M) : g.signature x = ((h.signature x).2, (h.signature x).1) := by
    have hq : (g x).toBilinForm.toQuadraticMap = -(h x).toBilinForm.toQuadraticMap := by
      ext v; simp [hneg x v v]
    refine Prod.ext ?_ ?_
    · rw [ContMDiffNondegenerateMetric.signature_fst, hq, sigPos_neg,
        ← ContMDiffNondegenerateMetric.signature_snd]
    · rw [ContMDiffNondegenerateMetric.signature_snd, hq, sigNeg_neg,
        ← ContMDiffNondegenerateMetric.signature_fst]
  simp only [isMostlyMinusLorentzian_iff, isLorentzianMetric_iff, hsig, Prod.ext_iff]
  exact ⟨fun H x ↦ ⟨(H x).2, (H x).1⟩, fun H x ↦ ⟨(H x).2, (H x).1⟩⟩

/-- The `(+, -, -, -)` Minkowski bilinear form `u 0 * v 0 - u 1 * v 1 - u 2 * v 2 - u 3 * v 3`
on `Euc4 := EuclideanSpace ℝ (Fin 4)`. -/
def minkowski13BilinCLM : Euc4 →L[ℝ] Euc4 →L[ℝ] ℝ :=
  -minkowskiBilin4CLM

theorem minkowski13BilinCLM_def : minkowski13BilinCLM = -minkowskiBilin4CLM := by rfl

@[simp, grind =]
theorem minkowski13BilinCLM_apply (u v : Euc4) :
    minkowski13BilinCLM u v = u 0 * v 0 - u 1 * v 1 - u 2 * v 2 - u 3 * v 3 := by
  simp only [minkowski13BilinCLM, neg_apply, minkowskiBilin4CLM_apply]
  ring

theorem minkowski13BilinCLM_isSymm : minkowski13BilinCLM.toBilinForm.IsSymm :=
  ⟨fun u v ↦ by simp only [ContinuousLinearMap.toBilinForm_apply, minkowski13BilinCLM_apply]; ring⟩

theorem minkowski13BilinCLM_nondegenerate : minkowski13BilinCLM.toBilinForm.Nondegenerate := by
  have h1 : ∀ u : Euc4, (∀ v, minkowski13BilinCLM.toBilinForm u v = 0) → u = 0 := by
    intro u hu
    exact minkowskiBilin4CLM_nondegenerate.1 u fun v ↦ by
      have hv := hu v
      simp only [ContinuousLinearMap.toBilinForm_apply, minkowski13BilinCLM,
        neg_apply, neg_eq_zero] at hv
      exact hv
  exact ⟨h1, fun v hv ↦ h1 v fun u ↦ by rw [minkowski13BilinCLM_isSymm.eq]; exact hv u⟩

/-- Four-dimensional Minkowski spacetime metric with signature `(+, -, -, -)` (`(1, 3)`). -/
def minkowski13Metric4 :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Euc4)) (M := Euc4) :=
  constNondegenerateMetric minkowski13BilinCLM
    minkowski13BilinCLM_isSymm minkowski13BilinCLM_nondegenerate

theorem minkowski13Metric4_def :
    minkowski13Metric4 =
      constNondegenerateMetric minkowski13BilinCLM
        minkowski13BilinCLM_isSymm minkowski13BilinCLM_nondegenerate := by rfl

@[simp, grind =]
theorem minkowski13Metric4_apply (x : Euc4)
    (u v : TangentSpace 𝓘(ℝ, Euc4) x) :
    minkowski13Metric4 x u v =
      minkowski13BilinCLM (NormedSpace.fromTangentSpace x u)
        (NormedSpace.fromTangentSpace x v) := by rfl

theorem minkowski13Metric4_eq_neg_minkowskiMetric4 (x : Euc4)
    (u v : TangentSpace 𝓘(ℝ, Euc4) x) :
    minkowski13Metric4 x u v = -(minkowskiMetric4 x u v) := by
  simp [minkowski13Metric4_apply, minkowski13BilinCLM, minkowskiMetric4_apply]

theorem isMostlyMinusLorentzian_minkowski13Metric4 :
    IsMostlyMinusLorentzian 3 minkowski13Metric4 :=
  (isMostlyMinusLorentzian_iff_isLorentzianMetric_of_neg 3
    minkowski13Metric4_eq_neg_minkowskiMetric4).mpr isLorentzianMetric_minkowskiMetric4

/-- Spatial projection `Euc4 →L[ℝ] Vec3` sending `(x⁰, x¹, x², x³)` to `(x¹, x², x³)`. -/
def spatialVec : Euc4 →L[ℝ] Vec3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ (EuclideanSpace.equiv (Fin 3) ℝ).symm ![x 1, x 2, x 3]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp }

@[simp, grind =]
theorem spatialVec_apply (x : Euc4) (i : Fin 3) :
    spatialVec x i = x i.succ := by
  fin_cases i <;> rfl

/-- Inertial-chart spacetime point `x^μ = (ct, r)`. -/
def spacetimePoint (c t : ℝ) (r : Vec3) : Euc4 :=
  (EuclideanSpace.equiv (Fin 4) ℝ).symm ![c * t, r 0, r 1, r 2]

theorem spacetimePoint_def (c t : ℝ) (r : Vec3) :
    spacetimePoint c t r =
      (EuclideanSpace.equiv (Fin 4) ℝ).symm ![c * t, r 0, r 1, r 2] := by rfl

@[simp, grind =]
theorem spacetimePoint_apply_zero (c t : ℝ) (r : Vec3) :
    spacetimePoint c t r 0 = c * t := by rfl

@[simp, grind =]
theorem spacetimePoint_apply_succ (c t : ℝ) (r : Vec3) (i : Fin 3) :
    spacetimePoint c t r i.succ = r i := by
  fin_cases i <;> rfl

@[simp, grind =]
theorem spatialVec_spacetimePoint (c t : ℝ) (r : Vec3) :
    spatialVec (spacetimePoint c t r) = r := by
  ext i; simp

private def smoothFunEuc4 (f : Euc4 → ℝ) (hf : ContDiff ℝ ∞ f) :
    C^∞⟮𝓘(ℝ, Euc4), Euc4; ℝ⟯ :=
  ⟨f, hf.contMDiff⟩

private def coordSmoothFun (μ : Fin 4) : C^∞⟮𝓘(ℝ, Euc4), Euc4; ℝ⟯ :=
  smoothFunEuc4 (fun x ↦ x μ) (EuclideanSpace.proj (ι := Fin 4) (𝕜 := ℝ) μ).contDiff

private def smoothCoordOneForm (μ : Fin 4) : SmoothForm 𝓘(ℝ, Euc4) Euc4 ℝ 1 :=
  mextDerivₗ 𝓘(ℝ, Euc4) 0 (SmoothForm.ofFunction (coordSmoothFun μ))

private theorem smoothCoordOneForm_apply (μ : Fin 4) (x : Euc4)
    (v : TangentSpace 𝓘(ℝ, Euc4) x) :
    (smoothCoordOneForm μ).1 x ![v] = (NormedSpace.fromTangentSpace x v) μ := by
  have hcomp : (coordSmoothFun μ : Euc4 → ℝ) =
      EuclideanSpace.proj (ι := Fin 4) (𝕜 := ℝ) μ := rfl
  rw [smoothCoordOneForm, mextDerivₗ_apply, SmoothForm.coe_ofFunction, mextDeriv_ofFunction_apply,
    mfderiv_eq_fderiv, hcomp, ContinuousLinearMap.fderiv]
  rfl

/-- Inertial-chart electromagnetic 1-form `A = -(φ/c) dx⁰ + A · dr` (Eq. (2) of
`arXiv:2610.38128v1`). -/
def minkowskiEMForm (c : ℝ) (φ : Euc4 → ℝ) (Avec : Euc4 → Vec3)
    (hφ : ContDiff ℝ ∞ φ) (hA : ContDiff ℝ ∞ Avec) : SmoothForm 𝓘(ℝ, Euc4) Euc4 ℝ 1 :=
  smoothFunEuc4 (fun x ↦ -(φ x / c)) (hφ.div_const c).neg • smoothCoordOneForm 0 +
    ∑ i : Fin 3,
      smoothFunEuc4 (fun x ↦ Avec x i)
        ((EuclideanSpace.proj (ι := Fin 3) (𝕜 := ℝ) i).contDiff.comp hA) •
          smoothCoordOneForm i.succ

@[simp, grind =]
theorem minkowskiEMForm_apply (c : ℝ) (φ : Euc4 → ℝ) (Avec : Euc4 → Vec3)
    (hφ : ContDiff ℝ ∞ φ) (hA : ContDiff ℝ ∞ Avec) (x : Euc4)
    (v : TangentSpace 𝓘(ℝ, Euc4) x) :
    (minkowskiEMForm c φ Avec hφ hA).1 x ![v] =
      -(φ x / c) * (NormedSpace.fromTangentSpace x v) 0 +
        ⟪Avec x, spatialVec (NormedSpace.fromTangentSpace x v)⟫_ℝ := by
  rw [minkowskiEMForm, SmoothForm.add_toRoughForm, Pi.add_apply,
    ContinuousAlternatingMap.add_apply, SmoothForm.smul_contMDiffMap_apply, smul_eq_mul,
    smoothCoordOneForm_apply]
  have hsum :
      ((∑ i : Fin 3,
          smoothFunEuc4 (fun y ↦ Avec y i)
            ((EuclideanSpace.proj (ι := Fin 3) (𝕜 := ℝ) i).contDiff.comp hA) •
              smoothCoordOneForm i.succ).1 x ![v]) =
        ⟪Avec x, spatialVec (NormedSpace.fromTangentSpace x v)⟫_ℝ := by
    rw [Fin.sum_univ_three, SmoothForm.add_toRoughForm, SmoothForm.add_toRoughForm,
      Pi.add_apply, Pi.add_apply, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.add_apply, SmoothForm.smul_contMDiffMap_apply,
      SmoothForm.smul_contMDiffMap_apply, SmoothForm.smul_contMDiffMap_apply,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smoothCoordOneForm_apply,
      smoothCoordOneForm_apply, smoothCoordOneForm_apply]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three,
      spatialVec_apply]
    change Avec x 0 * (NormedSpace.fromTangentSpace x v) (Fin.succ 0) +
        Avec x 1 * (NormedSpace.fromTangentSpace x v) (Fin.succ 1) +
        Avec x 2 * (NormedSpace.fromTangentSpace x v) (Fin.succ 2) =
      (NormedSpace.fromTangentSpace x v) (Fin.succ 0) * Avec x 0 +
        (NormedSpace.fromTangentSpace x v) (Fin.succ 1) * Avec x 1 +
        (NormedSpace.fromTangentSpace x v) (Fin.succ 2) * Avec x 2
    ring
  rw [hsum]; rfl

/-! ### 3. Relativistic Coordinate Lagrangian, Velocity Potential, & Trajectories -/

/-- Special-relativistic Lorentz factor `γ(v) = (√(1 - ‖v‖² / c²))⁻¹`. -/
def lorentzGamma (c : ℝ) (v : Vec3) : ℝ :=
  (Real.sqrt (1 - ‖v‖ ^ 2 / c ^ 2))⁻¹

theorem lorentzGamma_def (c : ℝ) (v : Vec3) :
    lorentzGamma c v = (Real.sqrt (1 - ‖v‖ ^ 2 / c ^ 2))⁻¹ := by rfl

/-- Relativistic coordinate-time Lagrangian in an inertial frame:
`L = -mc² √(1 - ‖v‖²/c²) - qφ + q v · A` (Eq. (12) of `arXiv:2610.38128v1`). -/
def relLagrangian (m c q : ℝ) (φ : ℝ → Vec3 → ℝ) (Avec : ℝ → Vec3 → Vec3)
    (t : ℝ) (r v : Vec3) : ℝ :=
  -m * c ^ 2 * Real.sqrt (1 - ‖v‖ ^ 2 / c ^ 2) - q * φ t r + q * ⟪v, Avec t r⟫_ℝ

theorem relLagrangian_def (m c q : ℝ) (φ : ℝ → Vec3 → ℝ) (Avec : ℝ → Vec3 → Vec3)
    (t : ℝ) (r v : Vec3) :
    relLagrangian m c q φ Avec t r v =
      -m * c ^ 2 * Real.sqrt (1 - ‖v‖ ^ 2 / c ^ 2) - q * φ t r + q * ⟪v, Avec t r⟫_ℝ := by rfl

/-- Electromagnetic velocity-dependent potential `U(r, v, t) = q φ - q v · A` (Eq. (14)). -/
def emPotentialU (q : ℝ) (φ : ℝ → Vec3 → ℝ) (Avec : ℝ → Vec3 → Vec3)
    (t : ℝ) (r v : Vec3) : ℝ :=
  q * φ t r - q * ⟪v, Avec t r⟫_ℝ

theorem emPotentialU_def (q : ℝ) (φ : ℝ → Vec3 → ℝ) (Avec : ℝ → Vec3 → Vec3)
    (t : ℝ) (r v : Vec3) :
    emPotentialU q φ Avec t r v = q * φ t r - q * ⟪v, Avec t r⟫_ℝ := by rfl

/-- A curve `x : ℝ → M` is **proper-time parametrized** on `J` for metric `g` and speed `c > 0`
if `x` is differentiable on `J` and `g (x τ) (u τ) (u τ) = c²` for all `τ ∈ J`. -/
def IsProperTimeParam {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (c : ℝ) (x : ℝ → M) (J : Set ℝ) : Prop :=
  0 < c ∧ MDifferentiableOn 𝓘(ℝ, ℝ) I x J ∧
    ∀ τ ∈ J, g (x τ) (curveVelocity I x τ) (curveVelocity I x τ) = c ^ 2

theorem isProperTimeParam_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (c : ℝ) (x : ℝ → M) (J : Set ℝ) :
    IsProperTimeParam g c x J ↔
      0 < c ∧ MDifferentiableOn 𝓘(ℝ, ℝ) I x J ∧
        ∀ τ ∈ J, g (x τ) (curveVelocity I x τ) (curveVelocity I x τ) = c ^ 2 := Iff.rfl

/-- Worldline Lorentz force trajectory on an open interval/set `J`: proper-time parametrized `C²`
curve satisfying `m (∇_u u)^♭ = q i_u F` with `F = dA` (Eq. (4)). -/
def IsWorldlineLorentzTrajectory {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (A : SmoothForm I M ℝ 1) (m c q : ℝ) (x : ℝ → M) (J : Set ℝ) : Prop :=
  IsOpen J ∧ ContMDiffOn 𝓘(ℝ, ℝ) I 2 x J ∧ IsProperTimeParam g c x J ∧
    ∀ τ ∈ J, ∀ Y : TangentSpace I (x τ),
      m * g (x τ) (acceleration g.leviCivitaConnection x τ) Y =
        q * (mextDerivₗ I 1 A).eval₂ (x τ) (curveVelocity I x τ) Y

theorem isWorldlineLorentzTrajectory_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (A : SmoothForm I M ℝ 1) (m c q : ℝ) (x : ℝ → M) (J : Set ℝ) :
    IsWorldlineLorentzTrajectory g A m c q x J ↔
      IsOpen J ∧ ContMDiffOn 𝓘(ℝ, ℝ) I 2 x J ∧ IsProperTimeParam g c x J ∧
        ∀ τ ∈ J, ∀ Y : TangentSpace I (x τ),
          m * g (x τ) (acceleration g.leviCivitaConnection x τ) Y =
            q * (mextDerivₗ I 1 A).eval₂ (x τ) (curveVelocity I x τ) Y := Iff.rfl

/-- Coordinate-time Euler–Lagrange trajectory `r : ℝ → Config N` on an open set `J` for
Lagrangian `L(t, r, v)`: `d/dt (∂L/∂v) = ∂L/∂r`. -/
def IsCoordEulerLagrange {N : ℕ} (L : ℝ → Config N → Config N → ℝ)
    (r : ℝ → Config N) (J : Set ℝ) : Prop :=
  IsOpen J ∧ ContDiffOn ℝ 2 r J ∧
    ∀ t ∈ J,
      HasDerivAt (fun τ ↦ fderiv ℝ (fun w ↦ L τ (r τ) w) (deriv r τ))
        (fderiv ℝ (fun y ↦ L t y (deriv r t)) (r t)) t

theorem isCoordEulerLagrange_def {N : ℕ} (L : ℝ → Config N → Config N → ℝ)
    (r : ℝ → Config N) (J : Set ℝ) :
    IsCoordEulerLagrange L r J ↔
      IsOpen J ∧ ContDiffOn ℝ 2 r J ∧
        ∀ t ∈ J,
          HasDerivAt (fun τ ↦ fderiv ℝ (fun w ↦ L τ (r τ) w) (deriv r τ))
            (fderiv ℝ (fun y ↦ L t y (deriv r t)) (r t)) t := Iff.rfl

end Papers.arxiv_2610_38128

end
