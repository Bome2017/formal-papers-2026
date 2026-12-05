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

public import Papers.arxiv_2610_38128.Defs
public import PaperLib.Geometry.Manifold.CartanCalculus
public import TauCeti.Geometry.Manifold.MFDeriv.Chart.Variation
public import TauCeti.Geometry.Symplectic.Hamiltonian.LagrangianAction

import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.NondegenerateMetric
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Christoffel
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorField.Derivation

/-!
# Gauge-Covariant Symmetry and Worldline Action (`arXiv:2610.38128v1`)

Formalizes the first part of Sections 1 and 2 (Eqs. (1)–(4)) of A. S. de Castro,
*"From gauge-covariant Noether invariants to electromagnetic velocity-dependent mechanics"*:

* **Eq. (1)**: Quasi-invariance conditions `IsGaugeCovariantEMSymmetry` (`L_X A = d χ_X`) and
  `IsSpacetimeEMSymmetry` (`L_X g = 0 ∧ L_X A = d χ_X`).
* **Eq. (2)**: Inertial-chart electromagnetic field `F = dA` in terms of `minkowskiElectricField`
  and `minkowskiMagneticField`, together with the pullback `q A_μ dx^μ` along a worldline.
* **Eqs. (3)–(4)**: Reparametrization-invariant worldline action `worldlineAction`, chart Lagrangian
  `worldlineChartLagrangian`, and the Euler–Lagrange equivalence with the covariant Lorentz force
  equation `m (∇_u u)^♭ = q i_u F`, both in charts and under global manifold variations.

Canonical momentum, the covariant Noether charge `C_X`, gauge invariance (Eqs. (5)–(11)),
Minkowski Poincaré generators, and the hyperbolic electromagnetic witness are formalized in
`Papers.«arxiv-2610.38128».CovariantNoetherCharge`.
-/

public section

noncomputable section

open Bundle CovariantDerivative Filter Function Manifold MeasureTheory Module Set TauCeti
open TauCeti.Manifold
open scoped ContDiff InnerProductSpace Interval Manifold Topology

namespace Papers.arxiv_2610_38128

/-! ### 1. Eq. (1): Gauge-Covariant Spacetime–Electromagnetic Symmetry -/

section Symmetry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Gauge-covariant quasi-invariance condition `L_X A = d χ` of Eq. (1). -/
def IsGaugeCovariantEMSymmetry (A : SmoothForm I M ℝ 1)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (χ : C^∞⟮I, M; ℝ⟯) : Prop :=
  SmoothForm.lieDeriv X A = mextDerivₗ I 0 (SmoothForm.ofFunction χ)

theorem isGaugeCovariantEMSymmetry_def (A : SmoothForm I M ℝ 1)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (χ : C^∞⟮I, M; ℝ⟯) :
    IsGaugeCovariantEMSymmetry A X χ ↔
      SmoothForm.lieDeriv X A = mextDerivₗ I 0 (SmoothForm.ofFunction χ) :=
  Iff.rfl

@[simp, grind =]
theorem isGaugeCovariantEMSymmetry_iff (A : SmoothForm I M ℝ 1)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (χ : C^∞⟮I, M; ℝ⟯) :
    IsGaugeCovariantEMSymmetry A X χ ↔
      SmoothForm.lieDeriv X A = mextDerivₗ I 0 (SmoothForm.ofFunction χ) :=
  Iff.rfl

/-- Under `L_X A = d χ`, the electromagnetic field two-form `F = dA` is strictly `X`-invariant:
`L_X (dA) = 0`. -/
theorem IsGaugeCovariantEMSymmetry.lieDeriv_mextDeriv {A : SmoothForm I M ℝ 1}
    {X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯} {χ : C^∞⟮I, M; ℝ⟯}
    (h : IsGaugeCovariantEMSymmetry A X χ) :
    SmoothForm.lieDeriv X (mextDerivₗ I 1 A) = 0 := by
  rw [← SmoothForm.mextDerivₗ_lieDeriv, (isGaugeCovariantEMSymmetry_iff A X χ).1 h]
  exact LinearMap.congr_fun (mextDerivₗ_comp_mextDerivₗ I 0) (SmoothForm.ofFunction χ)

/-- Combined spacetime Killing and electromagnetic quasi-invariance condition of Eq. (1):
`L_X g = 0` and `L_X A = d χ`. -/
def IsSpacetimeEMSymmetry [FiniteDimensional ℝ E]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (A : SmoothForm I M ℝ 1)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (χ : C^∞⟮I, M; ℝ⟯) : Prop :=
  g.IsKillingField g.leviCivitaConnection X ∧ IsGaugeCovariantEMSymmetry A X χ

theorem isSpacetimeEMSymmetry_def [FiniteDimensional ℝ E]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (A : SmoothForm I M ℝ 1)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (χ : C^∞⟮I, M; ℝ⟯) :
    IsSpacetimeEMSymmetry g A X χ ↔
      g.IsKillingField g.leviCivitaConnection X ∧ IsGaugeCovariantEMSymmetry A X χ :=
  Iff.rfl

@[simp, grind =]
theorem isSpacetimeEMSymmetry_iff [FiniteDimensional ℝ E]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (A : SmoothForm I M ℝ 1)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (χ : C^∞⟮I, M; ℝ⟯) :
    IsSpacetimeEMSymmetry g A X χ ↔
      g.IsKillingField g.leviCivitaConnection X ∧ IsGaugeCovariantEMSymmetry A X χ :=
  Iff.rfl

end Symmetry

/-! ### 2. Eq. (2): Inertial-Chart EM Field Tensor `F = dA` -/

section MinkowskiField

/-- Standard basis vector `e_μ` of `Euc4 := EuclideanSpace ℝ (Fin 4)`. -/
def euc4Basis (μ : Fin 4) : Euc4 :=
  (EuclideanSpace.equiv (Fin 4) ℝ).symm (Pi.single μ 1)

theorem euc4Basis_def (μ : Fin 4) :
    euc4Basis μ = (EuclideanSpace.equiv (Fin 4) ℝ).symm (Pi.single μ 1) := by rfl

@[simp, grind =]
theorem euc4Basis_apply (μ ν : Fin 4) : euc4Basis μ ν = if ν = μ then 1 else 0 := by
  simp [euc4Basis]

private theorem euc4_eq_sum_basis (u : Euc4) : u = ∑ μ : Fin 4, u μ • euc4Basis μ := by
  ext ν
  simp only [Fin.sum_univ_four]
  fin_cases ν <;> simp

/-- Inertial electric field `E = -∇_r φ - ∂_t A = -∇_r φ - c ∂₀ A` on `Euc4`. -/
def minkowskiElectricField (c : ℝ) (φ : Euc4 → ℝ) (Avec : Euc4 → Vec3) (x : Euc4) : Vec3 :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm fun i ↦
    -fderiv ℝ φ x (euc4Basis i.succ) - c * fderiv ℝ (fun y ↦ Avec y i) x (euc4Basis 0)

theorem minkowskiElectricField_def (c : ℝ) (φ : Euc4 → ℝ) (Avec : Euc4 → Vec3) (x : Euc4) :
    minkowskiElectricField c φ Avec x = (EuclideanSpace.equiv (Fin 3) ℝ).symm fun i ↦
      -fderiv ℝ φ x (euc4Basis i.succ) - c * fderiv ℝ (fun y ↦ Avec y i) x (euc4Basis 0) := by rfl

@[simp, grind =]
theorem minkowskiElectricField_apply (c : ℝ) (φ : Euc4 → ℝ) (Avec : Euc4 → Vec3)
    (x : Euc4) (i : Fin 3) :
    minkowskiElectricField c φ Avec x i =
      -fderiv ℝ φ x (euc4Basis i.succ) - c * fderiv ℝ (fun y ↦ Avec y i) x (euc4Basis 0) := by rfl

/-- Inertial magnetic field `B = ∇ × A` on `Euc4`. -/
def minkowskiMagneticField (Avec : Euc4 → Vec3) (x : Euc4) : Vec3 :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm
    ![fderiv ℝ (fun y ↦ Avec y 2) x (euc4Basis 2) - fderiv ℝ (fun y ↦ Avec y 1) x (euc4Basis 3),
      fderiv ℝ (fun y ↦ Avec y 0) x (euc4Basis 3) - fderiv ℝ (fun y ↦ Avec y 2) x (euc4Basis 1),
      fderiv ℝ (fun y ↦ Avec y 1) x (euc4Basis 1) - fderiv ℝ (fun y ↦ Avec y 0) x (euc4Basis 2)]

theorem minkowskiMagneticField_def (Avec : Euc4 → Vec3) (x : Euc4) :
    minkowskiMagneticField Avec x = (EuclideanSpace.equiv (Fin 3) ℝ).symm
      ![fderiv ℝ (fun y ↦ Avec y 2) x (euc4Basis 2) -
          fderiv ℝ (fun y ↦ Avec y 1) x (euc4Basis 3),
        fderiv ℝ (fun y ↦ Avec y 0) x (euc4Basis 3) -
          fderiv ℝ (fun y ↦ Avec y 2) x (euc4Basis 1),
        fderiv ℝ (fun y ↦ Avec y 1) x (euc4Basis 1) -
          fderiv ℝ (fun y ↦ Avec y 0) x (euc4Basis 2)] := by rfl

@[simp, grind =]
theorem minkowskiMagneticField_apply_zero (Avec : Euc4 → Vec3) (x : Euc4) :
    minkowskiMagneticField Avec x 0 =
      fderiv ℝ (fun y ↦ Avec y 2) x (euc4Basis 2) -
        fderiv ℝ (fun y ↦ Avec y 1) x (euc4Basis 3) := by rfl

@[simp, grind =]
theorem minkowskiMagneticField_apply_one (Avec : Euc4 → Vec3) (x : Euc4) :
    minkowskiMagneticField Avec x 1 =
      fderiv ℝ (fun y ↦ Avec y 0) x (euc4Basis 3) -
        fderiv ℝ (fun y ↦ Avec y 2) x (euc4Basis 1) := by rfl

@[simp, grind =]
theorem minkowskiMagneticField_apply_two (Avec : Euc4 → Vec3) (x : Euc4) :
    minkowskiMagneticField Avec x 2 =
      fderiv ℝ (fun y ↦ Avec y 1) x (euc4Basis 1) -
        fderiv ℝ (fun y ↦ Avec y 0) x (euc4Basis 2) := by rfl

/-- Exterior derivative `F = dA` of the inertial electromagnetic 1-form (Eq. (2)) evaluated on two
tangent vectors `u, v`, expressed in terms of `minkowskiElectricField` and
`minkowskiMagneticField`. -/
theorem mextDeriv_minkowskiEMForm_apply {c : ℝ} (hc : c ≠ 0) (φ : Euc4 → ℝ) (Avec : Euc4 → Vec3)
    (hφ : ContDiff ℝ ∞ φ) (hA : ContDiff ℝ ∞ Avec) (x u v : Euc4) :
    (mextDerivₗ 𝓘(ℝ, Euc4) 1 (minkowskiEMForm c φ Avec hφ hA)).eval₂ x u v =
      u 0 * (-⟪minkowskiElectricField c φ Avec x, spatialVec v⟫_ℝ / c) +
        v 0 * (⟪minkowskiElectricField c φ Avec x, spatialVec u⟫_ℝ / c) +
        ⟪cross3 (spatialVec u) (spatialVec v), minkowskiMagneticField Avec x⟫_ℝ := by
  let A := minkowskiEMForm c φ Avec hφ hA
  let α : Euc4 → Euc4 [⋀^Fin 1]→L[ℝ] ℝ := (A : RoughForm 𝓘(ℝ, Euc4) Euc4 ℝ 1)
  have hAdiff : DifferentiableAt ℝ α x :=
    (isSmoothForm_modelSpace_iff.mp A.isSmoothForm).contDiffAt.differentiableAt (by simp)
  have hdφ : DifferentiableAt ℝ φ x := hφ.contDiffAt.differentiableAt (by simp)
  have hdA (i : Fin 3) : DifferentiableAt ℝ (fun y ↦ Avec y i) x :=
    ((EuclideanSpace.proj (ι := Fin 3) (𝕜 := ℝ) i).contDiff.comp hA).contDiffAt.differentiableAt
      (by simp)
  have hsum_f (f : Euc4 → ℝ) (z : Euc4) :
      fderiv ℝ f x z = ∑ μ : Fin 4, z μ * fderiv ℝ f x (euc4Basis μ) := by
    conv_lhs => rw [euc4_eq_sum_basis z]
    simp only [map_sum, map_smul, smul_eq_mul]
  have hpair (z w : Euc4) :
      fderiv ℝ (fun y ↦ α y (fun _ ↦ w)) x z =
        -(∑ μ : Fin 4, z μ * fderiv ℝ φ x (euc4Basis μ)) / c * w 0 +
          ∑ i : Fin 3, w i.succ *
            ∑ μ : Fin 4, z μ * fderiv ℝ (fun y ↦ Avec y i) x (euc4Basis μ) := by
    have hfun : (fun y ↦ α y (fun _ ↦ w)) =
        fun y ↦ -(w 0 * ((1 / c) * φ y)) + ∑ i : Fin 3, w i.succ * Avec y i := by
      funext y
      change (A.1 y) (fun _ ↦ (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm w) = _
      have hvec : (fun _ : Fin 1 ↦ (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm w) =
          ![(NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm w] := by ext i; fin_cases i; rfl
      rw [hvec, minkowskiEMForm_apply]
      simp only [ContinuousLinearEquiv.apply_symm_apply, PiLp.inner_apply, RCLike.inner_apply,
        conj_trivial, Fin.sum_univ_three, spatialVec_apply]
      ring
    have hfd : HasFDerivAt (fun y ↦ α y (fun _ ↦ w))
        (-(w 0 • ((1 / c) • fderiv ℝ φ x)) +
          ∑ i : Fin 3, w i.succ • fderiv ℝ (fun y ↦ Avec y i) x) x := by
      rw [hfun]
      exact (((hdφ.hasFDerivAt.const_mul (1 / c)).const_mul (w 0)).neg).add
        (HasFDerivAt.fun_sum fun i _ ↦ (hdA i).hasFDerivAt.const_mul (w i.succ))
    rw [hfd.fderiv]
    simp only [add_apply, neg_apply, sum_apply, smul_apply, smul_eq_mul, hsum_f φ z]
    simp_rw [hsum_f (fun y ↦ Avec y _) z]
    ring
  have hev : (mextDerivₗ 𝓘(ℝ, Euc4) 1 (minkowskiEMForm c φ Avec hφ hA)).eval₂ x u v =
      (mextDerivₗ 𝓘(ℝ, Euc4) 1 A).1 x ![u, v] :=
    SmoothBundleForm.eval₂_apply _ x u v
  rw [hev, mextDerivₗ_apply]
  change mextDeriv α x ![u, v] = _
  rw [mextDeriv_eq_extDeriv α x]
  change extDeriv α x ![u, v] = _
  rw [extDeriv_apply_pair_of_differentiableAt hAdiff u v, hpair u v, hpair v u]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, cross3_apply,
    PiLp.coe_symm_continuousLinearEquiv, spatialVec_apply, minkowskiElectricField_apply,
    minkowskiMagneticField_apply_zero, minkowskiMagneticField_apply_one,
    minkowskiMagneticField_apply_two, Fin.sum_univ_three, Fin.sum_univ_four,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
    Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    show (Fin.succ 2 : Fin 4) = 3 from rfl, Fin.isValue]
  field_simp [hc]
  ring

/-- Along a spacetime worldline `t ↦ (c t, r t)` with velocity `v = r'(t)`,
`q A(u) = -q φ + q v · A` (Eq. (2) of `arXiv:2610.38128v1`). -/
theorem minkowskiEMForm_along_worldline {c : ℝ} (hc : c ≠ 0) (q : ℝ)
    (φ : Euc4 → ℝ) (Avec : Euc4 → Vec3) (hφ : ContDiff ℝ ∞ φ) (hA : ContDiff ℝ ∞ Avec)
    {r : ℝ → Vec3} {v : Vec3} {t : ℝ} (hr : HasDerivAt r v t) :
    q * (minkowskiEMForm c φ Avec hφ hA).1 (spacetimePoint c t (r t))
        ![curveVelocity 𝓘(ℝ, Euc4) (fun τ ↦ spacetimePoint c τ (r τ)) t] =
      -q * φ (spacetimePoint c t (r t)) + q * ⟪v, Avec (spacetimePoint c t (r t))⟫_ℝ := by
  have hdecomp (τ : ℝ) : spacetimePoint c τ (r τ) =
      (c * τ) • euc4Basis 0 + ∑ i : Fin 3, r τ i • euc4Basis i.succ := by
    ext μ; fin_cases μ <;> simp [spacetimePoint_def, Fin.sum_univ_three]
  have hvdecomp : spacetimePoint c 1 v =
      (c * 1) • euc4Basis 0 + ∑ i : Fin 3, v i • euc4Basis i.succ := by
    ext μ; fin_cases μ <;> simp [spacetimePoint_def, Fin.sum_univ_three]
  have hcomp (i : Fin 3) : HasDerivAt (fun τ ↦ r τ i) (v i) t :=
    (EuclideanSpace.proj (ι := Fin 3) (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hr
  have hcurve : HasDerivAt (fun τ ↦ spacetimePoint c τ (r τ)) (spacetimePoint c 1 v) t := by
    simp_rw [hdecomp, hvdecomp]
    exact (((hasDerivAt_id t).const_mul c).smul_const (euc4Basis 0)).add
      (HasDerivAt.fun_sum fun i _ ↦ (hcomp i).smul_const (euc4Basis i.succ))
  have hvel : curveVelocity 𝓘(ℝ, Euc4) (fun τ ↦ spacetimePoint c τ (r τ)) t =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (spacetimePoint c t (r t))).symm
        (spacetimePoint c 1 v) := by
    rw [curveVelocity_eq_deriv, hcurve.deriv]; rfl
  rw [hvel, minkowskiEMForm_apply, ContinuousLinearEquiv.apply_symm_apply,
    spacetimePoint_apply_zero, spatialVec_spacetimePoint, mul_one, real_inner_comm v]
  field_simp [hc]

end MinkowskiField

/-! ### 3. Eqs. (3)–(4): Worldline Action, Chart Lagrangian, and Lorentz Force -/

section WorldlineAction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Reparametrization-invariant relativistic charged-particle worldline action
`S_p[γ] = ∫_a^b (-m c √(g(γ', γ')) + q A(γ')) dλ` (Eq. (3)). -/
def worldlineAction (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (A : SmoothForm I M ℝ 1) (m c q : ℝ) (γ : ℝ → M) (a b : ℝ) : ℝ :=
  ∫ t in a..b,
    (-m * c * Real.sqrt (g (γ t) (curveVelocity I γ t) (curveVelocity I γ t)) +
      q * A.1 (γ t) ![curveVelocity I γ t])

theorem worldlineAction_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (A : SmoothForm I M ℝ 1) (m c q : ℝ) (γ : ℝ → M) (a b : ℝ) :
    worldlineAction g A m c q γ a b =
      ∫ t in a..b,
        (-m * c * Real.sqrt (g (γ t) (curveVelocity I γ t) (curveVelocity I γ t)) +
          q * A.1 (γ t) ![curveVelocity I γ t]) := by rfl

theorem worldlineAction_symm (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (A : SmoothForm I M ℝ 1) (m c q : ℝ) (γ : ℝ → M) (a b : ℝ) :
    worldlineAction g A m c q γ b a = -worldlineAction g A m c q γ a b :=
  intervalIntegral.integral_symm a b

/-- Local coordinate Lagrangian of `worldlineAction` in the extended chart centered at `x₀`. -/
def worldlineChartLagrangian (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (A : SmoothForm I M ℝ 1) (m c q : ℝ) (x₀ : M) : ℝ → E × E → ℝ :=
  fun _ p ↦
    -m * c * Real.sqrt (g.chartMetric x₀ p.1 p.2 p.2) +
      q * RoughForm.inChartAt (A : RoughForm I M ℝ 1) x₀ p.1 ![p.2]

theorem worldlineChartLagrangian_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (A : SmoothForm I M ℝ 1) (m c q : ℝ) (x₀ : M) (t : ℝ) (p : E × E) :
    worldlineChartLagrangian g A m c q x₀ t p =
      -m * c * Real.sqrt (g.chartMetric x₀ p.1 p.2 p.2) +
        q * RoughForm.inChartAt (A : RoughForm I M ℝ 1) x₀ p.1 ![p.2] := by rfl

@[simp, grind =]
theorem worldlineChartLagrangian_apply (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (A : SmoothForm I M ℝ 1) (m c q : ℝ) (x₀ : M) (t : ℝ) (y v : E) :
    worldlineChartLagrangian g A m c q x₀ t (y, v) =
      -m * c * Real.sqrt (g.chartMetric x₀ y v v) +
        q * RoughForm.inChartAt (A : RoughForm I M ℝ 1) x₀ y ![v] := by rfl

private theorem eval_one_eq_ofSubsingleton {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (α : F [⋀^Fin 1]→L[ℝ] ℝ) (v : F) :
    α ![v] =
      (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := F) (F := ℝ) (0 : Fin 1)).symm
        α v := by
  have hv : (![v] : Fin 1 → F) = fun _ ↦ v := funext fun i ↦ by fin_cases i; rfl
  rw [hv, ContinuousAlternatingMap.ofSubsingletonLIE_symm_apply,
    ContinuousAlternatingMap.ofSubsingleton_symm_apply_apply]

private theorem symmL_deriv_extChartAt_comp {γ : ℝ → M} {x₀ : M} {t : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t) (hy : γ t ∈ (extChartAt I x₀).source) :
    (trivializationAt E (TangentSpace I) x₀).symmL ℝ (γ t) (deriv (extChartAt I x₀ ∘ γ) t) =
      curveVelocity I γ t := by
  have hbase : γ t ∈ (trivializationAt E (TangentSpace I) x₀).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet, extChartAt_source] using hy
  rw [← curveVelocityWithin_univ, ← derivWithin_univ,
    derivWithin_extChartAt_comp γ hbase uniqueDiffWithinAt_univ
      (hasMFDerivWithinAt_curveVelocityWithin hγ.mdifferentiableWithinAt),
    (trivializationAt E (TangentSpace I) x₀).symmL_continuousLinearMapAt hbase]

private theorem worldlineIntegrand_eq_chart {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {A : SmoothForm I M ℝ 1} {m c q : ℝ} {x₀ : M} {γ : ℝ → M} {t : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t) (hy : γ t ∈ (extChartAt I x₀).source) :
    -m * c * Real.sqrt (g (γ t) (curveVelocity I γ t) (curveVelocity I γ t)) +
        q * A.1 (γ t) ![curveVelocity I γ t] =
      worldlineChartLagrangian g A m c q x₀ t
        (extChartAt I x₀ (γ t), deriv (extChartAt I x₀ ∘ γ) t) := by
  have hbase : γ t ∈ (trivializationAt E (TangentSpace I) x₀).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet, extChartAt_source] using hy
  have h1 : g.chartMetric x₀ (extChartAt I x₀ (γ t))
      (deriv (extChartAt I x₀ ∘ γ) t) (deriv (extChartAt I x₀ ∘ γ) t) =
      g (γ t) (curveVelocity I γ t) (curveVelocity I γ t) := by
    rw [g.chartMetric_extChartAt_apply hy,
      ← (trivializationAt E (TangentSpace I) x₀).symmL_apply (R := ℝ) hbase,
      symmL_deriv_extChartAt_comp hγ hy]
  have h2 : RoughForm.inChartAt (A : RoughForm I M ℝ 1) x₀ (extChartAt I x₀ (γ t))
      ![deriv (extChartAt I x₀ ∘ γ) t] = A.1 (γ t) ![curveVelocity I γ t] := by
    rw [RoughForm.inChartAt_apply, (extChartAt I x₀).left_inv hy]
    congr 1; ext i; fin_cases i
    rw [← symmL_deriv_extChartAt_comp hγ hy,
      TangentBundle.symmL_trivializationAt (by simpa only [extChartAt_source] using hy)]
    rfl
  rw [worldlineChartLagrangian_apply, h1, h2]

/-- On any curve remaining inside a single chart domain `(extChartAt I x₀).source`,
`worldlineAction` equals `TauCeti.lagrangianAction` of `worldlineChartLagrangian`. -/
theorem worldlineAction_eq_chart_lagrangianAction
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (A : SmoothForm I M ℝ 1) (m c q : ℝ) (x₀ : M) {γ : ℝ → M} {a b : ℝ}
    (hsrc : ∀ t ∈ uIcc a b, γ t ∈ (extChartAt I x₀).source)
    (hγ : ∀ t ∈ uIcc a b, MDifferentiableAt 𝓘(ℝ, ℝ) I γ t) :
    worldlineAction g A m c q γ a b =
      lagrangianAction (worldlineChartLagrangian g A m c q x₀) (extChartAt I x₀ ∘ γ) a b := by
  rw [worldlineAction_def, lagrangianAction_def]
  exact intervalIntegral.integral_congr fun t ht ↦ worldlineIntegrand_eq_chart (hγ t ht) (hsrc t ht)

private theorem continuousAt_worldlineIntegrand
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (A : SmoothForm I M ℝ 1) (m c q : ℝ) {γ : ℝ → M} {t : ℝ}
    (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ t) :
    ContinuousAt (fun r ↦
      -m * c * Real.sqrt (g (γ r) (curveVelocity I γ r) (curveVelocity I γ r)) +
        q * A.1 (γ r) ![curveVelocity I γ r]) t := by
  set x₀ := γ t
  have hmem : ∀ᶠ r in 𝓝 t, γ r ∈ (extChartAt I x₀).source :=
    hγ.continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source x₀).mem_nhds (mem_extChartAt_source x₀))
  have hUo : IsOpen {r | ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ r} :=
    isOpen_setOfPred_contMDiffAt (by simp)
  have hmd : ∀ᶠ r in 𝓝 t, MDifferentiableAt 𝓘(ℝ, ℝ) I γ r :=
    eventually_of_mem (hUo.mem_nhds hγ) fun r hr ↦ hr.mdifferentiableAt (by norm_num)
  have heq : (fun r ↦
      -m * c * Real.sqrt (g (γ r) (curveVelocity I γ r) (curveVelocity I γ r)) +
        q * A.1 (γ r) ![curveVelocity I γ r]) =ᶠ[𝓝 t]
      fun r ↦ worldlineChartLagrangian g A m c q x₀ r
        (extChartAt I x₀ (γ r), deriv (extChartAt I x₀ ∘ γ) r) := by
    filter_upwards [hmem, hmd] with r hr hm
    exact worldlineIntegrand_eq_chart hm hr
  have hchart : ContDiffAt ℝ 2 (extChartAt I x₀ ∘ γ) t :=
    contMDiffAt_iff_contDiffAt.mp ((contMDiffAt_extChartAt' (mem_chart_source H x₀)).comp t hγ)
  have hqcont : ContinuousAt (extChartAt I x₀ ∘ γ) t := hchart.continuousAt
  have hvcont : ContinuousAt (deriv (extChartAt I x₀ ∘ γ)) t :=
    (hchart.derivWithin (m := 1) (by norm_num)).continuousAt
  have hgcont : ContinuousAt (fun r ↦ g.chartMetric x₀ (extChartAt I x₀ (γ r))) t :=
    ((g.contDiffOn_chartMetric x₀).continuousOn _ (mem_extChartAt_target x₀)).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hqcont, hmem.mono fun r hr ↦ (extChartAt I x₀).map_source hr⟩)
  have hAcont : ContinuousAt
      (fun r ↦ RoughForm.inChartAt (A : RoughForm I M ℝ 1) x₀ (extChartAt I x₀ (γ r))) t :=
    (A.isSmoothForm.contDiffWithinAt_inChartAt_self x₀).continuousWithinAt.tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hqcont, .of_forall fun r ↦ mem_range_self _⟩)
  have h1 : ContinuousAt (fun r ↦
      -m * c * Real.sqrt (g.chartMetric x₀ (extChartAt I x₀ (γ r))
        (deriv (extChartAt I x₀ ∘ γ) r) (deriv (extChartAt I x₀ ∘ γ) r))) t :=
    ((hgcont.clm_apply hvcont).clm_apply hvcont).sqrt.const_mul (-m * c)
  let L :=
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ)
      (0 : Fin 1)).symm.toContinuousLinearEquiv
  have h2 : ContinuousAt (fun r ↦
      q * RoughForm.inChartAt (A : RoughForm I M ℝ 1) x₀ (extChartAt I x₀ (γ r))
        ![deriv (extChartAt I x₀ ∘ γ) r]) t := by
    simp_rw [eval_one_eq_ofSubsingleton]
    exact ((L.continuousAt.comp hAcont).clm_apply hvcont).const_mul q
  exact (h1.add h2).congr heq.symm

/-- Reparametrization invariance of `worldlineAction` under orientation-preserving `C¹`
reparametrizations `φ : ℝ → ℝ` (`0 ≤ deriv φ σ` on `uIcc a b`) (Eq. (3)). -/
theorem worldlineAction_reparam (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (A : SmoothForm I M ℝ 1) (m c q : ℝ) {γ : ℝ → M} {φ : ℝ → ℝ} {a b : ℝ}
    (hφ : ∀ σ ∈ uIcc a b, HasDerivAt φ (deriv φ σ) σ)
    (hφ' : ContinuousOn (deriv φ) (uIcc a b))
    (hpos : ∀ σ ∈ uIcc a b, 0 ≤ deriv φ σ)
    (hγ : ∀ τ ∈ φ '' uIcc a b, ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ τ) :
    worldlineAction g A m c q (γ ∘ φ) a b = worldlineAction g A m c q γ (φ a) (φ b) := by
  rw [worldlineAction_def, worldlineAction_def]
  let F : ℝ → ℝ := fun τ ↦
    -m * c * Real.sqrt (g (γ τ) (curveVelocity I γ τ) (curveVelocity I γ τ)) +
      q * A.1 (γ τ) ![curveVelocity I γ τ]
  have hcont : ContinuousOn F (φ '' uIcc a b) := fun τ hτ ↦
    (continuousAt_worldlineIntegrand g A m c q (hγ τ hτ)).continuousWithinAt
  have hint :
      (∫ σ in a..b,
        (-m * c * Real.sqrt (g (γ (φ σ)) (curveVelocity I (γ ∘ φ) σ)
          (curveVelocity I (γ ∘ φ) σ)) +
          q * A.1 (γ (φ σ)) ![curveVelocity I (γ ∘ φ) σ])) =
        ∫ σ in a..b, (F ∘ φ) σ * deriv φ σ := by
    refine intervalIntegral.integral_congr fun σ hσ ↦ ?_
    have hm : MDiffAt γ (φ σ) := (hγ (φ σ) ⟨σ, hσ, rfl⟩).mdifferentiableAt (by norm_num)
    have hvel := curveVelocity_comp (hφ σ hσ) hm
    rw [hvel, map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, Real.sqrt_mul (mul_nonneg (hpos σ hσ) (hpos σ hσ)),
      Real.sqrt_mul_self (hpos σ hσ)]
    have hA : A.1 (γ (φ σ)) ![deriv φ σ • curveVelocity I γ (φ σ)] =
        deriv φ σ * A.1 (γ (φ σ)) ![curveVelocity I γ (φ σ)] := by
      have hsm : (![deriv φ σ • curveVelocity I γ (φ σ)] : Fin 1 → TangentSpace I (γ (φ σ))) =
          Function.update ![curveVelocity I γ (φ σ)] 0 (deriv φ σ • curveVelocity I γ (φ σ)) := by
        ext i; fin_cases i; rfl
      rw [hsm, (A.1 (γ (φ σ))).map_update_smul, smul_eq_mul,
        show Function.update ![curveVelocity I γ (φ σ)] 0 (curveVelocity I γ (φ σ)) =
            ![curveVelocity I γ (φ σ)] from Function.update_eq_self 0 _]
    rw [hA]
    simp only [F, Function.comp_apply]
    ring
  dsimp only [Function.comp_apply]
  rw [hint]
  exact intervalIntegral.integral_comp_mul_deriv' hφ hφ' hcont

section EulerLagrange

variable [FiniteDimensional ℝ E]

private def altOneCLM (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    (F [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] (F →L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := F) (F := ℝ)
    (0 : Fin 1)).symm.toContinuousLinearEquiv.toContinuousLinearMap

private theorem altOneCLM_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (α : F [⋀^Fin 1]→L[ℝ] ℝ) (v : F) : altOneCLM F α v = α ![v] :=
  (eval_one_eq_ofSubsingleton α v).symm

omit [IsManifold I ∞ M] [FiniteDimensional ℝ E] in
private theorem target_mem_nhds_of_interior {x₀ : M} {y : E}
    (hy : y ∈ (extChartAt I x₀).target) (hint : y ∈ interior (range I)) :
    (extChartAt I x₀).target ∈ 𝓝 y := by
  rw [← nhdsWithin_eq_nhds.2 (mem_interior_iff_mem_nhds.1 hint)]
  exact extChartAt_target_mem_nhdsWithin_of_mem hy

omit [FiniteDimensional ℝ E] in
private theorem contDiffAt_inChartAt_smoothForm (A : SmoothForm I M ℝ 1) (x₀ : M)
    {y : E} (hy : y ∈ (extChartAt I x₀).target) (hint : y ∈ interior (range I)) :
    ContDiffAt ℝ 2 (RoughForm.inChartAt (A : RoughForm I M ℝ 1) x₀) y := by
  have : IsManifold I ((2 : WithTop ℕ∞) + 1) M := IsManifold.of_le (n := ∞) (by norm_num)
  have htarget := target_mem_nhds_of_interior hy hint
  exact ((A.isSmoothForm.of_le (by norm_num)).contDiffOn_inChartAt_interior_target
    x₀).contDiffAt (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.2 htarget))

omit [FiniteDimensional ℝ E] in
private theorem chart_worldline_metric_eq (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (c : ℝ) (x₀ : M) {γ : ℝ → M} {t : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t) (hy : γ t ∈ (extChartAt I x₀).source)
    (hprop : g (γ t) (curveVelocity I γ t) (curveVelocity I γ t) = c ^ 2) :
    g.chartMetric x₀ (extChartAt I x₀ (γ t))
      (deriv (extChartAt I x₀ ∘ γ) t) (deriv (extChartAt I x₀ ∘ γ) t) = c ^ 2 := by
  have hbase : γ t ∈ (trivializationAt E (TangentSpace I) x₀).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet, extChartAt_source] using hy
  rw [g.chartMetric_extChartAt_apply hy,
    ← (trivializationAt E (TangentSpace I) x₀).symmL_apply (R := ℝ) hbase,
    symmL_deriv_extChartAt_comp hγ hy]
  exact hprop

omit [FiniteDimensional ℝ E] in
private theorem contDiffAt_worldlineChartLagrangian
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (A : SmoothForm I M ℝ 1) (m c q : ℝ) (x₀ : M)
    {t : ℝ} {y v : E} (hy : y ∈ (extChartAt I x₀).target)
    (hint : y ∈ interior (range I)) (hpos : 0 < g.chartMetric x₀ y v v) :
    ContDiffAt ℝ 2 (uncurry (worldlineChartLagrangian g A m c q x₀)) (t, (y, v)) := by
  have hg : ContDiffAt ℝ ∞ (g.chartMetric x₀) y :=
    (g.contDiffOn_chartMetric x₀).contDiffAt (target_mem_nhds_of_interior hy hint)
  have hA := contDiffAt_inChartAt_smoothForm A x₀ hy hint
  have hgpair : ContDiffAt ℝ ∞
      (fun p : ℝ × E × E ↦ g.chartMetric x₀ p.2.1 p.2.2 p.2.2) (t, (y, v)) :=
    ((hg.comp (t, (y, v)) contDiffAt_snd.fst).clm_apply contDiffAt_snd.snd).clm_apply
      contDiffAt_snd.snd
  have hsqrt : ContDiffAt ℝ 2
      (fun p : ℝ × E × E ↦ Real.sqrt (g.chartMetric x₀ p.2.1 p.2.2 p.2.2)) (t, (y, v)) :=
    ((Real.contDiffAt_sqrt hpos.ne').comp (t, (y, v)) hgpair).of_le (by simp)
  have hApair : ContDiffAt ℝ 2
      (fun p : ℝ × E × E ↦ RoughForm.inChartAt (A : RoughForm I M ℝ 1) x₀ p.2.1 ![p.2.2])
      (t, (y, v)) := by
    simp_rw [← altOneCLM_apply]
    exact (((altOneCLM E).contDiff (n := 2)).contDiffAt.comp (t, (y, v))
      (hA.comp (t, (y, v)) contDiffAt_snd.fst)).clm_apply contDiffAt_snd.snd
  change ContDiffAt ℝ 2 (fun p : ℝ × E × E ↦
    -m * c * Real.sqrt (g.chartMetric x₀ p.2.1 p.2.2 p.2.2) +
      q * RoughForm.inChartAt (A : RoughForm I M ℝ 1) x₀ p.2.1 ![p.2.2]) (t, (y, v))
  exact (contDiffAt_const.mul hsqrt).add (contDiffAt_const.mul hApair)

omit [FiniteDimensional ℝ E] in
private theorem chart_contDiffAt_comp {x₀ : M} {γ : ℝ → M} {t : ℝ}
    (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ t) (hsrc : γ t ∈ (extChartAt I x₀).source) :
    ContDiffAt ℝ 2 (extChartAt I x₀ ∘ γ) t :=
  contMDiffAt_iff_contDiffAt.mp
    ((contMDiffAt_extChartAt' (by simpa only [extChartAt_source] using hsrc)).comp t hγ)

omit [FiniteDimensional ℝ E] in
private theorem chart_contDiffAt_worldlineLagrangian
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (A : SmoothForm I M ℝ 1) (m c q : ℝ) (x₀ : M) {γ : ℝ → M} {a b : ℝ}
    (hγ : ∀ t ∈ uIcc a b, ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ t)
    (hsrc : ∀ t ∈ uIcc a b, γ t ∈ (extChartAt I x₀).source)
    (hint : ∀ t ∈ uIcc a b, extChartAt I x₀ (γ t) ∈ interior (range I))
    (hparam : IsProperTimeParam g c γ (uIcc a b)) {t : ℝ} (ht : t ∈ uIcc a b) :
    ContDiffAt ℝ 2 (uncurry (worldlineChartLagrangian g A m c q x₀))
      (t, (extChartAt I x₀ (γ t), deriv (extChartAt I x₀ ∘ γ) t)) := by
  have hp := (isProperTimeParam_def g c γ (uIcc a b)).1 hparam
  have hm := chart_worldline_metric_eq g c x₀ ((hγ t ht).mdifferentiableAt (by norm_num))
    (hsrc t ht) (hp.2.2 t ht)
  have hc0 : 0 < c := hp.1
  exact contDiffAt_worldlineChartLagrangian g A m c q x₀
    ((extChartAt I x₀).map_source (hsrc t ht)) (hint t ht) (by rw [hm]; positivity)

omit [FiniteDimensional ℝ E] in
private theorem fderiv_worldlineChartLagrangian_snd
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (A : SmoothForm I M ℝ 1) (m c q : ℝ) (x₀ : M)
    (t : ℝ) {y v : E} (hy : y ∈ (extChartAt I x₀).target)
    (hpos : 0 < g.chartMetric x₀ y v v) (η : E) :
    fderiv ℝ (fun w ↦ worldlineChartLagrangian g A m c q x₀ t (y, w)) v η =
      -m * (c / Real.sqrt (g.chartMetric x₀ y v v)) * g.chartMetric x₀ y v η +
        q * RoughForm.inChartAt (A : RoughForm I M ℝ 1) x₀ y ![η] := by
  have hsymm := (g.isSymm_chartMetric hy).eq
  have hquad := ((hasFDerivAt_const (g.chartMetric x₀ y) v).clm_apply (hasFDerivAt_id v)).clm_apply
    (hasFDerivAt_id v)
  have hq' : HasFDerivAt (fun w ↦ g.chartMetric x₀ y w w) (2 • g.chartMetric x₀ y v) v := by
    refine hquad.congr_fderiv ?_
    ext η'
    have hη : g.chartMetric x₀ y η' v = g.chartMetric x₀ y v η' := hsymm η' v
    simp [two_smul, hη]
  have hsqrt : HasFDerivAt (fun w ↦ Real.sqrt (g.chartMetric x₀ y w w))
      ((1 / (2 * Real.sqrt (g.chartMetric x₀ y v v))) • (2 • g.chartMetric x₀ y v)) v :=
    HasDerivAt.comp_hasFDerivAt (f := fun w ↦ g.chartMetric x₀ y w w) v
      (Real.hasDerivAt_sqrt hpos.ne') hq'
  let αL : E →L[ℝ] ℝ := altOneCLM E (RoughForm.inChartAt (A : RoughForm I M ℝ 1) x₀ y)
  have hA : HasFDerivAt (fun w ↦ RoughForm.inChartAt (A : RoughForm I M ℝ 1) x₀ y ![w]) αL v := by
    have hfun : (fun w ↦ RoughForm.inChartAt (A : RoughForm I M ℝ 1) x₀ y ![w]) = αL :=
      funext fun w ↦ (altOneCLM_apply _ w).symm
    rw [hfun]; exact αL.hasFDerivAt
  have hfull : HasFDerivAt (fun w ↦ worldlineChartLagrangian g A m c q x₀ t (y, w))
      ((-m * c) • ((1 / (2 * Real.sqrt (g.chartMetric x₀ y v v))) • (2 • g.chartMetric x₀ y v)) +
        q • αL) v :=
    (hsqrt.const_mul (-m * c)).add (hA.const_mul q)
  rw [hfull.fderiv]
  have hs0 : Real.sqrt (g.chartMetric x₀ y v v) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  simp only [add_apply, smul_apply, smul_eq_mul, αL, altOneCLM_apply]
  field_simp [hs0]; ring

omit [FiniteDimensional ℝ E] in
private theorem fderiv_worldlineChartLagrangian_fst
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (A : SmoothForm I M ℝ 1) (m c q : ℝ) (x₀ : M)
    (t : ℝ) {y v : E} (hy : y ∈ (extChartAt I x₀).target)
    (hint : y ∈ interior (range I)) (hpos : 0 < g.chartMetric x₀ y v v) (η : E) :
    fderiv ℝ (fun z ↦ worldlineChartLagrangian g A m c q x₀ t (z, v)) y η =
      -m * (c / (2 * Real.sqrt (g.chartMetric x₀ y v v))) *
          fderiv ℝ (g.chartMetric x₀) y η v v +
        q * fderiv ℝ (RoughForm.inChartAt (A : RoughForm I M ℝ 1) x₀) y η ![v] := by
  have hgdiff : DifferentiableAt ℝ (g.chartMetric x₀) y :=
    ((g.contDiffOn_chartMetric x₀).contDiffAt
      (target_mem_nhds_of_interior hy hint)).differentiableAt (by simp)
  have hAdiff : DifferentiableAt ℝ (RoughForm.inChartAt (A : RoughForm I M ℝ 1) x₀) y :=
    (contDiffAt_inChartAt_smoothForm A x₀ hy hint).differentiableAt two_ne_zero
  let ev₁ : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) := ContinuousLinearMap.apply ℝ _ v
  let ev₂ : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
  have hgcomp : HasFDerivAt (fun z ↦ g.chartMetric x₀ z v v)
      ((ev₂.comp ev₁).comp (fderiv ℝ (g.chartMetric x₀) y)) y :=
    (ev₂.comp ev₁).hasFDerivAt.comp y hgdiff.hasFDerivAt
  have hsqrt : HasFDerivAt (fun z ↦ Real.sqrt (g.chartMetric x₀ z v v))
      ((1 / (2 * Real.sqrt (g.chartMetric x₀ y v v))) •
        ((ev₂.comp ev₁).comp (fderiv ℝ (g.chartMetric x₀) y))) y :=
    HasDerivAt.comp_hasFDerivAt (f := fun z ↦ g.chartMetric x₀ z v v) y
      (Real.hasDerivAt_sqrt hpos.ne') hgcomp
  have hAcomp : HasFDerivAt (fun z ↦ RoughForm.inChartAt (A : RoughForm I M ℝ 1) x₀ z ![v])
      ((ev₂.comp (altOneCLM E)).comp
        (fderiv ℝ (RoughForm.inChartAt (A : RoughForm I M ℝ 1) x₀) y)) y := by
    have hfun : (fun z ↦ RoughForm.inChartAt (A : RoughForm I M ℝ 1) x₀ z ![v]) =
        (ev₂.comp (altOneCLM E)) ∘ RoughForm.inChartAt (A : RoughForm I M ℝ 1) x₀ :=
      funext fun z ↦ (altOneCLM_apply _ v).symm
    rw [hfun]
    exact (ev₂.comp (altOneCLM E)).hasFDerivAt.comp y hAdiff.hasFDerivAt
  have hfull : HasFDerivAt (fun z ↦ worldlineChartLagrangian g A m c q x₀ t (z, v))
      ((-m * c) • ((1 / (2 * Real.sqrt (g.chartMetric x₀ y v v))) •
        ((ev₂.comp ev₁).comp (fderiv ℝ (g.chartMetric x₀) y))) +
        q • ((ev₂.comp (altOneCLM E)).comp
          (fderiv ℝ (RoughForm.inChartAt (A : RoughForm I M ℝ 1) x₀) y))) y :=
    (hsqrt.const_mul (-m * c)).add (hAcomp.const_mul q)
  rw [hfull.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul, ev₁, ev₂,
    ContinuousLinearMap.apply_apply, altOneCLM_apply]
  ring

omit [FiniteDimensional ℝ E] in
private theorem fderiv_inChartAt_apply_eq
    (A : SmoothForm I M ℝ 1) (x₀ : M) {y : E} (hy : y ∈ (extChartAt I x₀).target)
    (hint : y ∈ interior (range I)) (v η : E) :
    fderiv ℝ (RoughForm.inChartAt (A : RoughForm I M ℝ 1) x₀) y η ![v] =
      fderiv ℝ (fun z ↦ RoughForm.inChartAt (A : RoughForm I M ℝ 1) x₀ z (fun _ ↦ v)) y η := by
  have hAdiff : DifferentiableAt ℝ (RoughForm.inChartAt (A : RoughForm I M ℝ 1) x₀) y :=
    (contDiffAt_inChartAt_smoothForm A x₀ hy hint).differentiableAt two_ne_zero
  let ev : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
  have hfun : (fun z ↦ RoughForm.inChartAt (A : RoughForm I M ℝ 1) x₀ z (fun _ ↦ v)) =
      (ev.comp (altOneCLM E)) ∘ RoughForm.inChartAt (A : RoughForm I M ℝ 1) x₀ := by
    funext z
    have hvec : (fun _ : Fin 1 ↦ v) = ![v] := by ext i; fin_cases i; rfl
    rw [hvec, ← altOneCLM_apply]; rfl
  rw [hfun, ((ev.comp (altOneCLM E)).hasFDerivAt.comp y hAdiff.hasFDerivAt).fderiv,
    ContinuousLinearMap.comp_apply]
  exact (altOneCLM_apply _ v).symm

private theorem worldlineChartLagrangian_eulerLagrange_sub
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (A : SmoothForm I M ℝ 1) (m c q : ℝ) (x₀ : M)
    {γ : ℝ → M} {a b : ℝ}
    (hγ : ∀ t ∈ uIcc a b, ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ t)
    (hsrc : ∀ t ∈ uIcc a b, γ t ∈ (extChartAt I x₀).source)
    (hint : ∀ t ∈ uIcc a b, extChartAt I x₀ (γ t) ∈ interior (range I))
    (hparam : IsProperTimeParam g c γ (uIcc a b))
    {τ : ℝ} (hτ : τ ∈ uIoo a b) (η : E) :
    (fderiv ℝ (fun z ↦ worldlineChartLagrangian g A m c q x₀ τ
        (z, deriv (extChartAt I x₀ ∘ γ) τ)) (extChartAt I x₀ (γ τ)) -
      deriv (fun r ↦ fderiv ℝ (fun w ↦ worldlineChartLagrangian g A m c q x₀ r
        (extChartAt I x₀ (γ r), w)) (deriv (extChartAt I x₀ ∘ γ) r)) τ) η =
      m * g (γ τ) (acceleration g.leviCivitaConnection γ τ)
          ((trivializationAt E (TangentSpace I) x₀).symmL ℝ (γ τ) η) -
        q * (mextDerivₗ I 1 A).eval₂ (γ τ) (curveVelocity I γ τ)
          ((trivializationAt E (TangentSpace I) x₀).symmL ℝ (γ τ) η) := by
  let qC : ℝ → E := extChartAt I x₀ ∘ γ
  let L := worldlineChartLagrangian g A m c q x₀
  have hp_parts := (isProperTimeParam_def g c γ (uIcc a b)).1 hparam
  have hc0 : 0 < c := hp_parts.1
  have hτ_cc : τ ∈ uIcc a b := uIoo_subset_uIcc_self hτ
  have hq_cont : ∀ t ∈ uIcc a b, ContDiffAt ℝ 2 qC t :=
    fun t ht ↦ chart_contDiffAt_comp (hγ t ht) (hsrc t ht)
  have hmetric_val : ∀ t ∈ uIcc a b, g.chartMetric x₀ (qC t) (deriv qC t) (deriv qC t) = c ^ 2 :=
    fun t ht ↦ chart_worldline_metric_eq g c x₀ ((hγ t ht).mdifferentiableAt (by norm_num))
      (hsrc t ht) (hp_parts.2.2 t ht)
  have hL_smooth : ∀ t ∈ uIcc a b, ContDiffAt ℝ 2 (uncurry L) (t, (qC t, deriv qC t)) :=
    fun t ht ↦ chart_contDiffAt_worldlineLagrangian g A m c q x₀ hγ hsrc hint hparam ht
  have hp_smooth : ContDiffAt ℝ 1
      (fun r ↦ fderiv ℝ (fun w ↦ L r (qC r, w)) (deriv qC r)) τ :=
    contDiffAt_momentum (hq_cont τ hτ_cc) (hL_smooth τ hτ_cc)
  have hp_ev : (fun r ↦ fderiv ℝ (fun w ↦ L r (qC r, w)) (deriv qC r) η) =ᶠ[𝓝 τ]
      fun r ↦ -m * g.chartMetric x₀ (qC r) (deriv qC r) η +
        q * RoughForm.inChartAt (A : RoughForm I M ℝ 1) x₀ (qC r) ![η] := by
    filter_upwards [isOpen_Ioo.mem_nhds hτ] with r hr
    have hr_cc : r ∈ uIcc a b := uIoo_subset_uIcc_self hr
    dsimp only [L, qC, Function.comp_apply]
    have hmv := hmetric_val r hr_cc
    dsimp only [qC, Function.comp_apply] at hmv
    rw [fderiv_worldlineChartLagrangian_snd g A m c q x₀ r
        ((extChartAt I x₀).map_source (hsrc r hr_cc)) (by rw [hmv]; positivity) η,
      hmv, Real.sqrt_sq hc0.le, div_self hc0.ne', mul_one]
  have hp_deriv_lhs : HasDerivAt
      (fun r ↦ fderiv ℝ (fun w ↦ L r (qC r, w)) (deriv qC r) η)
      (deriv (fun r ↦ fderiv ℝ (fun w ↦ L r (qC r, w)) (deriv qC r)) τ η) τ :=
    ((hp_smooth.differentiableAt one_ne_zero).hasDerivAt.clm_apply
      (hasDerivAt_const τ η)).congr_deriv (by simp)
  have hqC_d : HasDerivAt qC (deriv qC τ) τ :=
    ((hq_cont τ hτ_cc).differentiableAt two_ne_zero).hasDerivAt
  have hqC'_d : HasDerivAt (deriv qC) (deriv (deriv qC) τ) τ :=
    (((hq_cont τ hτ_cc).derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero).hasDerivAt
  have htarget_τ := target_mem_nhds_of_interior
    ((extChartAt I x₀).map_source (hsrc τ hτ_cc)) (hint τ hτ_cc)
  have hg_d : DifferentiableAt ℝ (g.chartMetric x₀) (qC τ) :=
    ((g.contDiffOn_chartMetric x₀).contDiffAt htarget_τ).differentiableAt (by simp)
  have hA_d : DifferentiableAt ℝ (RoughForm.inChartAt (A : RoughForm I M ℝ 1) x₀) (qC τ) :=
    (contDiffAt_inChartAt_smoothForm A x₀
      ((extChartAt I x₀).map_source (hsrc τ hτ_cc)) (hint τ hτ_cc)).differentiableAt two_ne_zero
  have hg_along : HasDerivAt (fun r ↦ g.chartMetric x₀ (qC r) (deriv qC r) η)
      (fderiv ℝ (g.chartMetric x₀) (qC τ) (deriv qC τ) (deriv qC τ) η +
        g.chartMetric x₀ (qC τ) (deriv (deriv qC) τ) η) τ := by
    have h1 := ((hg_d.hasFDerivAt.comp_hasDerivAt τ hqC_d).clm_apply hqC'_d).clm_apply
      (hasDerivAt_const τ η)
    simpa only [Function.comp_apply, add_apply, map_zero, add_zero] using h1
  let evη : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ η
  have hA_along : HasDerivAt (fun r ↦ RoughForm.inChartAt (A : RoughForm I M ℝ 1) x₀ (qC r) ![η])
      (fderiv ℝ (RoughForm.inChartAt (A : RoughForm I M ℝ 1) x₀) (qC τ) (deriv qC τ) ![η]) τ := by
    have hfun : (fun r ↦ RoughForm.inChartAt (A : RoughForm I M ℝ 1) x₀ (qC r) ![η]) =
        (evη.comp (altOneCLM E)) ∘ (RoughForm.inChartAt (A : RoughForm I M ℝ 1) x₀ ∘ qC) :=
      funext fun r ↦ (altOneCLM_apply _ η).symm
    rw [hfun]
    simpa only [ContinuousLinearMap.comp_apply, evη, ContinuousLinearMap.apply_apply,
      altOneCLM_apply] using
      (evη.comp (altOneCLM E)).hasFDerivAt.comp_hasDerivAt τ
        (hA_d.hasFDerivAt.comp_hasDerivAt τ hqC_d)
  have hp_deriv_rhs : HasDerivAt
      (fun r ↦ -m * g.chartMetric x₀ (qC r) (deriv qC r) η +
        q * RoughForm.inChartAt (A : RoughForm I M ℝ 1) x₀ (qC r) ![η])
      (-m * (fderiv ℝ (g.chartMetric x₀) (qC τ) (deriv qC τ) (deriv qC τ) η +
        g.chartMetric x₀ (qC τ) (deriv (deriv qC) τ) η) +
        q * fderiv ℝ (RoughForm.inChartAt (A : RoughForm I M ℝ 1) x₀)
          (qC τ) (deriv qC τ) ![η]) τ :=
    (hg_along.const_mul (-m)).add (hA_along.const_mul q)
  have hp_eq := hp_deriv_lhs.unique (hp_deriv_rhs.congr_of_eventuallyEq hp_ev)
  have hfst : fderiv ℝ (fun z ↦ L τ (z, deriv qC τ)) (qC τ) η =
      -(m / 2) * fderiv ℝ (g.chartMetric x₀) (qC τ) η (deriv qC τ) (deriv qC τ) +
        q * fderiv ℝ (RoughForm.inChartAt (A : RoughForm I M ℝ 1) x₀) (qC τ) η ![deriv qC τ] := by
    dsimp only [L, qC, Function.comp_apply]
    have hmv := hmetric_val τ hτ_cc
    dsimp only [qC, Function.comp_apply] at hmv
    rw [fderiv_worldlineChartLagrangian_fst g A m c q x₀ τ
        ((extChartAt I x₀).map_source (hsrc τ hτ_cc)) (hint τ hτ_cc)
        (by rw [hmv]; positivity) η,
      hmv, Real.sqrt_sq hc0.le]
    field_simp [hc0.ne']
  have hsymm_nhd : ∀ᶠ z in 𝓝 (qC τ), (g.chartMetric x₀ z).toBilinForm.IsSymm :=
    Filter.eventually_of_mem htarget_τ fun _ hz ↦ ⟨fun u v ↦ (g.isSymm_chartMetric hz).eq u v⟩
  have hnd : (g.chartMetric x₀ (qC τ)).toBilinForm.Nondegenerate :=
    g.nondegenerate_chartMetric ((extChartAt I x₀).map_source (hsrc τ hτ_cc))
  have hdg₁ := fderiv_apply_eq_christoffelSecondKind_add hsymm_nhd hnd (deriv qC τ) (deriv qC τ) η
  have hdg₂ : fderiv ℝ (g.chartMetric x₀) (qC τ) η (deriv qC τ) (deriv qC τ) =
      2 * g.chartMetric x₀ (qC τ) (deriv qC τ)
        (christoffelSecondKind (g.chartMetric x₀) (qC τ) (deriv qC τ) η) := by
    have hsymm_τ : ∀ u v : E, g.chartMetric x₀ (qC τ) u v = g.chartMetric x₀ (qC τ) v u :=
      fun u v ↦ (g.isSymm_chartMetric ((extChartAt I x₀).map_source (hsrc τ hτ_cc))).eq u v
    rw [fderiv_apply_eq_christoffelSecondKind_add hsymm_nhd hnd η (deriv qC τ) (deriv qC τ),
      hsymm_τ _ (deriv qC τ), christoffelSecondKind_comm hsymm_nhd η (deriv qC τ)]
    ring
  have hsub_val :
      (fderiv ℝ (fun z ↦ L τ (z, deriv qC τ)) (qC τ) -
        deriv (fun r ↦ fderiv ℝ (fun w ↦ L r (qC r, w)) (deriv qC r)) τ) η =
      m * g.chartMetric x₀ (qC τ) (deriv (deriv qC) τ +
        christoffelSecondKind (g.chartMetric x₀) (qC τ) (deriv qC τ) (deriv qC τ)) η +
      q * extDeriv (RoughForm.inChartAt (A : RoughForm I M ℝ 1) x₀) (qC τ) ![η, deriv qC τ] := by
    simp only [sub_apply, hfst, hp_eq, hdg₁, hdg₂]
    rw [extDeriv_apply_pair_of_differentiableAt hA_d η (deriv qC τ)]
    dsimp only [qC, Function.comp_apply]
    rw [← fderiv_inChartAt_apply_eq A x₀ ((extChartAt I x₀).map_source (hsrc τ hτ_cc))
        (hint τ hτ_cc) (deriv (extChartAt I x₀ ∘ γ) τ) η,
      ← fderiv_inChartAt_apply_eq A x₀ ((extChartAt I x₀).map_source (hsrc τ hτ_cc))
        (hint τ hτ_cc) η (deriv (extChartAt I x₀ ∘ γ) τ)]
    simp only [map_add, add_apply]; ring
  have hacc_eq :
      g.chartMetric x₀ (qC τ) (deriv (deriv qC) τ +
        christoffelSecondKind (g.chartMetric x₀) (qC τ) (deriv qC τ) (deriv qC τ)) η =
      g (γ τ) (acceleration g.leviCivitaConnection γ τ)
        ((trivializationAt E (TangentSpace I) x₀).symmL ℝ (γ τ) η) := by
    have hγ₂ : ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ (uIoo a b) :=
      fun t ht ↦ (hγ t (uIoo_subset_uIcc_self ht)).contMDiffWithinAt
    have hbase : γ τ ∈ (trivializationAt E (TangentSpace I) x₀).baseSet := by
      simpa only [TangentBundle.trivializationAt_baseSet, extChartAt_source] using hsrc τ hτ_cc
    have hev_d : derivWithin (extChartAt I x₀ ∘ γ) (Ioo (min a b) (max a b)) =ᶠ[𝓝 τ]
        deriv (extChartAt I x₀ ∘ γ) :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hτ) fun _ hr ↦
        derivWithin_of_isOpen isOpen_Ioo hr
    have hacc_chart := accelerationWithin_eq_symmL g.leviCivitaConnection γ isOpen_Ioo.uniqueDiffOn
      hγ₂ hτ hbase
    rw [accelerationWithin_of_mem_nhds _ _ (isOpen_Ioo.mem_nhds hτ),
      (hev_d.filter_mono nhdsWithin_le_nhds).derivWithin_eq (derivWithin_of_isOpen isOpen_Ioo hτ),
      derivWithin_of_isOpen isOpen_Ioo hτ, derivWithin_of_isOpen isOpen_Ioo hτ,
      g.isLeviCivitaConnection_leviCivitaConnection.christoffelMap_apply_eq_christoffelSecondKind
        (Module.finBasis ℝ E) (hsrc τ hτ_cc) (hint τ hτ_cc)] at hacc_chart
    dsimp only [qC, Function.comp_apply]
    rw [hacc_chart, g.chartMetric_extChartAt_apply (hsrc τ hτ_cc),
      ← (trivializationAt E (TangentSpace I) x₀).symmL_apply (R := ℝ) hbase,
      ← (trivializationAt E (TangentSpace I) x₀).symmL_apply (R := ℝ) hbase]
  have hF_eq :
      extDeriv (RoughForm.inChartAt (A : RoughForm I M ℝ 1) x₀) (qC τ) ![η, deriv qC τ] =
        -(mextDerivₗ I 1 A).eval₂ (γ τ) (curveVelocity I γ τ)
          ((trivializationAt E (TangentSpace I) x₀).symmL ℝ (γ τ) η) := by
    have h_in := (A.isSmoothForm.of_le (by norm_num)).inChartAt_mextDeriv_eq_extDeriv x₀
      (mem_interior_iff_mem_nhds.2 htarget_τ)
    dsimp only [qC, Function.comp_apply]
    rw [← h_in, RoughForm.inChartAt_apply, (extChartAt I x₀).left_inv (hsrc τ hτ_cc)]
    have hm_t : MDifferentiableAt 𝓘(ℝ, ℝ) I γ τ := (hγ τ hτ_cc).mdifferentiableAt (by norm_num)
    have hbase : γ τ ∈ (chartAt H x₀).source := by
      simpa only [extChartAt_source] using hsrc τ hτ_cc
    have h1 : (mextDeriv (A : RoughForm I M ℝ 1) (γ τ))
        (fun i : Fin 2 ↦ mfderiv[range I] (extChartAt I x₀).symm (extChartAt I x₀ (γ τ))
          (![η, deriv (extChartAt I x₀ ∘ γ) τ] i)) =
        (mextDeriv (A : RoughForm I M ℝ 1) (γ τ))
          ![(trivializationAt E (TangentSpace I) x₀).symmL ℝ (γ τ) η, curveVelocity I γ τ] := by
      congr 1
      ext i; fin_cases i
      · simp only [TangentBundle.symmL_trivializationAt hbase]; rfl
      · simp only [TangentBundle.symmL_trivializationAt hbase,
          ← symmL_deriv_extChartAt_comp hm_t (hsrc τ hτ_cc)]
        rfl
    refine h1.trans ?_
    rw [SmoothBundleForm.eval₂_apply, mextDerivₗ_apply]
    have hsw : ![(trivializationAt E (TangentSpace I) x₀).symmL ℝ (γ τ) η, curveVelocity I γ τ] =
        (![curveVelocity I γ τ, (trivializationAt E (TangentSpace I) x₀).symmL ℝ (γ τ) η] :
          Fin 2 → TangentSpace I (γ τ)) ∘ Equiv.swap (0 : Fin 2) 1 := by
      ext i; fin_cases i <;> rfl
    rw [hsw]
    exact (mextDeriv (A : RoughForm I M ℝ 1) (γ τ)).toAlternatingMap.map_swap _ (by decide)
  dsimp only [L, qC, Function.comp_apply] at hsub_val hacc_eq hF_eq
  rw [hsub_val, hacc_eq, hF_eq]; ring

/-- Variational equivalence (Eq. (3) ↔ Eq. (4)): for a `C²` proper-time curve remaining inside
a chart domain whose chart images lie in the interior of the model, stationarity of the chart
worldline action is equivalent to the covariant Lorentz force equation `m (∇_u u)^♭ = q i_u F` on
the open interval `(a, b)`. -/
theorem isActionStationary_worldlineChartLagrangian_iff
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (A : SmoothForm I M ℝ 1) (m c q : ℝ) (x₀ : M)
    {γ : ℝ → M} {a b : ℝ}
    (hγ : ∀ t ∈ uIcc a b, ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ t)
    (hsrc : ∀ t ∈ uIcc a b, γ t ∈ (extChartAt I x₀).source)
    (hint : ∀ t ∈ uIcc a b, extChartAt I x₀ (γ t) ∈ interior (range I))
    (hparam : IsProperTimeParam g c γ (uIcc a b)) :
    IsActionStationary 2 (worldlineChartLagrangian g A m c q x₀) (extChartAt I x₀ ∘ γ) a b ↔
      ∀ τ ∈ uIoo a b, ∀ Y : TangentSpace I (γ τ),
        m * g (γ τ) (acceleration g.leviCivitaConnection γ τ) Y =
          q * (mextDerivₗ I 1 A).eval₂ (γ τ) (curveVelocity I γ τ) Y := by
  let qC : ℝ → E := extChartAt I x₀ ∘ γ
  let L := worldlineChartLagrangian g A m c q x₀
  have hq_cont : ∀ t ∈ uIcc a b, ContDiffAt ℝ 2 qC t :=
    fun t ht ↦ chart_contDiffAt_comp (hγ t ht) (hsrc t ht)
  have hL_smooth : ∀ t ∈ uIcc a b, ContDiffAt ℝ 2 (uncurry L) (t, (qC t, deriv qC t)) :=
    fun t ht ↦ chart_contDiffAt_worldlineLagrangian g A m c q x₀ hγ hsrc hint hparam ht
  rw [isActionStationary_iff_eulerLagrange le_rfl (by simp) hq_cont hL_smooth]
  constructor
  · intro hEL τ hτ Y
    have hτ_cc : τ ∈ uIcc a b := uIoo_subset_uIcc_self hτ
    have hbase : γ τ ∈ (trivializationAt E (TangentSpace I) x₀).baseSet := by
      simpa only [TangentBundle.trivializationAt_baseSet, extChartAt_source] using hsrc τ hτ_cc
    let η : E := (trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt ℝ (γ τ) Y
    have hY : (trivializationAt E (TangentSpace I) x₀).symmL ℝ (γ τ) η = Y :=
      (trivializationAt E (TangentSpace I) x₀).symmL_continuousLinearMapAt hbase Y
    have hsub := worldlineChartLagrangian_eulerLagrange_sub g A m c q x₀ hγ hsrc hint hparam hτ η
    dsimp only [qC, L, Function.comp_apply] at hEL
    rw [(hEL τ hτ).deriv, sub_self, zero_apply, hY] at hsub
    linarith
  · intro hLor τ hτ
    have hp := contDiffAt_momentum (hq_cont τ (uIoo_subset_uIcc_self hτ))
      (hL_smooth τ (uIoo_subset_uIcc_self hτ))
    refine (hp.differentiableAt one_ne_zero).hasDerivAt.congr_deriv ?_
    ext η
    have hsub := worldlineChartLagrangian_eulerLagrange_sub g A m c q x₀ hγ hsrc hint hparam hτ η
    rw [hLor τ hτ _, sub_self, sub_apply] at hsub
    exact (sub_eq_zero.mp hsub).symm

/-- Derivation of the covariant Lorentz force equation (Eq. (4)) from stationarity of the
chart worldline action (Eq. (3)). -/
theorem lorentz_of_isActionStationary_worldlineChartLagrangian
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (A : SmoothForm I M ℝ 1) (m c q : ℝ) (x₀ : M)
    {γ : ℝ → M} {a b : ℝ}
    (hγ : ∀ t ∈ uIcc a b, ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ t)
    (hsrc : ∀ t ∈ uIcc a b, γ t ∈ (extChartAt I x₀).source)
    (hint : ∀ t ∈ uIcc a b, extChartAt I x₀ (γ t) ∈ interior (range I))
    (hparam : IsProperTimeParam g c γ (uIcc a b))
    (hstat : IsActionStationary 2 (worldlineChartLagrangian g A m c q x₀)
      (extChartAt I x₀ ∘ γ) a b)
    {τ : ℝ} (hτ : τ ∈ uIoo a b) (Y : TangentSpace I (γ τ)) :
    m * g (γ τ) (acceleration g.leviCivitaConnection γ τ) Y =
      q * (mextDerivₗ I 1 A).eval₂ (γ τ) (curveVelocity I γ τ) Y :=
  (isActionStationary_worldlineChartLagrangian_iff g A m c q x₀ hγ hsrc hint hparam).1
    hstat τ hτ Y

/-- Converse of Eq. (4): every `IsWorldlineLorentzTrajectory` is stationary for
`worldlineChartLagrangian` on any compact subinterval contained in a chart domain. -/
theorem IsWorldlineLorentzTrajectory.isActionStationary_worldlineChartLagrangian
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {A : SmoothForm I M ℝ 1} {m c q : ℝ} {γ : ℝ → M} {J : Set ℝ}
    (hLor : IsWorldlineLorentzTrajectory g A m c q γ J)
    (x₀ : M) {a b : ℝ} (hsub : uIcc a b ⊆ J)
    (hsrc : ∀ t ∈ uIcc a b, γ t ∈ (extChartAt I x₀).source)
    (hint : ∀ t ∈ uIcc a b, extChartAt I x₀ (γ t) ∈ interior (range I)) :
    IsActionStationary 2 (worldlineChartLagrangian g A m c q x₀) (extChartAt I x₀ ∘ γ) a b := by
  have hL := (isWorldlineLorentzTrajectory_def g A m c q γ J).1 hLor
  have hp := (isProperTimeParam_def g c γ J).1 hL.2.2.1
  have hγ : ∀ t ∈ uIcc a b, ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ t :=
    fun t ht ↦ (hL.2.1 t (hsub ht)).contMDiffAt (hL.1.mem_nhds (hsub ht))
  have hparam : IsProperTimeParam g c γ (uIcc a b) :=
    (isProperTimeParam_def g c γ (uIcc a b)).2
      ⟨hp.1, hp.2.1.mono hsub, fun t ht ↦ hp.2.2 t (hsub ht)⟩
  exact (isActionStationary_worldlineChartLagrangian_iff g A m c q x₀ hγ hsrc hint hparam).2
    fun τ hτ Y ↦ hL.2.2.2 τ (hsub (uIoo_subset_uIcc_self hτ)) Y

/-- First variation formula for `worldlineAction` along a compactly supported `TauCeti`
`chartVariation`: the derivative at `s = 0` pairs the test field against the Lorentz force
Euler–Lagrange expression `m g(∇_u u, Y) - q F(u, Y)`. -/
theorem hasDerivAt_worldlineAction_chartVariation
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (A : SmoothForm I M ℝ 1) (m c q : ℝ) (x₀ : M)
    {γ : ℝ → M} {a b : ℝ}
    (hγ : ∀ t ∈ uIcc a b, ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ t)
    (hsrc : ∀ t ∈ uIcc a b, γ t ∈ (extChartAt I x₀).source)
    (hint : ∀ t ∈ uIcc a b, extChartAt I x₀ (γ t) ∈ interior (range I))
    (hparam : IsProperTimeParam g c γ (uIcc a b))
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hφsupp : tsupport φ ⊆ uIoo a b) (e : E) :
    HasDerivAt
      (fun s ↦ worldlineAction g A m c q (chartVariation I γ x₀ (uIoo a b) φ e s) a b)
      (∫ t in a..b, φ t *
        (m * g (γ t) (acceleration g.leviCivitaConnection γ t)
            ((trivializationAt E (TangentSpace I) x₀).symmL ℝ (γ t) e) -
          q * (mextDerivₗ I 1 A).eval₂ (γ t) (curveVelocity I γ t)
            ((trivializationAt E (TangentSpace I) x₀).symmL ℝ (γ t) e))) 0 := by
  let qC : ℝ → E := extChartAt I x₀ ∘ γ
  let L := worldlineChartLagrangian g A m c q x₀
  let Q : ℝ → ℝ → E := fun s t ↦ qC t + (s * φ t) • e
  have hq_cont : ∀ t ∈ uIcc a b, ContDiffAt ℝ 2 qC t :=
    fun t ht ↦ chart_contDiffAt_comp (hγ t ht) (hsrc t ht)
  have hL_smooth : ∀ t ∈ uIcc a b, ContDiffAt ℝ 2 (uncurry L) (t, (qC t, deriv qC t)) :=
    fun t ht ↦ chart_contDiffAt_worldlineLagrangian g A m c q x₀ hγ hsrc hint hparam ht
  have hQ0 : Q 0 = qC := funext fun r ↦ by simp [Q, qC]
  have hQ_fix : IsFixedEndpointVariation 𝓘(ℝ, E) 2 Q a b := by
    refine ⟨fun t ht ↦ contMDiffAt_iff_contDiffAt.mpr ?_, .of_forall fun s ↦ ?_,
      .of_forall fun s ↦ ?_⟩
    · exact ((hq_cont t ht).comp (0, t) contDiffAt_snd).add
        ((contDiffAt_fst.mul (hφ.contDiffAt.comp (0, t) contDiffAt_snd)).smul contDiffAt_const)
    · simp [Q, image_eq_zero_of_notMem_tsupport fun h ↦ left_notMem_uIoo (hφsupp h)]
    · simp [Q, image_eq_zero_of_notMem_tsupport fun h ↦ right_notMem_uIoo (hφsupp h)]
  have hLag := hQ_fix.hasDerivAt_lagrangianAction
    (fun t ht ↦ by simpa only [hQ0] using hL_smooth t ht)
  have hcover : ∀ t : ℝ, ∃ S ∈ 𝓝 (0 : ℝ), ∃ T ∈ 𝓝 t,
      t ∈ uIcc a b → ∀ s ∈ S, ∀ r ∈ T, Q s r ∈ interior (extChartAt I x₀).target := by
    intro t
    by_cases ht : t ∈ uIcc a b
    · have hcont : ContinuousAt (fun p : ℝ × ℝ ↦ Q p.1 p.2) (0, t) := by
        have h1 : ContinuousAt (fun p : ℝ × ℝ ↦ qC p.2) (0, t) :=
          ContinuousAt.comp (f := Prod.snd) (g := qC) (hq_cont t ht).continuousAt continuousAt_snd
        have h2 : ContinuousAt (fun p : ℝ × ℝ ↦ φ p.2) (0, t) :=
          ContinuousAt.comp (f := Prod.snd) (g := φ) hφ.continuous.continuousAt continuousAt_snd
        convert h1.add ((continuousAt_fst.mul h2).smul continuousAt_const) using 1
      have hmem : Q 0 t ∈ interior (extChartAt I x₀).target := by
        simpa only [Q, qC, Function.comp_apply, zero_mul, zero_smul, add_zero] using
          mem_interior_iff_mem_nhds.2 (target_mem_nhds_of_interior
            ((extChartAt I x₀).map_source (hsrc t ht)) (hint t ht))
      obtain ⟨S, hS, T, hT, hST⟩ :=
        mem_nhds_prod_iff.1 (hcont.preimage_mem_nhds (isOpen_interior.mem_nhds hmem))
      exact ⟨S, hS, T, hT, fun _ s hs r hr ↦ hST (Set.mk_mem_prod hs hr)⟩
    · exact ⟨Set.univ, Filter.univ_mem, Set.univ, Filter.univ_mem, fun h ↦ absurd h ht⟩
  choose S hS T hT hST using hcover
  obtain ⟨u, hu_sub, hu_cov⟩ := isCompact_uIcc.elim_nhds_subcover T fun t _ ↦ hT t
  have hs_nhd : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ t ∈ uIcc a b, Q s t ∈ interior (extChartAt I x₀).target := by
    filter_upwards [(biInter_finset_mem u).2 fun t _ ↦ hS t] with s hs t ht
    obtain ⟨t₀, ht₀u, ht₀T⟩ := mem_iUnion₂.1 (hu_cov ht)
    exact hST t₀ (hu_sub t₀ ht₀u) s (mem_iInter₂.1 hs t₀ ht₀u) t ht₀T
  have hev_action :
      (fun s ↦ worldlineAction g A m c q (chartVariation I γ x₀ (uIoo a b) φ e s) a b) =ᶠ[𝓝 0]
        fun s ↦ lagrangianAction L (Q s) a b := by
    filter_upwards [hs_nhd] with s hs
    let γs := chartVariation I γ x₀ (uIoo a b) φ e s
    have hsrc_s : ∀ t ∈ uIcc a b, γs t ∈ (extChartAt I x₀).source := fun t ht ↦ by
      by_cases htu : t ∈ uIoo a b
      · rw [show γs t = _ from chartVariation_of_mem htu s]
        exact (extChartAt I x₀).map_target (interior_subset (hs t ht))
      · rw [show γs t = _ from chartVariation_of_notMem htu s]; exact hsrc t ht
    have hmd_s : ∀ t ∈ uIcc a b, MDifferentiableAt 𝓘(ℝ, ℝ) I γs t := fun t ht ↦ by
      by_cases htu : t ∈ uIoo a b
      · have hQ_d : DifferentiableAt ℝ (Q s) t :=
          ((hq_cont t ht).differentiableAt two_ne_zero).add
            (((differentiableAt_const s).mul
              (hφ.differentiable (by norm_num)).differentiableAt).smul_const e)
        have hsymm_d : MDifferentiableAt 𝓘(ℝ, E) I (extChartAt I x₀).symm (Q s t) :=
          (mdifferentiableWithinAt_extChartAt_symm (interior_subset (hs t ht))).mdifferentiableAt
            (mem_of_superset (isOpen_interior.mem_nhds (hs t ht))
              (interior_subset.trans (extChartAt_target_subset_range x₀)))
        exact (hsymm_d.comp t hQ_d.mdifferentiableAt).congr_of_eventuallyEq
          (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds htu) fun r hr ↦ chartVariation_of_mem hr s)
      · have hev0 : φ =ᶠ[𝓝 t] 0 := notMem_tsupport_iff_eventuallyEq.mp fun h ↦ htu (hφsupp h)
        exact ((hγ t ht).mdifferentiableAt (by norm_num)).congr_of_eventuallyEq
          (hev0.mono fun r hr ↦ chartVariation_of_mul_eq_zero
            (fun w hw ↦ hsrc w (uIoo_subset_uIcc_self hw)) (by rw [hr, Pi.zero_apply, mul_zero]))
    have hchart_eq : extChartAt I x₀ ∘ γs = Q s := funext fun r ↦ by
      change extChartAt I x₀ (γs r) = Q s r
      by_cases hru : r ∈ uIoo a b
      · rw [show γs r = _ from chartVariation_of_mem hru s]
        exact (extChartAt I x₀).right_inv (interior_subset (hs r (uIoo_subset_uIcc_self hru)))
      · have h0 : φ r = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hru (hφsupp h)
        rw [show γs r = _ from chartVariation_of_notMem hru s]; simp [Q, qC, h0]
    rw [worldlineAction_eq_chart_lagrangianAction g A m c q x₀ hsrc_s hmd_s, hchart_eq]
  refine (hLag.congr_of_eventuallyEq hev_action).congr_deriv ?_
  have hae : ∀ᵐ t ∂volume, t ∈ uIoc a b → t ∈ uIoo a b := by
    filter_upwards [compl_mem_ae_iff.mpr ((Set.toFinite ({a, b} : Set ℝ)).measure_zero volume)]
      with t ht htoc
    have hcc := uIoc_subset_uIcc htoc
    refine ⟨lt_of_le_of_ne hcc.1 ?_, lt_of_le_of_ne hcc.2 ?_⟩ <;> intro heq <;> apply ht
    · rcases min_choice a b with h | h <;> rw [h] at heq <;> simp [heq]
    · rcases max_choice a b with h | h <;> rw [h] at heq <;> simp [heq]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hae] with t ht htoc
  have htu := ht htoc
  have hQs : HasDerivAt (fun s : ℝ ↦ Q s t) (φ t • e) 0 := by
    simpa only [Q, one_mul, id_eq] using
      (((hasDerivAt_id (0 : ℝ)).mul_const (φ t)).smul_const e).const_add (qC t)
  rw [hQ0, hQs.deriv, map_smul, smul_eq_mul]
  dsimp only [L, qC, Function.comp_apply]
  rw [worldlineChartLagrangian_eulerLagrange_sub g A m c q x₀ hγ hsrc hint hparam htu e]

end EulerLagrange

end WorldlineAction

end Papers.arxiv_2610_38128

end
