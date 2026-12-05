module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pradip Das, Nabadwip Sarkar, "Directional
   Coefficient Inequalities for Strongly Starlike Mappings in Complex Banach Spaces",
   arXiv:2610.20849, https://arxiv.org/abs/2610.20849. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Normed.AbsoluteSum.UnitBallGeometry
public import PaperLib.Analysis.BanachHolomorphic.Analyticity
public import PaperLib.Analysis.UnivalentFunctions.StronglyStarlikeExtremal

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Core Definitions and Preliminaries for Scalar-Profile Strongly Starlike Banach Mappings

Formalizes Section 2 (`pra1`–`pra7`) and the shared Section 3, 6, and 7 object definitions from
Das and Sarkar (*Directional Coefficient Inequalities for Strongly Starlike Mappings in Complex
Banach Spaces*, `arXiv:2610.20849`).

## Main declarations

- `Papers.arxiv_2610_20849.directionalCoeff`: directional coefficients $A_n$ along
  $x_0 \in \partial\mathbb{B}$ with respect to $T_{x_0} \in T(x_0)$ (`pra1`).
- `Papers.arxiv_2610_20849.normingState_eq_on_span`: independence of norming functional on
  $\mathrm{span}\{x\}$ (Lemma `pra2`).
- `Papers.arxiv_2610_20849.IsNormalizedBallMap`,
  `Papers.arxiv_2610_20849.IsLocallyBiholomorphicOn`,
  `Papers.arxiv_2610_20849.IsScalarProfileMap`,
  `Papers.arxiv_2610_20849.IsScalarProfileStronglyStarlike`: the class
  $\mathcal{S}^*_\alpha(\mathbb{B})$ of scalar-profile strongly starlike mappings (Definition
  `pra3`–`pra5`) together with automatic normalization $g(0) = 1$ (Remark `pra7`).
- `Papers.arxiv_2610_20849.sliceFunction`,
  `Papers.arxiv_2610_20849.liftedMapping`, `Papers.arxiv_2610_20849.liftingProfile`,
  `Papers.arxiv_2610_20849.liftingAuxPhi`,
  `Papers.arxiv_2610_20849.asymExtremalMapping`,
  `Papers.arxiv_2610_20849.symExtremalMapping`: one-variable slice, lifting construction
  (`pra18`), and canonical Banach-space extremals (`pra43`–`pra44`).
- `Papers.arxiv_2610_20849.directionalLogCoeff`,
  `Papers.arxiv_2610_20849.directionalLogHankelDet`: directional logarithmic coefficients
  $\Gamma_n$ (`pra45`–`pra46`) and second logarithmic Hankel determinant (`pra50`).
-/

public section

namespace Papers.arxiv_2610_20849

open Complex Metric Set PaperLib
open scoped Topology

section NormingStatesAndCoeffs

/-- Directional coefficients $A_n = \frac{1}{n!} T_{x_0}(D^n F(0)(x_0^n))$ of a mapping
`F : X → X` along direction `x₀` with respect to norming functional `T` (`pra1`). -/
noncomputable def directionalCoeff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (F : X → X) (x₀ : X) (T : StrongDual ℂ X) (n : ℕ) : ℂ :=
  (n.factorial : ℂ)⁻¹ * T (iteratedFDeriv ℂ n F 0 (fun _ ↦ x₀))

/-- Definitional unfolding of `directionalCoeff`. -/
theorem directionalCoeff_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (F : X → X) (x₀ : X) (T : StrongDual ℂ X) (n : ℕ) :
    directionalCoeff F x₀ T n = (n.factorial : ℂ)⁻¹ * T (iteratedFDeriv ℂ n F 0 (fun _ ↦ x₀)) := by
  rw [directionalCoeff]

@[simp]
theorem directionalCoeff_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (F : X → X) (x₀ : X) (T : StrongDual ℂ X) (n : ℕ) :
    directionalCoeff F x₀ T n = (n.factorial : ℂ)⁻¹ * T (iteratedFDeriv ℂ n F 0 (fun _ ↦ x₀)) := by
  rw [directionalCoeff]

/-- At `n = 0`, `directionalCoeff F x₀ T 0 = 0` whenever `F 0 = 0`. -/
theorem directionalCoeff_zero {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {F : X → X} (hF0 : F 0 = 0) (x₀ : X) (T : StrongDual ℂ X) :
    directionalCoeff F x₀ T 0 = 0 := by
  simp [directionalCoeff_apply, iteratedFDeriv_zero_apply, hF0]

/-- First directional coefficient `A₁ = 1` when `DF(0) = I`, `‖x₀‖ = 1`, and
`T ∈ BishopPhelpsBollobas.normingStates ℂ X x₀` (`pra1`). -/
theorem directionalCoeff_one {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {F : X → X} (hDF0 : fderiv ℂ F 0 = ContinuousLinearMap.id ℂ X)
    {x₀ : X} (hx₀ : x₀ ∈ Metric.sphere (0 : X) 1)
    {T : StrongDual ℂ X} (hT : T ∈ BishopPhelpsBollobas.normingStates ℂ X x₀) :
    directionalCoeff F x₀ T 1 = 1 := by
  rw [directionalCoeff_apply, Nat.factorial_one, Nat.cast_one, inv_one, one_mul]
  rw [iteratedFDeriv_one_apply, hDF0, ContinuousLinearMap.id_apply]
  have hTx := (BishopPhelpsBollobas.mem_normingStates_iff.mp hT).2
  rw [mem_sphere_zero_iff_norm.mp hx₀] at hTx
  simpa using hTx

/-- **Lemma `pra2`**: Any two norming functionals `T, S ∈ BishopPhelpsBollobas.normingStates ℂ X x`
agree on `Submodule.span ℂ {x}`. -/
theorem normingState_eq_on_span {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {x : X} {T S : StrongDual ℂ X}
    (hT : T ∈ BishopPhelpsBollobas.normingStates ℂ X x)
    (hS : S ∈ BishopPhelpsBollobas.normingStates ℂ X x)
    {v : X} (hv : v ∈ Submodule.span ℂ ({x} : Set X)) :
    T v = S v := by
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
  have hTx := (BishopPhelpsBollobas.mem_normingStates_iff.mp hT).2
  have hSx := (BishopPhelpsBollobas.mem_normingStates_iff.mp hS).2
  simp [map_smul, smul_eq_mul, hTx, hSx]

end NormingStatesAndCoeffs

section StronglyStarlikeClass

/-- A holomorphic mapping `F : X → X` on the open unit ball `Metric.ball (0 : X) 1` is normalized
when `F 0 = 0` and `fderiv ℂ F 0 = ContinuousLinearMap.id ℂ X`. -/
def IsNormalizedBallMap {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] (F : X → X) : Prop :=
  DifferentiableOn ℂ F (Metric.ball (0 : X) 1) ∧
    F 0 = 0 ∧ fderiv ℂ F 0 = ContinuousLinearMap.id ℂ X

/-- Definitional unfolding of `IsNormalizedBallMap`. -/
theorem isNormalizedBallMap_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] (F : X → X) :
    IsNormalizedBallMap F =
      (DifferentiableOn ℂ F (Metric.ball (0 : X) 1) ∧
        F 0 = 0 ∧ fderiv ℂ F 0 = ContinuousLinearMap.id ℂ X) := by
  rw [IsNormalizedBallMap]

@[simp]
theorem isNormalizedBallMap_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {F : X → X} :
    IsNormalizedBallMap F ↔
      DifferentiableOn ℂ F (Metric.ball (0 : X) 1) ∧
        F 0 = 0 ∧ fderiv ℂ F 0 = ContinuousLinearMap.id ℂ X := by
  rw [IsNormalizedBallMap]

theorem IsNormalizedBallMap.differentiableOn {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {F : X → X} (hF : IsNormalizedBallMap F) : DifferentiableOn ℂ F (Metric.ball (0 : X) 1) :=
  (isNormalizedBallMap_iff.mp hF).1

theorem IsNormalizedBallMap.map_zero {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {F : X → X} (hF : IsNormalizedBallMap F) : F 0 = 0 :=
  (isNormalizedBallMap_iff.mp hF).2.1

theorem IsNormalizedBallMap.fderiv_zero {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {F : X → X} (hF : IsNormalizedBallMap F) : fderiv ℂ F 0 = ContinuousLinearMap.id ℂ X :=
  (isNormalizedBallMap_iff.mp hF).2.2

/-- Holomorphic and locally biholomorphic on `s`: `fderiv ℂ F x` is invertible in `X →L[ℂ] X`
at every `x ∈ s`. -/
def IsLocallyBiholomorphicOn {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (F : X → X) (s : Set X) : Prop :=
  DifferentiableOn ℂ F s ∧ ∀ x ∈ s, IsUnit (fderiv ℂ F x)

/-- Definitional unfolding of `IsLocallyBiholomorphicOn`. -/
theorem isLocallyBiholomorphicOn_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (F : X → X) (s : Set X) :
    IsLocallyBiholomorphicOn F s = (DifferentiableOn ℂ F s ∧ ∀ x ∈ s, IsUnit (fderiv ℂ F x)) := by
  rw [IsLocallyBiholomorphicOn]

@[simp]
theorem isLocallyBiholomorphicOn_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {F : X → X} {s : Set X} :
    IsLocallyBiholomorphicOn F s ↔ DifferentiableOn ℂ F s ∧ ∀ x ∈ s, IsUnit (fderiv ℂ F x) := by
  rw [IsLocallyBiholomorphicOn]

/-- A normalized scalar-profile holomorphic mapping `F(x) = g(x) • x` on `Metric.ball (0 : X) 1`
with holomorphic profile `g : X → ℂ`. -/
def IsScalarProfileMap {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (F : X → X) (g : X → ℂ) : Prop :=
  IsNormalizedBallMap F ∧ DifferentiableOn ℂ g (Metric.ball (0 : X) 1) ∧
    Set.EqOn F (fun x ↦ g x • x) (Metric.ball (0 : X) 1)

/-- Definitional unfolding of `IsScalarProfileMap`. -/
theorem isScalarProfileMap_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (F : X → X) (g : X → ℂ) :
    IsScalarProfileMap F g =
      (IsNormalizedBallMap F ∧ DifferentiableOn ℂ g (Metric.ball (0 : X) 1) ∧
        Set.EqOn F (fun x ↦ g x • x) (Metric.ball (0 : X) 1)) := by
  rw [IsScalarProfileMap]

@[simp]
theorem isScalarProfileMap_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {F : X → X} {g : X → ℂ} :
    IsScalarProfileMap F g ↔
      IsNormalizedBallMap F ∧ DifferentiableOn ℂ g (Metric.ball (0 : X) 1) ∧
        Set.EqOn F (fun x ↦ g x • x) (Metric.ball (0 : X) 1) := by
  rw [IsScalarProfileMap]

theorem IsScalarProfileMap.isNormalizedBallMap {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {F : X → X} {g : X → ℂ} (hF : IsScalarProfileMap F g) : IsNormalizedBallMap F :=
  (isScalarProfileMap_iff.mp hF).1

theorem IsScalarProfileMap.differentiableOn_profile {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {F : X → X} {g : X → ℂ} (hF : IsScalarProfileMap F g) :
    DifferentiableOn ℂ g (Metric.ball (0 : X) 1) :=
  (isScalarProfileMap_iff.mp hF).2.1

theorem IsScalarProfileMap.eqOn {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {F : X → X} {g : X → ℂ} (hF : IsScalarProfileMap F g) :
    Set.EqOn F (fun x ↦ g x • x) (Metric.ball (0 : X) 1) :=
  (isScalarProfileMap_iff.mp hF).2.2

/-- **Remark `pra7`**: If `F(x) = g(x) • x` is a normalized scalar-profile mapping on a nontrivial
complex normed space, then `g 0 = 1` automatically from `DF(0) = I`. -/
theorem IsScalarProfileMap.profile_zero {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [Nontrivial X] {F : X → X} {g : X → ℂ} (hF : IsScalarProfileMap F g) : g 0 = 1 := by
  have h0 : (0 : X) ∈ Metric.ball (0 : X) 1 := mem_ball_self one_pos
  have hg0 : DifferentiableAt ℂ g 0 :=
    hF.differentiableOn_profile.differentiableAt (isOpen_ball.mem_nhds h0)
  have hsmul : HasFDerivAt (fun x : X ↦ g x • x)
      (g 0 • ContinuousLinearMap.id ℂ X + (fderiv ℂ g 0).smulRight 0) 0 :=
    hg0.hasFDerivAt.smul (hasFDerivAt_id 0)
  have hev : F =ᶠ[𝓝 (0 : X)] fun x ↦ g x • x :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds h0) hF.eqOn
  have hDF0 : fderiv ℂ F 0 = g 0 • ContinuousLinearMap.id ℂ X := by
    rw [hev.fderiv_eq, hsmul.fderiv]
    simp
  rw [hF.isNormalizedBallMap.fderiv_zero] at hDF0
  obtain ⟨v, hv⟩ := exists_ne (0 : X)
  have hv_eq : v = g 0 • v := by
    simpa [ContinuousLinearMap.id_apply] using congrFun (congrArg DFunLike.coe hDF0) v
  have hsub : (1 - g 0) • v = 0 := by
    rw [sub_smul, one_smul, sub_eq_zero]
    exact hv_eq
  exact (sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hv)).symm

/-- **Definition `pra3`–`pra5`**: The scalar-profile strongly starlike class
$\mathcal{S}^*_\alpha(\mathbb{B})$ of order $\alpha \in (0, 1]$: `F` is a normalized
locally biholomorphic scalar-profile mapping `F(x) = g(x) • x` on `Metric.ball (0 : X) 1` with
nonvanishing profile `g x ≠ 0` (`pra4`) and sector condition
`‖arg(T_x((DF(x))⁻¹ F(x)))‖ < α * π / 2` for every `x ∈ 𝔹 \ {0}` and `T_x ∈ T(x)` (`pra5`). -/
def IsScalarProfileStronglyStarlike {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (α : ℝ) (F : X → X) (g : X → ℂ) : Prop :=
  0 < α ∧ α ≤ 1 ∧ IsScalarProfileMap F g ∧
    (∀ x ∈ Metric.ball (0 : X) 1, IsUnit (fderiv ℂ F x)) ∧
    (∀ x ∈ Metric.ball (0 : X) 1, g x ≠ 0) ∧
    ∀ x ∈ Metric.ball (0 : X) 1, x ≠ 0 →
      ∀ T ∈ BishopPhelpsBollobas.normingStates ℂ X x,
        let w : ℂ := T ((Ring.inverse (fderiv ℂ F x)) (F x))
        w ≠ 0 ∧ |Complex.arg w| < α * (Real.pi / 2)

/-- Definitional unfolding of `IsScalarProfileStronglyStarlike`. -/
theorem isScalarProfileStronglyStarlike_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (α : ℝ) (F : X → X) (g : X → ℂ) :
    IsScalarProfileStronglyStarlike α F g =
      (0 < α ∧ α ≤ 1 ∧ IsScalarProfileMap F g ∧
        (∀ x ∈ Metric.ball (0 : X) 1, IsUnit (fderiv ℂ F x)) ∧
        (∀ x ∈ Metric.ball (0 : X) 1, g x ≠ 0) ∧
        ∀ x ∈ Metric.ball (0 : X) 1, x ≠ 0 →
          ∀ T ∈ BishopPhelpsBollobas.normingStates ℂ X x,
            T ((Ring.inverse (fderiv ℂ F x)) (F x)) ≠ 0 ∧
              |Complex.arg (T ((Ring.inverse (fderiv ℂ F x)) (F x)))| < α * (Real.pi / 2)) := by
  rw [IsScalarProfileStronglyStarlike]

@[simp]
theorem isScalarProfileStronglyStarlike_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {α : ℝ} {F : X → X} {g : X → ℂ} :
    IsScalarProfileStronglyStarlike α F g ↔
      0 < α ∧ α ≤ 1 ∧ IsScalarProfileMap F g ∧
        (∀ x ∈ Metric.ball (0 : X) 1, IsUnit (fderiv ℂ F x)) ∧
        (∀ x ∈ Metric.ball (0 : X) 1, g x ≠ 0) ∧
        ∀ x ∈ Metric.ball (0 : X) 1, x ≠ 0 →
          ∀ T ∈ BishopPhelpsBollobas.normingStates ℂ X x,
            T ((Ring.inverse (fderiv ℂ F x)) (F x)) ≠ 0 ∧
              |Complex.arg (T ((Ring.inverse (fderiv ℂ F x)) (F x)))| < α * (Real.pi / 2) := by
  rw [IsScalarProfileStronglyStarlike]

theorem IsScalarProfileStronglyStarlike.pos {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {α : ℝ} {F : X → X} {g : X → ℂ} (hF : IsScalarProfileStronglyStarlike α F g) : 0 < α :=
  (isScalarProfileStronglyStarlike_iff.mp hF).1

theorem IsScalarProfileStronglyStarlike.le_one {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {α : ℝ} {F : X → X} {g : X → ℂ} (hF : IsScalarProfileStronglyStarlike α F g) : α ≤ 1 :=
  (isScalarProfileStronglyStarlike_iff.mp hF).2.1

theorem IsScalarProfileStronglyStarlike.isScalarProfileMap {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {α : ℝ} {F : X → X} {g : X → ℂ}
    (hF : IsScalarProfileStronglyStarlike α F g) : IsScalarProfileMap F g :=
  (isScalarProfileStronglyStarlike_iff.mp hF).2.2.1

theorem IsScalarProfileStronglyStarlike.isLocallyBiholomorphicOn {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {α : ℝ} {F : X → X} {g : X → ℂ}
    (hF : IsScalarProfileStronglyStarlike α F g) :
    IsLocallyBiholomorphicOn F (Metric.ball (0 : X) 1) :=
  ⟨hF.isScalarProfileMap.isNormalizedBallMap.differentiableOn,
    (isScalarProfileStronglyStarlike_iff.mp hF).2.2.2.1⟩

theorem IsScalarProfileStronglyStarlike.isUnit_fderiv {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {α : ℝ} {F : X → X} {g : X → ℂ}
    (hF : IsScalarProfileStronglyStarlike α F g) {x : X} (hx : x ∈ Metric.ball (0 : X) 1) :
    IsUnit (fderiv ℂ F x) :=
  (isScalarProfileStronglyStarlike_iff.mp hF).2.2.2.1 x hx

theorem IsScalarProfileStronglyStarlike.profile_ne_zero {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {α : ℝ} {F : X → X} {g : X → ℂ}
    (hF : IsScalarProfileStronglyStarlike α F g) {x : X} (hx : x ∈ Metric.ball (0 : X) 1) :
    g x ≠ 0 :=
  (isScalarProfileStronglyStarlike_iff.mp hF).2.2.2.2.1 x hx

theorem IsScalarProfileStronglyStarlike.arg_lt {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {α : ℝ} {F : X → X} {g : X → ℂ} (hF : IsScalarProfileStronglyStarlike α F g)
    {x : X} (hx : x ∈ Metric.ball (0 : X) 1) (hx0 : x ≠ 0)
    {T : StrongDual ℂ X} (hT : T ∈ BishopPhelpsBollobas.normingStates ℂ X x) :
    T ((Ring.inverse (fderiv ℂ F x)) (F x)) ≠ 0 ∧
      |Complex.arg (T ((Ring.inverse (fderiv ℂ F x)) (F x)))| < α * (Real.pi / 2) :=
  (isScalarProfileStronglyStarlike_iff.mp hF).2.2.2.2.2 x hx hx0 T hT

/-- Non-vacuity witness: the identity map belongs to `IsScalarProfileStronglyStarlike α` for
every `α ∈ (0, 1]` on any complex normed space. -/
theorem isScalarProfileStronglyStarlike_id {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) :
    IsScalarProfileStronglyStarlike α (id : X → X) (fun _ ↦ 1) := by
  refine isScalarProfileStronglyStarlike_iff.mpr ⟨hα₀, hα₁, ?_, ?_, ?_, ?_⟩
  · refine isScalarProfileMap_iff.mpr ⟨isNormalizedBallMap_iff.mpr
      ⟨differentiableOn_id, rfl, fderiv_id⟩, differentiableOn_const 1, fun x _ ↦ by simp⟩
  · intro x _
    rw [fderiv_id]
    exact isUnit_one
  · intro x _
    exact one_ne_zero
  · intro x _ hx0 T hT
    have hTx : T x = (‖x‖ : ℂ) := (BishopPhelpsBollobas.mem_normingStates_iff.mp hT).2
    have hinv : Ring.inverse (fderiv ℂ (id : X → X) x) = (1 : X →L[ℂ] X) := by
      rw [fderiv_id]
      change Ring.inverse (1 : X →L[ℂ] X) = 1
      rw [Ring.inverse_one]
    have hpos : (0 : ℝ) < ‖x‖ := norm_pos_iff.mpr hx0
    have hw : T ((Ring.inverse (fderiv ℂ (id : X → X) x)) x) = (‖x‖ : ℂ) := by
      rw [hinv]
      simpa using hTx
    dsimp only [id_eq]
    rw [hw]
    refine ⟨Complex.ofReal_ne_zero.mpr hpos.ne', ?_⟩
    rw [Complex.arg_ofReal_of_nonneg hpos.le, abs_zero]
    exact mul_pos hα₀ (div_pos Real.pi_pos two_pos)

/-- Non-membership witness: the zero map is not scalar-profile strongly starlike on any
nontrivial complex normed space. -/
theorem not_isScalarProfileStronglyStarlike_zero {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [Nontrivial X] (α : ℝ) (g : X → ℂ) :
    ¬ IsScalarProfileStronglyStarlike α (fun _ : X ↦ (0 : X)) g := by
  intro h
  have hf0 := h.isScalarProfileMap.isNormalizedBallMap.fderiv_zero
  have hf0' : (0 : X →L[ℂ] X) = ContinuousLinearMap.id ℂ X := by simpa using hf0
  obtain ⟨v, hv⟩ := exists_ne (0 : X)
  have hEq := congrFun (congrArg DFunLike.coe hf0') v
  simp only [zero_apply, ContinuousLinearMap.id_apply] at hEq
  exact hv hEq.symm

end StronglyStarlikeClass

section SliceLiftingAndLogarithmic

/-- The one-variable slice function $f(\xi) = T_{x_0}(F(\xi x_0))$ associated with a mapping
`F : X → X`, boundary direction `x₀`, and norming functional `T` (Section 3). -/
noncomputable def sliceFunction {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (F : X → X) (x₀ : X) (T : StrongDual ℂ X) (ξ : ℂ) : ℂ :=
  T (F (ξ • x₀))

/-- Definitional unfolding of `sliceFunction`. -/
theorem sliceFunction_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (F : X → X) (x₀ : X) (T : StrongDual ℂ X) :
    sliceFunction F x₀ T = fun ξ ↦ T (F (ξ • x₀)) := by
  ext ξ
  rw [sliceFunction]

@[simp]
theorem sliceFunction_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (F : X → X) (x₀ : X) (T : StrongDual ℂ X) (ξ : ℂ) :
    sliceFunction F x₀ T ξ = T (F (ξ • x₀)) := by
  rw [sliceFunction]

/-- Scalar profile `h(T_u(x)) = dslope f 0 (T_u x)` used in the lifting construction (`pra18`).
-/
noncomputable def liftingProfile {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (f : ℂ → ℂ) (T : StrongDual ℂ X) (x : X) : ℂ :=
  dslope f 0 (T x)

/-- Definitional unfolding of `liftingProfile`. -/
theorem liftingProfile_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (f : ℂ → ℂ) (T : StrongDual ℂ X) :
    liftingProfile f T = fun x ↦ dslope f 0 (T x) := by
  ext x
  rw [liftingProfile]

@[simp]
theorem liftingProfile_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (f : ℂ → ℂ) (T : StrongDual ℂ X) (x : X) :
    liftingProfile f T x = dslope f 0 (T x) := by
  rw [liftingProfile]

/-- The Banach-space lifting $F_f(x) = h(T_u(x)) x$ of a one-variable function `f : ℂ → ℂ`
(`pra18`), where `h = dslope f 0`. -/
noncomputable def liftedMapping {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (f : ℂ → ℂ) (T : StrongDual ℂ X) (x : X) : X :=
  liftingProfile f T x • x

/-- Definitional unfolding of `liftedMapping`. -/
theorem liftedMapping_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (f : ℂ → ℂ) (T : StrongDual ℂ X) :
    liftedMapping f T = fun x ↦ liftingProfile f T x • x := by
  ext x
  rw [liftedMapping]

@[simp]
theorem liftedMapping_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (f : ℂ → ℂ) (T : StrongDual ℂ X) (x : X) :
    liftedMapping f T x = liftingProfile f T x • x := by
  rw [liftedMapping]

/-- Auxiliary scalar quotient $\Phi(z) = f(z)/(z f'(z))$ for $z \neq 0$, $\Phi(0) = 1$ appearing
in the proof of Proposition `pra18`. -/
noncomputable def liftingAuxPhi (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  if z = 0 then 1 else f z / (z * deriv f z)

/-- Definitional unfolding of `liftingAuxPhi`. -/
theorem liftingAuxPhi_def (f : ℂ → ℂ) :
    liftingAuxPhi f = fun z ↦ if z = 0 then 1 else f z / (z * deriv f z) := by
  ext z
  rw [liftingAuxPhi]

@[simp]
theorem liftingAuxPhi_apply (f : ℂ → ℂ) (z : ℂ) :
    liftingAuxPhi f z = if z = 0 then 1 else f z / (z * deriv f z) := by
  rw [liftingAuxPhi]

/-- Explicit asymmetric Banach-space extremal mapping $F_{\mathrm{ext},1}$ (`pra44`), obtained
by lifting `Complex.stronglyStarlikeAsymExtremal α` via `T`. -/
noncomputable def asymExtremalMapping {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (α : ℝ) (T : StrongDual ℂ X) (x : X) : X :=
  liftedMapping (Complex.stronglyStarlikeAsymExtremal α) T x

/-- Definitional unfolding of `asymExtremalMapping`. -/
theorem asymExtremalMapping_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (α : ℝ) (T : StrongDual ℂ X) :
    asymExtremalMapping α T = liftedMapping (Complex.stronglyStarlikeAsymExtremal α) T := by
  ext x
  rw [asymExtremalMapping]

@[simp]
theorem asymExtremalMapping_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (α : ℝ) (T : StrongDual ℂ X) (x : X) :
    asymExtremalMapping α T x = liftedMapping (Complex.stronglyStarlikeAsymExtremal α) T x := by
  rw [asymExtremalMapping]

/-- Explicit symmetric Banach-space extremal mapping $F_{\mathrm{ext},2}$ (`pra43`), obtained by
lifting `Complex.stronglyStarlikeSymExtremal α` via `T`. -/
noncomputable def symExtremalMapping {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (α : ℝ) (T : StrongDual ℂ X) (x : X) : X :=
  liftedMapping (Complex.stronglyStarlikeSymExtremal α) T x

/-- Definitional unfolding of `symExtremalMapping`. -/
theorem symExtremalMapping_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (α : ℝ) (T : StrongDual ℂ X) :
    symExtremalMapping α T = liftedMapping (Complex.stronglyStarlikeSymExtremal α) T := by
  ext x
  rw [symExtremalMapping]

@[simp]
theorem symExtremalMapping_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (α : ℝ) (T : StrongDual ℂ X) (x : X) :
    symExtremalMapping α T x = liftedMapping (Complex.stronglyStarlikeSymExtremal α) T x := by
  rw [symExtremalMapping]

/-- Directional logarithmic coefficients $\Gamma_n$ (`pra45`–`pra46`) defined from the local
Taylor expansion $L(\xi) = \log(g(\xi x_0)) = 2 \sum_{n=1}^\infty \Gamma_n \xi^n$. -/
noncomputable def directionalLogCoeff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (g : X → ℂ) (x₀ : X) (n : ℕ) : ℂ :=
  iteratedDeriv n (fun ξ : ℂ ↦ (1 / 2 : ℂ) * Complex.log (g (ξ • x₀))) 0 / (n.factorial : ℂ)

/-- Definitional unfolding of `directionalLogCoeff`. -/
theorem directionalLogCoeff_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (g : X → ℂ) (x₀ : X) (n : ℕ) :
    directionalLogCoeff g x₀ n =
      iteratedDeriv n (fun ξ : ℂ ↦ (1 / 2 : ℂ) * Complex.log (g (ξ • x₀))) 0 /
        (n.factorial : ℂ) := by
  rw [directionalLogCoeff]

@[simp]
theorem directionalLogCoeff_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (g : X → ℂ) (x₀ : X) (n : ℕ) :
    directionalLogCoeff g x₀ n =
      iteratedDeriv n (fun ξ : ℂ ↦ (1 / 2 : ℂ) * Complex.log (g (ξ • x₀))) 0 /
        (n.factorial : ℂ) := by
  rw [directionalLogCoeff]

/-- Second Hankel determinant $H_{2,1}^{\log}(F; x_0) = \Gamma_1 \Gamma_3 - \Gamma_2^2$ of the
directional logarithmic coefficients (`pra50`). -/
noncomputable def directionalLogHankelDet {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (g : X → ℂ) (x₀ : X) : ℂ :=
  directionalLogCoeff g x₀ 1 * directionalLogCoeff g x₀ 3 - (directionalLogCoeff g x₀ 2) ^ 2

/-- Definitional unfolding of `directionalLogHankelDet`. -/
theorem directionalLogHankelDet_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (g : X → ℂ) (x₀ : X) :
    directionalLogHankelDet g x₀ =
      directionalLogCoeff g x₀ 1 * directionalLogCoeff g x₀ 3 -
        (directionalLogCoeff g x₀ 2) ^ 2 := by
  rw [directionalLogHankelDet]

@[simp]
theorem directionalLogHankelDet_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (g : X → ℂ) (x₀ : X) :
    directionalLogHankelDet g x₀ =
      directionalLogCoeff g x₀ 1 * directionalLogCoeff g x₀ 3 -
        (directionalLogCoeff g x₀ 2) ^ 2 := by
  rw [directionalLogHankelDet]

end SliceLiftingAndLogarithmic

end Papers.arxiv_2610_20849
