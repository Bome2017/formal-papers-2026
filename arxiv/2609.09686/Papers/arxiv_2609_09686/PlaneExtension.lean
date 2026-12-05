module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rui Diao, "Counterexamples for BFGS-type
   methods under arbitrary strong Wolfe constants", arXiv:2609.09686,
   https://arxiv.org/abs/2609.09686v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Papers.arxiv_2609_09686.ConcreteTrajectories

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Trivial Coordinate Extension from $\mathbb R^2$ to $\mathbb R^n$ ($n \ge 2$)

Formalization of the coordinate extension of the smooth planar counterexample objective and all
Class $\mathcal C$ trajectories from $\mathbb R^2$ to $\mathbb R^n$ for every $n \ge 2$ (`line 86`
after `\label{thm:main}` in Section 1) of Rui Diao,
*Counterexamples for BFGS-type methods under arbitrary strong Wolfe constants*
(`main.tex`, `arXiv:2609.09686`), proved under standard Lean axioms.

## Main declarations

- **Planar projection, isometric embedding, and objective extension**: `projPlane`, `embedPlane`,
  `extendFromPlane`, `contDiff_extendFromPlane`, `differentiable_extendFromPlane`,
  `bddBelow_range_extendFromPlane`, `gradient_extendFromPlane`,
  `lipschitzWith_gradient_extendFromPlane`.
- **Line-search and Class $\mathcal C$ lifting**: `extendFromPlane_ray`,
  `isFirstLocalMin_extendFromPlane_iff`, `firstLocalMinStep_extendFromPlane`,
  `satisfiesArmijoStep_extendFromPlane_iff`, `satisfiesStrongWolfeStep_extendFromPlane_iff`,
  `satisfiesWeakWolfeStep_extendFromPlane_iff`, `satisfiesGoldsteinStep_extendFromPlane_iff`,
  `IsClassCTrajectory.lift_extendFromPlane`.
- **Block-diagonal matrix embedding and concrete $\mathbb R^n$ trajectories**: `blockDiag2`,
  `blockDiag2_one`, `blockDiag2_mul`, `blockDiag2_inv`, `matApply_blockDiag2_embedPlane`,
  `blockDiag2_bfgsUpdate`, `blockDiag2_broydenPositiveUpdate`, `blockDiag2_bfgsInvUpdate`,
  `broydenIter_extendFromPlane_orbit`, `lbfgsIter_extendFromPlane`, `hsIter_extendFromPlane`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2609.09686`):
- Trivial extension $f(x_1, \dots, x_n) = f(x_1, x_2)$ from $\mathbb R^2$ to $\mathbb R^n$ for
  $n \ge 2$ initialized at $(x_0, 0) \in \mathbb R^n$ with $H_0 = I_n$ (`line 86`): `projPlane`,
  `embedPlane`, `extendFromPlane`, `blockDiag2`, `IsClassCTrajectory.lift_extendFromPlane`,
  `broydenIter_extendFromPlane_orbit`, `lbfgsIter_extendFromPlane`, `hsIter_extendFromPlane`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_09686

open Matrix
open scoped ContDiff NNReal

/-! ### 1. Planar Projection, Isometric Embedding, and Objective Extension -/

section PlaneExtension

private lemma sum_fin_eq_add_first_two {n : ℕ} (hn : 2 ≤ n) (φ : Fin n → ℝ)
    (hzero : ∀ i : Fin n, 2 ≤ i.1 → φ i = 0) :
    ∑ i : Fin n, φ i = φ ⟨0, by omega⟩ + φ ⟨1, by omega⟩ := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := by
    intro h
    have hv : (0 : ℕ) = 1 := congrArg Fin.val h
    omega
  have hsub : ∑ i : Fin n, φ i = ∑ i ∈ ({i₀, i₁} : Finset (Fin n)), φ i := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_).symm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    push Not at hi
    have hi0 : i.1 ≠ 0 := fun h ↦ hi.1 (Fin.ext h)
    have hi1 : i.1 ≠ 1 := fun h ↦ hi.2 (Fin.ext h)
    exact hzero i (by omega)
  rw [hsub, Finset.sum_pair hne]

private noncomputable def projPlaneLinear (n : ℕ) (hn : 2 ≤ n) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := mkVec2 (x ⟨0, by omega⟩) (x ⟨1, by omega⟩)
  map_add' x y := by ext i; fin_cases i <;> simp
  map_smul' c x := by ext i; fin_cases i <;> simp

private lemma norm_projPlaneLinear_le (n : ℕ) (hn : 2 ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    ‖projPlaneLinear n hn x‖ ≤ 1 * ‖x‖ := by
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  change ‖mkVec2 (x ⟨0, by omega⟩) (x ⟨1, by omega⟩)‖ ^ 2 ≤ ‖x‖ ^ 2
  rw [norm_sq_mkVec2, EuclideanSpace.real_norm_sq_eq]
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := by
    intro h
    have hv : (0 : ℕ) = 1 := congrArg Fin.val h
    omega
  have hpair : x i₀ ^ 2 + x i₁ ^ 2 = ∑ i ∈ ({i₀, i₁} : Finset (Fin n)), x i ^ 2 :=
    (Finset.sum_pair (f := fun i : Fin n ↦ x i ^ 2) hne).symm
  rw [hpair]
  exact Finset.sum_le_univ_sum_of_nonneg fun i ↦ sq_nonneg (x i)

/-- Orthogonal coordinate projection from `EuclideanSpace ℝ (Fin n)` (`n ≥ 2`) onto its first two
coordinates `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def projPlane (n : ℕ) (hn : 2 ≤ n) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (projPlaneLinear n hn).mkContinuous 1 (norm_projPlaneLinear_le n hn)

/-- Explicit formula `projPlane n hn x = mkVec2 (x ⟨0, _⟩) (x ⟨1, _⟩)`. -/
theorem projPlane_apply (n : ℕ) (hn : 2 ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    projPlane n hn x = mkVec2 (x ⟨0, by omega⟩) (x ⟨1, by omega⟩) := by
  unfold projPlane projPlaneLinear; rfl

@[simp]
theorem projPlane_zero_coord (n : ℕ) (hn : 2 ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    projPlane n hn x 0 = x ⟨0, by omega⟩ := by
  rw [projPlane_apply, mkVec2_zero]

@[simp]
theorem projPlane_one_coord (n : ℕ) (hn : 2 ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    projPlane n hn x 1 = x ⟨1, by omega⟩ := by
  rw [projPlane_apply, mkVec2_one]

/-- Norm contraction `‖projPlane n hn x‖ ≤ ‖x‖`. -/
theorem norm_projPlane_le (n : ℕ) (hn : 2 ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    ‖projPlane n hn x‖ ≤ ‖x‖ := by
  unfold projPlane
  simpa using norm_projPlaneLinear_le n hn x

/-- Isometric coordinate embedding of `EuclideanSpace ℝ (Fin 2)` into the first two coordinates of
`EuclideanSpace ℝ (Fin n)` (`n ≥ 2`), padding coordinates `i ≥ 2` with `0`. -/
noncomputable def embedPlane (n : ℕ) (hn : 2 ≤ n) :
    EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun u := (WithLp.equiv 2 (Fin n → ℝ)).symm
    fun i ↦ if i.1 = 0 then u 0 else if i.1 = 1 then u 1 else 0
  map_add' u v := by ext i; dsimp; split_ifs <;> simp
  map_smul' c u := by ext i; dsimp; split_ifs <;> simp
  norm_map' u := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    have hsum := sum_fin_eq_add_first_two hn
      (fun i : Fin n ↦ ((WithLp.equiv 2 (Fin n → ℝ)).symm
        (fun j : Fin n ↦ if j.1 = 0 then u 0 else if j.1 = 1 then u 1 else 0) i) ^ 2)
      fun i hi ↦ by
        have h0 : i.1 ≠ 0 := by omega
        have h1 : i.1 ≠ 1 := by omega
        change (if i.1 = 0 then u 0 else if i.1 = 1 then u 1 else 0) ^ 2 = 0
        simp only [h0, h1, ↓reduceIte, sq, mul_zero]
    refine hsum.trans ?_
    change (if (0 : ℕ) = 0 then u 0 else if (0 : ℕ) = 1 then u 1 else 0) ^ 2 +
      (if (1 : ℕ) = 0 then u 0 else if (1 : ℕ) = 1 then u 1 else 0) ^ 2 = u 0 ^ 2 + u 1 ^ 2
    simp

/-- Coordinatewise formula for `embedPlane`. -/
theorem embedPlane_apply (n : ℕ) (hn : 2 ≤ n) (u : EuclideanSpace ℝ (Fin 2)) (i : Fin n) :
    embedPlane n hn u i = if i.1 = 0 then u 0 else if i.1 = 1 then u 1 else 0 := by
  unfold embedPlane; rfl

/-- Left-inverse identity `projPlane n hn (embedPlane n hn u) = u`. -/
@[simp]
theorem projPlane_embedPlane (n : ℕ) (hn : 2 ≤ n) (u : EuclideanSpace ℝ (Fin 2)) :
    projPlane n hn (embedPlane n hn u) = u := by
  ext i; fin_cases i <;> simp [embedPlane_apply]

/-- Norm preservation of `embedPlane`. -/
theorem norm_embedPlane (n : ℕ) (hn : 2 ≤ n) (u : EuclideanSpace ℝ (Fin 2)) :
    ‖embedPlane n hn u‖ = ‖u‖ :=
  (embedPlane n hn).norm_map u

/-- Inner-product preservation of `embedPlane`. -/
theorem inner_embedPlane (n : ℕ) (hn : 2 ≤ n) (u v : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (embedPlane n hn u) (embedPlane n hn v) = inner ℝ u v :=
  (embedPlane n hn).inner_map_map u v

/-- Adjoint identity `inner ℝ (embedPlane n hn u) x = inner ℝ u (projPlane n hn x)`. -/
theorem inner_embedPlane_left (n : ℕ) (hn : 2 ≤ n) (u : EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (embedPlane n hn u) x = inner ℝ u (projPlane n hn x) := by
  rw [PiLp.inner_apply, inner_vec2, projPlane_zero_coord, projPlane_one_coord]
  have hsum := sum_fin_eq_add_first_two hn (fun i ↦ x i * embedPlane n hn u i) fun i hi ↦ by
    have h0 : i.1 ≠ 0 := by omega
    have h1 : i.1 ≠ 1 := by omega
    simp [embedPlane_apply, h0, h1]
  simp only [RCLike.inner_apply, conj_trivial]
  rw [hsum]
  simp [embedPlane_apply, mul_comm]

/-- Trivial extension `x ↦ f (projPlane n hn x)` of a planar objective `f : ℝ² → ℝ` to `ℝⁿ`
(`n ≥ 2`). -/
noncomputable def extendFromPlane (n : ℕ) (hn : 2 ≤ n) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  f (projPlane n hn x)

/-- Definitional unfolding of `extendFromPlane`. -/
theorem extendFromPlane_def (n : ℕ) (hn : 2 ≤ n) (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    extendFromPlane n hn f = fun x ↦ f (projPlane n hn x) := by
  funext x; rw [extendFromPlane]

@[simp]
theorem extendFromPlane_apply (n : ℕ) (hn : 2 ≤ n) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    extendFromPlane n hn f x = f (projPlane n hn x) := by
  rw [extendFromPlane]

/-- Smoothness preservation: `ContDiff ℝ m f` implies `ContDiff ℝ m (extendFromPlane n hn f)`. -/
theorem contDiff_extendFromPlane {n : ℕ} (hn : 2 ≤ n) {m : ℕ∞}
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContDiff ℝ m f) :
    ContDiff ℝ m (extendFromPlane n hn f) := by
  rw [extendFromPlane_def]
  exact hf.comp (projPlane n hn).contDiff

/-- Differentiability preservation of `extendFromPlane`. -/
theorem differentiable_extendFromPlane {n : ℕ} (hn : 2 ≤ n) {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : Differentiable ℝ f) : Differentiable ℝ (extendFromPlane n hn f) :=
  fun x ↦ (hf (projPlane n hn x)).comp x (projPlane n hn).differentiableAt

/-- Lower-boundedness preservation for `extendFromPlane`. -/
theorem bddBelow_range_extendFromPlane {n : ℕ} (hn : 2 ≤ n) {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hb : BddBelow (Set.range f)) : BddBelow (Set.range (extendFromPlane n hn f)) := by
  rw [extendFromPlane_def]
  exact hb.mono (Set.range_comp_subset_range (projPlane n hn) f)

/-- Gradient formula `∇(extendFromPlane n hn f)(x) = embedPlane n hn (∇f(projPlane n hn x))`. -/
theorem gradient_extendFromPlane {n : ℕ} (hn : 2 ≤ n) {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f (projPlane n hn x)) :
    gradient (extendFromPlane n hn f) x = embedPlane n hn (gradient f (projPlane n hn x)) := by
  have hcomp : HasFDerivAt (extendFromPlane n hn f)
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
        (gradient f (projPlane n hn x))).comp (projPlane n hn)) x := by
    rw [extendFromPlane_def]
    exact HasFDerivAt.comp x hf.hasGradientAt.hasFDerivAt (projPlane n hn).hasFDerivAt
  have hdual : ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
      (gradient f (projPlane n hn x))).comp (projPlane n hn)) =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
        (embedPlane n hn (gradient f (projPlane n hn x))) := by
    ext v
    simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply]
    exact (inner_embedPlane_left n hn _ v).symm
  rw [hdual] at hcomp
  exact (hasGradientAt_iff_hasFDerivAt.mpr hcomp).gradient

/-- Lipschitz-gradient preservation with identical Lipschitz constant `L` under
`extendFromPlane`. -/
theorem lipschitzWith_gradient_extendFromPlane {n : ℕ} (hn : 2 ≤ n) {L : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : Differentiable ℝ f)
    (hL : LipschitzWith L (gradient f)) :
    LipschitzWith L (gradient (extendFromPlane n hn f)) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [gradient_extendFromPlane hn (hf _), gradient_extendFromPlane hn (hf _),
    (embedPlane n hn).isometry.dist_eq]
  refine (hL.dist_le_mul (projPlane n hn x) (projPlane n hn y)).trans ?_
  gcongr
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  exact norm_projPlane_le n hn (x - y)

/-! ### 2. Line-Search Equivalences and Class $\mathcal C$ Lifting -/

/-- Ray restriction identity along embedded planar rays. -/
theorem extendFromPlane_ray {n : ℕ} (hn : 2 ≤ n) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x₂ d₂ : EuclideanSpace ℝ (Fin 2)) :
    (fun t : ℝ ↦ extendFromPlane n hn f (embedPlane n hn x₂ + t • embedPlane n hn d₂)) =
      fun t : ℝ ↦ f (x₂ + t • d₂) := by
  funext t
  simp [← map_smul, ← map_add]

/-- Preservation of `IsFirstLocalMin` along embedded planar rays. -/
theorem isFirstLocalMin_extendFromPlane_iff {n : ℕ} (hn : 2 ≤ n)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x₂ d₂ : EuclideanSpace ℝ (Fin 2)) (t₀ : ℝ) :
    IsFirstLocalMin
        (fun t ↦ extendFromPlane n hn f (embedPlane n hn x₂ + t • embedPlane n hn d₂)) t₀ ↔
      IsFirstLocalMin (fun t ↦ f (x₂ + t • d₂)) t₀ := by
  rw [extendFromPlane_ray]

/-- Agreement of `firstLocalMinStep` on embedded planar vectors. -/
@[simp]
theorem firstLocalMinStep_extendFromPlane {n : ℕ} (hn : 2 ≤ n)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x₂ d₂ : EuclideanSpace ℝ (Fin 2)) :
    firstLocalMinStep (extendFromPlane n hn f) (embedPlane n hn x₂) (embedPlane n hn d₂) =
      firstLocalMinStep f x₂ d₂ := by
  by_cases hex : ∃ t : ℝ, IsFirstLocalMin (fun τ ↦ f (x₂ + τ • d₂)) t
  · rcases hex with ⟨t₀, ht₀⟩
    rw [firstLocalMinStep_eq_of_isFirstLocalMin
          ((isFirstLocalMin_extendFromPlane_iff hn f x₂ d₂ t₀).mpr ht₀),
        firstLocalMinStep_eq_of_isFirstLocalMin ht₀]
  · have hex' : ¬ ∃ t : ℝ, IsFirstLocalMin
        (fun τ ↦ extendFromPlane n hn f (embedPlane n hn x₂ + τ • embedPlane n hn d₂)) t := by
      rwa [extendFromPlane_ray]
    rw [firstLocalMinStep_def, firstLocalMinStep_def]
    dsimp only
    simp only [hex, hex', ↓reduceDIte]

/-- Equivalence of `SatisfiesArmijoStep` under `extendFromPlane` on embedded vectors. -/
theorem satisfiesArmijoStep_extendFromPlane_iff {n : ℕ} (hn : 2 ≤ n)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {c₁ : ℝ} {x₂ s₂ : EuclideanSpace ℝ (Fin 2)}
    (hf : DifferentiableAt ℝ f x₂) :
    SatisfiesArmijoStep (extendFromPlane n hn f) c₁ (embedPlane n hn x₂) (embedPlane n hn s₂) ↔
      SatisfiesArmijoStep f c₁ x₂ s₂ := by
  rw [satisfiesArmijoStep_iff, satisfiesArmijoStep_iff, ← map_add,
    gradient_extendFromPlane hn (by simpa using hf)]
  simp

/-- Equivalence of `SatisfiesStrongWolfeStep` under `extendFromPlane` on embedded vectors. -/
theorem satisfiesStrongWolfeStep_extendFromPlane_iff {n : ℕ} (hn : 2 ≤ n)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {c₁ c₂ : ℝ} {x₂ s₂ : EuclideanSpace ℝ (Fin 2)}
    (hf₀ : DifferentiableAt ℝ f x₂) (hfs : DifferentiableAt ℝ f (x₂ + s₂)) :
    SatisfiesStrongWolfeStep (extendFromPlane n hn f) c₁ c₂
        (embedPlane n hn x₂) (embedPlane n hn s₂) ↔
      SatisfiesStrongWolfeStep f c₁ c₂ x₂ s₂ := by
  rw [satisfiesStrongWolfeStep_iff, satisfiesStrongWolfeStep_iff, ← map_add,
    gradient_extendFromPlane hn (by simpa using hf₀),
    gradient_extendFromPlane hn (by simpa using hfs)]
  simp

/-- Equivalence of `SatisfiesWeakWolfeStep` under `extendFromPlane` on embedded vectors. -/
theorem satisfiesWeakWolfeStep_extendFromPlane_iff {n : ℕ} (hn : 2 ≤ n)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {c₁ c₂ : ℝ} {x₂ s₂ : EuclideanSpace ℝ (Fin 2)}
    (hf₀ : DifferentiableAt ℝ f x₂) (hfs : DifferentiableAt ℝ f (x₂ + s₂)) :
    SatisfiesWeakWolfeStep (extendFromPlane n hn f) c₁ c₂
        (embedPlane n hn x₂) (embedPlane n hn s₂) ↔
      SatisfiesWeakWolfeStep f c₁ c₂ x₂ s₂ := by
  rw [satisfiesWeakWolfeStep_iff, satisfiesWeakWolfeStep_iff, ← map_add,
    gradient_extendFromPlane hn (by simpa using hf₀),
    gradient_extendFromPlane hn (by simpa using hfs)]
  simp

/-- Equivalence of `SatisfiesGoldsteinStep` under `extendFromPlane` on embedded vectors. -/
theorem satisfiesGoldsteinStep_extendFromPlane_iff {n : ℕ} (hn : 2 ≤ n)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {c₁ c₂ : ℝ} {x₂ s₂ : EuclideanSpace ℝ (Fin 2)}
    (hf : DifferentiableAt ℝ f x₂) :
    SatisfiesGoldsteinStep (extendFromPlane n hn f) c₁ c₂
        (embedPlane n hn x₂) (embedPlane n hn s₂) ↔
      SatisfiesGoldsteinStep f c₁ c₂ x₂ s₂ := by
  rw [satisfiesGoldsteinStep_iff, satisfiesGoldsteinStep_iff, ← map_add,
    gradient_extendFromPlane hn (by simpa using hf)]
  simp

/-- Lifting an `IsClassCTrajectory` from `ℝ²` to `ℝⁿ` (`n ≥ 2`) along `embedPlane`. -/
theorem IsClassCTrajectory.lift_extendFromPlane {n : ℕ} (hn : 2 ≤ n)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {x₀ : EuclideanSpace ℝ (Fin 2)}
    {x d : ℕ → EuclideanSpace ℝ (Fin 2)} {α : ℕ → ℝ}
    (hf : Differentiable ℝ f) (hC : IsClassCTrajectory f x₀ x d α) :
    IsClassCTrajectory (extendFromPlane n hn f) (embedPlane n hn x₀)
      (fun k ↦ embedPlane n hn (x k)) (fun k ↦ embedPlane n hn (d k)) α := by
  rw [isClassCTrajectory_iff]
  refine ⟨congrArg (embedPlane n hn) hC.x_zero, ?_, ?_, ?_, ?_⟩
  · obtain ⟨c, hc, hd0⟩ := hC.d_zero
    refine ⟨c, hc, ?_⟩
    rw [gradient_extendFromPlane hn (by simpa using hf x₀), projPlane_embedPlane, hd0, map_smul,
      map_neg]
  · intro k
    exact (isFirstLocalMin_extendFromPlane_iff hn f (x k) (d k) (α k)).mpr (hC.firstLocalMin k)
  · intro k
    rw [hC.x_succ k, map_add, map_smul]
  · intro k horth
    rw [gradient_extendFromPlane hn (by simpa using hf (x (k + 1))),
      projPlane_embedPlane, inner_embedPlane] at horth
    have hstep := hC.classC horth
    rw [gradient_extendFromPlane hn (by simpa using hf (x (k + 1))),
      gradient_extendFromPlane hn (by simpa using hf (x k)),
      projPlane_embedPlane, projPlane_embedPlane, ← map_sub, isClassCDirection_iff,
      inner_embedPlane, inner_embedPlane]
    exact (isClassCDirection_iff _ _ _).mp hstep

/-! ### 3. Block-Diagonal Matrix Extension and Concrete `ℝⁿ` Trajectories -/

/-- Block-diagonal embedding of a `2 × 2` matrix `M` into `Matrix (Fin n) (Fin n) ℝ` (`n ≥ 2`),
acting as `M` on the first two coordinates and as the identity on the remaining `n - 2`
coordinates. -/
def blockDiag2 (n : ℕ) (_hn : 2 ≤ n) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if i.1 = 0 ∧ j.1 = 0 then M 0 0
    else if i.1 = 0 ∧ j.1 = 1 then M 0 1
    else if i.1 = 1 ∧ j.1 = 0 then M 1 0
    else if i.1 = 1 ∧ j.1 = 1 then M 1 1
    else if i = j then 1
    else 0

/-- Coordinatewise unfolding of `blockDiag2`. -/
theorem blockDiag2_apply (n : ℕ) (hn : 2 ≤ n) (M : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin n) :
    blockDiag2 n hn M i j =
      if i.1 = 0 ∧ j.1 = 0 then M 0 0
      else if i.1 = 0 ∧ j.1 = 1 then M 0 1
      else if i.1 = 1 ∧ j.1 = 0 then M 1 0
      else if i.1 = 1 ∧ j.1 = 1 then M 1 1
      else if i = j then 1
      else 0 := by
  unfold blockDiag2; rfl

/-- Identity preservation `blockDiag2 n hn 1 = 1`. -/
@[simp]
theorem blockDiag2_one (n : ℕ) (hn : 2 ≤ n) :
    blockDiag2 n hn (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
  ext i j
  rw [blockDiag2_apply, Matrix.one_apply]
  split_ifs with h00 h01 h10 h11 hij <;> simp_all [Fin.ext_iff, Matrix.one_apply]

/-- Multiplicativity `blockDiag2 n hn (M₁ * M₂) = blockDiag2 n hn M₁ * blockDiag2 n hn M₂`. -/
theorem blockDiag2_mul (n : ℕ) (hn : 2 ≤ n) (M₁ M₂ : Matrix (Fin 2) (Fin 2) ℝ) :
    blockDiag2 n hn (M₁ * M₂) = blockDiag2 n hn M₁ * blockDiag2 n hn M₂ := by
  ext i j
  rw [Matrix.mul_apply]
  rcases lt_or_ge i.1 2 with hi | hi
  · have hsum := sum_fin_eq_add_first_two hn
      (fun k ↦ blockDiag2 n hn M₁ i k * blockDiag2 n hn M₂ k j) fun k hk ↦ by
        have hik : i ≠ k := fun h ↦ by subst h; omega
        have h0 : ¬ (i.1 = 0 ∧ k.1 = 0) := by omega
        have h1 : ¬ (i.1 = 0 ∧ k.1 = 1) := by omega
        have h2 : ¬ (i.1 = 1 ∧ k.1 = 0) := by omega
        have h3 : ¬ (i.1 = 1 ∧ k.1 = 1) := by omega
        simp [blockDiag2_apply, h0, h1, h2, h3, hik]
    rw [hsum]
    rcases lt_or_ge j.1 2 with hj | hj
    · have hi01 : i.1 = 0 ∨ i.1 = 1 := by omega
      have hj01 : j.1 = 0 ∨ j.1 = 1 := by omega
      rcases hi01 with hi0 | hi1 <;> rcases hj01 with hj0 | hj1 <;>
        simp_all [blockDiag2_apply, Matrix.mul_apply, Fin.sum_univ_two]
    · have hj0 : j.1 ≠ 0 := by omega
      have hj1 : j.1 ≠ 1 := by omega
      have h0j : (⟨0, by omega⟩ : Fin n) ≠ j := fun h ↦ hj0 (congrArg Fin.val h).symm
      have h1j : (⟨1, by omega⟩ : Fin n) ≠ j := fun h ↦ hj1 (congrArg Fin.val h).symm
      have hij : i ≠ j := fun h ↦ by subst h; omega
      simp [blockDiag2_apply, hj0, hj1, h0j, h1j, hij]
  · have hsingle : ∑ k : Fin n, blockDiag2 n hn M₁ i k * blockDiag2 n hn M₂ k j =
        blockDiag2 n hn M₁ i i * blockDiag2 n hn M₂ i j := by
      refine Finset.sum_eq_single i (fun k _ hki ↦ ?_)
        (fun hi_abs ↦ absurd (Finset.mem_univ i) hi_abs)
      have hi0 : i.1 ≠ 0 := by omega
      have hi1 : i.1 ≠ 1 := by omega
      simp [blockDiag2_apply, hi0, hi1, hki.symm]
    rw [hsingle]
    have hi0 : i.1 ≠ 0 := by omega
    have hi1 : i.1 ≠ 1 := by omega
    simp [blockDiag2_apply, hi0, hi1]

/-- Inverse commutation `(blockDiag2 n hn M)⁻¹ = blockDiag2 n hn M⁻¹` for nonsingular `M`. -/
theorem blockDiag2_inv {n : ℕ} (hn : 2 ≤ n) {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : IsUnit M.det) :
    (blockDiag2 n hn M)⁻¹ = blockDiag2 n hn M⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [← blockDiag2_mul, Matrix.mul_nonsing_inv _ hM, blockDiag2_one]

/-- Action of `blockDiag2 n hn M` on an embedded planar vector `embedPlane n hn u`. -/
theorem matApply_blockDiag2_embedPlane (n : ℕ) (hn : 2 ≤ n) (M : Matrix (Fin 2) (Fin 2) ℝ)
    (u : EuclideanSpace ℝ (Fin 2)) :
    matApply (blockDiag2 n hn M) (embedPlane n hn u) = embedPlane n hn (matApply M u) := by
  ext i
  rw [matApply_apply, Matrix.mulVec, dotProduct]
  have hsum := sum_fin_eq_add_first_two hn
    (fun k ↦ blockDiag2 n hn M i k * embedPlane n hn u k) fun k hk ↦ by
      have hk0 : k.1 ≠ 0 := by omega
      have hk1 : k.1 ≠ 1 := by omega
      simp [embedPlane_apply, hk0, hk1]
  rw [hsum]
  rcases lt_or_ge i.1 2 with hi | hi
  · have hi01 : i.1 = 0 ∨ i.1 = 1 := by omega
    rcases hi01 with hi0 | hi1 <;>
      simp_all [blockDiag2_apply, embedPlane_apply, matApply_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two]
  · have hi0 : i.1 ≠ 0 := by omega
    have hi1 : i.1 ≠ 1 := by omega
    have hi0' : i ≠ ⟨0, by omega⟩ := fun h ↦ hi0 (congrArg Fin.val h)
    have hi1' : i ≠ ⟨1, by omega⟩ := fun h ↦ hi1 (congrArg Fin.val h)
    simp [blockDiag2_apply, embedPlane_apply, hi0, hi1, hi0', hi1']

private lemma ofLp_embedPlane_dotProduct (n : ℕ) (hn : 2 ≤ n)
    (u v : EuclideanSpace ℝ (Fin 2)) :
    (embedPlane n hn u).ofLp ⬝ᵥ (embedPlane n hn v).ofLp = u.ofLp ⬝ᵥ v.ofLp := by
  have h := inner_embedPlane n hn u v
  rwa [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, star_trivial, dotProduct_comm, dotProduct_comm v.ofLp u.ofLp] at h

private lemma ofLp_embedPlane_vecMul_blockDiag2 (n : ℕ) (hn : 2 ≤ n)
    (M : Matrix (Fin 2) (Fin 2) ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    (embedPlane n hn u).ofLp ᵥ* blockDiag2 n hn M =
      (embedPlane n hn (matApply Mᵀ u)).ofLp := by
  ext j
  rw [Matrix.vecMul, dotProduct]
  have hsum := sum_fin_eq_add_first_two hn
    (fun k ↦ embedPlane n hn u k * blockDiag2 n hn M k j) fun k hk ↦ by
      have hk0 : k.1 ≠ 0 := by omega
      have hk1 : k.1 ≠ 1 := by omega
      simp [embedPlane_apply, hk0, hk1]
  rw [hsum]
  rcases lt_or_ge j.1 2 with hj | hj
  · have hj01 : j.1 = 0 ∨ j.1 = 1 := by omega
    rcases hj01 with hj0 | hj1 <;>
      simp_all [blockDiag2_apply, embedPlane_apply, matApply_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, mul_comm]
  · have hj0 : j.1 ≠ 0 := by omega
    have hj1 : j.1 ≠ 1 := by omega
    have h0j : (⟨0, by omega⟩ : Fin n) ≠ j := fun h ↦ hj0 (congrArg Fin.val h).symm
    have h1j : (⟨1, by omega⟩ : Fin n) ≠ j := fun h ↦ hj1 (congrArg Fin.val h).symm
    simp [blockDiag2_apply, embedPlane_apply, hj0, hj1, h0j, h1j]

private def padMat2 (n : ℕ) (_hn : 2 ≤ n) (E : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if i.1 = 0 ∧ j.1 = 0 then E 0 0
    else if i.1 = 0 ∧ j.1 = 1 then E 0 1
    else if i.1 = 1 ∧ j.1 = 0 then E 1 0
    else if i.1 = 1 ∧ j.1 = 1 then E 1 1
    else 0

private lemma blockDiag2_add_padMat2 (n : ℕ) (hn : 2 ≤ n) (M E : Matrix (Fin 2) (Fin 2) ℝ) :
    blockDiag2 n hn (M + E) = blockDiag2 n hn M + padMat2 n hn E := by
  ext i j
  simp only [blockDiag2_apply, padMat2, Matrix.of_apply, Matrix.add_apply]
  split_ifs <;> ring

private lemma blockDiag2_sub_padMat2 (n : ℕ) (hn : 2 ≤ n) (M E : Matrix (Fin 2) (Fin 2) ℝ) :
    blockDiag2 n hn (M - E) = blockDiag2 n hn M - padMat2 n hn E := by
  ext i j
  simp only [blockDiag2_apply, padMat2, Matrix.of_apply, Matrix.sub_apply]
  split_ifs <;> ring

private lemma padMat2_smul (n : ℕ) (hn : 2 ≤ n) (c : ℝ) (E : Matrix (Fin 2) (Fin 2) ℝ) :
    padMat2 n hn (c • E) = c • padMat2 n hn E := by
  ext i j
  simp only [padMat2, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> ring

private lemma vecMulVec_embedPlane (n : ℕ) (hn : 2 ≤ n) (u v : EuclideanSpace ℝ (Fin 2)) :
    Matrix.vecMulVec (embedPlane n hn u).ofLp (embedPlane n hn v).ofLp =
      padMat2 n hn (Matrix.vecMulVec u.ofLp v.ofLp) := by
  ext i j
  have hu : (embedPlane n hn u).ofLp i =
      if i.1 = 0 then u.ofLp 0 else if i.1 = 1 then u.ofLp 1 else 0 :=
    embedPlane_apply n hn u i
  have hv : (embedPlane n hn v).ofLp j =
      if j.1 = 0 then v.ofLp 0 else if j.1 = 1 then v.ofLp 1 else 0 :=
    embedPlane_apply n hn v j
  simp only [Matrix.vecMulVec_apply, padMat2, Matrix.of_apply, hu, hv]
  rcases eq_or_ne i.1 0 with hi0 | hi0 <;>
    rcases eq_or_ne i.1 1 with hi1 | hi1 <;>
    rcases eq_or_ne j.1 0 with hj0 | hj0 <;>
    rcases eq_or_ne j.1 1 with hj1 | hj1 <;>
    simp_all

/-- Commutation of `blockDiag2` with `Optimization.bfgsUpdate` along embedded planar pairs. -/
theorem blockDiag2_bfgsUpdate (n : ℕ) (hn : 2 ≤ n) (M : Matrix (Fin 2) (Fin 2) ℝ)
    (s y : EuclideanSpace ℝ (Fin 2)) :
    Optimization.bfgsUpdate (blockDiag2 n hn M)
        (embedPlane n hn s).ofLp (embedPlane n hn y).ofLp =
      blockDiag2 n hn (Optimization.bfgsUpdate M s.ofLp y.ofLp) := by
  have hmul : blockDiag2 n hn M *ᵥ (embedPlane n hn s).ofLp =
      (embedPlane n hn (matApply M s)).ofLp := by
    rw [← ofLp_matApply, matApply_blockDiag2_embedPlane]
  have hds : (embedPlane n hn s).ofLp ⬝ᵥ (blockDiag2 n hn M *ᵥ (embedPlane n hn s).ofLp) =
      s.ofLp ⬝ᵥ (M *ᵥ s.ofLp) := by
    rw [hmul, ofLp_embedPlane_dotProduct, ofLp_matApply]
  have hys : (embedPlane n hn y).ofLp ⬝ᵥ (embedPlane n hn s).ofLp = y.ofLp ⬝ᵥ s.ofLp :=
    ofLp_embedPlane_dotProduct n hn y s
  rw [Optimization.bfgsUpdate_def, Optimization.bfgsUpdate_def, hds, hmul, hys,
    vecMulVec_embedPlane, vecMulVec_embedPlane, ofLp_matApply, ← padMat2_smul, ← padMat2_smul,
    ← blockDiag2_sub_padMat2, ← blockDiag2_add_padMat2]

/-- Commutation of `blockDiag2` with `broydenPositiveUpdate` along embedded planar pairs. -/
theorem blockDiag2_broydenPositiveUpdate (n : ℕ) (hn : 2 ≤ n) (M : Matrix (Fin 2) (Fin 2) ℝ)
    (θ : ℝ) (s y : EuclideanSpace ℝ (Fin 2)) :
    broydenPositiveUpdate (blockDiag2 n hn M) θ
        (embedPlane n hn s).ofLp (embedPlane n hn y).ofLp =
      blockDiag2 n hn (broydenPositiveUpdate M θ s.ofLp y.ofLp) := by
  have hmul : blockDiag2 n hn M *ᵥ (embedPlane n hn s).ofLp =
      (embedPlane n hn (matApply M s)).ofLp := by
    rw [← ofLp_matApply, matApply_blockDiag2_embedPlane]
  have hds : (embedPlane n hn s).ofLp ⬝ᵥ (blockDiag2 n hn M *ᵥ (embedPlane n hn s).ofLp) =
      s.ofLp ⬝ᵥ (M *ᵥ s.ofLp) := by
    rw [hmul, ofLp_embedPlane_dotProduct, ofLp_matApply]
  have hys : (embedPlane n hn y).ofLp ⬝ᵥ (embedPlane n hn s).ofLp = y.ofLp ⬝ᵥ s.ofLp :=
    ofLp_embedPlane_dotProduct n hn y s
  let w : EuclideanSpace ℝ (Fin 2) :=
    (1 / (y.ofLp ⬝ᵥ s.ofLp)) • y - (1 / (s.ofLp ⬝ᵥ (M *ᵥ s.ofLp))) • matApply M s
  have hw_emb : (1 / (y.ofLp ⬝ᵥ s.ofLp)) • (embedPlane n hn y).ofLp -
      (1 / (s.ofLp ⬝ᵥ (M *ᵥ s.ofLp))) • (embedPlane n hn (matApply M s)).ofLp =
      (embedPlane n hn w).ofLp := by
    dsimp [w]; rw [map_sub, map_smul, map_smul]; rfl
  have hw_ofLp : w.ofLp =
      (1 / (y.ofLp ⬝ᵥ s.ofLp)) • y.ofLp -
        (1 / (s.ofLp ⬝ᵥ (M *ᵥ s.ofLp))) • (M *ᵥ s.ofLp) := by
    dsimp [w]; simp [ofLp_matApply]
  rw [broydenPositiveUpdate_def, broydenPositiveUpdate_def, blockDiag2_bfgsUpdate, hds, hmul, hys,
    hw_emb, vecMulVec_embedPlane, hw_ofLp, ← padMat2_smul, ← blockDiag2_add_padMat2]

/-- Commutation of `blockDiag2` with `Optimization.bfgsInvUpdate` along embedded planar pairs. -/
theorem blockDiag2_bfgsInvUpdate (n : ℕ) (hn : 2 ≤ n) (M : Matrix (Fin 2) (Fin 2) ℝ)
    (s y : EuclideanSpace ℝ (Fin 2)) :
    Optimization.bfgsInvUpdate (blockDiag2 n hn M)
        (embedPlane n hn s).ofLp (embedPlane n hn y).ofLp =
      blockDiag2 n hn (Optimization.bfgsInvUpdate M s.ofLp y.ofLp) := by
  have hmul : blockDiag2 n hn M *ᵥ (embedPlane n hn y).ofLp =
      (embedPlane n hn (matApply M y)).ofLp := by
    rw [← ofLp_matApply, matApply_blockDiag2_embedPlane]
  have hvmul := ofLp_embedPlane_vecMul_blockDiag2 n hn M y
  have hydy : (embedPlane n hn y).ofLp ⬝ᵥ (blockDiag2 n hn M *ᵥ (embedPlane n hn y).ofLp) =
      y.ofLp ⬝ᵥ (M *ᵥ y.ofLp) := by
    rw [hmul, ofLp_embedPlane_dotProduct, ofLp_matApply]
  have hys : (embedPlane n hn y).ofLp ⬝ᵥ (embedPlane n hn s).ofLp = y.ofLp ⬝ᵥ s.ofLp :=
    ofLp_embedPlane_dotProduct n hn y s
  rw [Optimization.bfgsInvUpdate_eq_add_rankTwo, Optimization.bfgsInvUpdate_eq_add_rankTwo,
    hydy, hmul, hvmul, hys, vecMulVec_embedPlane, vecMulVec_embedPlane, vecMulVec_embedPlane,
    ofLp_matApply, ofLp_matApply, Matrix.mulVec_transpose, ← padMat2_smul, ← padMat2_smul,
    ← padMat2_smul, ← blockDiag2_sub_padMat2, ← blockDiag2_sub_padMat2, ← blockDiag2_add_padMat2]

/-- Orbital trajectory of the Broyden positive family (`0 ≤ θ`, including BFGS and DFP) in `ℝⁿ`
(`n ≥ 2`) initialized at `(embedPlane n hn (orbitPt 0), 1)`. -/
theorem broydenIter_extendFromPlane_orbit {n : ℕ} (hn : 2 ≤ n)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {θ : ℝ} (hf : Differentiable ℝ f) (hθ : 0 ≤ θ)
    (hgrad : ∀ k, gradient f (orbitPt k) = orbitGrad k)
    (hmin : ∀ k, IsFirstLocalMin (fun τ ↦ f (orbitPt k + τ • stepDir k)) 1) :
    (∀ k,
      broydenIter (extendFromPlane n hn f) θ (embedPlane n hn (orbitPt 0)) 1 k =
        embedPlane n hn (orbitPt k) ∧
      broydenDir (extendFromPlane n hn f) θ (embedPlane n hn (orbitPt 0)) 1 k =
        embedPlane n hn (broydenDir f θ (orbitPt 0) 1 k) ∧
      broydenStepSize (extendFromPlane n hn f) θ (embedPlane n hn (orbitPt 0)) 1 k =
        broydenStepSize f θ (orbitPt 0) 1 k) ∧
      IsClassCTrajectory (extendFromPlane n hn f) (embedPlane n hn (orbitPt 0))
        (broydenIter (extendFromPlane n hn f) θ (embedPlane n hn (orbitPt 0)) 1)
        (broydenDir (extendFromPlane n hn f) θ (embedPlane n hn (orbitPt 0)) 1)
        (broydenStepSize (extendFromPlane n hn f) θ (embedPlane n hn (orbitPt 0)) 1) := by
  have horb := broyden_one_orbit_trajectory hθ hgrad hmin
  have hstate : ∀ k,
      broydenIter (extendFromPlane n hn f) θ (embedPlane n hn (orbitPt 0)) 1 k =
        embedPlane n hn (broydenIter f θ (orbitPt 0) 1 k) ∧
      broydenMat (extendFromPlane n hn f) θ (embedPlane n hn (orbitPt 0)) 1 k =
        blockDiag2 n hn (broydenMat f θ (orbitPt 0) 1 k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rcases ih with ⟨hxk, hBk⟩
      have hpd : (broydenMat f θ (orbitPt 0) 1 k).PosDef := (horb.1 k).2
      have hunit : IsUnit (broydenMat f θ (orbitPt 0) 1 k).det :=
        isUnit_iff_ne_zero.mpr hpd.det_pos.ne'
      have hdk : broydenDir (extendFromPlane n hn f) θ (embedPlane n hn (orbitPt 0)) 1 k =
          embedPlane n hn (broydenDir f θ (orbitPt 0) 1 k) := by
        rw [broydenDir_def, broydenDir_def, hBk, hxk, blockDiag2_inv hn hunit,
          gradient_extendFromPlane hn (by simpa using hf _), projPlane_embedPlane,
          matApply_blockDiag2_embedPlane, map_neg]
      have hαk : broydenStepSize (extendFromPlane n hn f) θ (embedPlane n hn (orbitPt 0)) 1 k =
          broydenStepSize f θ (orbitPt 0) 1 k := by
        rw [broydenStepSize_def, broydenStepSize_def, hxk, hdk, firstLocalMinStep_extendFromPlane]
      have hx_succ : broydenIter (extendFromPlane n hn f) θ (embedPlane n hn (orbitPt 0)) 1
            (k + 1) = embedPlane n hn (broydenIter f θ (orbitPt 0) 1 (k + 1)) := by
        rw [broydenIter_succ, broydenIter_succ, hxk, hdk, hαk, map_add, map_smul]
      refine ⟨hx_succ, ?_⟩
      rw [broydenMat_succ, broydenMat_succ, hBk, hx_succ, hxk, ← map_sub,
        gradient_extendFromPlane hn (by simpa using hf _),
        gradient_extendFromPlane hn (by simpa using hf _),
        projPlane_embedPlane, projPlane_embedPlane, ← map_sub, blockDiag2_broydenPositiveUpdate]
  have hstep : ∀ k,
      broydenIter (extendFromPlane n hn f) θ (embedPlane n hn (orbitPt 0)) 1 k =
        embedPlane n hn (orbitPt k) ∧
      broydenDir (extendFromPlane n hn f) θ (embedPlane n hn (orbitPt 0)) 1 k =
        embedPlane n hn (broydenDir f θ (orbitPt 0) 1 k) ∧
      broydenStepSize (extendFromPlane n hn f) θ (embedPlane n hn (orbitPt 0)) 1 k =
        broydenStepSize f θ (orbitPt 0) 1 k := by
    intro k
    obtain ⟨hxk, hBk⟩ := hstate k
    have hpd : (broydenMat f θ (orbitPt 0) 1 k).PosDef := (horb.1 k).2
    have hunit : IsUnit (broydenMat f θ (orbitPt 0) 1 k).det :=
      isUnit_iff_ne_zero.mpr hpd.det_pos.ne'
    have hdk : broydenDir (extendFromPlane n hn f) θ (embedPlane n hn (orbitPt 0)) 1 k =
        embedPlane n hn (broydenDir f θ (orbitPt 0) 1 k) := by
      rw [broydenDir_def, broydenDir_def, hBk, hxk, blockDiag2_inv hn hunit,
        gradient_extendFromPlane hn (by simpa using hf _), projPlane_embedPlane,
        matApply_blockDiag2_embedPlane, map_neg]
    have hαk : broydenStepSize (extendFromPlane n hn f) θ (embedPlane n hn (orbitPt 0)) 1 k =
        broydenStepSize f θ (orbitPt 0) 1 k := by
      rw [broydenStepSize_def, broydenStepSize_def, hxk, hdk, firstLocalMinStep_extendFromPlane]
    exact ⟨by rw [hxk, (horb.1 k).1], hdk, hαk⟩
  refine ⟨hstep, ?_⟩
  have hC := horb.2.lift_extendFromPlane hn hf
  have hx_eq : broydenIter (extendFromPlane n hn f) θ (embedPlane n hn (orbitPt 0)) 1 =
      fun k ↦ embedPlane n hn (broydenIter f θ (orbitPt 0) 1 k) := funext fun k ↦ (hstate k).1
  have hd_eq : broydenDir (extendFromPlane n hn f) θ (embedPlane n hn (orbitPt 0)) 1 =
      fun k ↦ embedPlane n hn (broydenDir f θ (orbitPt 0) 1 k) := funext fun k ↦ (hstep k).2.1
  have hα_eq : broydenStepSize (extendFromPlane n hn f) θ (embedPlane n hn (orbitPt 0)) 1 =
      broydenStepSize f θ (orbitPt 0) 1 := funext fun k ↦ (hstep k).2.2
  rwa [← hx_eq, ← hd_eq, ← hα_eq] at hC

private lemma blockDiag2_lbfgsInvOp (n : ℕ) (hn : 2 ≤ n) (H₀ : Matrix (Fin 2) (Fin 2) ℝ)
    (pairs : List (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) :
    lbfgsInvOp (blockDiag2 n hn H₀)
        (pairs.map fun p ↦ ((embedPlane n hn p.1).ofLp, (embedPlane n hn p.2).ofLp)) =
      blockDiag2 n hn (lbfgsInvOp H₀ (pairs.map fun p ↦ (p.1.ofLp, p.2.ofLp))) := by
  induction pairs generalizing H₀ with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, lbfgsInvOp_cons, blockDiag2_bfgsInvUpdate, ih]

/-- Exact invariance of L-BFGS iterates, directions, and step sizes under `extendFromPlane` for any
differentiable planar objective `f` and any memory `m`. -/
theorem lbfgsIter_extendFromPlane {n : ℕ} (hn : 2 ≤ n) {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : Differentiable ℝ f) (m : ℕ) (x₀ : EuclideanSpace ℝ (Fin 2))
    (H₀ : Matrix (Fin 2) (Fin 2) ℝ) (k : ℕ) :
    lbfgsIter (extendFromPlane n hn f) m (embedPlane n hn x₀) (blockDiag2 n hn H₀) k =
      embedPlane n hn (lbfgsIter f m x₀ H₀ k) ∧
    lbfgsDir (extendFromPlane n hn f) m (embedPlane n hn x₀) (blockDiag2 n hn H₀) k =
      embedPlane n hn (lbfgsDir f m x₀ H₀ k) ∧
    lbfgsStepSize (extendFromPlane n hn f) m (embedPlane n hn x₀) (blockDiag2 n hn H₀) k =
      lbfgsStepSize f m x₀ H₀ k := by
  have hstate : ∀ j,
      lbfgsIter (extendFromPlane n hn f) m (embedPlane n hn x₀) (blockDiag2 n hn H₀) j =
        embedPlane n hn (lbfgsIter f m x₀ H₀ j) ∧
      ∃ pairs : List (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)),
        lbfgsHistory f m x₀ H₀ j = pairs.map (fun p ↦ (p.1.ofLp, p.2.ofLp)) ∧
        lbfgsHistory (extendFromPlane n hn f) m (embedPlane n hn x₀) (blockDiag2 n hn H₀) j =
          pairs.map (fun p ↦ ((embedPlane n hn p.1).ofLp, (embedPlane n hn p.2).ofLp)) := by
    intro j
    induction j with
    | zero => exact ⟨by simp, [], by simp, by simp⟩
    | succ j ih =>
      rcases ih with ⟨hxj, pairs, hp2, hpn⟩
      have hdj : lbfgsDir (extendFromPlane n hn f) m (embedPlane n hn x₀)
            (blockDiag2 n hn H₀) j = embedPlane n hn (lbfgsDir f m x₀ H₀ j) := by
        rw [lbfgsDir_def, lbfgsDir_def, hpn, hp2, hxj, blockDiag2_lbfgsInvOp,
          gradient_extendFromPlane hn (by simpa using hf _), projPlane_embedPlane,
          matApply_blockDiag2_embedPlane, map_neg]
      have hαj : lbfgsStepSize (extendFromPlane n hn f) m (embedPlane n hn x₀)
            (blockDiag2 n hn H₀) j = lbfgsStepSize f m x₀ H₀ j := by
        rw [lbfgsStepSize_def, lbfgsStepSize_def, hxj, hdj, firstLocalMinStep_extendFromPlane]
      have hx_succ : lbfgsIter (extendFromPlane n hn f) m (embedPlane n hn x₀)
            (blockDiag2 n hn H₀) (j + 1) = embedPlane n hn (lbfgsIter f m x₀ H₀ (j + 1)) := by
        rw [lbfgsIter_succ, lbfgsIter_succ, hxj, hdj, hαj, map_add, map_smul]
      let s₂ := lbfgsIter f m x₀ H₀ (j + 1) - lbfgsIter f m x₀ H₀ j
      let y₂ := gradient f (lbfgsIter f m x₀ H₀ (j + 1)) - gradient f (lbfgsIter f m x₀ H₀ j)
      refine ⟨hx_succ, truncateHistory m (pairs ++ [(s₂, y₂)]), ?_, ?_⟩
      · rw [lbfgsHistory_succ, hp2, ← truncateHistory_map, List.map_append, List.map_singleton]
      · rw [lbfgsHistory_succ, hpn, hx_succ, hxj, ← map_sub,
          gradient_extendFromPlane hn (by simpa using hf _),
          gradient_extendFromPlane hn (by simpa using hf _),
          projPlane_embedPlane, projPlane_embedPlane, ← map_sub, ← truncateHistory_map,
          List.map_append, List.map_singleton]
  rcases hstate k with ⟨hxk, pairs, hp2, hpn⟩
  have hdk : lbfgsDir (extendFromPlane n hn f) m (embedPlane n hn x₀) (blockDiag2 n hn H₀) k =
      embedPlane n hn (lbfgsDir f m x₀ H₀ k) := by
    rw [lbfgsDir_def, lbfgsDir_def, hpn, hp2, hxk, blockDiag2_lbfgsInvOp,
      gradient_extendFromPlane hn (by simpa using hf _), projPlane_embedPlane,
      matApply_blockDiag2_embedPlane, map_neg]
  have hαk : lbfgsStepSize (extendFromPlane n hn f) m (embedPlane n hn x₀)
        (blockDiag2 n hn H₀) k = lbfgsStepSize f m x₀ H₀ k := by
    rw [lbfgsStepSize_def, lbfgsStepSize_def, hxk, hdk, firstLocalMinStep_extendFromPlane]
  exact ⟨hxk, hdk, hαk⟩

/-- Exact invariance of Hestenes–Stiefel iterates, directions, and step sizes under
`extendFromPlane` for any differentiable planar objective `f`. -/
theorem hsIter_extendFromPlane {n : ℕ} (hn : 2 ≤ n) {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : Differentiable ℝ f) (x₀ : EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    hsIter (extendFromPlane n hn f) (embedPlane n hn x₀) k = embedPlane n hn (hsIter f x₀ k) ∧
    hsDir (extendFromPlane n hn f) (embedPlane n hn x₀) k = embedPlane n hn (hsDir f x₀ k) ∧
    hsStepSize (extendFromPlane n hn f) (embedPlane n hn x₀) k = hsStepSize f x₀ k := by
  have hstate : ∀ j,
      hsIter (extendFromPlane n hn f) (embedPlane n hn x₀) j = embedPlane n hn (hsIter f x₀ j) ∧
      hsDir (extendFromPlane n hn f) (embedPlane n hn x₀) j = embedPlane n hn (hsDir f x₀ j) := by
    intro j
    induction j with
    | zero =>
      simp only [hsIter_zero, hsDir_zero, true_and]
      rw [gradient_extendFromPlane hn (by simpa using hf x₀), projPlane_embedPlane, map_neg]
    | succ j ih =>
      rcases ih with ⟨hxj, hdj⟩
      have hαj : hsStepSize (extendFromPlane n hn f) (embedPlane n hn x₀) j =
          hsStepSize f x₀ j := by
        rw [hsStepSize_def, hsStepSize_def, hxj, hdj, firstLocalMinStep_extendFromPlane]
      have hx_succ : hsIter (extendFromPlane n hn f) (embedPlane n hn x₀) (j + 1) =
          embedPlane n hn (hsIter f x₀ (j + 1)) := by
        rw [hsIter_succ, hsIter_succ, hxj, hdj, hαj, map_add, map_smul]
      refine ⟨hx_succ, ?_⟩
      rw [hsDir_succ, hsDir_succ, hx_succ, hxj, hdj,
        gradient_extendFromPlane hn (by simpa using hf _),
        gradient_extendFromPlane hn (by simpa using hf _),
        projPlane_embedPlane, projPlane_embedPlane, ← map_sub, hestenesStiefelDir_def,
        hestenesStiefelDir_def, inner_embedPlane, inner_embedPlane, map_add, map_neg, map_smul]
  obtain ⟨hxk, hdk⟩ := hstate k
  exact ⟨hxk, hdk, by
    rw [hsStepSize_def, hsStepSize_def, hxk, hdk, firstLocalMinStep_extendFromPlane]⟩

end PlaneExtension

end Papers.arxiv_2609_09686
