module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Foucart, Jingchun Shao, "Worst-Case
   Completion of Tensors with Approximately Few ANOVA Terms", arXiv:2609.38749,
   https://arxiv.org/abs/2609.38749. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Basic.Real.Pointwise
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Spectral Theory of Convex Combinations of Two Orthogonal Projectors

Formalizes the closed-form spectral analysis of `A_τ = (1 - τ) P_{V⊥} + τ P_{W⊥}` on a real
Hilbert space under standard Lean axioms, replacing the ODE proof of Section 4.2
(`\label{quadratic_tau}`) of Foucart and Shao (`arXiv:2609.38749`) with an algebraic and
two-dimensional block reduction proof.

## Main declarations

- `twoProjOp`, `twoProjMinEig`, `twoProjSumMinEig`, `twoProjConst`: operator `A_τ`, minimal
  Rayleigh quotients `e(τ)` and `μ = eig_min(P_{V⊥} + P_{W⊥})`, and `c = μ(2 - μ)`.
- `twoProjOp_isSymmetric`, `twoProjOp_comp_one_sub`, `sub_sq_eq_add_mul_two_sub`,
  `anticomm_add_sub`, `twoProjOp_posDef_of_disjoint`, `twoProjOpEquiv`: operator identities,
  positive definiteness, and invertibility for disjoint subspaces.
- `twoProjSumMinEig_pos`, `twoProjSumMinEig_le_one`, `twoProjConst_pos`, `twoProjConst_le_one`,
  `twoProjConst_lt_one_iff`: spectral bounds and equivalence `c < 1 ↔ ¬ (V ⟂ W)`.
- `twoProjMinEig_eq_closed_form`, `twoProjMinEig_mul_one_sub`,
  `twoProjMinEig_lt_half_of_const_lt_one`, `exists_minEigenvector_twoProjOp`: closed-form
  formula `e(τ) = (1 - √(1 - 4 c τ (1 - τ))) / 2`, quadratic relation
  `e(τ)(1 - e(τ)) = c τ (1 - τ)`, and unit eigenvector projection norms.
-/

public section

open scoped InnerProductSpace Pointwise

namespace Papers.arxiv_2609_38749

/-! ### 1. Definitions and Basic Operator Identities -/

section Operators

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Weighted sum of orthogonal projections onto `Vᗮ` and `Wᗮ`:
`A_τ = (1 - τ) • P_{V⊥} + τ • P_{W⊥}`. -/
noncomputable def twoProjOp [CompleteSpace F] (V W : Submodule ℝ F) (τ : ℝ) : F →L[ℝ] F :=
  (1 - τ) • Vᗮ.starProjection + τ • Wᗮ.starProjection

/-- Defining equation for `twoProjOp`. -/
theorem twoProjOp_def [CompleteSpace F] (V W : Submodule ℝ F) (τ : ℝ) :
    twoProjOp V W τ = (1 - τ) • Vᗮ.starProjection + τ • Wᗮ.starProjection := by rfl

/-- Pointwise evaluation of `twoProjOp V W τ`. -/
@[simp]
theorem twoProjOp_apply [CompleteSpace F] (V W : Submodule ℝ F) (τ : ℝ) (x : F) :
    twoProjOp V W τ x = (1 - τ) • Vᗮ.starProjection x + τ • Wᗮ.starProjection x := by rfl

/-- At `τ = 1 / 2`, `twoProjOp V W (1 / 2)` is half the sum `P_{V⊥} + P_{W⊥}`. -/
theorem twoProjOp_half [CompleteSpace F] (V W : Submodule ℝ F) :
    twoProjOp V W (1 / 2) = (1 / 2 : ℝ) • (Vᗮ.starProjection + Wᗮ.starProjection) := by
  ext x
  rw [twoProjOp_apply, smul_apply, add_apply, smul_add, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]

/-- Decomposition of `twoProjOp V W τ` into `P_{V⊥} + P_{W⊥}` and `P_{V⊥} - P_{W⊥}`. -/
theorem twoProjOp_eq_add_sub [CompleteSpace F] (V W : Submodule ℝ F) (τ : ℝ) :
    twoProjOp V W τ =
      (1 / 2 : ℝ) • (Vᗮ.starProjection + Wᗮ.starProjection) +
        ((1 - 2 * τ) / 2 : ℝ) • (Vᗮ.starProjection - Wᗮ.starProjection) := by
  ext x
  rw [twoProjOp_apply, add_apply, smul_apply, smul_apply, add_apply, sub_apply, smul_add,
    smul_sub]
  have h1 : (1 - τ) • Vᗮ.starProjection x =
      (1 / 2 : ℝ) • Vᗮ.starProjection x + ((1 - 2 * τ) / 2 : ℝ) • Vᗮ.starProjection x := by
    rw [← add_smul]; congr 1; ring
  have h2 : τ • Wᗮ.starProjection x =
      (1 / 2 : ℝ) • Wᗮ.starProjection x - ((1 - 2 * τ) / 2 : ℝ) • Wᗮ.starProjection x := by
    rw [← sub_smul]; congr 1; ring
  rw [h1, h2]; abel

/-- Minimal Rayleigh quotient of `twoProjOp V W τ` over unit vectors. -/
noncomputable def twoProjMinEig [CompleteSpace F] (V W : Submodule ℝ F) (τ : ℝ) : ℝ :=
  sInf {r : ℝ | ∃ x : F, ‖x‖ = 1 ∧ r = ⟪x, twoProjOp V W τ x⟫_ℝ}

/-- Defining equation for `twoProjMinEig`. -/
theorem twoProjMinEig_def [CompleteSpace F] (V W : Submodule ℝ F) (τ : ℝ) :
    twoProjMinEig V W τ = sInf {r : ℝ | ∃ x : F, ‖x‖ = 1 ∧ r = ⟪x, twoProjOp V W τ x⟫_ℝ} := by
  rfl

/-- Minimal Rayleigh quotient of `P_{V⊥} + P_{W⊥}` over unit vectors. -/
noncomputable def twoProjSumMinEig [CompleteSpace F] (V W : Submodule ℝ F) : ℝ :=
  sInf {r : ℝ | ∃ x : F, ‖x‖ = 1 ∧ r = ⟪x, (Vᗮ.starProjection + Wᗮ.starProjection) x⟫_ℝ}

/-- Defining equation for `twoProjSumMinEig`. -/
theorem twoProjSumMinEig_def [CompleteSpace F] (V W : Submodule ℝ F) :
    twoProjSumMinEig V W =
      sInf {r : ℝ | ∃ x : F, ‖x‖ = 1 ∧ r = ⟪x, (Vᗮ.starProjection + Wᗮ.starProjection) x⟫_ℝ} := by
  rfl

/-- Spectral constant `c = μ (2 - μ)` associated with `μ = twoProjSumMinEig V W`. -/
noncomputable def twoProjConst [CompleteSpace F] (V W : Submodule ℝ F) : ℝ :=
  twoProjSumMinEig V W * (2 - twoProjSumMinEig V W)

/-- Defining equation for `twoProjConst`. -/
theorem twoProjConst_def [CompleteSpace F] (V W : Submodule ℝ F) :
    twoProjConst V W = twoProjSumMinEig V W * (2 - twoProjSumMinEig V W) := by rfl

/-- `twoProjConst V W` equals `1 - (1 - twoProjSumMinEig V W) ^ 2`. -/
theorem twoProjConst_eq_one_sub_sq [CompleteSpace F] (V W : Submodule ℝ F) :
    twoProjConst V W = 1 - (1 - twoProjSumMinEig V W) ^ 2 := by
  rw [twoProjConst_def]; ring

/-- `twoProjSumMinEig V W` equals twice `twoProjMinEig V W (1 / 2)`. -/
theorem twoProjSumMinEig_eq_two_mul [CompleteSpace F] (V W : Submodule ℝ F) :
    twoProjSumMinEig V W = 2 * twoProjMinEig V W (1 / 2) := by
  rw [twoProjSumMinEig_def, twoProjMinEig_def]
  have hset :
      {r : ℝ | ∃ x : F, ‖x‖ = 1 ∧ r = ⟪x, (Vᗮ.starProjection + Wᗮ.starProjection) x⟫_ℝ} =
        (2 : ℝ) • {r : ℝ | ∃ x : F, ‖x‖ = 1 ∧ r = ⟪x, twoProjOp V W (1 / 2) x⟫_ℝ} := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_smul_set, smul_eq_mul, twoProjOp_half, smul_apply,
      inner_smul_right]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(1 / 2) * ⟪x, (Vᗮ.starProjection + Wᗮ.starProjection) x⟫_ℝ, ⟨x, hx, rfl⟩, by ring⟩
    · rintro ⟨s, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, by ring⟩
  rw [hset, Real.sInf_smul_of_nonneg (by positivity), smul_eq_mul]

private theorem inner_starProjection_self (U : Submodule ℝ F) [U.HasOrthogonalProjection]
    (x : F) : ⟪x, U.starProjection x⟫_ℝ = ‖U.starProjection x‖ ^ 2 := by
  have hidem : U.starProjection (U.starProjection x) = U.starProjection x := by
    simpa using DFunLike.congr_fun U.isIdempotentElem_starProjection.eq x
  calc ⟪x, U.starProjection x⟫_ℝ = ⟪x, U.starProjection (U.starProjection x)⟫_ℝ := by rw [hidem]
    _ = ⟪U.starProjection x, U.starProjection x⟫_ℝ :=
      (U.starProjection_isSymmetric x (U.starProjection x)).symm
    _ = ‖U.starProjection x‖ ^ 2 := real_inner_self_eq_norm_sq _

/-- Explicit quadratic form formula for `twoProjOp V W τ`. -/
theorem twoProjOp_inner_self [CompleteSpace F] (V W : Submodule ℝ F) (τ : ℝ) (x : F) :
    ⟪x, twoProjOp V W τ x⟫_ℝ =
      (1 - τ) * ‖Vᗮ.starProjection x‖ ^ 2 + τ * ‖Wᗮ.starProjection x‖ ^ 2 := by
  rw [twoProjOp_apply, inner_add_right, inner_smul_right, inner_smul_right,
    inner_starProjection_self, inner_starProjection_self]

/-- `twoProjOp V W τ` is symmetric as a linear map. -/
theorem twoProjOp_isSymmetric [CompleteSpace F] (V W : Submodule ℝ F) (τ : ℝ) :
    (twoProjOp V W τ : F →ₗ[ℝ] F).IsSymmetric := by
  rw [twoProjOp_def]
  exact ((Vᗮ.starProjection_isSymmetric).smul (conj_trivial (1 - τ))).add
    ((Wᗮ.starProjection_isSymmetric).smul (conj_trivial τ))

/-- `twoProjOp V W τ` is self-adjoint as a continuous linear operator. -/
theorem isSelfAdjoint_twoProjOp [CompleteSpace F] (V W : Submodule ℝ F) (τ : ℝ) :
    IsSelfAdjoint (twoProjOp V W τ) :=
  (twoProjOp_isSymmetric V W τ).isSelfAdjoint

/-- Nonnegativity of `⟪x, twoProjOp V W τ x⟫_ℝ` for `τ ∈ [0, 1]`. -/
theorem twoProjOp_inner_nonneg [CompleteSpace F] (V W : Submodule ℝ F) {τ : ℝ}
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (x : F) : 0 ≤ ⟪x, twoProjOp V W τ x⟫_ℝ := by
  rw [twoProjOp_inner_self]
  have h1 : 0 ≤ 1 - τ := sub_nonneg.mpr hτ.2
  have h0 : 0 ≤ τ := hτ.1
  positivity

/-- Upper bound `⟪x, twoProjOp V W τ x⟫_ℝ ≤ ‖x‖ ^ 2` for `τ ∈ [0, 1]`. -/
theorem twoProjOp_inner_le_norm_sq [CompleteSpace F] (V W : Submodule ℝ F) {τ : ℝ}
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (x : F) : ⟪x, twoProjOp V W τ x⟫_ℝ ≤ ‖x‖ ^ 2 := by
  rw [twoProjOp_inner_self]
  have hP : ‖Vᗮ.starProjection x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    gcongr; exact Submodule.norm_starProjection_apply_le Vᗮ x
  have hQ : ‖Wᗮ.starProjection x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    gcongr; exact Submodule.norm_starProjection_apply_le Wᗮ x
  calc (1 - τ) * ‖Vᗮ.starProjection x‖ ^ 2 + τ * ‖Wᗮ.starProjection x‖ ^ 2
      ≤ (1 - τ) * ‖x‖ ^ 2 + τ * ‖x‖ ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_left hP (sub_nonneg.mpr hτ.2))
          (mul_le_mul_of_nonneg_left hQ hτ.1)
    _ = ‖x‖ ^ 2 := by ring

/-- Algebraic identity `(P - Q)^2 = (P + Q) * (2 • 1 - (P + Q))` for any two idempotents. -/
theorem sub_sq_eq_add_mul_two_sub {R : Type*} [Ring R] [Module ℝ R] [SMulCommClass ℝ R R]
    {P Q : R} (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q) :
    (P - Q) ^ 2 = (P + Q) * ((2 : ℝ) • (1 : R) - (P + Q)) := by
  simp only [sq, mul_sub, sub_mul, mul_add, add_mul, mul_smul_comm, mul_one, hP.eq, hQ.eq]; module

/-- Anticommutator identity `(P + Q)(P - Q) + (P - Q)(P + Q) = 2 • (P - Q)` for idempotents. -/
theorem anticomm_add_sub {R : Type*} [Ring R] [Module ℝ R] {P Q : R}
    (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q) :
    (P + Q) * (P - Q) + (P - Q) * (P + Q) = (2 : ℝ) • (P - Q) := by
  simp only [mul_sub, sub_mul, mul_add, add_mul, hP.eq, hQ.eq]; module

/-- Fundamental polynomial relation `A_τ (I - A_τ) = τ (1 - τ) (P_{V⊥} - P_{W⊥})^2`. -/
theorem twoProjOp_comp_one_sub [CompleteSpace F] (V W : Submodule ℝ F) (τ : ℝ) :
    twoProjOp V W τ * (1 - twoProjOp V W τ) =
      (τ * (1 - τ)) • ((Vᗮ.starProjection - Wᗮ.starProjection) ^ 2) := by
  rw [twoProjOp_def]
  set P : F →L[ℝ] F := Vᗮ.starProjection
  set Q : F →L[ℝ] F := Wᗮ.starProjection
  set A : F →L[ℝ] F := (1 - τ) • P + τ • Q
  have hP2 : P * P = P := Vᗮ.isIdempotentElem_starProjection.eq
  have hQ2 : Q * Q = Q := Wᗮ.isIdempotentElem_starProjection.eq
  have hAA : A * A = ((1 - τ) * (1 - τ)) • P + (τ * (1 - τ)) • (P * Q) +
      (τ * (1 - τ)) • (Q * P) + (τ * τ) • Q := by
    dsimp [A]
    rw [add_mul, mul_add, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, hP2,
      smul_mul_assoc, mul_smul_comm, smul_smul, smul_mul_assoc, mul_smul_comm, smul_smul,
      smul_mul_assoc, mul_smul_comm, smul_smul, hQ2, mul_comm (1 - τ) τ]
    abel
  have hD2 : (P - Q) ^ 2 = P - P * Q - Q * P + Q := by
    simp only [sq, mul_sub, sub_mul, hP2, hQ2]; abel
  have hRHS : (τ * (1 - τ)) • ((P - Q) ^ 2) = (τ * (1 - τ)) • P - (τ * (1 - τ)) • (P * Q) -
      (τ * (1 - τ)) • (Q * P) + (τ * (1 - τ)) • Q := by
    rw [hD2]; simp only [smul_add, smul_sub]
  have hsub1 : ((1 - τ) * (1 - τ)) • P = (1 - τ) • P - (τ * (1 - τ)) • P := by
    rw [show (1 - τ) * (1 - τ) = (1 - τ) - τ * (1 - τ) by ring, sub_smul]
  have hsub2 : (τ * τ) • Q = τ • Q - (τ * (1 - τ)) • Q := by
    rw [show τ * τ = τ - τ * (1 - τ) by ring, sub_smul]
  rw [mul_sub, mul_one, hAA, hRHS, hsub1, hsub2]
  dsimp only [A]
  abel

/-- Positive definiteness of `twoProjOp V W τ` when `V ⊓ W = ⊥` and `τ ∈ (0, 1)`. -/
theorem twoProjOp_posDef_of_disjoint [CompleteSpace F] {V W : Submodule ℝ F}
    [V.HasOrthogonalProjection] [W.HasOrthogonalProjection]
    (hVW : V ⊓ W = ⊥) {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) {x : F} (hx : x ≠ 0) :
    0 < ⟪x, twoProjOp V W τ x⟫_ℝ := by
  rw [twoProjOp_inner_self]
  have hτ0 : 0 < τ := hτ.1
  have hτ1 : 0 < 1 - τ := sub_pos.mpr hτ.2
  have hnn : 0 ≤ (1 - τ) * ‖Vᗮ.starProjection x‖ ^ 2 + τ * ‖Wᗮ.starProjection x‖ ^ 2 := by
    positivity
  refine lt_of_le_of_ne hnn fun hzero ↦ hx ?_
  have ha : 0 ≤ (1 - τ) * ‖Vᗮ.starProjection x‖ ^ 2 := mul_nonneg hτ1.le (sq_nonneg _)
  have hb : 0 ≤ τ * ‖Wᗮ.starProjection x‖ ^ 2 := mul_nonneg hτ0.le (sq_nonneg _)
  have hP0 : (1 - τ) * ‖Vᗮ.starProjection x‖ ^ 2 = 0 := by linarith
  have hQ0 : τ * ‖Wᗮ.starProjection x‖ ^ 2 = 0 := by linarith
  have hPx : Vᗮ.starProjection x = 0 := by
    rw [mul_eq_zero, sq_eq_zero_iff, norm_eq_zero] at hP0; exact hP0.resolve_left hτ1.ne'
  have hQx : Wᗮ.starProjection x = 0 := by
    rw [mul_eq_zero, sq_eq_zero_iff, norm_eq_zero] at hQ0; exact hQ0.resolve_left hτ0.ne'
  have hxV : x ∈ V := by
    rw [← V.orthogonal_orthogonal, ← Submodule.ker_starProjection Vᗮ]; exact hPx
  have hxW : x ∈ W := by
    rw [← W.orthogonal_orthogonal, ← Submodule.ker_starProjection Wᗮ]; exact hQx
  simpa using (hVW ▸ Submodule.mem_inf.mpr ⟨hxV, hxW⟩ : x ∈ (⊥ : Submodule ℝ F))

/-- Invertibility of `twoProjOp V W τ` as a continuous linear equivalence in finite dimension when
`V ⊓ W = ⊥` and `τ ∈ (0, 1)`. -/
noncomputable def twoProjOpEquiv [FiniteDimensional ℝ F] {V W : Submodule ℝ F}
    (hVW : V ⊓ W = ⊥) {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) : F ≃L[ℝ] F :=
  (LinearEquiv.ofInjectiveEndo (twoProjOp V W τ).toLinearMap fun x y hxy ↦ by
    by_contra hne
    have hker : twoProjOp V W τ (x - y) = 0 := by rw [map_sub, sub_eq_zero]; exact hxy
    have hpos := twoProjOp_posDef_of_disjoint hVW hτ (sub_ne_zero.mpr hne)
    rw [hker, inner_zero_right] at hpos; exact lt_irrefl 0 hpos).toContinuousLinearEquiv

/-- Applying `twoProjOpEquiv hVW hτ` agrees with `twoProjOp V W τ`. -/
@[simp]
theorem twoProjOpEquiv_apply [FiniteDimensional ℝ F] {V W : Submodule ℝ F}
    (hVW : V ⊓ W = ⊥) {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) (x : F) :
    twoProjOpEquiv hVW hτ x = twoProjOp V W τ x := by rfl

/-- Coercion of `twoProjOpEquiv hVW hτ` to `F →L[ℝ] F` equals `twoProjOp V W τ`. -/
@[simp]
theorem twoProjOpEquiv_toContinuousLinearMap [FiniteDimensional ℝ F] {V W : Submodule ℝ F}
    (hVW : V ⊓ W = ⊥) {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) :
    (twoProjOpEquiv hVW hτ : F →L[ℝ] F) = twoProjOp V W τ := by
  ext x; exact twoProjOpEquiv_apply hVW hτ x

/-- Right inverse identity for `twoProjOp V W τ` and `(twoProjOpEquiv hVW hτ).symm`. -/
theorem twoProjOp_apply_symm [FiniteDimensional ℝ F] {V W : Submodule ℝ F}
    (hVW : V ⊓ W = ⊥) {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) (y : F) :
    twoProjOp V W τ ((twoProjOpEquiv hVW hτ).symm y) = y := by
  rw [← twoProjOpEquiv_apply hVW hτ]; exact (twoProjOpEquiv hVW hτ).apply_symm_apply y

end Operators

/-! ### 2. Spectral Eigenbasis Reduction and Eigenvalue Bounds -/

section SpectralHelpers

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private theorem nontrivial_of_ne_bot {V : Submodule ℝ F} (hV : V ≠ ⊥) : Nontrivial F := by
  obtain ⟨v, _, hv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV; exact ⟨⟨v, 0, hv⟩⟩

private theorem norm_sq_add_of_inner_eq_zero {a b : F} (h : ⟪a, b⟫_ℝ = 0) :
    ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  have hba : ⟪b, a⟫_ℝ = 0 := by rw [real_inner_comm, h]
  rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right, h, hba,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]; ring

private theorem inner_linComb {e₁ e₂ : F} (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1)
    (h12 : ⟪e₁, e₂⟫_ℝ = 0) (a₁ a₂ b₁ b₂ : ℝ) :
    ⟪a₁ • e₁ + a₂ • e₂, b₁ • e₁ + b₂ • e₂⟫_ℝ = a₁ * b₁ + a₂ * b₂ := by
  have h21 : ⟪e₂, e₁⟫_ℝ = 0 := by rw [real_inner_comm, h12]
  have h11 : ⟪e₁, e₁⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, h1, one_pow]
  have h22 : ⟪e₂, e₂⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, h2, one_pow]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    starRingEnd_apply, star_trivial, h12, h21, h11, h22]; ring

private theorem norm_sq_linComb {e₁ e₂ : F} (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1)
    (h12 : ⟪e₁, e₂⟫_ℝ = 0) (a₁ a₂ : ℝ) : ‖a₁ • e₁ + a₂ • e₂‖ ^ 2 = a₁ ^ 2 + a₂ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_linComb h1 h2 h12]; ring

private theorem rayleigh_bddBelow (T : F →L[ℝ] F) :
    BddBelow {r : ℝ | ∃ x : F, ‖x‖ = 1 ∧ r = ⟪x, T x⟫_ℝ} := by
  refine ⟨-‖T‖, ?_⟩; rintro r ⟨x, hx, rfl⟩
  have h1 : |⟪x, T x⟫_ℝ| ≤ ‖x‖ * ‖T x‖ := abs_real_inner_le_norm x (T x)
  have h2 : ‖T x‖ ≤ ‖T‖ * ‖x‖ := T.le_opNorm x
  rw [hx, one_mul] at h1; rw [hx, mul_one] at h2
  linarith [neg_le_of_abs_le (h1.trans h2)]

private theorem rayleigh_nonempty (T : F →L[ℝ] F) [Nontrivial F] :
    {r : ℝ | ∃ x : F, ‖x‖ = 1 ∧ r = ⟪x, T x⟫_ℝ}.Nonempty := by
  obtain ⟨y, hy⟩ := exists_ne (0 : F); exact ⟨_, ‖y‖⁻¹ • y, norm_smul_inv_norm hy, rfl⟩

private theorem sInf_rayleigh_eq_iInf_eigenvalues [FiniteDimensional ℝ F] [Nontrivial F]
    {T : F →L[ℝ] F} (hT : (T : F →ₗ[ℝ] F).IsSymmetric) {n : ℕ}
    (hn : Module.finrank ℝ F = n) :
    sInf {r : ℝ | ∃ x : F, ‖x‖ = 1 ∧ r = ⟪x, T x⟫_ℝ} = ⨅ i : Fin n, hT.eigenvalues hn i := by
  let b := hT.eigenvectorBasis hn
  have hpos : 0 < n := by rw [← hn]; exact Module.finrank_pos
  have : Nonempty (Fin n) := ⟨⟨0, hpos⟩⟩
  apply le_antisymm
  · refine le_ciInf fun i ↦ csInf_le (rayleigh_bddBelow T) ?_
    have heig : T (b i) = hT.eigenvalues hn i • b i := hT.apply_eigenvectorBasis hn i
    exact ⟨b i, b.norm_eq_one i, by rw [heig, inner_smul_right, b.inner_eq_one i, mul_one]⟩
  · refine le_csInf (rayleigh_nonempty T) ?_; rintro r ⟨x, hx, rfl⟩
    have hinner : ⟪x, T x⟫_ℝ = ∑ i : Fin n, hT.eigenvalues hn i * b.repr x i ^ 2 := by
      rw [← b.repr.inner_map_map x (T x), PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hrep : b.repr (T x) i = hT.eigenvalues hn i * b.repr x i :=
        hT.eigenvectorBasis_apply_self_apply hn x i
      simp only [RCLike.inner_apply, conj_trivial]; rw [hrep]; ring
    have hsum1 : ∑ i : Fin n, b.repr x i ^ 2 = 1 := by
      rw [← EuclideanSpace.real_norm_sq_eq (b.repr x), b.repr.norm_map x, hx, one_pow]
    rw [hinner]
    calc ⨅ i : Fin n, hT.eigenvalues hn i
        = (⨅ i : Fin n, hT.eigenvalues hn i) * ∑ i : Fin n, b.repr x i ^ 2 := by
          rw [hsum1, mul_one]
      _ = ∑ i : Fin n, (⨅ j : Fin n, hT.eigenvalues hn j) * b.repr x i ^ 2 := Finset.mul_sum ..
      _ ≤ ∑ i : Fin n, hT.eigenvalues hn i * b.repr x i ^ 2 := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_right (ciInf_le (Finite.bddBelow_range _) i) (sq_nonneg _)

private theorem sInf_rayleigh_eq_last_eigenvalue [FiniteDimensional ℝ F] {T : F →L[ℝ] F}
    (hT : (T : F →ₗ[ℝ] F).IsSymmetric) {m : ℕ} (hm : Module.finrank ℝ F = m + 1) :
    sInf {r : ℝ | ∃ x : F, ‖x‖ = 1 ∧ r = ⟪x, T x⟫_ℝ} = hT.eigenvalues hm (Fin.last m) := by
  have : Nontrivial F := Module.finrank_pos_iff.mp (by rw [hm]; omega)
  rw [sInf_rayleigh_eq_iInf_eigenvalues hT hm]
  exact le_antisymm (ciInf_le (Finite.bddBelow_range _) (Fin.last m))
    (le_ciInf fun i ↦ hT.eigenvalues_antitone hm (Fin.le_last i))

private theorem exists_unit_eigenvector_of_sInf_rayleigh [FiniteDimensional ℝ F] [Nontrivial F]
    {T : F →L[ℝ] F} (hT : (T : F →ₗ[ℝ] F).IsSymmetric) :
    ∃ x : F, ‖x‖ = 1 ∧ T x = sInf {r : ℝ | ∃ x : F, ‖x‖ = 1 ∧ r = ⟪x, T x⟫_ℝ} • x := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Module.finrank_pos (R := ℝ) (M := F)).ne'
  rw [sInf_rayleigh_eq_last_eigenvalue hT hm]
  exact ⟨hT.eigenvectorBasis hm (Fin.last m), (hT.eigenvectorBasis hm).norm_eq_one _,
    hT.apply_eigenvectorBasis hm (Fin.last m)⟩

/-- Equivalence of `twoProjMinEig V W τ` with the infimum of eigenvalues of `twoProjOp V W τ`. -/
theorem twoProjMinEig_eq_iInf_eigenvalues [FiniteDimensional ℝ F] [Nontrivial F]
    (V W : Submodule ℝ F) (τ : ℝ) {n : ℕ} (hn : Module.finrank ℝ F = n) :
    twoProjMinEig V W τ = ⨅ i : Fin n, (twoProjOp_isSymmetric V W τ).eigenvalues hn i :=
  sInf_rayleigh_eq_iInf_eigenvalues (twoProjOp_isSymmetric V W τ) hn

/-- Equivalence of `twoProjMinEig V W τ` with the last eigenvalue of `twoProjOp V W τ`. -/
theorem twoProjMinEig_eq_last_eigenvalue [FiniteDimensional ℝ F]
    (V W : Submodule ℝ F) (τ : ℝ) {m : ℕ} (hm : Module.finrank ℝ F = m + 1) :
    twoProjMinEig V W τ = (twoProjOp_isSymmetric V W τ).eigenvalues hm (Fin.last m) :=
  sInf_rayleigh_eq_last_eigenvalue (twoProjOp_isSymmetric V W τ) hm

/-- Existence of a unit eigenvector of `twoProjOp V W τ` achieving `twoProjMinEig V W τ`. -/
theorem exists_unit_eigenvector_twoProjMinEig [FiniteDimensional ℝ F] [Nontrivial F]
    (V W : Submodule ℝ F) (τ : ℝ) :
    ∃ x : F, ‖x‖ = 1 ∧ twoProjOp V W τ x = twoProjMinEig V W τ • x :=
  exists_unit_eigenvector_of_sInf_rayleigh (twoProjOp_isSymmetric V W τ)

/-- `P_{V⊥} + P_{W⊥}` is symmetric as a linear map. -/
theorem sumProj_isSymmetric [CompleteSpace F] (V W : Submodule ℝ F) :
    ((Vᗮ.starProjection + Wᗮ.starProjection : F →L[ℝ] F) : F →ₗ[ℝ] F).IsSymmetric :=
  Vᗮ.starProjection_isSymmetric.add Wᗮ.starProjection_isSymmetric

/-- Equivalence of `twoProjSumMinEig V W` with the infimum of eigenvalues of `P_{V⊥} + P_{W⊥}`. -/
theorem twoProjSumMinEig_eq_iInf_eigenvalues [FiniteDimensional ℝ F] [Nontrivial F]
    (V W : Submodule ℝ F) {n : ℕ} (hn : Module.finrank ℝ F = n) :
    twoProjSumMinEig V W = ⨅ i : Fin n, (sumProj_isSymmetric V W).eigenvalues hn i :=
  sInf_rayleigh_eq_iInf_eigenvalues (sumProj_isSymmetric V W) hn

/-- Equivalence of `twoProjSumMinEig V W` with the last eigenvalue of `P_{V⊥} + P_{W⊥}`. -/
theorem twoProjSumMinEig_eq_last_eigenvalue [FiniteDimensional ℝ F]
    (V W : Submodule ℝ F) {m : ℕ} (hm : Module.finrank ℝ F = m + 1) :
    twoProjSumMinEig V W = (sumProj_isSymmetric V W).eigenvalues hm (Fin.last m) :=
  sInf_rayleigh_eq_last_eigenvalue (sumProj_isSymmetric V W) hm

/-- Existence of a unit eigenvector of `P_{V⊥} + P_{W⊥}` achieving `twoProjSumMinEig V W`. -/
theorem exists_unit_eigenvector_twoProjSumMinEig [FiniteDimensional ℝ F] [Nontrivial F]
    (V W : Submodule ℝ F) :
    ∃ u : F, ‖u‖ = 1 ∧ (Vᗮ.starProjection + Wᗮ.starProjection) u = twoProjSumMinEig V W • u :=
  exists_unit_eigenvector_of_sInf_rayleigh (sumProj_isSymmetric V W)

/-- Strict positivity of `twoProjMinEig V W τ` when `V ⊓ W = ⊥` and `τ ∈ (0, 1)`. -/
theorem twoProjMinEig_pos [FiniteDimensional ℝ F] [Nontrivial F] {V W : Submodule ℝ F}
    (hVW : V ⊓ W = ⊥) {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) : 0 < twoProjMinEig V W τ := by
  obtain ⟨x, hxnorm, heig⟩ := exists_unit_eigenvector_twoProjMinEig V W τ
  have hxne : x ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hxnorm; exact one_ne_zero hxnorm.symm
  have hpos := twoProjOp_posDef_of_disjoint hVW hτ hxne
  rw [heig, inner_smul_right, real_inner_self_eq_norm_sq, hxnorm, one_pow, mul_one] at hpos
  exact hpos

end SpectralHelpers

/-! ### 3. Bounds on `twoProjSumMinEig` and `twoProjConst` -/

section Bounds

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- Strict positivity of `twoProjSumMinEig V W` when `V ⊓ W = ⊥` and `V ≠ ⊥`. -/
theorem twoProjSumMinEig_pos {V W : Submodule ℝ F} (hVW : V ⊓ W = ⊥) (hV : V ≠ ⊥) :
    0 < twoProjSumMinEig V W := by
  have := nontrivial_of_ne_bot hV
  rw [twoProjSumMinEig_eq_two_mul]
  have hpos := twoProjMinEig_pos hVW (τ := 1 / 2) ⟨by norm_num, by norm_num⟩
  positivity

/-- Upper bound `twoProjSumMinEig V W ≤ 1` when `V ≠ ⊥`. -/
theorem twoProjSumMinEig_le_one {V W : Submodule ℝ F} (hV : V ≠ ⊥) :
    twoProjSumMinEig V W ≤ 1 := by
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV
  let u : F := ‖v‖⁻¹ • v
  have hunorm : ‖u‖ = 1 := norm_smul_inv_norm hv0
  have hPu : Vᗮ.starProjection u = 0 :=
    Submodule.starProjection_orthogonal_apply_eq_zero (V.smul_mem _ hv)
  have hle : twoProjSumMinEig V W ≤ ⟪u, (Vᗮ.starProjection + Wᗮ.starProjection) u⟫_ℝ :=
    csInf_le (rayleigh_bddBelow _) ⟨u, hunorm, rfl⟩
  have hQ := Submodule.norm_starProjection_apply_le Wᗮ u; rw [hunorm] at hQ
  have hQ2 : ‖Wᗮ.starProjection u‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (Wᗮ.starProjection u)]
  rw [add_apply, inner_add_right, inner_starProjection_self, inner_starProjection_self, hPu,
    norm_zero, zero_pow two_ne_zero, zero_add] at hle
  linarith

/-- Strict positivity of `twoProjConst V W` when `V ⊓ W = ⊥` and `V ≠ ⊥`. -/
theorem twoProjConst_pos {V W : Submodule ℝ F} (hVW : V ⊓ W = ⊥) (hV : V ≠ ⊥) :
    0 < twoProjConst V W := by
  rw [twoProjConst_def]
  have hpos := twoProjSumMinEig_pos hVW hV; have hle := twoProjSumMinEig_le_one (W := W) hV
  nlinarith

/-- Upper bound `twoProjConst V W ≤ 1`. -/
theorem twoProjConst_le_one (V W : Submodule ℝ F) : twoProjConst V W ≤ 1 := by
  rw [twoProjConst_eq_one_sub_sq]; linarith [sq_nonneg (1 - twoProjSumMinEig V W)]

/-- When `V ⟂ W` and `V ≠ ⊥`, `twoProjSumMinEig V W = 1`. -/
theorem twoProjSumMinEig_eq_one_of_isOrtho {V W : Submodule ℝ F} (hV : V ≠ ⊥)
    (hperp : V ⟂ W) : twoProjSumMinEig V W = 1 := by
  have := nontrivial_of_ne_bot hV
  apply le_antisymm (twoProjSumMinEig_le_one hV)
  refine le_csInf (rayleigh_nonempty _) ?_; rintro r ⟨x, hx, rfl⟩
  let y : F := V.starProjection x + W.starProjection x
  have hVW_inner : ⟪V.starProjection x, W.starProjection x⟫_ℝ = 0 :=
    hperp.inner_eq (Submodule.starProjection_apply_mem V x)
      (Submodule.starProjection_apply_mem W x)
  have hy_norm := norm_sq_add_of_inner_eq_zero hVW_inner
  have hxy_orthV : ⟪x - y, V.starProjection x⟫_ℝ = 0 := by
    have h1 := Submodule.starProjection_inner_eq_zero x _ (Submodule.starProjection_apply_mem V x)
    rw [show x - y = (x - V.starProjection x) - W.starProjection x by dsimp [y]; abel,
      inner_sub_left, h1, real_inner_comm, hVW_inner, sub_zero]
  have hxy_orthW : ⟪x - y, W.starProjection x⟫_ℝ = 0 := by
    have h1 := Submodule.starProjection_inner_eq_zero x _ (Submodule.starProjection_apply_mem W x)
    rw [show x - y = (x - W.starProjection x) - V.starProjection x by dsimp [y]; abel,
      inner_sub_left, h1, hVW_inner, sub_zero]
  have hxy_orth : ⟪x - y, y⟫_ℝ = 0 := by
    dsimp only [y]; rw [inner_add_right, hxy_orthV, hxy_orthW, add_zero]
  have hx_decomp : ‖x‖ ^ 2 = ‖x - y‖ ^ 2 + ‖y‖ ^ 2 := by
    conv_lhs => rw [show x = (x - y) + y by abel]
    exact norm_sq_add_of_inner_eq_zero hxy_orth
  have hPV := Submodule.norm_sq_eq_add_norm_sq_starProjection x V
  have hQW := Submodule.norm_sq_eq_add_norm_sq_starProjection x W
  have hx2 : ‖x‖ ^ 2 = 1 := by rw [hx, one_pow]
  rw [add_apply, inner_add_right, inner_starProjection_self, inner_starProjection_self]
  linarith [sq_nonneg ‖x - y‖]

private theorem norm_sq_orthProj_le_of_mem {A : Submodule ℝ F} {a b : F}
    (haA : a ∈ A) (ha_norm : ‖a‖ = 1) (hb_norm : ‖b‖ = 1) :
    ‖Aᗮ.starProjection b‖ ^ 2 ≤ 1 - ⟪a, b⟫_ℝ ^ 2 := by
  have hpyth := Submodule.norm_sq_eq_add_norm_sq_starProjection b A
  have h1 : ⟪a, b⟫_ℝ = ⟪a, A.starProjection b⟫_ℝ := by
    calc ⟪a, b⟫_ℝ = ⟪A.starProjection a, b⟫_ℝ := by
          rw [Submodule.starProjection_eq_self_iff.mpr haA]
      _ = ⟪a, A.starProjection b⟫_ℝ := A.starProjection_isSymmetric a b
  have h3 := abs_real_inner_le_norm a (A.starProjection b)
  rw [← h1, ha_norm, one_mul] at h3
  have hcs2 : ⟪a, b⟫_ℝ ^ 2 ≤ ‖A.starProjection b‖ ^ 2 := by
    rw [← sq_abs ⟪a, b⟫_ℝ]; exact pow_le_pow_left₀ (abs_nonneg _) h3 2
  rw [hb_norm, one_pow] at hpyth; linarith

/-- Equivalence `twoProjSumMinEig V W < 1 ↔ ¬ (V ⟂ W)` when `V ⊓ W = ⊥`, `V ≠ ⊥`. -/
theorem twoProjSumMinEig_lt_one_iff {V W : Submodule ℝ F} (hVW : V ⊓ W = ⊥) (hV : V ≠ ⊥) :
    twoProjSumMinEig V W < 1 ↔ ¬ (V ⟂ W) := by
  constructor
  · intro hlt hperp
    rw [twoProjSumMinEig_eq_one_of_isOrtho hV hperp] at hlt; exact lt_irrefl 1 hlt
  · intro hnot
    rw [Submodule.isOrtho_iff_inner_eq] at hnot; push Not at hnot
    obtain ⟨v, hv, w, hw, hvw⟩ := hnot
    have hv0 : v ≠ 0 := fun h0 ↦ by rw [h0, inner_zero_left] at hvw; exact hvw rfl
    have hw0 : w ≠ 0 := fun h0 ↦ by rw [h0, inner_zero_right] at hvw; exact hvw rfl
    let v1 : F := ‖v‖⁻¹ • v; let w0 : F := ‖w‖⁻¹ • w
    have hv1V : v1 ∈ V := V.smul_mem _ hv; have hw0W : w0 ∈ W := W.smul_mem _ hw
    have hv1_norm : ‖v1‖ = 1 := norm_smul_inv_norm hv0
    have hw0_norm : ‖w0‖ = 1 := norm_smul_inv_norm hw0
    have hinner0 : ⟪v1, w0⟫_ℝ ≠ 0 := by
      simp [v1, w0, inner_smul_left, inner_smul_right, norm_ne_zero_iff.mpr hv0,
        norm_ne_zero_iff.mpr hw0, hvw]
    obtain ⟨w1, hw1W, hw1_norm, hα_pos⟩ : ∃ w1 ∈ W, ‖w1‖ = 1 ∧ 0 < ⟪v1, w1⟫_ℝ := by
      rcases lt_or_gt_of_ne hinner0 with hlt | hgt
      · exact ⟨-w0, W.neg_mem hw0W, by simpa using hw0_norm, by rw [inner_neg_right]; linarith⟩
      · exact ⟨w0, hw0W, hw0_norm, hgt⟩
    set α : ℝ := ⟪v1, w1⟫_ℝ
    have hv1_ne_w1 : v1 ≠ w1 := fun heq ↦ by
      have h0 : v1 = 0 := by
        simpa using (hVW ▸ Submodule.mem_inf.mpr ⟨hv1V, heq ▸ hw1W⟩ : v1 ∈ (⊥ : Submodule ℝ F))
      rw [h0, norm_zero] at hv1_norm; exact one_ne_zero hv1_norm.symm
    have hdiff_pos : 0 < ‖v1 - w1‖ ^ 2 := by
      rw [sq_pos_iff, norm_ne_zero_iff]; exact sub_ne_zero.mpr hv1_ne_w1
    have hcomm : ⟪w1, v1⟫_ℝ = α := by rw [real_inner_comm]
    have hα_lt_one : α < 1 := by
      have hsq : ‖v1 - w1‖ ^ 2 = 2 * (1 - α) := by
        rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
          real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hv1_norm, hw1_norm, hcomm]
        ring
      linarith
    have hsum_sq : ‖v1 + w1‖ ^ 2 = 2 * (1 + α) := by
      rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hv1_norm, hw1_norm, hcomm]
      ring
    have hsum_ne : v1 + w1 ≠ 0 := fun h0 ↦ by
      rw [h0, norm_zero, zero_pow two_ne_zero] at hsum_sq; linarith
    let x : F := ‖v1 + w1‖⁻¹ • (v1 + w1)
    have hP_le := norm_sq_orthProj_le_of_mem hv1V hv1_norm hw1_norm
    have hQ_le := norm_sq_orthProj_le_of_mem hw1W hw1_norm hv1_norm; rw [hcomm] at hQ_le
    have hray_sum : ⟪v1 + w1, (Vᗮ.starProjection + Wᗮ.starProjection) (v1 + w1)⟫_ℝ ≤
        2 * (1 - α ^ 2) := by
      rw [add_apply, inner_add_right, inner_starProjection_self, inner_starProjection_self,
        map_add, Submodule.starProjection_orthogonal_apply_eq_zero hv1V, zero_add,
        map_add, Submodule.starProjection_orthogonal_apply_eq_zero hw1W, add_zero]
      linarith
    have hden_pos : 0 < 2 * (1 + α) := by linarith
    have hray_x : ⟪x, (Vᗮ.starProjection + Wᗮ.starProjection) x⟫_ℝ ≤ 1 - α := by
      have hscale : ⟪x, (Vᗮ.starProjection + Wᗮ.starProjection) x⟫_ℝ =
          (‖v1 + w1‖ ^ 2)⁻¹ *
            ⟪v1 + w1, (Vᗮ.starProjection + Wᗮ.starProjection) (v1 + w1)⟫_ℝ := by
        simp only [x, map_smul, inner_smul_left, inner_smul_right, starRingEnd_apply,
          star_trivial]
        ring
      rw [hscale, hsum_sq]
      calc (2 * (1 + α))⁻¹ * ⟪v1 + w1, (Vᗮ.starProjection + Wᗮ.starProjection) (v1 + w1)⟫_ℝ
          ≤ (2 * (1 + α))⁻¹ * (2 * (1 - α ^ 2)) :=
            mul_le_mul_of_nonneg_left hray_sum (inv_nonneg.mpr hden_pos.le)
        _ = 1 - α := by field_simp [hden_pos.ne']; ring
    have hle : twoProjSumMinEig V W ≤ ⟪x, (Vᗮ.starProjection + Wᗮ.starProjection) x⟫_ℝ :=
      csInf_le (rayleigh_bddBelow _) ⟨x, norm_smul_inv_norm hsum_ne, rfl⟩
    linarith

/-- Equivalence `twoProjConst V W < 1 ↔ ¬ (V ⟂ W)` when `V ⊓ W = ⊥`, `V ≠ ⊥`. -/
theorem twoProjConst_lt_one_iff {V W : Submodule ℝ F} (hVW : V ⊓ W = ⊥) (hV : V ≠ ⊥) :
    twoProjConst V W < 1 ↔ ¬ (V ⟂ W) := by
  rw [← twoProjSumMinEig_lt_one_iff hVW hV, twoProjConst_eq_one_sub_sq]
  have hle := twoProjSumMinEig_le_one (W := W) hV
  constructor
  · intro hc
    have hne : 1 - twoProjSumMinEig V W ≠ 0 := fun h0 ↦ by
      rw [h0, zero_pow two_ne_zero] at hc; linarith
    exact lt_of_le_of_ne hle (sub_ne_zero.mp hne).symm
  · intro hμ; linarith [sq_pos_of_pos (sub_pos.mpr hμ)]

end Bounds

/-! ### 4. Closed-Form Minimal Eigenvalue and Unit Eigenvector Norms -/

section ClosedForm

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- Nonnegativity of `twoProjMinEig V W τ` for `τ ∈ [0, 1]`. -/
theorem twoProjMinEig_nonneg (V W : Submodule ℝ F) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ twoProjMinEig V W τ :=
  Real.sInf_nonneg fun _ ⟨x, _, hr⟩ ↦ hr ▸ twoProjOp_inner_nonneg V W hτ x

private theorem twoProjMinEig_le_coeff_of_ne_bot {V W A B : Submodule ℝ F} (hA : A ≠ ⊥)
    {τ a b : ℝ} (hb : 0 ≤ b)
    (hinner : ∀ x, ⟪x, twoProjOp V W τ x⟫_ℝ =
      a * ‖Aᗮ.starProjection x‖ ^ 2 + b * ‖Bᗮ.starProjection x‖ ^ 2) :
    twoProjMinEig V W τ ≤ b := by
  obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hA
  let u : F := ‖z‖⁻¹ • z
  have hu_norm : ‖u‖ = 1 := norm_smul_inv_norm hz0
  have hAu : Aᗮ.starProjection u = 0 :=
    Submodule.starProjection_orthogonal_apply_eq_zero (A.smul_mem _ hz)
  have hle : twoProjMinEig V W τ ≤ ⟪u, twoProjOp V W τ u⟫_ℝ :=
    csInf_le (rayleigh_bddBelow _) ⟨u, hu_norm, rfl⟩
  have hB := Submodule.norm_starProjection_apply_le Bᗮ u; rw [hu_norm] at hB
  have hB2 : ‖Bᗮ.starProjection u‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (Bᗮ.starProjection u)]
  rw [hinner u, hAu, norm_zero, zero_pow two_ne_zero, mul_zero, zero_add] at hle
  exact hle.trans (by nlinarith)

/-- Upper bound `twoProjMinEig V W τ ≤ min τ (1 - τ)` when `V ≠ ⊥`, `W ≠ ⊥`, `τ ∈ [0, 1]`. -/
theorem twoProjMinEig_le_min {V W : Submodule ℝ F} (hV : V ≠ ⊥) (hW : W ≠ ⊥) {τ : ℝ}
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) : twoProjMinEig V W τ ≤ min τ (1 - τ) :=
  le_min
    (twoProjMinEig_le_coeff_of_ne_bot hV hτ.1 (fun x ↦ twoProjOp_inner_self V W τ x))
    (twoProjMinEig_le_coeff_of_ne_bot hW (sub_nonneg.mpr hτ.2)
      (fun x ↦ by rw [twoProjOp_inner_self, add_comm]))

/-- Upper bound `twoProjMinEig V W τ ≤ 1 / 2` when `V ≠ ⊥`, `W ≠ ⊥`, `τ ∈ [0, 1]`. -/
theorem twoProjMinEig_le_half {V W : Submodule ℝ F} (hV : V ≠ ⊥) (hW : W ≠ ⊥) {τ : ℝ}
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) : twoProjMinEig V W τ ≤ 1 / 2 :=
  (twoProjMinEig_le_min hV hW hτ).trans (by
    rcases le_total τ (1 / 2) with h | h
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (by linarith))

private theorem discr_eq (c τ : ℝ) :
    1 - 4 * c * τ * (1 - τ) = (1 - c) + c * (1 - 2 * τ) ^ 2 := by ring

private theorem discr_nonneg {V W : Submodule ℝ F} (hVW : V ⊓ W = ⊥) (hV : V ≠ ⊥) (τ : ℝ) :
    0 ≤ 1 - 4 * twoProjConst V W * τ * (1 - τ) := by
  rw [discr_eq]
  have hc0 := (twoProjConst_pos hVW hV).le
  have hc1 := sub_nonneg.mpr (twoProjConst_le_one V W)
  positivity

private theorem discr_pos_of_lt_one {V W : Submodule ℝ F} (hVW : V ⊓ W = ⊥) (hV : V ≠ ⊥)
    (hc : twoProjConst V W < 1) (τ : ℝ) : 0 < 1 - 4 * twoProjConst V W * τ * (1 - τ) := by
  rw [discr_eq]
  have hc0 := (twoProjConst_pos hVW hV).le
  have h1c : 0 < 1 - twoProjConst V W := sub_pos.mpr hc
  linarith [mul_nonneg hc0 (sq_nonneg (1 - 2 * τ))]

private theorem sumProj_subProj_eigenvector {V W : Submodule ℝ F} {v : F} {lam : ℝ}
    (hv : (Vᗮ.starProjection + Wᗮ.starProjection) v = lam • v) :
    (Vᗮ.starProjection + Wᗮ.starProjection) ((Vᗮ.starProjection - Wᗮ.starProjection) v) =
      (2 - lam) • ((Vᗮ.starProjection - Wᗮ.starProjection) v) := by
  have hanti := congrArg (fun T : F →L[ℝ] F ↦ T v)
    (anticomm_add_sub Vᗮ.isIdempotentElem_starProjection Wᗮ.isIdempotentElem_starProjection)
  rw [add_apply, mul_apply_eq_comp, mul_apply_eq_comp, smul_apply] at hanti
  change (Vᗮ.starProjection + Wᗮ.starProjection) ((Vᗮ.starProjection - Wᗮ.starProjection) v) +
    (Vᗮ.starProjection - Wᗮ.starProjection) ((Vᗮ.starProjection + Wᗮ.starProjection) v) =
      (2 : ℝ) • ((Vᗮ.starProjection - Wᗮ.starProjection) v) at hanti
  rw [hv, map_smul] at hanti; rw [eq_sub_of_add_eq hanti, ← sub_smul]

private theorem subProj_sq_eigenvector {V W : Submodule ℝ F} {v : F} {lam : ℝ}
    (hv : (Vᗮ.starProjection + Wᗮ.starProjection) v = lam • v) :
    ((Vᗮ.starProjection - Wᗮ.starProjection) ^ 2) v = (lam * (2 - lam)) • v := by
  have hsub := congrArg (fun T : F →L[ℝ] F ↦ T v)
    (sub_sq_eq_add_mul_two_sub Vᗮ.isIdempotentElem_starProjection
      Wᗮ.isIdempotentElem_starProjection)
  rw [mul_apply_eq_comp, sub_apply, smul_apply, one_apply_eq_self] at hsub
  change ((Vᗮ.starProjection - Wᗮ.starProjection) ^ 2) v =
    (Vᗮ.starProjection + Wᗮ.starProjection)
      ((2 : ℝ) • v - (Vᗮ.starProjection + Wᗮ.starProjection) v) at hsub
  rw [hv, ← sub_smul, map_smul, hv, smul_smul, mul_comm (2 - lam)] at hsub; exact hsub

private theorem norm_sq_subProj_eigenvector {V W : Submodule ℝ F} {v : F} {lam : ℝ}
    (hv_norm : ‖v‖ = 1) (hv : (Vᗮ.starProjection + Wᗮ.starProjection) v = lam • v) :
    ‖(Vᗮ.starProjection - Wᗮ.starProjection) v‖ ^ 2 = lam * (2 - lam) := by
  have hD_sym : ((Vᗮ.starProjection - Wᗮ.starProjection : F →L[ℝ] F) : F →ₗ[ℝ] F).IsSymmetric :=
    Vᗮ.starProjection_isSymmetric.sub Wᗮ.starProjection_isSymmetric
  have hD2 : (Vᗮ.starProjection - Wᗮ.starProjection)
      ((Vᗮ.starProjection - Wᗮ.starProjection) v) =
        ((Vᗮ.starProjection - Wᗮ.starProjection) ^ 2) v := by simp [sq, mul_apply_eq_comp]
  have hsym : ⟪(Vᗮ.starProjection - Wᗮ.starProjection) v,
      (Vᗮ.starProjection - Wᗮ.starProjection) v⟫_ℝ =
      ⟪v, (Vᗮ.starProjection - Wᗮ.starProjection)
        ((Vᗮ.starProjection - Wᗮ.starProjection) v)⟫_ℝ := hD_sym v _
  rw [← real_inner_self_eq_norm_sq, hsym, hD2, subProj_sq_eigenvector hv, inner_smul_right,
    real_inner_self_eq_norm_sq, hv_norm, one_pow, mul_one]

private theorem twoByTwo_proj_quad {a₁ a₂ c sc τ e₀ d r α₀ β₀ s : ℝ}
    (ha₁₂_sum : a₁ + a₂ = 1) (ha₁₂_prod : a₁ * a₂ = c / 4) (hsc : sc ^ 2 = c)
    (hd : d = ((1 - 2 * τ) / 2) * sc) (hd_sq : d ^ 2 = (a₁ - e₀) * (a₂ - e₀))
    (hα₀ : α₀ = a₂ - e₀) (hβ₀ : β₀ = -d) (ha₂_gt : α₀ ≠ 0)
    (hr_sq : r ^ 2 = α₀ * (1 - 2 * e₀)) :
    (α₀ / r) * (a₁ * (α₀ / r) + s * (sc / 2) * (β₀ / r)) +
        (β₀ / r) * (s * (sc / 2) * (α₀ / r) + a₂ * (β₀ / r)) =
      (c / 2 - e₀ - s * ((1 - 2 * τ) / 2) * c) / (1 - 2 * e₀) := by
  have hsc_β : sc * β₀ = -((1 - 2 * τ) / 2) * c := by
    calc sc * β₀ = -((1 - 2 * τ) / 2) * sc ^ 2 := by rw [hβ₀, hd]; ring
      _ = -((1 - 2 * τ) / 2) * c := by rw [hsc]
  have hβ2 : β₀ ^ 2 = (a₁ - e₀) * α₀ := by rw [hβ₀, neg_sq, hd_sq, hα₀]
  have hnum : α₀ * (a₁ * α₀ + s * (sc / 2) * β₀) + β₀ * (s * (sc / 2) * α₀ + a₂ * β₀) =
      α₀ * (c / 2 - e₀ - s * ((1 - 2 * τ) / 2) * c) := by
    calc α₀ * (a₁ * α₀ + s * (sc / 2) * β₀) + β₀ * (s * (sc / 2) * α₀ + a₂ * β₀)
        = a₁ * α₀ ^ 2 + s * α₀ * (sc * β₀) + a₂ * β₀ ^ 2 := by ring
      _ = α₀ * (a₁ * α₀ - s * ((1 - 2 * τ) / 2) * c + a₂ * (a₁ - e₀)) := by
          rw [hsc_β, hβ2]; ring
      _ = α₀ * (2 * (a₁ * a₂) - (a₁ + a₂) * e₀ - s * ((1 - 2 * τ) / 2) * c) := by
          rw [hα₀]; ring
      _ = α₀ * (c / 2 - e₀ - s * ((1 - 2 * τ) / 2) * c) := by rw [ha₁₂_prod, ha₁₂_sum]; ring
  calc (α₀ / r) * (a₁ * (α₀ / r) + s * (sc / 2) * (β₀ / r)) +
        (β₀ / r) * (s * (sc / 2) * (α₀ / r) + a₂ * (β₀ / r))
      = (α₀ * (a₁ * α₀ + s * (sc / 2) * β₀) + β₀ * (s * (sc / 2) * α₀ + a₂ * β₀)) / r ^ 2 := by
        ring
    _ = (α₀ * (c / 2 - e₀ - s * ((1 - 2 * τ) / 2) * c)) / (α₀ * (1 - 2 * e₀)) := by
        rw [hnum, hr_sq]
    _ = (c / 2 - e₀ - s * ((1 - 2 * τ) / 2) * c) / (1 - 2 * e₀) :=
        mul_div_mul_left _ _ ha₂_gt

private theorem twoByTwo_eigenvector_algebra {μ c τ e₀ sc : ℝ} (hμ_lt : μ < 1)
    (hsc : sc ^ 2 = c) (hc_def : c = μ * (2 - μ))
    (he₀_sq : e₀ * (1 - e₀) = c * τ * (1 - τ)) (h12e_pos : 0 < 1 - 2 * e₀) :
    ∃ α β : ℝ, α ^ 2 + β ^ 2 = 1 ∧
      (μ / 2) * α + (((1 - 2 * τ) / 2) * sc) * β = e₀ * α ∧
      (((1 - 2 * τ) / 2) * sc) * α + ((2 - μ) / 2) * β = e₀ * β ∧
      α * ((μ / 2) * α + (sc / 2) * β) + β * ((sc / 2) * α + ((2 - μ) / 2) * β) =
        (c * τ - e₀) / (1 - 2 * e₀) ∧
      α * ((μ / 2) * α - (sc / 2) * β) + β * (-(sc / 2) * α + ((2 - μ) / 2) * β) =
        (c * (1 - τ) - e₀) / (1 - 2 * e₀) := by
  let a₁ : ℝ := μ / 2; let a₂ : ℝ := (2 - μ) / 2; let d : ℝ := ((1 - 2 * τ) / 2) * sc
  have ha₁₂_sum : a₁ + a₂ = 1 := by dsimp [a₁, a₂]; ring
  have ha₁₂_prod : a₁ * a₂ = c / 4 := by dsimp [a₁, a₂]; rw [hc_def]; ring
  have hd_sq : d ^ 2 = (a₁ - e₀) * (a₂ - e₀) := by
    have h1 : (a₁ - e₀) * (a₂ - e₀) = c / 4 - e₀ + e₀ ^ 2 := by
      calc (a₁ - e₀) * (a₂ - e₀) = a₁ * a₂ - (a₁ + a₂) * e₀ + e₀ ^ 2 := by ring
        _ = c / 4 - e₀ + e₀ ^ 2 := by rw [ha₁₂_prod, ha₁₂_sum, one_mul]
    have h3 : d ^ 2 = c / 4 - c * τ * (1 - τ) := by
      calc d ^ 2 = (((1 - 2 * τ) / 2) ^ 2) * sc ^ 2 := by dsimp [d]; ring
        _ = (((1 - 2 * τ) / 2) ^ 2) * c := by rw [hsc]
        _ = c / 4 - c * τ * (1 - τ) := by ring
    linarith [he₀_sq]
  have ha₂_gt : 0 < a₂ - e₀ := by
    have : 1 / 2 < a₂ := by dsimp [a₂]; linarith
    have : e₀ < 1 / 2 := by linarith
    linarith
  let r : ℝ := Real.sqrt ((a₂ - e₀) * (1 - 2 * e₀))
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (mul_pos ha₂_gt h12e_pos)
  have hr_sq : r ^ 2 = (a₂ - e₀) * (1 - 2 * e₀) := Real.sq_sqrt (mul_pos ha₂_gt h12e_pos).le
  let α₀ : ℝ := a₂ - e₀; let β₀ : ℝ := -d
  have hαβ₀ : α₀ ^ 2 + β₀ ^ 2 = r ^ 2 := by
    calc α₀ ^ 2 + β₀ ^ 2 = α₀ ^ 2 + (a₁ - e₀) * α₀ := by dsimp [β₀]; rw [neg_sq, hd_sq]
      _ = α₀ * (a₁ + a₂ - 2 * e₀) := by dsimp [α₀]; ring
      _ = r ^ 2 := by rw [ha₁₂_sum, hr_sq]
  have hP := twoByTwo_proj_quad ha₁₂_sum ha₁₂_prod hsc rfl hd_sq rfl rfl ha₂_gt.ne' hr_sq (s := 1)
  have hQ :=
    twoByTwo_proj_quad ha₁₂_sum ha₁₂_prod hsc rfl hd_sq rfl rfl ha₂_gt.ne' hr_sq (s := -1)
  refine ⟨α₀ / r, β₀ / r, ?_, ?_, ?_, ?_, ?_⟩
  · rw [div_pow, div_pow, ← add_div, hαβ₀, div_self (pow_ne_zero 2 hr_pos.ne')]
  · have hc1 : a₁ * α₀ + d * β₀ = e₀ * α₀ := by
      calc a₁ * α₀ + d * β₀ = a₁ * α₀ - d ^ 2 := by dsimp [β₀]; ring
        _ = a₁ * α₀ - (a₁ - e₀) * α₀ := by rw [hd_sq]
        _ = e₀ * α₀ := by ring
    calc a₁ * (α₀ / r) + d * (β₀ / r) = (a₁ * α₀ + d * β₀) / r := by ring
      _ = e₀ * (α₀ / r) := by rw [hc1]; ring
  · have hc2 : d * α₀ + a₂ * β₀ = e₀ * β₀ := by dsimp [α₀, β₀]; ring
    calc d * (α₀ / r) + a₂ * (β₀ / r) = (d * α₀ + a₂ * β₀) / r := by ring
      _ = e₀ * (β₀ / r) := by rw [hc2]; ring
  · convert hP using 1 <;> ring
  · convert hQ using 1 <;> ring

private theorem exists_closedForm_eigenvector_of_sumMinEig_lt_one {V W : Submodule ℝ F}
    (hVW : V ⊓ W = ⊥) (hV : V ≠ ⊥) (hμ : twoProjSumMinEig V W < 1) (τ : ℝ) :
    let c := twoProjConst V W
    let e₀ := (1 - Real.sqrt (1 - 4 * c * τ * (1 - τ))) / 2
    ∃ h : F, ‖h‖ = 1 ∧ twoProjOp V W τ h = e₀ • h ∧
      ‖Vᗮ.starProjection h‖ ^ 2 = (c * τ - e₀) / (1 - 2 * e₀) ∧
      ‖Wᗮ.starProjection h‖ ^ 2 = (c * (1 - τ) - e₀) / (1 - 2 * e₀) := by
  have := nontrivial_of_ne_bot hV
  set μ : ℝ := twoProjSumMinEig V W
  set c : ℝ := twoProjConst V W
  set e₀ : ℝ := (1 - Real.sqrt (1 - 4 * c * τ * (1 - τ))) / 2
  have hc_pos : 0 < c := twoProjConst_pos hVW hV
  have hc_lt_one : c < 1 := by
    have hc1 := twoProjConst_eq_one_sub_sq V W; linarith [sq_pos_of_pos (sub_pos.mpr hμ)]
  have hc_def : c = μ * (2 - μ) := twoProjConst_def V W
  obtain ⟨u, hu_norm, hu_eig⟩ := exists_unit_eigenvector_twoProjSumMinEig V W
  set P : F →L[ℝ] F := Vᗮ.starProjection; set Q : F →L[ℝ] F := Wᗮ.starProjection
  set S : F →L[ℝ] F := P + Q; set D : F →L[ℝ] F := P - Q; set w : F := D u
  have hSD_u : S w = (2 - μ) • w := sumProj_subProj_eigenvector hu_eig
  have huw : ⟪u, w⟫_ℝ = 0 := by
    have h1 : μ * ⟪u, w⟫_ℝ = ⟪S u, w⟫_ℝ := by rw [hu_eig, inner_smul_left, conj_trivial]
    have h2 : ⟪S u, w⟫_ℝ = ⟪u, S w⟫_ℝ := (sumProj_isSymmetric V W) u w
    have h3 : ⟪u, S w⟫_ℝ = (2 - μ) * ⟪u, w⟫_ℝ := by rw [hSD_u, inner_smul_right]
    exact (mul_eq_zero.mp (by linarith : (2 * μ - 2) * ⟪u, w⟫_ℝ = 0)).resolve_left (by linarith)
  have hD2_u : (D ^ 2) u = c • u := by rw [subProj_sq_eigenvector hu_eig, ← hc_def]
  have hw_norm : ‖w‖ = Real.sqrt c := by
    rw [← Real.sqrt_sq (norm_nonneg w), norm_sq_subProj_eigenvector hu_norm hu_eig, ← hc_def]
  have hsqrt_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc_pos
  have hsqrt_sq : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc_pos.le
  set e₁ : F := u; set e₂ : F := (Real.sqrt c)⁻¹ • w
  have he₁_norm : ‖e₁‖ = 1 := hu_norm
  have he₂_norm : ‖e₂‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsqrt_pos.le), hw_norm,
      inv_mul_cancel₀ hsqrt_pos.ne']
  have he₁₂ : ⟪e₁, e₂⟫_ℝ = 0 := by rw [inner_smul_right, show e₁ = u from rfl, huw, mul_zero]
  have hw_eq : w = Real.sqrt c • e₂ := by
    simp only [e₂, smul_smul, mul_inv_cancel₀ hsqrt_pos.ne', one_smul]
  have hDw : D w = c • e₁ := by
    have h2 : D w = (D ^ 2) u := by simp [w, sq, mul_apply_eq_comp]
    rw [h2, hD2_u]
  have hinv_c : (Real.sqrt c)⁻¹ * c = Real.sqrt c := by
    calc (Real.sqrt c)⁻¹ * c = (Real.sqrt c)⁻¹ * (Real.sqrt c * Real.sqrt c) := by
          rw [← sq, hsqrt_sq]
      _ = Real.sqrt c := by rw [← mul_assoc, inv_mul_cancel₀ hsqrt_pos.ne', one_mul]
  have hblock1 : ∀ a b : ℝ, (a • S + b • D) e₁ = (a * μ) • e₁ + (b * Real.sqrt c) • e₂ := by
    intro a b
    rw [add_apply, smul_apply, smul_apply, show S e₁ = μ • e₁ from hu_eig,
      show D e₁ = w from rfl, hw_eq, smul_smul, smul_smul]
  have hblock2 : ∀ a b : ℝ,
      (a • S + b • D) e₂ = (b * Real.sqrt c) • e₁ + (a * (2 - μ)) • e₂ := by
    intro a b
    rw [add_apply, smul_apply, smul_apply, show e₂ = (Real.sqrt c)⁻¹ • w from rfl,
      map_smul, map_smul, hSD_u, hDw, smul_smul, smul_smul, smul_smul, smul_smul, add_comm,
      mul_assoc b, hinv_c, mul_assoc a (Real.sqrt c)⁻¹ (2 - μ), mul_comm (Real.sqrt c)⁻¹ (2 - μ),
      ← mul_assoc a (2 - μ) _, smul_smul]
  have hP_eq : P = (1 / 2 : ℝ) • S + (1 / 2 : ℝ) • D := by
    ext z; rw [add_apply, smul_apply, smul_apply]; dsimp [P, S, D]
    rw [add_apply, sub_apply]; module
  have hQ_eq : Q = (1 / 2 : ℝ) • S + (-1 / 2 : ℝ) • D := by
    ext z; rw [add_apply, smul_apply, smul_apply]; dsimp [Q, S, D]
    rw [add_apply, sub_apply]; module
  have hPe₁ : P e₁ = (μ / 2) • e₁ + (Real.sqrt c / 2) • e₂ := by
    rw [hP_eq, hblock1]; congr 1 <;> congr 1 <;> ring
  have hPe₂ : P e₂ = (Real.sqrt c / 2) • e₁ + ((2 - μ) / 2) • e₂ := by
    rw [hP_eq, hblock2]; congr 1 <;> congr 1 <;> ring
  have hQe₁ : Q e₁ = (μ / 2) • e₁ - (Real.sqrt c / 2) • e₂ := by
    rw [hQ_eq, hblock1, sub_eq_add_neg, ← neg_smul]; congr 1 <;> congr 1 <;> ring
  have hQe₂ : Q e₂ = -(Real.sqrt c / 2) • e₁ + ((2 - μ) / 2) • e₂ := by
    rw [hQ_eq, hblock2]; congr 1 <;> congr 1 <;> ring
  have hAe₁ : twoProjOp V W τ e₁ = (μ / 2) • e₁ + (((1 - 2 * τ) / 2) * Real.sqrt c) • e₂ := by
    rw [twoProjOp_eq_add_sub, show Vᗮ.starProjection + Wᗮ.starProjection = S from rfl,
      show Vᗮ.starProjection - Wᗮ.starProjection = D from rfl, hblock1]
    congr 1; congr 1; ring
  have hAe₂ :
      twoProjOp V W τ e₂ = (((1 - 2 * τ) / 2) * Real.sqrt c) • e₁ + ((2 - μ) / 2) • e₂ := by
    rw [twoProjOp_eq_add_sub, show Vᗮ.starProjection + Wᗮ.starProjection = S from rfl,
      show Vᗮ.starProjection - Wᗮ.starProjection = D from rfl, hblock2]
    congr 1; congr 1; ring
  have hdiscr_pos : 0 < 1 - 4 * c * τ * (1 - τ) := discr_pos_of_lt_one hVW hV hc_lt_one τ
  have he₀_sq : e₀ * (1 - e₀) = c * τ * (1 - τ) := by
    have hs2 := Real.sq_sqrt hdiscr_pos.le; dsimp only [e₀]; nlinarith [hs2]
  have h12e₀_pos : 0 < 1 - 2 * e₀ := by
    rw [show 1 - 2 * e₀ = Real.sqrt (1 - 4 * c * τ * (1 - τ)) by dsimp only [e₀]; ring]
    exact Real.sqrt_pos.mpr hdiscr_pos
  obtain ⟨α, β, hαβ, hM1, hM2, hP_alg, hQ_alg⟩ :=
    twoByTwo_eigenvector_algebra hμ hsqrt_sq hc_def he₀_sq h12e₀_pos
  let h : F := α • e₁ + β • e₂
  refine ⟨h, ?_, ?_, ?_, ?_⟩
  · rw [← Real.sqrt_sq (norm_nonneg h), norm_sq_linComb he₁_norm he₂_norm he₁₂, hαβ,
      Real.sqrt_one]
  · calc twoProjOp V W τ h = α • twoProjOp V W τ e₁ + β • twoProjOp V W τ e₂ := by
          simp only [h, map_add, map_smul]
      _ = ((μ / 2) * α + (((1 - 2 * τ) / 2) * Real.sqrt c) * β) • e₁ +
          ((((1 - 2 * τ) / 2) * Real.sqrt c) * α + ((2 - μ) / 2) * β) • e₂ := by
          rw [hAe₁, hAe₂]; module
      _ = e₀ • h := by rw [hM1, hM2]; simp only [h]; module
  · have hPh : P h = ((μ / 2) * α + (Real.sqrt c / 2) * β) • e₁ +
        ((Real.sqrt c / 2) * α + ((2 - μ) / 2) * β) • e₂ := by
      simp only [h, map_add, map_smul, hPe₁, hPe₂]; module
    rw [← inner_starProjection_self Vᗮ h, show Vᗮ.starProjection h = P h from rfl, hPh,
      inner_linComb he₁_norm he₂_norm he₁₂, hP_alg]
  · have hQh : Q h = ((μ / 2) * α - (Real.sqrt c / 2) * β) • e₁ +
        (-(Real.sqrt c / 2) * α + ((2 - μ) / 2) * β) • e₂ := by
      simp only [h, map_add, map_smul, hQe₁, hQe₂]; module
    rw [← inner_starProjection_self Wᗮ h, show Wᗮ.starProjection h = Q h from rfl, hQh,
      inner_linComb he₁_norm he₂_norm he₁₂, hQ_alg]

private theorem orth_starProjection_eq_self_of_norm_sq {U : Submodule ℝ F} {v : F}
    (hv : ‖v‖ = 1) (hP : ‖Uᗮ.starProjection v‖ ^ 2 = 1) : Uᗮ.starProjection v = v := by
  have hpyth := Submodule.norm_sq_eq_add_norm_sq_starProjection v U; rw [hv, one_pow, hP] at hpyth
  have hU0 : U.starProjection v = 0 := by rw [← norm_eq_zero, ← sq_eq_zero_iff]; linarith
  have hsum := Submodule.starProjection_add_starProjection_orthogonal (K := U) v
  rw [hU0, zero_add] at hsum; exact hsum

/-- Closed-form formula for the minimal eigenvalue of `twoProjOp V W τ`:
`e(τ) = (1 - √(1 - 4 c τ (1 - τ))) / 2` for `τ ∈ [0, 1]`. -/
theorem twoProjMinEig_eq_closed_form {V W : Submodule ℝ F} (hVW : V ⊓ W = ⊥) (hV : V ≠ ⊥)
    (hW : W ≠ ⊥) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    twoProjMinEig V W τ =
      (1 - Real.sqrt (1 - 4 * twoProjConst V W * τ * (1 - τ))) / 2 := by
  have := nontrivial_of_ne_bot hV
  set μ : ℝ := twoProjSumMinEig V W; set c : ℝ := twoProjConst V W
  set e₀ : ℝ := (1 - Real.sqrt (1 - 4 * c * τ * (1 - τ))) / 2
  have hμ_le : μ ≤ 1 := twoProjSumMinEig_le_one hV
  have hc_def : c = μ * (2 - μ) := twoProjConst_def V W
  have he₀_le_half : e₀ ≤ 1 / 2 := by
    have : 0 ≤ Real.sqrt (1 - 4 * c * τ * (1 - τ)) := Real.sqrt_nonneg _
    dsimp only [e₀]; linarith
  have he₀_sq : e₀ * (1 - e₀) = c * τ * (1 - τ) := by
    have hs2 := Real.sq_sqrt (discr_nonneg hVW hV τ); dsimp only [e₀]; nlinarith [hs2]
  have hupper : twoProjMinEig V W τ ≤ e₀ := by
    rcases eq_or_lt_of_le hμ_le with hμ1 | hμ_lt
    · have hc1 : c = 1 := by rw [hc_def, hμ1]; norm_num
      have he₀_min : e₀ = min τ (1 - τ) := by
        dsimp only [e₀]
        rw [show 1 - 4 * c * τ * (1 - τ) = (1 - 2 * τ) ^ 2 by rw [hc1]; ring, Real.sqrt_sq_eq_abs]
        rcases le_total (1 - 2 * τ) 0 with h | h
        · rw [abs_of_nonpos h, min_eq_right (by linarith)]; ring
        · rw [abs_of_nonneg h, min_eq_left (by linarith)]; ring
      exact he₀_min ▸ twoProjMinEig_le_min hV hW hτ
    · obtain ⟨h, hh_norm, hh_eig, _, _⟩ :=
        exists_closedForm_eigenvector_of_sumMinEig_lt_one hVW hV hμ_lt τ
      have hle : twoProjMinEig V W τ ≤ ⟪h, twoProjOp V W τ h⟫_ℝ :=
        csInf_le (rayleigh_bddBelow _) ⟨h, hh_norm, rfl⟩
      rw [hh_eig, inner_smul_right, real_inner_self_eq_norm_sq, hh_norm, one_pow, mul_one] at hle
      exact hle
  have hlower : e₀ ≤ twoProjMinEig V W τ := by
    rcases eq_or_lt_of_le hτ.1 with rfl | hτ0
    · have he0 : twoProjMinEig V W 0 = 0 :=
        le_antisymm ((twoProjMinEig_le_min hV hW hτ).trans (by norm_num))
          (twoProjMinEig_nonneg V W hτ)
      have he₀0 : e₀ = 0 := by simp [e₀]
      linarith
    rcases eq_or_lt_of_le hτ.2 with rfl | hτ1
    · have he1 : twoProjMinEig V W 1 = 0 :=
        le_antisymm ((twoProjMinEig_le_min hV hW hτ).trans (by norm_num))
          (twoProjMinEig_nonneg V W hτ)
      have he₀1 : e₀ = 0 := by simp [e₀]
      linarith
    have hτ_prod : 0 < τ * (1 - τ) := mul_pos hτ0 (sub_pos.mpr hτ1)
    set e : ℝ := twoProjMinEig V W τ
    have he_le_half : e ≤ 1 / 2 := twoProjMinEig_le_half hV hW hτ
    obtain ⟨x, hx_norm, hx_eig⟩ := exists_unit_eigenvector_twoProjMinEig V W τ
    set P : F →L[ℝ] F := Vᗮ.starProjection; set Q : F →L[ℝ] F := Wᗮ.starProjection
    set S : F →L[ℝ] F := P + Q; set D : F →L[ℝ] F := P - Q
    have hD2_x : (τ * (1 - τ)) • ((D ^ 2) x) = (e * (1 - e)) • x := by
      have hcomp := congrArg (fun T : F →L[ℝ] F ↦ T x) (twoProjOp_comp_one_sub V W τ)
      rw [mul_apply_eq_comp, sub_apply, one_apply_eq_self, smul_apply] at hcomp
      change twoProjOp V W τ (x - twoProjOp V W τ x) = (τ * (1 - τ)) • (D ^ 2) x at hcomp
      have hx1 : x - twoProjOp V W τ x = (1 - e) • x := by rw [hx_eig, sub_smul, one_smul]
      rw [hx1, map_smul, hx_eig, smul_smul] at hcomp; rw [← hcomp]; module
    have hD2_inner : (τ * (1 - τ)) * ⟪x, (D ^ 2) x⟫_ℝ = e * (1 - e) := by
      calc (τ * (1 - τ)) * ⟪x, (D ^ 2) x⟫_ℝ = ⟪x, (τ * (1 - τ)) • (D ^ 2) x⟫_ℝ := by
            rw [inner_smul_right]
        _ = ⟪x, (e * (1 - e)) • x⟫_ℝ := by rw [hD2_x]
        _ = e * (1 - e) := by
            rw [inner_smul_right, real_inner_self_eq_norm_sq, hx_norm, one_pow, mul_one]
    set n : ℕ := Module.finrank ℝ F; have hn : Module.finrank ℝ F = n := rfl
    have hS : (S : F →ₗ[ℝ] F).IsSymmetric := sumProj_isSymmetric V W
    let b := hS.eigenvectorBasis hn; let lam := hS.eigenvalues hn
    have hD2_repr :
        ⟪x, (D ^ 2) x⟫_ℝ = ∑ i : Fin n, (b.repr x i) ^ 2 * (lam i * (2 - lam i)) := by
      have hD2_xsum : (D ^ 2) x = ∑ i : Fin n, (b.repr x i * (lam i * (2 - lam i))) • b i := by
        conv_lhs => rw [← b.sum_repr x]
        rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hD2_bi : (D ^ 2) (b i) = (lam i * (2 - lam i)) • b i :=
          subProj_sq_eigenvector (hS.apply_eigenvectorBasis hn i)
        rw [map_smul, hD2_bi, smul_smul]
      rw [hD2_xsum, inner_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hrep : ⟪x, b i⟫_ℝ = b.repr x i := by rw [real_inner_comm, ← b.repr_apply_apply x i]
      rw [inner_smul_right, hrep]; ring
    have hterm_ge :
        ∀ i : Fin n, (b.repr x i) ^ 2 * c ≤ (b.repr x i) ^ 2 * (lam i * (2 - lam i)) := by
      intro i
      have hbi_norm : ‖b i‖ = 1 := b.norm_eq_one i
      have hSbi : S (b i) = lam i • b i := hS.apply_eigenvectorBasis hn i
      have hlam_eq : lam i = ‖P (b i)‖ ^ 2 + ‖Q (b i)‖ ^ 2 := by
        have h1 : lam i = ⟪b i, S (b i)⟫_ℝ := by
          rw [hSbi, inner_smul_right, real_inner_self_eq_norm_sq, hbi_norm, one_pow, mul_one]
        rw [h1, show S = P + Q from rfl, add_apply, inner_add_right, inner_starProjection_self,
          inner_starProjection_self]
      have hP_le : ‖P (b i)‖ ^ 2 ≤ 1 := by
        have h1 := Submodule.norm_starProjection_apply_le Vᗮ (b i); rw [hbi_norm] at h1
        nlinarith [norm_nonneg (P (b i))]
      have hQ_le : ‖Q (b i)‖ ^ 2 ≤ 1 := by
        have h1 := Submodule.norm_starProjection_apply_le Wᗮ (b i); rw [hbi_norm] at h1
        nlinarith [norm_nonneg (Q (b i))]
      rcases eq_or_lt_of_le (by linarith : lam i ≤ 2) with h2 | hlt2
      · have hP_fix :=
          orth_starProjection_eq_self_of_norm_sq hbi_norm (by linarith : ‖P (b i)‖ ^ 2 = 1)
        have hQ_fix :=
          orth_starProjection_eq_self_of_norm_sq hbi_norm (by linarith : ‖Q (b i)‖ ^ 2 = 1)
        have hA_fix : twoProjOp V W τ (b i) = b i := by
          rw [twoProjOp_apply, hP_fix, hQ_fix]; module
        have hcoeff_eq : b.repr x i = e * b.repr x i := by
          calc b.repr x i = ⟪b i, x⟫_ℝ := b.repr_apply_apply x i
            _ = ⟪twoProjOp V W τ (b i), x⟫_ℝ := by rw [hA_fix]
            _ = ⟪b i, twoProjOp V W τ x⟫_ℝ := (twoProjOp_isSymmetric V W τ) (b i) x
            _ = e * b.repr x i := by rw [hx_eig, inner_smul_right, b.repr_apply_apply x i]
        have hcoeff0 : b.repr x i = 0 :=
          (mul_eq_zero.mp (by linarith : (1 - e) * b.repr x i = 0)).resolve_left (by linarith)
        simp [hcoeff0]
      · refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        have hlam_ge_μ : μ ≤ lam i := by
          have hle : twoProjSumMinEig V W ≤ ⟪b i, S (b i)⟫_ℝ :=
            csInf_le (rayleigh_bddBelow _) ⟨b i, hbi_norm, rfl⟩
          rw [hlam_eq]
          rw [show S = P + Q from rfl, add_apply, inner_add_right, inner_starProjection_self,
            inner_starProjection_self] at hle
          exact hle
        rcases le_or_gt (lam i) 1 with hle1 | hgt1
        · have hsq : (1 - lam i) ^ 2 ≤ (1 - μ) ^ 2 := by nlinarith [hlam_ge_μ, hμ_le, hle1]
          rw [hc_def]; linarith
        · set wi : F := D (b i)
          have hS_wi : S wi = (2 - lam i) • wi := sumProj_subProj_eigenvector hSbi
          have hwi_norm_sq : ‖wi‖ ^ 2 = lam i * (2 - lam i) :=
            norm_sq_subProj_eigenvector hbi_norm hSbi
          have hwi_ne : wi ≠ 0 := fun h0 ↦ by
            rw [h0, norm_zero, zero_pow two_ne_zero] at hwi_norm_sq; nlinarith
          let wi' : F := ‖wi‖⁻¹ • wi
          have hwi'_norm : ‖wi'‖ = 1 := norm_smul_inv_norm hwi_ne
          have hSwi' : S wi' = (2 - lam i) • wi' := by
            dsimp [wi']; rw [map_smul, hS_wi, smul_comm]
          have h2lam_ge_μ : μ ≤ 2 - lam i := by
            have hle : twoProjSumMinEig V W ≤ ⟪wi', S wi'⟫_ℝ :=
              csInf_le (rayleigh_bddBelow _) ⟨wi', hwi'_norm, rfl⟩
            rw [hSwi', inner_smul_right, real_inner_self_eq_norm_sq, hwi'_norm, one_pow,
              mul_one] at hle
            exact hle
          have hsq : (1 - lam i) ^ 2 ≤ (1 - μ) ^ 2 := by nlinarith [h2lam_ge_μ, hμ_le, hgt1]
          rw [hc_def]; linarith
    have hsum1 : ∑ i : Fin n, (b.repr x i) ^ 2 = 1 := by
      rw [← EuclideanSpace.real_norm_sq_eq (b.repr x), b.repr.norm_map x, hx_norm, one_pow]
    have hc_le_D2 : c ≤ ⟪x, (D ^ 2) x⟫_ℝ := by
      calc c = (∑ i : Fin n, (b.repr x i) ^ 2) * c := by rw [hsum1, one_mul]
        _ = ∑ i : Fin n, (b.repr x i) ^ 2 * c := Finset.sum_mul ..
        _ ≤ ∑ i : Fin n, (b.repr x i) ^ 2 * (lam i * (2 - lam i)) :=
            Finset.sum_le_sum fun i _ ↦ hterm_ge i
        _ = ⟪x, (D ^ 2) x⟫_ℝ := hD2_repr.symm
    have hc_prod : c * τ * (1 - τ) ≤ e * (1 - e) := by
      rw [← hD2_inner, mul_assoc, mul_comm c (τ * (1 - τ))]
      exact mul_le_mul_of_nonneg_left hc_le_D2 hτ_prod.le
    have hsq_le : (1 / 2 - e) ^ 2 ≤ (1 / 2 - e₀) ^ 2 := by linarith [he₀_sq]
    nlinarith
  exact le_antisymm hupper hlower

/-- Quadratic eigenvalue identity `e(τ)(1 - e(τ)) = c τ (1 - τ)` for `τ ∈ [0, 1]`. -/
theorem twoProjMinEig_mul_one_sub {V W : Submodule ℝ F} (hVW : V ⊓ W = ⊥) (hV : V ≠ ⊥)
    (hW : W ≠ ⊥) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    twoProjMinEig V W τ * (1 - twoProjMinEig V W τ) = twoProjConst V W * τ * (1 - τ) := by
  rw [twoProjMinEig_eq_closed_form hVW hV hW hτ]
  nlinarith [Real.sq_sqrt (discr_nonneg hVW hV τ)]

/-- Strict inequality `e(τ) < 1 / 2` for all `τ ∈ [0, 1]` whenever `c < 1`. -/
theorem twoProjMinEig_lt_half_of_const_lt_one {V W : Submodule ℝ F} (hVW : V ⊓ W = ⊥)
    (hV : V ≠ ⊥) (hW : W ≠ ⊥) (hc : twoProjConst V W < 1) {τ : ℝ}
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) : twoProjMinEig V W τ < 1 / 2 := by
  rw [twoProjMinEig_eq_closed_form hVW hV hW hτ]
  linarith [Real.sqrt_pos.mpr (discr_pos_of_lt_one hVW hV hc τ)]

/-- Existence of a unit minimal eigenvector `h` of `twoProjOp V W τ` orthogonal to `Vᗮ ⊓ Wᗮ`, with
exact closed-form norms `‖P_{V⊥} h‖^2` and `‖P_{W⊥} h‖^2` when `c < 1` and `τ ∈ (0, 1)`. -/
theorem exists_minEigenvector_twoProjOp {V W : Submodule ℝ F} (hVW : V ⊓ W = ⊥) (hV : V ≠ ⊥)
    (hW : W ≠ ⊥) (hc : twoProjConst V W < 1) {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ h : F, ‖h‖ = 1 ∧ twoProjOp V W τ h = twoProjMinEig V W τ • h ∧
      h ∈ (Vᗮ ⊓ Wᗮ)ᗮ ∧
      ‖Vᗮ.starProjection h‖ ^ 2 =
        twoProjMinEig V W τ * (τ - twoProjMinEig V W τ) /
          ((1 - τ) * (1 - 2 * twoProjMinEig V W τ)) ∧
      ‖Wᗮ.starProjection h‖ ^ 2 =
        twoProjMinEig V W τ * (1 - τ - twoProjMinEig V W τ) /
          (τ * (1 - 2 * twoProjMinEig V W τ)) := by
  have hτ_icc : τ ∈ Set.Icc (0 : ℝ) 1 := ⟨hτ.1.le, hτ.2.le⟩
  have hμ : twoProjSumMinEig V W < 1 := by
    rw [twoProjSumMinEig_lt_one_iff hVW hV, ← twoProjConst_lt_one_iff hVW hV]; exact hc
  have he_eq := twoProjMinEig_eq_closed_form hVW hV hW hτ_icc
  obtain ⟨h, hh_norm, hh_eig, hh_P, hh_Q⟩ :=
    exists_closedForm_eigenvector_of_sumMinEig_lt_one hVW hV hμ τ
  rw [← he_eq] at hh_eig hh_P hh_Q
  set e : ℝ := twoProjMinEig V W τ
  have he_lt : e < 1 / 2 := twoProjMinEig_lt_half_of_const_lt_one hVW hV hW hc hτ_icc
  have h12e_ne : 1 - 2 * e ≠ 0 := by linarith
  have h1τ_ne : 1 - τ ≠ 0 := sub_ne_zero.mpr hτ.2.ne'
  have hτ_ne : τ ≠ 0 := hτ.1.ne'
  have he_sq : e * (1 - e) = twoProjConst V W * τ * (1 - τ) :=
    twoProjMinEig_mul_one_sub hVW hV hW hτ_icc
  have hh_orth : h ∈ (Vᗮ ⊓ Wᗮ)ᗮ := by
    rw [Submodule.mem_orthogonal]; intro z hz
    obtain ⟨hzV, hzW⟩ := Submodule.mem_inf.mp hz
    have hAz : twoProjOp V W τ z = z := by
      rw [twoProjOp_apply, Submodule.starProjection_eq_self_iff.mpr hzV,
        Submodule.starProjection_eq_self_iff.mpr hzW]; module
    have hinner : ⟪z, h⟫_ℝ = e * ⟪z, h⟫_ℝ := by
      calc ⟪z, h⟫_ℝ = ⟪twoProjOp V W τ z, h⟫_ℝ := by rw [hAz]
        _ = ⟪z, twoProjOp V W τ h⟫_ℝ := (twoProjOp_isSymmetric V W τ) z h
        _ = e * ⟪z, h⟫_ℝ := by rw [hh_eig, inner_smul_right]
    exact (mul_eq_zero.mp (by linarith : (1 - e) * ⟪z, h⟫_ℝ = 0)).resolve_left (by linarith)
  have hP_formula : ‖Vᗮ.starProjection h‖ ^ 2 = e * (τ - e) / ((1 - τ) * (1 - 2 * e)) := by
    rw [hh_P, div_eq_div_iff h12e_ne (mul_ne_zero h1τ_ne h12e_ne)]
    calc (twoProjConst V W * τ - e) * ((1 - τ) * (1 - 2 * e))
        = (twoProjConst V W * τ * (1 - τ) - e * (1 - τ)) * (1 - 2 * e) := by ring
      _ = (e * (1 - e) - e * (1 - τ)) * (1 - 2 * e) := by rw [he_sq]
      _ = e * (τ - e) * (1 - 2 * e) := by ring
  have hQ_formula : ‖Wᗮ.starProjection h‖ ^ 2 = e * (1 - τ - e) / (τ * (1 - 2 * e)) := by
    rw [hh_Q, div_eq_div_iff h12e_ne (mul_ne_zero hτ_ne h12e_ne)]
    calc (twoProjConst V W * (1 - τ) - e) * (τ * (1 - 2 * e))
        = (twoProjConst V W * τ * (1 - τ) - e * τ) * (1 - 2 * e) := by ring
      _ = (e * (1 - e) - e * τ) * (1 - 2 * e) := by rw [he_sq]
      _ = e * (1 - τ - e) * (1 - 2 * e) := by ring
  exact ⟨h, hh_norm, hh_eig, hh_orth, hP_formula, hQ_formula⟩

end ClosedForm

end Papers.arxiv_2609_38749
