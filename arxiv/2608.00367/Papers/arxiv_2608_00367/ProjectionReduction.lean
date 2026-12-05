module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James M. Hyman, "Sylvester's Theorem and
   Reduced Linear Systems: From Three-Factor Products to Small Dynamical Models",
   arXiv:2608.00367 (v1), https://arxiv.org/abs/2608.00367v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Papers.arxiv_2608_00367.ODEReduction
public import Papers.arxiv_2608_00367.ThreeFactors
public import TauCeti.Analysis.Matrix.L2OpNorm

import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Papers.arxiv_2608_00367.Sylvester

/-!
# Petrov–Galerkin Projection, Invariant-Subspace Reduction, and Failure/Repair Examples

This module formalizes Section 11 (Theorem 11.1, Example 11.2) and Exercise 14.13 of
`arXiv:2608.00367v1` bridging exact three-factor operators and projection-based model reduction:

* Petrov–Galerkin residual derivation (`§11.1`): under biorthogonality `W * T = 1`, the residual
  orthogonality condition `W *ᵥ (T *ᵥ y' - L *ᵥ (T *ᵥ y)) = 0` is equivalent to the projected
  reduced ODE `y' = (W * L * T) *ᵥ y`.
* Lifted reduced operator `L_tilde = T * (W * L * T) * W` (`§11.2`): exact characteristic
  polynomial `L_tilde.charpoly = X ^ (card m - card n) * (W * L * T).charpoly`, scalar determinant
  identity, and exact nonzero spectrum agreement.
* Theorem 11.1 (`thm:invariant-subspace-reduction`): if `W * T = 1` and `L * T = T * S`, then
  `W * L * T = S` and every trajectory of `x' = L *ᵥ x` starting at `x 0 = T *ᵥ y₀` satisfies
  `x t = T *ᵥ (exp (t • S) *ᵥ y₀)`.
* Invariance residual `R = L * T - T * (W * L * T)` (`§11.4`): `R = 0 ↔ L * T = T * (W * L * T)`,
  and when `W * T = 1` and `R = 0`, every eigenvector of `W * L * T` lifts via `T` to an
  eigenvector of `L` with the same eigenvalue, and `(W * L * T).charpoly ∣ L.charpoly`.
* Example 11.2 (`ex:projection-failure`): explicit `3 × 3` upper-triangular operator `L` with
  spectrum `{-1, -2, 1}` whose Petrov–Galerkin projection onto `odeExT` has spectrum `{-1, -4}`
  (losing the growing mode `1` and introducing spurious `-4`), exact invariance residual
  `R = ![![0, 0], ![0, 0], ![4, 6]]` of rank `1` and Frobenius norm `2√13`, and repaired trial
  space `T' = ![![1, 0], ![0, 1], ![0, 0]]` achieving `R' = 0` and exact eigenvalues `{-1, -2}`
  while still omitting the growing eigenvector `(-1, -1, 3)`.
* Exercise 14.13 (`ex:projection-invariance`): for `L : Matrix (Fin 4) (Fin 4) ℝ` and orthonormal
  `T : Matrix (Fin 4) (Fin 2) ℝ` (`Tᵀ * T = 1`, `W = Tᵀ`, `L_r = W * L * T`), parts (a)–(c):
  nonzero spectral identity for `T * L_r * W` and `L_r`, explicit `4 × 4` counterexample where an
  eigenvalue of `L_r` is not an eigenvalue of `L`, and exact eigenvalue inclusion under
  `L * T = T * L_r`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `petrovGalerkin_residual_iff`, `petrovGalerkin_ode_iff`.
* `lifted_reduced_charpoly`, `lifted_reduced_det_sub_eq`,
  `lifted_reduced_rootMultiplicity_of_ne_zero`, `lifted_reduced_isRoot_iff`.
* `invariant_subspace_reduction`.
* `invarianceResidual`, `invarianceResidual_def`, `invarianceResidual_eq_zero_iff`,
  `eigenvector_of_invarianceResidual_zero`, `charpoly_dvd_of_invarianceResidual_zero`.
* `projExL`, `projExLr`, `projExLtilde`, `projExR`, `projExT'`, `projExLr'`,
  `projExL_def`, `projExLr_def`, `projExLtilde_def`, `projExR_def`, `projExT'_def`,
  `projExLr'_def`, `projEx_failure`, `projEx_residual_frobenius_norm`, `projEx_repair`.
* `exercise_projection_invariance_part_a`, `exercise_projection_invariance_part_b`,
  `exercise_projection_invariance_part_c`.

## Source correspondence

- `hyman2026sylvester.tex` (`arXiv:2608.00367v1`):
  - `\label{eq:projection-residual}`–`\label{eq:projected-operator}`:
    `petrovGalerkin_residual_iff`, `petrovGalerkin_ode_iff`.
  - `\label{eq:lifted-reduced-operator}`–`\label{eq:exact-lifted-spectrum}`:
    `lifted_reduced_charpoly`, `lifted_reduced_det_sub_eq`,
    `lifted_reduced_rootMultiplicity_of_ne_zero`, `lifted_reduced_isRoot_iff`.
  - `\label{thm:invariant-subspace-reduction}`,
    `\label{eq:invariance-condition}`–`\label{eq:invariant-exact-solution}`:
    `invariant_subspace_reduction`.
  - `\label{eq:invariance-residual}`: `invarianceResidual`, `invarianceResidual_eq_zero_iff`,
    `eigenvector_of_invarianceResidual_zero`, `charpoly_dvd_of_invarianceResidual_zero`.
  - `\label{ex:projection-failure}`,
    `\label{eq:projection-example-L}`–`\label{eq:projection-example-good}`:
    `projExL`, `projExLr`, `projExLtilde`, `projExR`, `projExT'`, `projExLr'`, `projEx_failure`,
    `projEx_residual_frobenius_norm`, `projEx_repair`.
  - `\label{ex:projection-invariance}`: `exercise_projection_invariance_part_a`,
    `exercise_projection_invariance_part_b`, `exercise_projection_invariance_part_c`.

## Formalization Notes

None.
-/

public section

open Matrix Polynomial
open scoped Matrix.Norms.L2Operator

namespace Papers.arxiv_2608_00367

/-! ### Section 11.1–11.2: Petrov–Galerkin Projection and Lifted Reduced Operator -/

section PetrovGalerkin

variable {m n R F : Type*} [Fintype m] [Fintype n]

/-- **Petrov–Galerkin residual equation**: under `W * T = 1`, the projected residual
`W *ᵥ (T *ᵥ v - L *ᵥ (T *ᵥ y))` vanishes if and only if `v = (W * L * T) *ᵥ y`. -/
theorem petrovGalerkin_residual_iff [Ring R] [DecidableEq n]
    (L : Matrix m m R) (T : Matrix m n R) (W : Matrix n m R) (hWT : W * T = 1)
    (y v : n → R) :
    W *ᵥ (T *ᵥ v - L *ᵥ (T *ᵥ y)) = 0 ↔ v = (W * L * T) *ᵥ y := by
  have hW : W *ᵥ (T *ᵥ v - L *ᵥ (T *ᵥ y)) = v - (W * L * T) *ᵥ y := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hWT, Matrix.one_mulVec,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [hW, sub_eq_zero]

/-- ODE form of the Petrov–Galerkin condition: under `W * T = 1`, for a differentiable curve
`y : ℝ → n → 𝕜` with derivative `y'`, `W *ᵥ (T *ᵥ y' - L *ᵥ (T *ᵥ y t)) = 0` holds iff
`HasDerivAt y ((W * L * T) *ᵥ y t) t`. -/
theorem petrovGalerkin_ode_iff {𝕜 : Type*} [RCLike 𝕜] [DecidableEq n]
    (L : Matrix m m 𝕜) (T : Matrix m n 𝕜) (W : Matrix n m 𝕜) (hWT : W * T = 1)
    (y : ℝ → n → 𝕜) (y' : n → 𝕜) (t : ℝ) (hy : HasDerivAt y y' t) :
    W *ᵥ (T *ᵥ y' - L *ᵥ (T *ᵥ y t)) = 0 ↔ HasDerivAt y ((W * L * T) *ᵥ y t) t := by
  rw [petrovGalerkin_residual_iff L T W hWT (y t) y']
  exact ⟨fun h ↦ h ▸ hy, fun h ↦ hy.unique h⟩

/-- **Characteristic polynomial of the lifted reduced operator**: when `W * T = 1` and
`card n ≤ card m`,
`(T * (W * L * T) * W).charpoly = X ^ (card m - card n) * (W * L * T).charpoly`. -/
theorem lifted_reduced_charpoly [CommRing R] [DecidableEq m] [DecidableEq n]
    (L : Matrix m m R) (T : Matrix m n R) (W : Matrix n m R) (hWT : W * T = 1)
    (hmn : Fintype.card n ≤ Fintype.card m) :
    (T * (W * L * T) * W).charpoly =
      Polynomial.X ^ (Fintype.card m - Fintype.card n) * (W * L * T).charpoly := by
  have h := (threeFactor_charpoly T (W * L * T) W hmn).1
  rwa [hWT, Matrix.one_mul] at h

/-- Scalar determinant identity for the lifted reduced operator `T * (W * L * T) * W`. -/
theorem lifted_reduced_det_sub_eq [CommRing R] [DecidableEq m] [DecidableEq n]
    (L : Matrix m m R) (T : Matrix m n R) (W : Matrix n m R) (hWT : W * T = 1) (lam : R)
    (hmn : Fintype.card n ≤ Fintype.card m) :
    Matrix.det (lam • (1 : Matrix m m R) - T * (W * L * T) * W) =
      lam ^ (Fintype.card m - Fintype.card n) *
        Matrix.det (lam • (1 : Matrix n n R) - W * L * T) := by
  have h := (threeFactor_det_sub_eq T (W * L * T) W hmn lam).1
  rwa [hWT, Matrix.one_mul] at h

/-- Exact nonzero algebraic multiplicity agreement between `T * (W * L * T) * W` and `W * L * T`. -/
theorem lifted_reduced_rootMultiplicity_of_ne_zero [Field F] [DecidableEq m] [DecidableEq n]
    (L : Matrix m m F) (T : Matrix m n F) (W : Matrix n m F) (hWT : W * T = 1) {lam : F}
    (hlam : lam ≠ 0) :
    (T * (W * L * T) * W).charpoly.rootMultiplicity lam =
      (W * L * T).charpoly.rootMultiplicity lam := by
  have h := (threeFactor_rootMultiplicity_of_ne_zero T (W * L * T) W hlam).1
  rwa [hWT, Matrix.one_mul] at h

/-- Exact nonzero eigenvalue equivalence between `T * (W * L * T) * W` and `W * L * T`. -/
theorem lifted_reduced_isRoot_iff [Field F] [DecidableEq m] [DecidableEq n]
    (L : Matrix m m F) (T : Matrix m n F) (W : Matrix n m F) (hWT : W * T = 1) {lam : F}
    (hlam : lam ≠ 0) :
    (T * (W * L * T) * W).charpoly.IsRoot lam ↔ (W * L * T).charpoly.IsRoot lam := by
  have hm := lifted_reduced_rootMultiplicity_of_ne_zero L T W hWT hlam
  rw [← Polynomial.rootMultiplicity_pos (Matrix.charpoly_monic _).ne_zero,
    ← Polynomial.rootMultiplicity_pos (Matrix.charpoly_monic _).ne_zero, hm]

end PetrovGalerkin

/-! ### Section 11.3–11.4: Exact Invariant-Subspace Reduction and Invariance Residual -/

section InvariantSubspace

attribute [local instance] Matrix.l2OpNormedAlgebraReal

variable {m n R F 𝕜 : Type*} [Fintype m] [Fintype n]

private noncomputable def mulVecLeftCLM' [RCLike 𝕜] (A : Matrix m n 𝕜) :
    (n → 𝕜) →L[ℝ] (m → 𝕜) :=
  let L : (n → 𝕜) →ₗ[ℝ] (m → 𝕜) :=
    { toFun := fun v ↦ A *ᵥ v
      map_add' := fun u v ↦ Matrix.mulVec_add A u v
      map_smul' := fun r v ↦ by
        change A *ᵥ (r • v) = r • (A *ᵥ v)
        rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), RCLike.real_smul_eq_coe_smul (K := 𝕜),
          Matrix.mulVec_smul] }
  L.toContinuousLinearMap

/-- **Exact invariant-subspace reduction**: if `W * T = 1` and `L * T = T * S`, then the projected
matrix equals `W * L * T = S`, and for every initial state `x 0 = T *ᵥ y₀`, the unique full
solution of `x' = L *ᵥ x` is `x t = T *ᵥ (exp (t • S) *ᵥ y₀)`. -/
theorem invariant_subspace_reduction [RCLike 𝕜] [DecidableEq n]
    (L : Matrix m m 𝕜) (T : Matrix m n 𝕜) (W : Matrix n m 𝕜) (S : Matrix n n 𝕜)
    (hWT : W * T = 1) (hLT : L * T = T * S) :
    W * L * T = S ∧
    ∀ (y₀ : n → 𝕜) (x : ℝ → m → 𝕜),
      x 0 = T *ᵥ y₀ → (∀ t : ℝ, HasDerivAt x (L *ᵥ x t) t) →
        ∀ t : ℝ, x t = T *ᵥ (NormedSpace.exp ((t : 𝕜) • S) *ᵥ y₀) := by
  classical
  have hproj : W * L * T = S := by
    calc
      W * L * T = W * (L * T) := Matrix.mul_assoc W L T
      _ = W * (T * S) := by rw [hLT]
      _ = (W * T) * S := (Matrix.mul_assoc W T S).symm
      _ = S := by rw [hWT, Matrix.one_mul]
  refine ⟨hproj, fun y₀ x hx0 hx t ↦ ?_⟩
  let z : ℝ → m → 𝕜 := fun s ↦ T *ᵥ (NormedSpace.exp ((s : 𝕜) • S) *ᵥ y₀)
  have hz0 : z 0 = T *ᵥ y₀ := by simp [z]
  have hz_deriv : ∀ s : ℝ, HasDerivAt z (L *ᵥ z s) s := by
    intro s
    have hd := (mulVecLeftCLM' T).hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_exp_smul_mulVec S y₀ s)
    refine hd.congr_deriv ?_
    change T *ᵥ (S *ᵥ (NormedSpace.exp ((s : 𝕜) • S) *ᵥ y₀)) =
      L *ᵥ (T *ᵥ (NormedSpace.exp ((s : 𝕜) • S) *ᵥ y₀))
    rw [Matrix.mulVec_mulVec (NormedSpace.exp ((s : 𝕜) • S) *ᵥ y₀) T S,
      Matrix.mulVec_mulVec (NormedSpace.exp ((s : 𝕜) • S) *ᵥ y₀) L T, hLT]
  have h1 := eq_exp_smul_mulVec_of_hasDerivAt L (T *ᵥ y₀) x hx0 hx t
  have h2 := eq_exp_smul_mulVec_of_hasDerivAt L (T *ᵥ y₀) z hz0 hz_deriv t
  exact h1.trans h2.symm

/-- The **invariance residual** `R = L * T - T * (W * L * T)` measuring departure of `range T` from
`L`-invariance. -/
def invarianceResidual [Ring R] (L : Matrix m m R) (T : Matrix m n R) (W : Matrix n m R) :
    Matrix m n R :=
  L * T - T * (W * L * T)

/-- Definitional expansion of `invarianceResidual`. -/
theorem invarianceResidual_def [Ring R] (L : Matrix m m R) (T : Matrix m n R) (W : Matrix n m R) :
    invarianceResidual L T W = L * T - T * (W * L * T) := by rfl

/-- The invariance residual vanishes if and only if `L * T = T * (W * L * T)`. -/
theorem invarianceResidual_eq_zero_iff [Ring R]
    (L : Matrix m m R) (T : Matrix m n R) (W : Matrix n m R) :
    invarianceResidual L T W = 0 ↔ L * T = T * (W * L * T) :=
  sub_eq_zero

/-- When `W * T = 1` and the invariance residual vanishes, every eigenvector `v ≠ 0` of the
projected matrix `W * L * T` lifts via `T` to a nonzero eigenvector `T *ᵥ v` of `L` with the same
eigenvalue. -/
theorem eigenvector_of_invarianceResidual_zero [Field F] [DecidableEq n]
    (L : Matrix m m F) (T : Matrix m n F) (W : Matrix n m F)
    (hWT : W * T = 1) (hR : invarianceResidual L T W = 0)
    {μ : F} {v : n → F} (hv : v ≠ 0) (heig : (W * L * T) *ᵥ v = μ • v) :
    T *ᵥ v ≠ 0 ∧ L *ᵥ (T *ᵥ v) = μ • (T *ᵥ v) := by
  have hLT : L * T = T * (W * L * T) := (invarianceResidual_eq_zero_iff L T W).mp hR
  refine ⟨fun hTv ↦ hv ?_, ?_⟩
  · calc
      v = (1 : Matrix n n F) *ᵥ v := (Matrix.one_mulVec v).symm
      _ = (W * T) *ᵥ v := by rw [hWT]
      _ = W *ᵥ (T *ᵥ v) := (Matrix.mulVec_mulVec v W T).symm
      _ = 0 := by rw [hTv, Matrix.mulVec_zero]
  · calc
      L *ᵥ (T *ᵥ v) = (L * T) *ᵥ v := Matrix.mulVec_mulVec v L T
      _ = (T * (W * L * T)) *ᵥ v := by rw [hLT]
      _ = T *ᵥ ((W * L * T) *ᵥ v) := (Matrix.mulVec_mulVec v T (W * L * T)).symm
      _ = T *ᵥ (μ • v) := by rw [heig]
      _ = μ • (T *ᵥ v) := Matrix.mulVec_smul T μ v

/-- **Characteristic polynomial divisibility under vanishing invariance residual**: when
`W * T = 1` and `invarianceResidual L T W = 0`, the characteristic polynomial of the projected
matrix `W * L * T` divides the characteristic polynomial of `L` (so every eigenvalue of `W * L * T`
in any extension field is an eigenvalue of `L` with at least the same algebraic multiplicity). -/
theorem charpoly_dvd_of_invarianceResidual_zero [Field F] [DecidableEq m] [DecidableEq n]
    (L : Matrix m m F) (T : Matrix m n F) (W : Matrix n m F)
    (hWT : W * T = 1) (hR : invarianceResidual L T W = 0) :
    (W * L * T).charpoly ∣ L.charpoly := by
  have hLT : L * T = T * (W * L * T) := (invarianceResidual_eq_zero_iff L T W).mp hR
  let U : Submodule F (m → F) := LinearMap.range T.mulVecLin
  let V : Submodule F (m → F) := LinearMap.ker W.mulVecLin
  have hcompl : IsCompl U V := by
    refine isCompl_iff.mpr ⟨Submodule.disjoint_def.mpr ?_,
      codisjoint_iff.mpr (eq_top_iff.mpr fun x _ ↦ ?_)⟩
    · rintro x ⟨y, rfl⟩ hxV
      have hWy : W *ᵥ (T *ᵥ y) = 0 := hxV
      have hy0 : y = 0 := by
        calc
          y = (1 : Matrix n n F) *ᵥ y := (Matrix.one_mulVec y).symm
          _ = (W * T) *ᵥ y := by rw [hWT]
          _ = W *ᵥ (T *ᵥ y) := (Matrix.mulVec_mulVec y W T).symm
          _ = 0 := hWy
      simp [hy0]
    · obtain ⟨hdecomp, hmemT, hmemW⟩ := biorthogonal_decomp T W hWT x
      rw [hdecomp]
      exact Submodule.add_mem_sup hmemT hmemW
  have hT_inj : Function.Injective T.mulVecLin := fun u v huv ↦ by
    calc
      u = (W * T) *ᵥ u := by rw [hWT, Matrix.one_mulVec]
      _ = W *ᵥ (T *ᵥ u) := (Matrix.mulVec_mulVec u W T).symm
      _ = W *ᵥ (T *ᵥ v) := by rw [show T *ᵥ u = T *ᵥ v from huv]
      _ = (W * T) *ᵥ v := Matrix.mulVec_mulVec v W T
      _ = v := by rw [hWT, Matrix.one_mulVec]
  let eT : (n → F) ≃ₗ[F] U := LinearEquiv.ofInjective T.mulVecLin hT_inj
  let bU : Module.Basis n F U := (Pi.basisFun F n).map eT
  let bV : Module.Basis (Fin (Module.finrank F V)) F V := Module.finBasis F V
  let eUV : (U × V) ≃ₗ[F] (m → F) := Submodule.prodEquivOfIsCompl U V hcompl
  let b : Module.Basis (n ⊕ Fin (Module.finrank F V)) F (m → F) := (bU.prod bV).map eUV
  have hb_inl (j : n) : b (Sum.inl j) = T *ᵥ Pi.single j 1 := by
    simp only [b, bU, eUV, eT, Module.Basis.map_apply, Module.Basis.prod_apply,
      Submodule.coe_prodEquivOfIsCompl', Function.comp_apply, Sum.elim_inl, LinearMap.inl_apply,
      Pi.basisFun_apply, ZeroMemClass.coe_zero, add_zero]
    rfl
  have hstd : LinearMap.toMatrix (Pi.basisFun F m) (Pi.basisFun F m) L.mulVecLin = L := by
    ext i j
    simp [Matrix.mulVec_single]
  have hL_charpoly : L.charpoly = (LinearMap.toMatrix b b L.mulVecLin).charpoly := by
    calc L.charpoly
        = (LinearMap.toMatrix (Pi.basisFun F m) (Pi.basisFun F m) L.mulVecLin).charpoly := by
          rw [hstd]
      _ = L.mulVecLin.charpoly := LinearMap.charpoly_toMatrix _ _
      _ = (LinearMap.toMatrix b b L.mulVecLin).charpoly := (LinearMap.charpoly_toMatrix _ _).symm
  let M := LinearMap.toMatrix b b L.mulVecLin
  have hM_block : M = Matrix.fromBlocks (W * L * T)
      (Matrix.submatrix M Sum.inl Sum.inr) 0 (Matrix.submatrix M Sum.inr Sum.inr) := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        simp only [Matrix.fromBlocks_apply₁₁, M, LinearMap.toMatrix_apply]
        have hApply : L.mulVecLin (b (Sum.inl j)) = T *ᵥ ((W * L * T) *ᵥ Pi.single j 1) := by
          rw [hb_inl, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hLT, ← Matrix.mulVec_mulVec]
        have hEq : L.mulVecLin (b (Sum.inl j)) =
            ∑ i' : n, ((W * L * T) i' j) • b (Sum.inl i') := by
          rw [hApply]
          have hvec : (W * L * T) *ᵥ Pi.single j (1 : F) =
              ∑ i' : n, ((W * L * T) i' j) • Pi.single i' (1 : F) := by
            ext k
            simp [Matrix.mulVec_single, Finset.sum_apply, Pi.single_apply]
          rw [hvec, Matrix.mulVec_sum]
          refine Finset.sum_congr rfl fun i' _ ↦ ?_
          rw [Matrix.mulVec_smul, hb_inl]
        have hcoord := congrArg (fun v ↦ b.repr v (Sum.inl i)) hEq
        simpa [map_sum, map_smul, Module.Basis.repr_self, Finsupp.single_apply] using hcoord
      | inr j => simp [M]
    | inr i =>
      cases j with
      | inl j =>
        simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, M, LinearMap.toMatrix_apply]
        have hApply : L.mulVecLin (b (Sum.inl j)) = T *ᵥ ((W * L * T) *ᵥ Pi.single j 1) := by
          rw [hb_inl, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hLT, ← Matrix.mulVec_mulVec]
        have hEq : L.mulVecLin (b (Sum.inl j)) =
            ∑ i' : n, ((W * L * T) i' j) • b (Sum.inl i') := by
          rw [hApply]
          have hvec : (W * L * T) *ᵥ Pi.single j (1 : F) =
              ∑ i' : n, ((W * L * T) i' j) • Pi.single i' (1 : F) := by
            ext k
            simp [Matrix.mulVec_single, Finset.sum_apply, Pi.single_apply]
          rw [hvec, Matrix.mulVec_sum]
          refine Finset.sum_congr rfl fun i' _ ↦ ?_
          rw [Matrix.mulVec_smul, hb_inl]
        have hcoord := congrArg (fun v ↦ b.repr v (Sum.inr i)) hEq
        simpa [map_sum, map_smul, Module.Basis.repr_self, Finsupp.single_apply] using hcoord
      | inr j => simp [M]
  have hM_cp : M.charpoly =
      (W * L * T).charpoly * (Matrix.submatrix M Sum.inr Sum.inr).charpoly := by
    rw [hM_block]
    exact Matrix.charpoly_fromBlocks_zero₂₁ _ _ _
  rw [hL_charpoly, hM_cp]
  exact dvd_mul_right _ _

end InvariantSubspace

/-! ### Example 11.2: Projection Failure, Invariance Residual, and Subspace Repair -/

section ProjectionFailureExample

/-- Full `3 × 3` upper-triangular operator `L` for the projection failure-and-repair example,
with eigenvalues `-1, -2, 1`. -/
def projExL (R : Type*) [Ring R] : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of ![![-1, -1, -1], ![0, -2, -1], ![0, 0, 1]]

/-- Projected `2 × 2` operator `L_r = odeExW * L * odeExT` for the non-invariant trial basis. -/
def projExLr (R : Type*) [Ring R] : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of ![![-2, -2], ![-1, -3]]

/-- Lifted `3 × 3` operator `L_tilde = odeExT * L_r * odeExW` for the non-invariant trial basis. -/
def projExLtilde (R : Type*) [Ring R] : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of ![![-2, -2, 0], ![-1, -3, 0], ![-3, -5, 0]]

/-- Invariance residual `R = L * odeExT - odeExT * L_r` for the non-invariant trial basis. -/
def projExR (R : Type*) [Ring R] : Matrix (Fin 3) (Fin 2) R :=
  Matrix.of ![![0, 0], ![0, 0], ![4, 6]]

/-- Repaired `L`-invariant `3 × 2` trial basis `T'` spanning the stable `-1, -2` eigenspaces. -/
def projExT' (R : Type*) [Zero R] [One R] : Matrix (Fin 3) (Fin 2) R :=
  Matrix.of ![![1, 0], ![0, 1], ![0, 0]]

/-- Repaired projected `2 × 2` operator `L_r' = odeExW * L * T'` on the invariant subspace. -/
def projExLr' (R : Type*) [Ring R] : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of ![![-1, -1], ![0, -2]]

/-- Definitional matrix entries of `projExL`. -/
theorem projExL_def (R : Type*) [Ring R] :
    projExL R = Matrix.of ![![-1, -1, -1], ![0, -2, -1], ![0, 0, 1]] := by rfl

/-- Definitional matrix entries of `projExLr`. -/
theorem projExLr_def (R : Type*) [Ring R] :
    projExLr R = Matrix.of ![![-2, -2], ![-1, -3]] := by rfl

/-- Definitional matrix entries of `projExLtilde`. -/
theorem projExLtilde_def (R : Type*) [Ring R] :
    projExLtilde R = Matrix.of ![![-2, -2, 0], ![-1, -3, 0], ![-3, -5, 0]] := by rfl

/-- Definitional matrix entries of `projExR`. -/
theorem projExR_def (R : Type*) [Ring R] :
    projExR R = Matrix.of ![![0, 0], ![0, 0], ![4, 6]] := by rfl

/-- Definitional matrix entries of `projExT'`. -/
theorem projExT'_def (R : Type*) [Zero R] [One R] :
    projExT' R = Matrix.of ![![1, 0], ![0, 1], ![0, 0]] := by rfl

/-- Definitional matrix entries of `projExLr'`. -/
theorem projExLr'_def (R : Type*) [Ring R] :
    projExLr' R = Matrix.of ![![-1, -1], ![0, -2]] := by rfl

/-- Projection failure for the non-invariant trial basis: exact products, characteristic
polynomials of `L`, `L_r`, and `L_tilde`, the growing eigenvector `(-1, -1, 3)` outside
`range odeExT`, the invariance residual `R = ![![0, 0], ![0, 0], ![4, 6]]` of rank `1`, and the
spectral mismatch (`-4` spurious in `L_r`, `1` lost from `L`). -/
theorem projEx_failure :
    (projExL ℝ).charpoly =
      (Polynomial.X + Polynomial.C 1) * (Polynomial.X + Polynomial.C 2) *
        (Polynomial.X - Polynomial.C 1) ∧
    odeExW ℝ * projExL ℝ * odeExT ℝ = projExLr ℝ ∧
    (projExLr ℝ).charpoly =
      (Polynomial.X + Polynomial.C 1) * (Polynomial.X + Polynomial.C 4) ∧
    odeExT ℝ * projExLr ℝ * odeExW ℝ = projExLtilde ℝ ∧
    (projExLtilde ℝ).charpoly =
      Polynomial.X * ((Polynomial.X + Polynomial.C 1) * (Polynomial.X + Polynomial.C 4)) ∧
    projExL ℝ *ᵥ ![-1, -1, 3] = ![-1, -1, 3] ∧
    (![-1, -1, 3] : Fin 3 → ℝ) ∉ LinearMap.range (odeExT ℝ).mulVecLin ∧
    invarianceResidual (projExL ℝ) (odeExT ℝ) (odeExW ℝ) = projExR ℝ ∧
    (projExR ℝ).rank = 1 ∧
    (projExLr ℝ).charpoly.IsRoot (-4) ∧ ¬ (projExL ℝ).charpoly.IsRoot (-4) ∧
    (projExL ℝ).charpoly.IsRoot 1 ∧ ¬ (projExLr ℝ).charpoly.IsRoot 1 := by
  have hLcp : (projExL ℝ).charpoly =
      (Polynomial.X + Polynomial.C 1) * (Polynomial.X + Polynomial.C 2) *
        (Polynomial.X - Polynomial.C 1) := by
    rw [Matrix.charpoly, Matrix.det_fin_three]
    simp [projExL, Matrix.charmatrix, map_ofNat]
  have hLr : odeExW ℝ * projExL ℝ * odeExT ℝ = projExLr ℝ := by
    rw [odeExW_def, odeExT_def]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [projExL, projExLr, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hLrcp : (projExLr ℝ).charpoly =
      (Polynomial.X + Polynomial.C 1) * (Polynomial.X + Polynomial.C 4) := by
    rw [Matrix.charpoly_fin_two]
    simp [projExLr, Matrix.trace, Matrix.det_fin_two, Fin.sum_univ_two, map_ofNat]
    ring
  have hLt : odeExT ℝ * projExLr ℝ * odeExW ℝ = projExLtilde ℝ := by
    rw [odeExT_def, odeExW_def]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [projExLr, projExLtilde, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hLtcp : (projExLtilde ℝ).charpoly =
      Polynomial.X * ((Polynomial.X + Polynomial.C 1) * (Polynomial.X + Polynomial.C 4)) := by
    obtain ⟨hWT, _, _, _, _⟩ := odeEx_products ℝ
    have h := lifted_reduced_charpoly (projExL ℝ) (odeExT ℝ) (odeExW ℝ) hWT (by decide)
    rw [hLr, hLt, hLrcp] at h
    simpa using h
  have hgrow : projExL ℝ *ᵥ ![-1, -1, 3] = ![-1, -1, 3] := by
    ext i
    fin_cases i <;> simp [projExL, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num
  have hnotmem : (![-1, -1, 3] : Fin 3 → ℝ) ∉ LinearMap.range (odeExT ℝ).mulVecLin := by
    rintro ⟨y, hy⟩
    rw [odeExT_def] at hy
    have h0 : y 0 = -1 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hy 0
    have h1 : y 1 = -1 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hy 1
    have h2 : y 0 + y 1 = 3 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hy 2
    linarith
  have hRes : invarianceResidual (projExL ℝ) (odeExT ℝ) (odeExW ℝ) = projExR ℝ := by
    rw [invarianceResidual_def, hLr, odeExT_def]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [projExL, projExLr, projExR] <;> norm_num
  have hRank : (projExR ℝ).rank = 1 := by
    rw [Matrix.rank]
    have hrange : LinearMap.range (projExR ℝ).mulVecLin = Submodule.span ℝ {![0, 0, 1]} := by
      apply le_antisymm
      · rintro _ ⟨y, rfl⟩
        rw [Submodule.mem_span_singleton]
        refine ⟨4 * y 0 + 6 * y 1, ?_⟩
        ext i
        fin_cases i <;> simp [projExR, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      · rw [Submodule.span_singleton_le_iff_mem]
        refine ⟨![1 / 4, 0], ?_⟩
        ext i
        fin_cases i <;> simp [projExR, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hrange, finrank_span_singleton]
    intro h0
    have h2 := congrFun h0 2
    norm_num at h2
  refine ⟨hLcp, hLr, hLrcp, hLt, hLtcp, hgrow, hnotmem, hRes, hRank, ?_, ?_, ?_, ?_⟩
  · simp [Polynomial.IsRoot, hLrcp]
  · simp [Polynomial.IsRoot, hLcp]; norm_num
  · simp [Polynomial.IsRoot, hLcp]
  · simp [Polynomial.IsRoot, hLrcp]; norm_num

/-- Frobenius norm of the invariance residual in the `3 × 3` projection-failure example:
`‖projExR ℝ‖_F = 2 * √13`. -/
theorem projEx_residual_frobenius_norm :
    open scoped Matrix.Norms.Frobenius in
    ‖projExR ℝ‖ = 2 * Real.sqrt 13 := by
  open scoped Matrix.Norms.Frobenius in
  rw [Matrix.frobenius_norm_def]
  have hsum : ∑ i : Fin 3, ∑ j : Fin 2, ‖projExR ℝ i j‖ ^ (2 : ℝ) = 52 := by
    simp [projExR, Fin.sum_univ_three, Fin.sum_univ_two]
    norm_num
  rw [hsum, ← Real.sqrt_eq_rpow]
  have h52 : (52 : ℝ) = 2 ^ 2 * 13 := by norm_num
  rw [h52, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

/-- Repaired invariant subspace on the `3 × 3` projection example: replacing `odeExT` with
`projExT'` preserves biorthogonality `W * T' = 1`, zeroes the invariance residual `R' = 0`,
recovers two exact eigenvalues `-1, -2` of `L` (`projExLr'.charpoly ∣ projExL.charpoly`), yet still
omits the growing mode `(-1, -1, 3)`. -/
theorem projEx_repair :
    odeExW ℝ * projExT' ℝ = 1 ∧
    odeExW ℝ * projExL ℝ * projExT' ℝ = projExLr' ℝ ∧
    invarianceResidual (projExL ℝ) (projExT' ℝ) (odeExW ℝ) = 0 ∧
    (projExLr' ℝ).charpoly =
      (Polynomial.X + Polynomial.C 1) * (Polynomial.X + Polynomial.C 2) ∧
    (projExLr' ℝ).charpoly ∣ (projExL ℝ).charpoly ∧
    (![-1, -1, 3] : Fin 3 → ℝ) ∉ LinearMap.range (projExT' ℝ).mulVecLin := by
  have hWT' : odeExW ℝ * projExT' ℝ = 1 := by
    rw [odeExW_def]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [projExT', Matrix.mul_apply, Fin.sum_univ_three]
  have hLr' : odeExW ℝ * projExL ℝ * projExT' ℝ = projExLr' ℝ := by
    rw [odeExW_def]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [projExL, projExT', projExLr', Matrix.mul_apply, Fin.sum_univ_three]
  have hR' : invarianceResidual (projExL ℝ) (projExT' ℝ) (odeExW ℝ) = 0 := by
    rw [invarianceResidual_def, hLr']
    ext i j
    fin_cases i <;> fin_cases j <;> simp [projExL, projExT', projExLr']
  have hcp' : (projExLr' ℝ).charpoly =
      (Polynomial.X + Polynomial.C 1) * (Polynomial.X + Polynomial.C 2) := by
    rw [Matrix.charpoly_fin_two]
    simp [projExLr', Matrix.trace, Matrix.det_fin_two, Fin.sum_univ_two, map_ofNat]
    ring
  have hdvd : (projExLr' ℝ).charpoly ∣ (projExL ℝ).charpoly := by
    rw [← hLr']
    exact charpoly_dvd_of_invarianceResidual_zero (projExL ℝ) (projExT' ℝ) (odeExW ℝ) hWT' hR'
  have hnotmem : (![-1, -1, 3] : Fin 3 → ℝ) ∉ LinearMap.range (projExT' ℝ).mulVecLin := by
    rintro ⟨y, hy⟩
    have h2 : (0 : ℝ) = 3 := by
      simpa [projExT', Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hy 2
    norm_num at h2
  exact ⟨hWT', hLr', hR', hcp', hdvd, hnotmem⟩

end ProjectionFailureExample

/-! ### Exercise 14.13: Projection and Invariance in Dimension 4 -/

section ExerciseProjectionInvariance

/-- For `L : Matrix (Fin 4) (Fin 4) ℝ` and `T : Matrix (Fin 4) (Fin 2) ℝ` with orthonormal columns
(`Tᵀ * T = 1`), `W = Tᵀ`, and `L_r = W * L * T`, the lifted operator `T * L_r * W` has
characteristic polynomial `X^2 * L_r.charpoly` and the exact same nonzero eigenvalues and algebraic
multiplicities as `L_r`. -/
theorem exercise_projection_invariance_part_a
    (L : Matrix (Fin 4) (Fin 4) ℝ) (T : Matrix (Fin 4) (Fin 2) ℝ) (hT : Tᵀ * T = 1) :
    let W : Matrix (Fin 2) (Fin 4) ℝ := Tᵀ
    let Lr : Matrix (Fin 2) (Fin 2) ℝ := W * L * T
    (T * Lr * W).charpoly = Polynomial.X ^ 2 * Lr.charpoly ∧
    (∀ lam : ℝ, lam ≠ 0 →
      (T * Lr * W).charpoly.rootMultiplicity lam = Lr.charpoly.rootMultiplicity lam ∧
      ((T * Lr * W).charpoly.IsRoot lam ↔ Lr.charpoly.IsRoot lam)) := by
  intro W Lr
  refine ⟨by simpa using lifted_reduced_charpoly L T W hT (by decide), fun lam hlam ↦ ⟨?_, ?_⟩⟩
  · exact lifted_reduced_rootMultiplicity_of_ne_zero L T W hT hlam
  · exact lifted_reduced_isRoot_iff L T W hT hlam

/-- Explicit `4 × 4` real matrix `L` and orthonormal `4 × 2` matrix `T` (`Tᵀ * T = 1`) for which
`L_r = Tᵀ * L * T = 0` has eigenvalue `0` even though `0` is not an eigenvalue of `L`
(`L * L = 1`, hence `det L ≠ 0`). -/
theorem exercise_projection_invariance_part_b :
    ∃ (L : Matrix (Fin 4) (Fin 4) ℝ) (T : Matrix (Fin 4) (Fin 2) ℝ),
      Tᵀ * T = 1 ∧
      ∃ lam : ℝ, (Tᵀ * L * T).charpoly.IsRoot lam ∧ ¬ L.charpoly.IsRoot lam := by
  let L : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of ![![0, 0, 1, 0], ![0, 0, 0, 1], ![1, 0, 0, 0], ![0, 1, 0, 0]]
  let T : Matrix (Fin 4) (Fin 2) ℝ :=
    Matrix.of ![![1, 0], ![0, 1], ![0, 0], ![0, 0]]
  have hT : Tᵀ * T = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [T, Matrix.mul_apply, Fin.sum_univ_four]
  have hLr : Tᵀ * L * T = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [L, T, Matrix.mul_apply, Fin.sum_univ_four]
  have hdet_ne : L.det ≠ 0 := by
    have hL2 : L * L = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [L, Matrix.mul_apply, Fin.sum_univ_four]
    have hdet2 : L.det * L.det = 1 := by
      rw [← Matrix.det_mul, hL2, Matrix.det_one]
    intro h0
    rw [h0, mul_zero] at hdet2
    norm_num at hdet2
  refine ⟨L, T, hT, 0, ?_, ?_⟩
  · rw [hLr, Polynomial.IsRoot, Matrix.eval_charpoly]
    simp
  · rw [Polynomial.IsRoot, Matrix.eval_charpoly]
    simpa [Matrix.det_neg] using hdet_ne

/-- If `Tᵀ * T = 1` and the invariance condition `L * T = T * (Tᵀ * L * T)` holds, then
`(Tᵀ * L * T).charpoly ∣ L.charpoly`, so every real or complex eigenvalue of `L_r = Tᵀ * L * T`
is an eigenvalue of `L`. -/
theorem exercise_projection_invariance_part_c
    (L : Matrix (Fin 4) (Fin 4) ℝ) (T : Matrix (Fin 4) (Fin 2) ℝ)
    (hT : Tᵀ * T = 1) (hinv : L * T = T * (Tᵀ * L * T)) :
    (Tᵀ * L * T).charpoly ∣ L.charpoly ∧
    (∀ lam : ℝ, (Tᵀ * L * T).charpoly.IsRoot lam → L.charpoly.IsRoot lam) ∧
    (∀ z : ℂ, Polynomial.aeval z (Tᵀ * L * T).charpoly = 0 →
      Polynomial.aeval z L.charpoly = 0) := by
  have hdvd : (Tᵀ * L * T).charpoly ∣ L.charpoly :=
    charpoly_dvd_of_invarianceResidual_zero L T Tᵀ hT
      ((invarianceResidual_eq_zero_iff L T Tᵀ).mpr hinv)
  refine ⟨hdvd, fun lam hlam ↦ ?_, fun z hz ↦ ?_⟩
  · obtain ⟨q, hq⟩ := hdvd
    rw [Polynomial.IsRoot, hq, Polynomial.eval_mul, hlam, zero_mul]
  · obtain ⟨q, hq⟩ := hdvd
    rw [hq, map_mul, hz, zero_mul]

end ExerciseProjectionInvariance

end Papers.arxiv_2608_00367
