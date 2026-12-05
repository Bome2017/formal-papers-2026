module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
William Huang and Jose Israel Rodriguez, "Euclidean Distance Degrees in Macaulay2",
arXiv:2607.13277 (v1), https://arxiv.org/abs/2607.13277. Original paper copyright (c) 2026
William Huang and Jose Israel Rodriguez, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2607_13277.CriticalIdeal

import TauCeti.InformationTheory.Coding.EuclideanDual
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Left-Kernel Lagrange Multipliers and Smooth / Affine-Chart Exactness

This module formalizes the projective left-kernel Lagrange-multiplier formulation for Euclidean
distance (ED) degrees from Huang and Rodriguez (2026), Subsection 2.2 (`arXiv:2607.13277v1`),
over projective multiplier space `ℙ K (Fin (k + 1) → K)`:

- **Left-kernel formulation and Fritz John criticality**: `IsLeftKernelSolution`,
  `leftKernelSolutionSet`, `unitLeftKernelSolutionSet`, `affineLeftKernelSolutionSet`,
  `mk_isLeftKernelSolution_iff`, `mk_rep_zero_ne_zero_iff`, and
  `exists_leftKernelSolution_iff_rank_augmentedJacobian_le`.
- **Regular-locus, smooth, and affine-chart bijections**: `regularLeftKernelEquiv`,
  `leftKernelSolutionSet_equiv_of_singular_empty`,
  `unitLeftKernelSolutionSet_ncard_eq_unitEDDegree_of_singular_empty`, `affineLeftKernelEquiv`, and
  `notMem_range_vecMulLinear_of_notMem_jacobiSingularIdeal_hypersurface`.
- **Hypersurface singular decomposition**: `unitLeftKernelSolutionSet_eq_union_singular`,
  `disjoint_affineLeftKernelSolutionSet_singular`, and
  `unitLeftKernelSolutionSet_ncard_eq_add_singular`.

## Main declarations

- `Papers.arxiv_2607_13277.IsLeftKernelSolution`,
  `Papers.arxiv_2607_13277.mk_isLeftKernelSolution_iff`,
  `Papers.arxiv_2607_13277.leftKernelSolutionSet`,
  `Papers.arxiv_2607_13277.unitLeftKernelSolutionSet`,
  `Papers.arxiv_2607_13277.mk_rep_zero_ne_zero_iff`,
  `Papers.arxiv_2607_13277.affineLeftKernelSolutionSet`,
  `Papers.arxiv_2607_13277.exists_leftKernelSolution_iff_rank_augmentedJacobian_le`.
- `Papers.arxiv_2607_13277.regularLeftKernelEquiv`,
  `Papers.arxiv_2607_13277.leftKernelSolutionSet_equiv_of_singular_empty`,
  `Papers.arxiv_2607_13277.unitLeftKernelSolutionSet_ncard_eq_unitEDDegree_of_singular_empty`,
  `Papers.arxiv_2607_13277.affineLeftKernelEquiv`,
  `Papers.arxiv_2607_13277.notMem_range_vecMulLinear_of_notMem_jacobiSingularIdeal_hypersurface`.
- `Papers.arxiv_2607_13277.unitLeftKernelSolutionSet_eq_union_singular`,
  `Papers.arxiv_2607_13277.disjoint_affineLeftKernelSolutionSet_singular`,
  `Papers.arxiv_2607_13277.unitLeftKernelSolutionSet_ncard_eq_add_singular`.

## Source correspondence

Source: `main.tex` (`arXiv:2607.13277v1`).

- Subsection `\label{subsec:leftkernel}`, Eq. `\label{eq:G}`: `IsLeftKernelSolution`,
  `leftKernelSolutionSet`, `unitLeftKernelSolutionSet`, `affineLeftKernelSolutionSet`,
  `exists_leftKernelSolution_iff_rank_augmentedJacobian_le`, `regularLeftKernelEquiv`,
  `leftKernelSolutionSet_equiv_of_singular_empty`, `affineLeftKernelEquiv`,
  `unitLeftKernelSolutionSet_ncard_eq_add_singular`.

## Formalization Notes

In Subsection `\label{subsec:leftkernel}` (`arXiv:2607.13277v1`, lines 175–176), on a singular
complete intersection $X = V(f_1, \ldots, f_k)$, solutions of $G(\mathbf{x}, \lambda) = 0$ with
$\lambda_0 = 0$ correspond to nontrivial left-kernel vectors of $\mathcal{J}_f(\mathbf{x})$ at
$\mathbf{x} \in X_{\mathrm{sing}}$ rather than nonsingular ED critical points: for any hypersurface
$f_1 = 0$ and $\mathbf{u} \notin X_{\mathrm{sing}}$, each isolated singular point contributes
$(\mathbf{x}, [0 : 1])$ (`unitLeftKernelSolutionSet_ncard_eq_add_singular`). Exactness holds when
$X_{\mathrm{sing}} = \emptyset$ (`leftKernelSolutionSet_equiv_of_singular_empty`) or on the affine
chart $\lambda_0 \neq 0$ away from the singular normal locus (`affineLeftKernelEquiv`).
-/

@[expose] public section

namespace Papers.arxiv_2607_13277

open AlgebraicGeometry MvPolynomial
open scoped LinearAlgebra.Projectivization Matrix

/-! ### Part 1: Left-kernel Lagrange multiplier system and Fritz John criticality -/

section LeftKernelFormulation

private theorem vecMul_map_eval_augmentedJacobian_apply {R : Type*} {k n : ℕ} [CommRing R]
    (f : Fin k → MvPolynomial (Fin n) R) (u w x : Fin n → R) (v : Fin (k + 1) → R) (j : Fin n) :
    ((augmentedJacobian f u w).map (eval x)).vecMul v j =
      v 0 * (w j * (x j - u j)) + ∑ i : Fin k, v i.succ * eval x (pderiv j (f i)) := by
  rw [Matrix.vecMul, dotProduct, Fin.sum_univ_succ]; simp

variable {K : Type*} {k n : ℕ} [Field K]
/-- A pair `(x, lam)` solves the weighted left-kernel Lagrange-multiplier system for `f`, data `u`,
and weights `w` if `x` vanishes on `f` and
`lam.rep 0 * (w j * (x j - u j)) + ∑ i, lam.rep i.succ * eval x (pderiv j (f i)) = 0` for all `j`.
-/
def IsLeftKernelSolution (f : Fin k → MvPolynomial (Fin n) K) (u w x : Fin n → K)
    (lam : ℙ K (Fin (k + 1) → K)) : Prop :=
  x ∈ zeroLocus K (Ideal.span (Set.range f)) ∧ ∀ j : Fin n,
    lam.rep 0 * (w j * (x j - u j)) + ∑ i : Fin k, lam.rep i.succ * eval x (pderiv j (f i)) = 0
@[simp, grind =] theorem isLeftKernelSolution_iff {f : Fin k → MvPolynomial (Fin n) K}
    {u w x : Fin n → K} {lam : ℙ K (Fin (k + 1) → K)} :
    IsLeftKernelSolution f u w x lam ↔ x ∈ zeroLocus K (Ideal.span (Set.range f)) ∧ ∀ j : Fin n,
      lam.rep 0 * (w j * (x j - u j)) + ∑ i : Fin k, lam.rep i.succ * eval x (pderiv j (f i)) = 0 :=
  Iff.rfl
/-- Matrix left-kernel characterization of `IsLeftKernelSolution`. -/
theorem isLeftKernelSolution_iff_vecMul_augmentedJacobian {f : Fin k → MvPolynomial (Fin n) K}
    {u w x : Fin n → K} {lam : ℙ K (Fin (k + 1) → K)} :
    IsLeftKernelSolution f u w x lam ↔ x ∈ zeroLocus K (Ideal.span (Set.range f)) ∧
      ((augmentedJacobian f u w).map (eval x)).vecMul lam.rep = 0 := by
  rw [isLeftKernelSolution_iff, funext_iff]
  exact and_congr_right fun _ ↦ forall_congr' fun j ↦ by
    rw [vecMul_map_eval_augmentedJacobian_apply, Pi.zero_apply]
/-- Homogeneous-coordinate characterization of `IsLeftKernelSolution`. -/
@[grind =] theorem mk_isLeftKernelSolution_iff {f : Fin k → MvPolynomial (Fin n) K}
    {u w x : Fin n → K} {v : Fin (k + 1) → K} (hv : v ≠ 0) :
    IsLeftKernelSolution f u w x (Projectivization.mk K v hv) ↔
      x ∈ zeroLocus K (Ideal.span (Set.range f)) ∧ ∀ j : Fin n,
        v 0 * (w j * (x j - u j)) + ∑ i : Fin k, v i.succ * eval x (pderiv j (f i)) = 0 := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep K v hv
  rw [isLeftKernelSolution_iff]; refine and_congr_right fun _ ↦ forall_congr' fun j ↦ ?_
  rw [← ha, Units.smul_def]
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, ← mul_add, mul_eq_zero,
    or_iff_right a.ne_zero]
/-- The projective left-kernel solution set for `f`, data point `u`, and weights `w`. -/
def leftKernelSolutionSet (f : Fin k → MvPolynomial (Fin n) K) (u w : Fin n → K) :
    Set ((Fin n → K) × ℙ K (Fin (k + 1) → K)) := {p | IsLeftKernelSolution f u w p.1 p.2}
theorem leftKernelSolutionSet_def (f : Fin k → MvPolynomial (Fin n) K) (u w : Fin n → K) :
    leftKernelSolutionSet f u w = {p | IsLeftKernelSolution f u w p.1 p.2} := rfl
@[simp, grind =] theorem mem_leftKernelSolutionSet_iff {f : Fin k → MvPolynomial (Fin n) K}
    {u w : Fin n → K} {p : (Fin n → K) × ℙ K (Fin (k + 1) → K)} :
    p ∈ leftKernelSolutionSet f u w ↔ IsLeftKernelSolution f u w p.1 p.2 := Iff.rfl
theorem mk_mem_leftKernelSolutionSet_iff {f : Fin k → MvPolynomial (Fin n) K} {u w x : Fin n → K}
    {v : Fin (k + 1) → K} (hv : v ≠ 0) :
    (x, Projectivization.mk K v hv) ∈ leftKernelSolutionSet f u w ↔
      x ∈ zeroLocus K (Ideal.span (Set.range f)) ∧ ∀ j : Fin n,
        v 0 * (w j * (x j - u j)) + ∑ i : Fin k, v i.succ * eval x (pderiv j (f i)) = 0 :=
  mk_isLeftKernelSolution_iff hv
/-- The unit-weight projective left-kernel solution set `leftKernelSolutionSet f u 1`. -/
def unitLeftKernelSolutionSet (f : Fin k → MvPolynomial (Fin n) K) (u : Fin n → K) :
    Set ((Fin n → K) × ℙ K (Fin (k + 1) → K)) := leftKernelSolutionSet f u 1
theorem unitLeftKernelSolutionSet_def (f : Fin k → MvPolynomial (Fin n) K) (u : Fin n → K) :
    unitLeftKernelSolutionSet f u = leftKernelSolutionSet f u 1 := rfl
@[simp] theorem leftKernelSolutionSet_one (f : Fin k → MvPolynomial (Fin n) K) (u : Fin n → K) :
    leftKernelSolutionSet f u 1 = unitLeftKernelSolutionSet f u := rfl
/-- Coordinate expansion of membership in `unitLeftKernelSolutionSet`. -/
theorem mem_unitLeftKernelSolutionSet_iff {f : Fin k → MvPolynomial (Fin n) K} {u x : Fin n → K}
    {lam : ℙ K (Fin (k + 1) → K)} :
    (x, lam) ∈ unitLeftKernelSolutionSet f u ↔ x ∈ zeroLocus K (Ideal.span (Set.range f)) ∧
      ∀ j : Fin n,
        lam.rep 0 * (x j - u j) + ∑ i : Fin k, lam.rep i.succ * eval x (pderiv j (f i)) = 0 := by
  rw [unitLeftKernelSolutionSet_def, mem_leftKernelSolutionSet_iff, isLeftKernelSolution_iff]
  simp only [Pi.one_apply, one_mul]
/-- Well-definedness of `lam.rep 0 ≠ 0` on `ℙ K (Fin (k + 1) → K)` across homogeneous coordinates.
-/
@[simp, grind =] theorem mk_rep_zero_ne_zero_iff {v : Fin (k + 1) → K} (hv : v ≠ 0) :
    (Projectivization.mk K v hv).rep 0 ≠ 0 ↔ v 0 ≠ 0 := by
  rw [← Projectivization.mem_affineOpen_iff 0, Projectivization.mk_mem_affineOpen_iff]
/-- The affine-chart filtered left-kernel solution set `{p ∈ leftKernelSolutionSet f u w | p.2.rep 0
≠ 0}`. -/
def affineLeftKernelSolutionSet (f : Fin k → MvPolynomial (Fin n) K) (u w : Fin n → K) :
    Set ((Fin n → K) × ℙ K (Fin (k + 1) → K)) := {p ∈ leftKernelSolutionSet f u w | p.2.rep 0 ≠ 0}
theorem affineLeftKernelSolutionSet_def (f : Fin k → MvPolynomial (Fin n) K) (u w : Fin n → K) :
    affineLeftKernelSolutionSet f u w = {p ∈ leftKernelSolutionSet f u w | p.2.rep 0 ≠ 0} := rfl
@[simp, grind =] theorem mem_affineLeftKernelSolutionSet_iff {f : Fin k → MvPolynomial (Fin n) K}
    {u w : Fin n → K} {p : (Fin n → K) × ℙ K (Fin (k + 1) → K)} :
    p ∈ affineLeftKernelSolutionSet f u w ↔
      p ∈ leftKernelSolutionSet f u w ∧ p.2.rep 0 ≠ 0 := Iff.rfl
theorem mk_mem_affineLeftKernelSolutionSet_iff {f : Fin k → MvPolynomial (Fin n) K}
    {u w x : Fin n → K} {v : Fin (k + 1) → K} (hv : v ≠ 0) :
    (x, Projectivization.mk K v hv) ∈ affineLeftKernelSolutionSet f u w ↔
      (x, Projectivization.mk K v hv) ∈ leftKernelSolutionSet f u w ∧ v 0 ≠ 0 := by
  rw [mem_affineLeftKernelSolutionSet_iff, mk_rep_zero_ne_zero_iff]
/-- Every affine-chart left-kernel solution belongs to `leftKernelSolutionSet f u w`. -/
theorem affineLeftKernelSolutionSet_subset_leftKernelSolutionSet
    (f : Fin k → MvPolynomial (Fin n) K) (u w : Fin n → K) :
    affineLeftKernelSolutionSet f u w ⊆ leftKernelSolutionSet f u w := fun _ hp ↦ hp.1
/-- **Fritz John Criticality**: `x : Fin n → K` admits `lam` with `(x, lam) ∈ leftKernelSolutionSet
f u w` iff `x ∈ zeroLocus K (Ideal.span (Set.range f))` and
`((augmentedJacobian f u w).map (eval x)).rank ≤ k`. -/
theorem exists_leftKernelSolution_iff_rank_augmentedJacobian_le
    (f : Fin k → MvPolynomial (Fin n) K) (u w x : Fin n → K) :
    (∃ lam : ℙ K (Fin (k + 1) → K), (x, lam) ∈ leftKernelSolutionSet f u w) ↔
      x ∈ zeroLocus K (Ideal.span (Set.range f)) ∧
        ((augmentedJacobian f u w).map (eval x)).rank ≤ k := by
  let A : Matrix (Fin (k + 1)) (Fin n) K := (augmentedJacobian f u w).map (eval x)
  have hrank : A.rank ≤ k ↔ ∃ v : Fin (k + 1) → K, v ≠ 0 ∧ A.vecMul v = 0 := by
    have hlt := Matrix.rank_lt_card_iff_exists_mulVec_eq_zero Aᵀ
    rw [Matrix.rank_transpose, Fintype.card_fin, Nat.lt_succ_iff] at hlt
    exact hlt.trans (exists_congr fun v ↦ and_congr_right fun _ ↦ by rw [Matrix.mulVec_transpose])
  rw [hrank]
  refine ⟨fun ⟨lam, hmem⟩ ↦ ?_, fun ⟨hx, v, hv, hvec⟩ ↦ ⟨Projectivization.mk K v hv, ?_⟩⟩
  · rw [mem_leftKernelSolutionSet_iff, isLeftKernelSolution_iff_vecMul_augmentedJacobian] at hmem
    exact ⟨hmem.1, lam.rep, lam.rep_ne_zero, hmem.2⟩
  · rw [mem_leftKernelSolutionSet_iff, isLeftKernelSolution_iff_vecMul_augmentedJacobian]
    obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep K v hv
    refine ⟨hx, ?_⟩; change A.vecMul (Projectivization.mk K v hv).rep = 0
    rw [← ha, Units.smul_def, Matrix.smul_vecMul, hvec, smul_zero]

end LeftKernelFormulation

/-! ### Part 2: Regular-locus bijection, smooth exactness, and affine-chart exactness -/

section RegularAndAffineLeftKernel
variable {K : Type*} {k n : ℕ} [Field K]

private theorem rank_jacobiMatrixAt_le_card (f : Fin k → MvPolynomial (Fin n) K) (x : Fin n → K) :
    (TauCeti.jacobiMatrixAt f x).rank ≤ k := by
  rw [← Matrix.rank_transpose]; simpa using (TauCeti.jacobiMatrixAt f x)ᵀ.rank_le_card_width

/-- At any `x ∈ zeroLocus K (Ideal.span (Set.range f))` outside `zeroLocus K (jacobiSingularIdeal f
k)`, `TauCeti.jacobiMatrixAt f x` has rank `k`. -/
theorem rank_jacobiMatrixAt_eq_of_notMem_jacobiSingularIdeal {f : Fin k → MvPolynomial (Fin n) K}
    {x : Fin n → K} (hx : x ∈ zeroLocus K (Ideal.span (Set.range f)))
    (hnsing : x ∉ zeroLocus K (jacobiSingularIdeal f k)) :
    (TauCeti.jacobiMatrixAt f x).rank = k :=
  ((mem_zeroLocus_sdiff_jacobiSingularIdeal_iff_of_rank_le
    (fun y _ ↦ rank_jacobiMatrixAt_le_card f y)).mp ⟨hx, hnsing⟩).2

/-- At `x ∉ zeroLocus K (jacobiSingularIdeal f k)`, `(x, lam) ∈ leftKernelSolutionSet f u w`
implies `lam.rep 0 ≠ 0`. -/
theorem rep_zero_ne_zero_of_mem_leftKernelSolutionSet {f : Fin k → MvPolynomial (Fin n) K}
    {u w x : Fin n → K} {lam : ℙ K (Fin (k + 1) → K)}
    (hmem : (x, lam) ∈ leftKernelSolutionSet f u w)
    (hnsing : x ∉ zeroLocus K (jacobiSingularIdeal f k)) : lam.rep 0 ≠ 0 := by
  intro h0; rw [mem_leftKernelSolutionSet_iff, isLeftKernelSolution_iff] at hmem
  have hrank := rank_jacobiMatrixAt_eq_of_notMem_jacobiSingularIdeal hmem.1 hnsing
  have hinj : Function.Injective (TauCeti.jacobiMatrixAt f x).vecMul :=
    (Matrix.rank_eq_card_iff_vecMul_injective _).mp (by simpa using hrank)
  have hvec : (TauCeti.jacobiMatrixAt f x).vecMul (fun i ↦ lam.rep i.succ) = 0 := funext fun j ↦ by
    have hj := hmem.2 j; rw [h0, zero_mul, zero_add] at hj
    simpa [Matrix.vecMul, dotProduct, TauCeti.jacobiMatrixAt_apply] using hj
  exact lam.rep_ne_zero
    (funext fun r ↦ Fin.cases h0 (congr_fun (hinj (hvec.trans (Matrix.zero_vecMul _).symm))) r)

/-- For `(2 : K) ≠ 0`, `(x, lam) ∈ leftKernelSolutionSet f u w` with
`x ∉ zeroLocus K (jacobiSingularIdeal f k)` implies `x ∈ weightedEDCriticalSet f k u w`. -/
theorem mem_weightedEDCriticalSet_of_mem_leftKernelSolutionSet (h2 : (2 : K) ≠ 0)
    {f : Fin k → MvPolynomial (Fin n) K} {u w x : Fin n → K} {lam : ℙ K (Fin (k + 1) → K)}
    (hmem : (x, lam) ∈ leftKernelSolutionSet f u w)
    (hnsing : x ∉ zeroLocus K (jacobiSingularIdeal f k)) : x ∈ weightedEDCriticalSet f k u w := by
  obtain ⟨hx0, hrankA⟩ :=
    (exists_leftKernelSolution_iff_rank_augmentedJacobian_le f u w x).mp ⟨lam, hmem⟩
  have hrankJ := rank_jacobiMatrixAt_eq_of_notMem_jacobiSingularIdeal hx0 hnsing
  exact ⟨⟨hx0, hnsing⟩,
    (forall_zariskiTangentSubspace_eq_zero_iff_rank_augmentedJacobian_le h2 u w x hrankJ).mpr
      hrankA⟩

/-- Projective multiplier uniqueness on `x ∉ zeroLocus K (jacobiSingularIdeal f k)`. -/
theorem leftKernelSolution_unique_of_notMem_jacobiSingularIdeal {f : Fin k → MvPolynomial (Fin n) K}
    {u w x : Fin n → K} {lam₁ lam₂ : ℙ K (Fin (k + 1) → K)}
    (h₁ : (x, lam₁) ∈ leftKernelSolutionSet f u w) (h₂ : (x, lam₂) ∈ leftKernelSolutionSet f u w)
    (hnsing : x ∉ zeroLocus K (jacobiSingularIdeal f k)) : lam₁ = lam₂ := by
  have h0₁ := rep_zero_ne_zero_of_mem_leftKernelSolutionSet h₁ hnsing
  have h0₂ := rep_zero_ne_zero_of_mem_leftKernelSolutionSet h₂ hnsing
  rw [mem_leftKernelSolutionSet_iff, isLeftKernelSolution_iff_vecMul_augmentedJacobian] at h₁ h₂
  have hrank := rank_jacobiMatrixAt_eq_of_notMem_jacobiSingularIdeal h₁.1 hnsing
  have hinj : Function.Injective (TauCeti.jacobiMatrixAt f x).vecMul :=
    (Matrix.rank_eq_card_iff_vecMul_injective _).mp (by simpa using hrank)
  let v₁ : Fin (k + 1) → K := (lam₁.rep 0)⁻¹ • lam₁.rep
  let v₂ : Fin (k + 1) → K := (lam₂.rep 0)⁻¹ • lam₂.rep
  have hdiff0 : (v₁ - v₂) 0 = 0 := by simp [v₁, v₂, inv_mul_cancel₀ h0₁, inv_mul_cancel₀ h0₂]
  have hdiff_vec : ((augmentedJacobian f u w).map (eval x)).vecMul (v₁ - v₂) = 0 := by
    rw [Matrix.sub_vecMul, Matrix.smul_vecMul, Matrix.smul_vecMul, h₁.2, h₂.2, smul_zero,
      smul_zero, sub_self]
  have hJ_vec : (TauCeti.jacobiMatrixAt f x).vecMul (fun i ↦ (v₁ - v₂) i.succ) = 0 :=
    funext fun j ↦ by
      have hj := congr_fun hdiff_vec j
      rw [vecMul_map_eval_augmentedJacobian_apply, hdiff0, zero_mul, zero_add] at hj
      simpa [Matrix.vecMul, dotProduct, TauCeti.jacobiMatrixAt_apply] using hj
  have hsucc := hinj (hJ_vec.trans (Matrix.zero_vecMul _).symm)
  have hv_eq : v₁ = v₂ := sub_eq_zero.mp (funext fun r ↦ Fin.cases hdiff0 (congr_fun hsucc) r)
  have heq_rep : lam₁.rep = (lam₁.rep 0 * (lam₂.rep 0)⁻¹) • lam₂.rep := by
    simpa [v₁, v₂, smul_smul, mul_inv_cancel₀ h0₁] using congr_arg (lam₁.rep 0 • ·) hv_eq
  rw [← lam₁.mk_rep, ← lam₂.mk_rep, Projectivization.mk_eq_mk_iff']
  exact ⟨lam₁.rep 0 * (lam₂.rep 0)⁻¹, heq_rep.symm⟩

/-- For `(2 : K) ≠ 0`, every `x ∈ weightedEDCriticalSet f k u w` admits a unique projective
multiplier `lam` with `(x, lam) ∈ leftKernelSolutionSet f u w`. -/
theorem existsUnique_leftKernelSolution_of_mem_weightedEDCriticalSet (h2 : (2 : K) ≠ 0)
    {f : Fin k → MvPolynomial (Fin n) K} {u w x : Fin n → K}
    (hx : x ∈ weightedEDCriticalSet f k u w) :
    ∃! lam : ℙ K (Fin (k + 1) → K), (x, lam) ∈ leftKernelSolutionSet f u w := by
  rw [mem_weightedEDCriticalSet_iff, isWeightedEDCriticalPoint_iff, Set.mem_sdiff] at hx
  have hrankJ := rank_jacobiMatrixAt_eq_of_notMem_jacobiSingularIdeal hx.1.1 hx.1.2
  have hrankA :=
    (forall_zariskiTangentSubspace_eq_zero_iff_rank_augmentedJacobian_le h2 u w x hrankJ).mp hx.2
  obtain ⟨lam, hlam⟩ :=
    (exists_leftKernelSolution_iff_rank_augmentedJacobian_le f u w x).mpr ⟨hx.1.1, hrankA⟩
  exact ⟨lam, hlam, fun _ hlam' ↦
    leftKernelSolution_unique_of_notMem_jacobiSingularIdeal hlam' hlam hx.1.2⟩

/-- **Regular-Locus Left-Kernel Bijection**: for `(2 : K) ≠ 0`, projection to the first factor gives
a bijection between left-kernel solutions outside `zeroLocus K (jacobiSingularIdeal f k)` and
`weightedEDCriticalSet f k u w`. -/
noncomputable def regularLeftKernelEquiv (h2 : (2 : K) ≠ 0)
    (f : Fin k → MvPolynomial (Fin n) K) (u w : Fin n → K) :
    {p : (Fin n → K) × ℙ K (Fin (k + 1) → K) //
      p ∈ leftKernelSolutionSet f u w ∧ p.1 ∉ zeroLocus K (jacobiSingularIdeal f k)} ≃
      weightedEDCriticalSet f k u w where
  toFun p := ⟨p.1.1, mem_weightedEDCriticalSet_of_mem_leftKernelSolutionSet h2 p.2.1 p.2.2⟩
  invFun x :=
    ⟨(x.1, (existsUnique_leftKernelSolution_of_mem_weightedEDCriticalSet h2 x.2).choose),
      (existsUnique_leftKernelSolution_of_mem_weightedEDCriticalSet h2 x.2).choose_spec.1,
      ((isWeightedEDCriticalPoint_iff.mp x.2).1).2⟩
  left_inv p := Subtype.ext (Prod.ext rfl
    ((existsUnique_leftKernelSolution_of_mem_weightedEDCriticalSet h2
      (mem_weightedEDCriticalSet_of_mem_leftKernelSolutionSet h2 p.2.1 p.2.2)).choose_spec.2
      p.1.2 p.2.1).symm)
  right_inv _ := Subtype.ext rfl
@[simp, grind =] theorem regularLeftKernelEquiv_apply (h2 : (2 : K) ≠ 0)
    (f : Fin k → MvPolynomial (Fin n) K) (u w : Fin n → K)
    (p : {q : (Fin n → K) × ℙ K (Fin (k + 1) → K) //
      q ∈ leftKernelSolutionSet f u w ∧ q.1 ∉ zeroLocus K (jacobiSingularIdeal f k)}) :
    (regularLeftKernelEquiv h2 f u w p : Fin n → K) = p.1.1 := rfl
@[simp, grind =] theorem regularLeftKernelEquiv_symm_apply_fst (h2 : (2 : K) ≠ 0)
    (f : Fin k → MvPolynomial (Fin n) K) (u w : Fin n → K) (x : weightedEDCriticalSet f k u w) :
    ((regularLeftKernelEquiv h2 f u w).symm x).1.1 = x.1 := rfl

/-- **Smooth Complete-Intersection Exactness**: when `zeroLocus K (jacobiSingularIdeal f k) = ∅`
and `(2 : K) ≠ 0`, `leftKernelSolutionSet f u w ≃ weightedEDCriticalSet f k u w`. -/
noncomputable def leftKernelSolutionSet_equiv_of_singular_empty (h2 : (2 : K) ≠ 0)
    {f : Fin k → MvPolynomial (Fin n) K} (hsing : zeroLocus K (jacobiSingularIdeal f k) = ∅)
    (u w : Fin n → K) : leftKernelSolutionSet f u w ≃ weightedEDCriticalSet f k u w :=
  (Equiv.subtypeEquivRight fun _ ↦ by simp [hsing]).symm.trans (regularLeftKernelEquiv h2 f u w)
@[simp, grind =] theorem leftKernelSolutionSet_equiv_of_singular_empty_apply (h2 : (2 : K) ≠ 0)
    {f : Fin k → MvPolynomial (Fin n) K} (hsing : zeroLocus K (jacobiSingularIdeal f k) = ∅)
    (u w : Fin n → K) (p : leftKernelSolutionSet f u w) :
    (leftKernelSolutionSet_equiv_of_singular_empty h2 hsing u w p : Fin n → K) = p.1.1 := rfl
@[simp, grind =] theorem leftKernelSolutionSet_equiv_of_singular_empty_symm_apply_fst
    (h2 : (2 : K) ≠ 0) {f : Fin k → MvPolynomial (Fin n) K}
    (hsing : zeroLocus K (jacobiSingularIdeal f k) = ∅) (u w : Fin n → K)
    (x : weightedEDCriticalSet f k u w) :
    ((leftKernelSolutionSet_equiv_of_singular_empty h2 hsing u w).symm x).1.1 = x.1 := rfl

/-- When `zeroLocus K (jacobiSingularIdeal f k) = ∅` and `(2 : K) ≠ 0`,
`(leftKernelSolutionSet f u w).ncard = (weightedEDCriticalSet f k u w).ncard`. -/
theorem ncard_leftKernelSolutionSet_of_singular_empty (h2 : (2 : K) ≠ 0)
    {f : Fin k → MvPolynomial (Fin n) K} (hsing : zeroLocus K (jacobiSingularIdeal f k) = ∅)
    (u w : Fin n → K) :
    (leftKernelSolutionSet f u w).ncard = (weightedEDCriticalSet f k u w).ncard :=
  Set.ncard_congr' (leftKernelSolutionSet_equiv_of_singular_empty h2 hsing u w)

/-- Over `[Infinite K]` with `(2 : K) ≠ 0`, when `zeroLocus K (jacobiSingularIdeal f k) = ∅` and
`HasConstantWeightedEDDegree f k 1 d`, `unitLeftKernelSolutionSet f u` generically has cardinality
`unitEDDegree f k`. -/
theorem unitLeftKernelSolutionSet_ncard_eq_unitEDDegree_of_singular_empty [Infinite K]
    (h2 : (2 : K) ≠ 0) {f : Fin k → MvPolynomial (Fin n) K} {d : ℕ}
    (hsing : zeroLocus K (jacobiSingularIdeal f k) = ∅)
    (hconst : HasConstantWeightedEDDegree f k 1 d) :
    ∃ Δ : MvPolynomial (Fin n) K, Δ ≠ 0 ∧ ∀ u : Fin n → K, eval u Δ ≠ 0 →
      (unitLeftKernelSolutionSet f u).Finite ∧
        (unitLeftKernelSolutionSet f u).ncard = unitEDDegree f k := by
  have hd : unitEDDegree f k = d := hconst.unitEDDegree_eq
  obtain ⟨Δ, hΔ, hcard⟩ := hconst; refine ⟨Δ, hΔ, fun u hu ↦ ?_⟩
  obtain ⟨hfin, hnc⟩ := hcard u hu
  have hfin_lk : (unitLeftKernelSolutionSet f u).Finite := by
    rw [unitLeftKernelSolutionSet_def, ← Set.finite_coe_iff]
    have : Finite (weightedEDCriticalSet f k u 1) := hfin.to_subtype
    exact Finite.of_equiv _ (leftKernelSolutionSet_equiv_of_singular_empty h2 hsing u 1).symm
  exact ⟨hfin_lk, by
    rw [unitLeftKernelSolutionSet_def, ncard_leftKernelSolutionSet_of_singular_empty h2 hsing u 1,
      hnc, hd]⟩

/-- When `u` avoids the singular normal locus of `f`, no point of
`affineLeftKernelSolutionSet f u w` projects into `zeroLocus K (jacobiSingularIdeal f k)`. -/
theorem notMem_jacobiSingularIdeal_of_mem_affineLeftKernelSolutionSet
    {f : Fin k → MvPolynomial (Fin n) K} {u w : Fin n → K}
    (hu : ∀ x ∈ zeroLocus K (jacobiSingularIdeal f k),
      (fun j ↦ w j * (x j - u j)) ∉ LinearMap.range (TauCeti.jacobiMatrixAt f x).vecMulLinear)
    {p : (Fin n → K) × ℙ K (Fin (k + 1) → K)} (hp : p ∈ affineLeftKernelSolutionSet f u w) :
    p.1 ∉ zeroLocus K (jacobiSingularIdeal f k) := by
  intro hsing; rcases hp with ⟨hmem, h0⟩
  rw [mem_leftKernelSolutionSet_iff, isLeftKernelSolution_iff] at hmem
  refine hu p.1 hsing ⟨fun i ↦ -(p.2.rep 0)⁻¹ * p.2.rep i.succ, funext fun j ↦ ?_⟩
  simp only [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, TauCeti.jacobiMatrixAt_apply,
    mul_assoc, ← Finset.mul_sum, eq_neg_of_add_eq_zero_right (hmem.2 j), neg_mul_neg,
    inv_mul_cancel_left₀ h0]

/-- **Affine-Chart Left-Kernel Bijection**: for `(2 : K) ≠ 0`, when `u` avoids the singular normal
locus of `f`, `affineLeftKernelSolutionSet f u w ≃ weightedEDCriticalSet f k u w`. -/
noncomputable def affineLeftKernelEquiv (h2 : (2 : K) ≠ 0) {f : Fin k → MvPolynomial (Fin n) K}
    {u w : Fin n → K} (hu : ∀ x ∈ zeroLocus K (jacobiSingularIdeal f k),
      (fun j ↦ w j * (x j - u j)) ∉ LinearMap.range (TauCeti.jacobiMatrixAt f x).vecMulLinear) :
    affineLeftKernelSolutionSet f u w ≃ weightedEDCriticalSet f k u w :=
  (Equiv.subtypeEquivRight fun _ ↦
    ⟨fun hp ↦ ⟨hp.1, notMem_jacobiSingularIdeal_of_mem_affineLeftKernelSolutionSet hu hp⟩,
      fun ⟨hp, hnsing⟩ ↦ ⟨hp, rep_zero_ne_zero_of_mem_leftKernelSolutionSet hp hnsing⟩⟩).trans
    (regularLeftKernelEquiv h2 f u w)
@[simp, grind =] theorem affineLeftKernelEquiv_apply (h2 : (2 : K) ≠ 0)
    {f : Fin k → MvPolynomial (Fin n) K} {u w : Fin n → K}
    (hu : ∀ x ∈ zeroLocus K (jacobiSingularIdeal f k),
      (fun j ↦ w j * (x j - u j)) ∉ LinearMap.range (TauCeti.jacobiMatrixAt f x).vecMulLinear)
    (p : affineLeftKernelSolutionSet f u w) :
    (affineLeftKernelEquiv h2 hu p : Fin n → K) = p.1.1 := rfl
@[simp, grind =] theorem affineLeftKernelEquiv_symm_apply_fst (h2 : (2 : K) ≠ 0)
    {f : Fin k → MvPolynomial (Fin n) K} {u w : Fin n → K}
    (hu : ∀ x ∈ zeroLocus K (jacobiSingularIdeal f k),
      (fun j ↦ w j * (x j - u j)) ∉ LinearMap.range (TauCeti.jacobiMatrixAt f x).vecMulLinear)
    (x : weightedEDCriticalSet f k u w) : ((affineLeftKernelEquiv h2 hu).symm x).1.1 = x.1 := rfl

/-- Coordinate characterization of `zeroLocus K (jacobiSingularIdeal f 1)` for a single polynomial
`f : Fin 1 → MvPolynomial (Fin n) K`. -/
theorem mem_zeroLocus_jacobiSingularIdeal_fin_one_iff
    (f : Fin 1 → MvPolynomial (Fin n) K) (x : Fin n → K) :
    x ∈ zeroLocus K (jacobiSingularIdeal f 1) ↔
      x ∈ zeroLocus K (Ideal.span (Set.range f)) ∧ ∀ j : Fin n, eval x (pderiv j (f 0)) = 0 := by
  have : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
  rw [mem_zeroLocus_jacobiSingularIdeal_iff, Nat.lt_one_iff, ← Nat.le_zero_eq,
    Matrix.rank_le_iff_forall_det_submatrix_eq_zero]
  refine and_congr_right fun _ ↦ ⟨fun h j ↦ ?_, fun h r c ↦ ?_⟩
  · simpa [Matrix.det_unique, TauCeti.jacobiMatrixAt_apply] using
      h ⟨fun _ ↦ 0, Function.injective_of_subsingleton _⟩
        ⟨fun _ ↦ j, Function.injective_of_subsingleton _⟩
  · simpa [Matrix.det_unique, Subsingleton.elim (r 0) 0, TauCeti.jacobiMatrixAt_apply] using h (c 0)

/-- For a hypersurface `f : Fin 1 → MvPolynomial (Fin n) K` with everywhere-nonzero weights `w`,
singular-normal avoidance holds whenever `u ∉ zeroLocus K (jacobiSingularIdeal f 1)`. -/
theorem notMem_range_vecMulLinear_of_notMem_jacobiSingularIdeal_hypersurface
    {f : Fin 1 → MvPolynomial (Fin n) K} {u w : Fin n → K} (hw : ∀ j, w j ≠ 0)
    (hu : u ∉ zeroLocus K (jacobiSingularIdeal f 1)) :
    ∀ x ∈ zeroLocus K (jacobiSingularIdeal f 1),
      (fun j ↦ w j * (x j - u j)) ∉ LinearMap.range (TauCeti.jacobiMatrixAt f x).vecMulLinear := by
  intro x hx ⟨μ, hμ⟩
  obtain ⟨_, hpderiv⟩ := (mem_zeroLocus_jacobiSingularIdeal_fin_one_iff f x).mp hx
  have hxu : x = u := funext fun j ↦ by
    have hj := congr_fun hμ j
    simp only [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_one,
      TauCeti.jacobiMatrixAt_apply, hpderiv j, mul_zero] at hj
    exact sub_eq_zero.mp ((mul_eq_zero.mp hj.symm).resolve_left (hw j))
  exact hu (hxu ▸ hx)

end RegularAndAffineLeftKernel

/-! ### Part 3: Hypersurface singular-point decomposition -/

section HypersurfaceDecomposition
variable {K : Type*} {n : ℕ} [Field K]

private theorem eq_mk_zero_one_iff_rep_zero_eq_zero (lam : ℙ K (Fin 2 → K)) :
    lam.rep 0 = 0 ↔ lam = Projectivization.mk K ![0, 1] (by simp) := by
  refine ⟨fun h0 ↦ ?_, ?_⟩
  · have h1 : lam.rep 1 ≠ 0 := fun h1 ↦
      lam.rep_ne_zero (funext fun i ↦ by fin_cases i <;> assumption)
    rw [← lam.mk_rep, Projectivization.mk_eq_mk_iff']
    exact ⟨lam.rep 1, funext fun i ↦ by fin_cases i <;> simp [h0]⟩
  · rintro rfl; by_contra hne; exact (mk_rep_zero_ne_zero_iff (by simp)).mp hne rfl

/-- For any hypersurface `f : Fin 1 → MvPolynomial (Fin n) K` and `u : Fin n → K`,
`unitLeftKernelSolutionSet f u` is the union of `affineLeftKernelSolutionSet f u 1` and
`zeroLocus K (jacobiSingularIdeal f 1) ×ˢ {[0 : 1]}`. -/
theorem unitLeftKernelSolutionSet_eq_union_singular
    (f : Fin 1 → MvPolynomial (Fin n) K) (u : Fin n → K) :
    unitLeftKernelSolutionSet f u = affineLeftKernelSolutionSet f u 1 ∪
      zeroLocus K (jacobiSingularIdeal f 1) ×ˢ {Projectivization.mk K ![0, 1] (by simp)} := by
  ext ⟨x, lam⟩; by_cases h0 : lam.rep 0 = 0
  · have hlam := (eq_mk_zero_one_iff_rep_zero_eq_zero lam).mp h0; subst hlam
    simp only [Set.mem_union, mem_affineLeftKernelSolutionSet_iff, h0, ne_eq, not_true_eq_false,
      and_false, false_or, Set.mem_prod, Set.mem_singleton_iff, and_true,
      unitLeftKernelSolutionSet_def, mk_mem_leftKernelSolutionSet_iff,
      mem_zeroLocus_jacobiSingularIdeal_fin_one_iff, Fin.sum_univ_one]; simp
  · have hlam := mt (eq_mk_zero_one_iff_rep_zero_eq_zero lam).mpr h0
    rw [unitLeftKernelSolutionSet_def]
    simp [mem_affineLeftKernelSolutionSet_iff, -leftKernelSolutionSet_one, h0, hlam]

/-- Disjointness of `affineLeftKernelSolutionSet f u 1` and
`zeroLocus K (jacobiSingularIdeal f 1) ×ˢ {[0 : 1]}`. -/
theorem disjoint_affineLeftKernelSolutionSet_singular
    (f : Fin 1 → MvPolynomial (Fin n) K) (u : Fin n → K) :
    Disjoint (affineLeftKernelSolutionSet f u 1)
      (zeroLocus K (jacobiSingularIdeal f 1) ×ˢ {Projectivization.mk K ![0, 1] (by simp)}) := by
  rw [Set.disjoint_left]; rintro ⟨_, lam⟩ haff ⟨_, hlam⟩
  rw [Set.mem_singleton_iff] at hlam; subst hlam
  exact (mk_rep_zero_ne_zero_iff (by simp)).mp haff.2 rfl

/-- **Hypersurface Left-Kernel Cardinality Formula**: for `(2 : K) ≠ 0` and
`u ∉ zeroLocus K (jacobiSingularIdeal f 1)`, when `unitEDCriticalSet f 1 u` and
`zeroLocus K (jacobiSingularIdeal f 1)` are finite, `unitLeftKernelSolutionSet f u` is finite of
cardinality `(unitEDCriticalSet f 1 u).ncard + (zeroLocus K (jacobiSingularIdeal f 1)).ncard`. -/
theorem unitLeftKernelSolutionSet_ncard_eq_add_singular (h2 : (2 : K) ≠ 0)
    {f : Fin 1 → MvPolynomial (Fin n) K} {u : Fin n → K}
    (hu : u ∉ zeroLocus K (jacobiSingularIdeal f 1)) (hfin₁ : (unitEDCriticalSet f 1 u).Finite)
    (hfin₂ : (zeroLocus K (jacobiSingularIdeal f 1)).Finite) :
    (unitLeftKernelSolutionSet f u).Finite ∧ (unitLeftKernelSolutionSet f u).ncard =
      (unitEDCriticalSet f 1 u).ncard + (zeroLocus K (jacobiSingularIdeal f 1)).ncard := by
  have havoid := notMem_range_vecMulLinear_of_notMem_jacobiSingularIdeal_hypersurface
    (w := (1 : Fin n → K)) (fun _ ↦ one_ne_zero) hu
  let eAff : affineLeftKernelSolutionSet f u 1 ≃ unitEDCriticalSet f 1 u :=
    affineLeftKernelEquiv h2 havoid
  let pt : ℙ K (Fin 2 → K) := Projectivization.mk K ![0, 1] (by simp)
  let singProd := zeroLocus K (jacobiSingularIdeal f 1) ×ˢ {pt}
  have hfin_aff : (affineLeftKernelSolutionSet f u 1).Finite := by
    rw [← Set.finite_coe_iff]; have : Finite (unitEDCriticalSet f 1 u) := hfin₁.to_subtype
    exact Finite.of_equiv _ eAff.symm
  have hfin_sing : singProd.Finite := hfin₂.prod (Set.finite_singleton pt)
  have hnc_sing : singProd.ncard = (zeroLocus K (jacobiSingularIdeal f 1)).ncard :=
    Set.ncard_congr'
      { toFun := fun p ↦ ⟨p.1.1, p.2.1⟩
        invFun := fun x ↦ ⟨(x.1, pt), x.2, rfl⟩
        left_inv := fun p ↦ Subtype.ext (Prod.ext rfl p.2.2.symm)
        right_inv := fun _ ↦ rfl }
  rw [unitLeftKernelSolutionSet_eq_union_singular f u]
  exact ⟨hfin_aff.union hfin_sing, by
    rw [Set.ncard_union_eq (disjoint_affineLeftKernelSolutionSet_singular f u) hfin_aff hfin_sing,
      Set.ncard_congr' eAff, hnc_sing]⟩

end HypersurfaceDecomposition

end Papers.arxiv_2607_13277
