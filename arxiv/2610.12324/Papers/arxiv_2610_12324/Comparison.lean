module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Augusto Paredes Salazar, James
   Usevitch, Ankit Goel, "Convex Safety Filtering via Spectral Selection for Nonconvex Safe
   Sets", arXiv:2610.12324 (v1), https://arxiv.org/abs/2610.12324. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_12324.Obstacles
public import Papers.arxiv_2610_12324.SpectralSelection

import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Full-Matrix Weyl Comparison and Specializations to Nonconvex Obstacle Safe Sets

Formalizes Sections IV.C and IV.D of Paredes Salazar, Usevitch, and Goel (`arXiv:2610.12324v1`)
under standard Lean axioms:

1. **Comparison with the full-matrix identity-shift condition** (Section IV.C, Proposition 4.2):
   `fullMatrixAdmissibleSet` (Eq. (24)), convexity under matrix concavity
   (`convex_fullMatrixAdmissibleSet`), inclusion into the spectral-selection admissible set
   (`fullMatrixAdmissibleSet_subset_spectralFilterAdmissibleSet`), one-step and geometric lower
   bounds on `\lambda_j(H(x_k))` (`fullMatrix_eigenvalue_step_bound`,
   `fullMatrix_eigenvalue_geometric_bound`), and forward invariance of `\mathcal{S}^{(j)}`
   (`fullMatrix_forward_invariant`, `fullMatrix_isForwardInvariant`).
2. **Rank-one specialization at `j = p`** (Section IV.D, Eq. (25)): `leadingEigenvector` (unit
   eigenvector associated with `\lambda_p(A)`), `scalarFilterAdmissibleSet`, and exact equality
   `spectralFilterAdmissibleSet_last_eq_scalarFilterAdmissibleSet` reducing the `1 × 1` matrix
   compression inequality to a single scalar quadratic-form inequality.
3. **Specialization to the three obstacle classes**:
   - *Complement of a polytope* (Eq. (12)): `polytope_basis_eigenvector_constraint`,
     `exists_polytope_maximizer_basis_eigenvector`, `polytope_controlAffineStep_linear_iff`, and
     `scalarFilterAdmissibleSet_polytope_eq_of_unique_max`.
   - *Complement of a spectrahedron* (Eq. (14)): `spectrahedronBarrierMatrix_quadratic_step` and
     `spectrahedron_scalar_constraint_affine`.
   - *Union of convex sets* (Eq. (16)): `union_basis_eigenvector_constraint_iff_lmi`,
     `exists_union_maximizer_basis_eigenvector`, `convex_union_component_lmi_admissibleSet`, and
     `scalarFilterAdmissibleSet_union_eq_lmi_of_unique_max`.

## Main declarations

- `fullMatrixAdmissibleSet`, `convex_fullMatrixAdmissibleSet`,
  `fullMatrixAdmissibleSet_subset_spectralFilterAdmissibleSet`,
  `fullMatrix_eigenvalue_step_bound`, `fullMatrix_eigenvalue_geometric_bound`,
  `fullMatrix_forward_invariant`, `fullMatrix_isForwardInvariant`.
- `leadingEigenvector`, `leadingEigenvector_dotProduct_self`, `mulVec_leadingEigenvector`,
  `scalarFilterAdmissibleSet`, `spectralFilterAdmissibleSet_last_eq_scalarFilterAdmissibleSet`,
  `convex_scalarFilterAdmissibleSet`.
- `polytope_basis_eigenvector_constraint`, `exists_polytope_maximizer_basis_eigenvector`,
  `scalarFilterAdmissibleSet_polytope_eq_of_unique_max`,
  `spectrahedronBarrierMatrix_quadratic_step`, `spectrahedron_scalar_constraint_affine`,
  `union_basis_eigenvector_constraint_iff_lmi`, `exists_union_maximizer_basis_eigenvector`,
  `convex_union_component_lmi_admissibleSet`,
  `scalarFilterAdmissibleSet_union_eq_lmi_of_unique_max`.

## Source correspondence

- `main.tex`:
  - Section IV.C, Eq. (24): `fullMatrixAdmissibleSet`, `mem_fullMatrixAdmissibleSet_iff`,
    `convex_fullMatrixAdmissibleSet`
  - Proposition 4.2: `fullMatrixAdmissibleSet_subset_spectralFilterAdmissibleSet`,
    `fullMatrix_eigenvalue_step_bound`, `fullMatrix_eigenvalue_geometric_bound`,
    `fullMatrix_forward_invariant`, `fullMatrix_isForwardInvariant`
  - Section IV.D, Eq. (25): `leadingEigenvector`, `leadingEigenvector_dotProduct_self`,
    `mulVec_leadingEigenvector`, `scalarFilterAdmissibleSet`,
    `spectralFilterAdmissibleSet_last_eq_scalarFilterAdmissibleSet`
  - Section IV.D, Eq. (12): `polytope_basis_eigenvector_constraint`,
    `exists_polytope_maximizer_basis_eigenvector`, `polytope_controlAffineStep_linear_iff`,
    `scalarFilterAdmissibleSet_polytope_eq_of_unique_max`
  - Section IV.D, Eq. (14): `spectrahedronBarrierMatrix_quadratic_step`,
    `spectrahedron_scalar_constraint_affine`
  - Section IV.D, Eq. (16): `union_basis_eigenvector_constraint_iff_lmi`,
    `exists_union_maximizer_basis_eigenvector`, `convex_union_component_lmi_admissibleSet`,
    `scalarFilterAdmissibleSet_union_eq_lmi_of_unique_max`
-/

@[expose] public section

namespace Papers.arxiv_2610_12324

open Matrix
open scoped MatrixOrder

/-! ### Internal Spectral and Rank-One Helpers -/

section Helpers

private lemma posSemidef_fin_eq_one_iff {m : ℕ} (hm : m = 1) {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.IsSymm) :
    M.PosSemidef ↔ 0 ≤ M ⟨0, by omega⟩ ⟨0, by omega⟩ := by
  let k₀ : Fin m := ⟨0, by omega⟩
  have huniv : ∀ k : Fin m, k = k₀ := fun k ↦ Fin.ext (by dsimp [k₀]; omega)
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨_, hquad⟩ ↦ ?_, fun h00 ↦ ⟨isHermitian_iff_isSymm.mpr hM, fun w ↦ ?_⟩⟩
  · have hw := hquad (fun _ ↦ 1)
    have hsum : star (fun _ : Fin m ↦ (1 : ℝ)) ⬝ᵥ (M *ᵥ fun _ ↦ 1) = M k₀ k₀ := by
      simp only [star_trivial, dotProduct, mulVec]
      rw [Finset.sum_eq_single k₀ (fun k _ hk ↦ (hk (huniv k)).elim)
        (fun h ↦ (h (Finset.mem_univ k₀)).elim)]
      rw [Finset.sum_eq_single k₀ (fun k _ hk ↦ (hk (huniv k)).elim)
        (fun h ↦ (h (Finset.mem_univ k₀)).elim)]
      ring
    rwa [hsum] at hw
  · have hsum : star w ⬝ᵥ (M *ᵥ w) = M k₀ k₀ * (w k₀ * w k₀) := by
      simp only [star_trivial, dotProduct, mulVec]
      rw [Finset.sum_eq_single k₀ (fun k _ hk ↦ (hk (huniv k)).elim)
        (fun h ↦ (h (Finset.mem_univ k₀)).elim)]
      rw [Finset.sum_eq_single k₀ (fun k _ hk ↦ (hk (huniv k)).elim)
        (fun h ↦ (h (Finset.mem_univ k₀)).elim)]
      ring
    rw [hsum]
    exact mul_nonneg h00 (mul_self_nonneg (w k₀))

private lemma smul_one_le_iff_le_eigenvaluesInc_zero {q : Type*} [Fintype q] [DecidableEq q]
    {M : Matrix q q ℝ} (hM : M.IsSymm) (hq : 0 < Fintype.card q) (c : ℝ) :
    c • (1 : Matrix q q ℝ) ≤ M ↔
      c ≤ (isHermitian_iff_isSymm.mpr hM).eigenvaluesInc ⟨0, hq⟩ := by
  let hMh : M.IsHermitian := isHermitian_iff_isSymm.mpr hM
  rw [Matrix.le_iff]
  refine ⟨fun hpsd ↦ ?_, fun hc ↦ ?_⟩
  · let e : Fin (Fintype.card q) ≃ q := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card q))
    let r : q := e (⟨0, hq⟩ : Fin (Fintype.card q)).rev
    have heig : hMh.eigenvalues r = hMh.eigenvaluesInc ⟨0, hq⟩ := by
      rw [show r = e (⟨0, hq⟩ : Fin (Fintype.card q)).rev from rfl,
        hMh.eigenvalues_apply_equivOfCardEq, ← hMh.eigenvaluesInc_def]
    let u : EuclideanSpace ℝ q := hMh.eigenvectorBasis r
    let v : q → ℝ := ⇑u
    have hu_norm : ‖u‖ = 1 := hMh.eigenvectorBasis.orthonormal.1 r
    have hvv : v ⬝ᵥ v = 1 := by
      have hsq : ‖u‖ ^ 2 = v ⬝ᵥ v := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [v, dotProduct, Real.norm_eq_abs, sq, abs_mul_abs_self]
      rw [← hsq, hu_norm, one_pow]
    have hMv : M *ᵥ v = (hMh.eigenvalues r) • v := hMh.mulVec_eigenvectorBasis r
    have hnonneg : 0 ≤ v ⬝ᵥ (M - c • (1 : Matrix q q ℝ)) *ᵥ v := by
      simpa only [star_trivial] using hpsd.dotProduct_mulVec_nonneg v
    simp only [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, hMv, hvv, mul_one, heig] at hnonneg
    linarith
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hMh.sub (isHermitian_one.smul_real c), fun w ↦ ?_⟩
    by_cases hw : w = 0
    · simp [hw]
    · have : Nonempty q := Fintype.card_pos_iff.mp hq
      have hww_nonneg : 0 ≤ w ⬝ᵥ w :=
        Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (w i)
      have hww_ne : w ⬝ᵥ w ≠ 0 := by
        intro h0
        apply hw
        ext i
        have hi0 : w i * w i = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ mul_self_nonneg (w j))).mp h0 i
            (Finset.mem_univ i)
        exact mul_self_eq_zero.mp hi0
      have hww_pos : 0 < w ⬝ᵥ w := lt_of_le_of_ne hww_nonneg hww_ne.symm
      have hray : c ≤ (w ⬝ᵥ M *ᵥ w) / (w ⬝ᵥ w) := by
        have h0 := hMh.eigenvaluesInc_zero_le_rayleighQuotient hw
        rw [rayleighQuotient_def] at h0
        exact hc.trans h0
      have hmul : c * (w ⬝ᵥ w) ≤ w ⬝ᵥ M *ᵥ w := (le_div_iff₀ hww_pos).mp hray
      simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul]
      linarith

end Helpers

/-! ### 1. Comparison with the Full-Matrix Identity-Shift Condition (Section IV.C) -/

section FullMatrixComparison

variable {n m p : Type*} [Fintype m] [Fintype p] [DecidableEq p]

/-- Admissible control input set defined by the full-matrix Loewner shift inequality
`H(x) - γ \lambda_j(H(x)) I_p ≤ H(f(x) + g(x) u)` (Eq. (24)). -/
def fullMatrixAdmissibleSet (f : (n → ℝ) → (n → ℝ)) (g : (n → ℝ) → Matrix n m ℝ)
    (H : (n → ℝ) → Matrix p p ℝ) (hH : ∀ x, (H x).IsSymm)
    (j : Fin (Fintype.card p)) (γ : ℝ) (x : n → ℝ) : Set (m → ℝ) :=
  {u : m → ℝ |
    H x - (γ * (isHermitian_iff_isSymm.mpr (hH x)).eigenvaluesInc j) • 1 ≤
      H (controlAffineStep f g x u)}

/-- Definitional characterization of `fullMatrixAdmissibleSet`. -/
theorem fullMatrixAdmissibleSet_def (f : (n → ℝ) → (n → ℝ)) (g : (n → ℝ) → Matrix n m ℝ)
    (H : (n → ℝ) → Matrix p p ℝ) (hH : ∀ x, (H x).IsSymm)
    (j : Fin (Fintype.card p)) (γ : ℝ) (x : n → ℝ) :
    fullMatrixAdmissibleSet f g H hH j γ x =
      {u : m → ℝ |
        H x - (γ * (isHermitian_iff_isSymm.mpr (hH x)).eigenvaluesInc j) • 1 ≤
          H (controlAffineStep f g x u)} := rfl

@[simp, grind =]
theorem mem_fullMatrixAdmissibleSet_iff {f : (n → ℝ) → (n → ℝ)} {g : (n → ℝ) → Matrix n m ℝ}
    {H : (n → ℝ) → Matrix p p ℝ} {hH : ∀ x, (H x).IsSymm}
    {j : Fin (Fintype.card p)} {γ : ℝ} {x : n → ℝ} {u : m → ℝ} :
    u ∈ fullMatrixAdmissibleSet f g H hH j γ x ↔
      H x - (γ * (isHermitian_iff_isSymm.mpr (hH x)).eigenvaluesInc j) • 1 ≤
        H (controlAffineStep f g x u) := Iff.rfl

/-- **Convexity of `fullMatrixAdmissibleSet` under matrix concavity** (Section IV.C, Eq. (24)):
when `H` is matrix concave, `fullMatrixAdmissibleSet` is convex in `u` for every state `x`. -/
theorem convex_fullMatrixAdmissibleSet (f : (n → ℝ) → (n → ℝ)) (g : (n → ℝ) → Matrix n m ℝ)
    {H : (n → ℝ) → Matrix p p ℝ} (hH : IsMatrixConcave H)
    (j : Fin (Fintype.card p)) (γ : ℝ) (x : n → ℝ) :
    Convex ℝ (fullMatrixAdmissibleSet f g H hH.isSymm j γ x) := by
  have hcomp : IsMatrixConcave (fun u : m → ℝ ↦ H (controlAffineStep f g x u)) := by
    simpa only [controlAffineStep_def, mulVecLin_apply, add_comm (f x)] using
      hH.comp_affine (g x).mulVecLin (f x)
  exact hcomp.convex_superlevel
    (H x - (γ * (isHermitian_iff_isSymm.mpr (hH.isSymm x)).eigenvaluesInc j) • 1)

/-- **Full-matrix Weyl constraint implies spectral-selection constraint** (Proposition 4.2,
Eq. (24)): for `0 ≤ γ`, every control input `u` satisfying the full-matrix inequality
`H(x) - γ \lambda_j(H(x)) I_p ≤ H(f(x) + g(x) u)` also satisfies the compressed spectral filter
inequality `(1 - γ) \Lambda(x) ≤ Y(x)ᵀ H(f(x) + g(x) u) Y(x)`. -/
theorem fullMatrixAdmissibleSet_subset_spectralFilterAdmissibleSet
    {f : (n → ℝ) → (n → ℝ)} {g : (n → ℝ) → Matrix n m ℝ}
    {H : (n → ℝ) → Matrix p p ℝ} {hH : ∀ x, (H x).IsSymm}
    {j : Fin (Fintype.card p)} {γ : ℝ} (hγ0 : 0 ≤ γ) {x : n → ℝ} :
    fullMatrixAdmissibleSet f g H hH j γ x ⊆ spectralFilterAdmissibleSet f g H hH j γ x := by
  intro u hu
  rw [mem_fullMatrixAdmissibleSet_iff] at hu
  rw [spectralFilterAdmissibleSet_def, mem_sdteAdmissibleSet_iff, spectralSafeSubsetFn_def]
  let x' := controlAffineStep f g x u
  let Y := selectedEigenvectors H hH j x
  let Λ := selectedEigenvalueDiag H hH j x
  let lamj := (isHermitian_iff_isSymm.mpr (hH x)).eigenvaluesInc j
  have hpsd_comp : (Yᴴ * (H x' - (H x - (γ * lamj) • 1)) * Y).PosSemidef :=
    (Matrix.le_iff.mp hu).conjTranspose_mul_mul_same Y
  have hYtY : Yᵀ * Y = 1 :=
    isOrthonormalCols_iff.mp (isOrthonormalCols_selectedEigenvectors H hH j x)
  have hconj_expand :
      Yᴴ * (H x' - (H x - (γ * lamj) • 1)) * Y =
        Yᵀ * H x' * Y - (Λ - (γ * lamj) • 1) := by
    rw [conjTranspose_eq_transpose_of_trivial]
    calc Yᵀ * (H x' - (H x - (γ * lamj) • (1 : Matrix p p ℝ))) * Y
        = Yᵀ * H x' * Y - Yᵀ * (H x - (γ * lamj) • (1 : Matrix p p ℝ)) * Y := by
            rw [Matrix.mul_sub, Matrix.sub_mul]
      _ = Yᵀ * H x' * Y -
            (Yᵀ * H x * Y - (γ * lamj) • (Yᵀ * (1 : Matrix p p ℝ) * Y)) := by
            rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
      _ = Yᵀ * H x' * Y - (Λ - (γ * lamj) • 1) := by
            rw [Matrix.mul_one, hYtY]; rfl
  rw [hconj_expand] at hpsd_comp
  have hstep2 : Λ - (γ * lamj) • 1 ≤ Yᵀ * H x' * Y := Matrix.le_iff.mpr hpsd_comp
  have hΛ_ge : (Λ - lamj • 1).PosSemidef := by
    have hdiag : Λ - lamj • (1 : Matrix (Fin (Fintype.card p - j.1))
        (Fin (Fintype.card p - j.1)) ℝ) =
        Matrix.diagonal fun k : Fin (Fintype.card p - j.1) ↦
          (isHermitian_iff_isSymm.mpr (hH x)).eigenvaluesInc ⟨j.1 + k.1, by omega⟩ - lamj := by
      rw [show Λ = selectedEigenvalueDiag H hH j x from rfl, selectedEigenvalueDiag_eq_diagonal,
        ← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.diagonal_sub]
      congr 1; ext k; simp [lamj]
    rw [hdiag, Matrix.posSemidef_diagonal_iff]
    intro k
    exact sub_nonneg.mpr
      ((isHermitian_iff_isSymm.mpr (hH x)).eigenvaluesInc_mono (Nat.le_add_right j.1 k.1))
  have hstep1 : (1 - γ) • Λ ≤ Λ - (γ * lamj) • 1 := by
    rw [Matrix.le_iff]
    have halg : (Λ - (γ * lamj) • (1 : Matrix (Fin (Fintype.card p - j.1))
        (Fin (Fintype.card p - j.1)) ℝ)) - (1 - γ) • Λ =
        γ • (Λ - lamj • 1) := by
      rw [sub_smul, one_smul, smul_sub, smul_smul]
      abel
    rw [halg]
    exact hΛ_ge.smul hγ0
  exact hstep1.trans hstep2

/-- **One-step Weyl eigenvalue bound under the full-matrix constraint** (Proposition 4.2): if
`u ∈ fullMatrixAdmissibleSet f g H hH j γ x`, then
`(1 - γ) * \lambda_j(H(x)) ≤ \lambda_j(H(f(x) + g(x) u))`. -/
theorem fullMatrix_eigenvalue_step_bound
    {f : (n → ℝ) → (n → ℝ)} {g : (n → ℝ) → Matrix n m ℝ}
    {H : (n → ℝ) → Matrix p p ℝ} {hH : ∀ x, (H x).IsSymm}
    {j : Fin (Fintype.card p)} {γ : ℝ} {x : n → ℝ} {u : m → ℝ}
    (hu : u ∈ fullMatrixAdmissibleSet f g H hH j γ x) :
    (1 - γ) * (isHermitian_iff_isSymm.mpr (hH x)).eigenvaluesInc j ≤
      (isHermitian_iff_isSymm.mpr (hH (controlAffineStep f g x u))).eigenvaluesInc j := by
  let x' := controlAffineStep f g x u
  let hHx := isHermitian_iff_isSymm.mpr (hH x)
  let c := -(γ * hHx.eigenvaluesInc j)
  have hn : 0 < Fintype.card p := Fin.pos j
  have hshift_symm : (H x + c • (1 : Matrix p p ℝ)).IsSymm := (hH x).add (isSymm_one.smul c)
  have hle : H x + c • (1 : Matrix p p ℝ) ≤ H x' := by
    simpa only [c, neg_smul, sub_eq_add_neg] using mem_fullMatrixAdmissibleSet_iff.mp hu
  have hmono := eigenvaluesInc_mono_of_le hshift_symm (hH x') hle j
  have hweyl := weyl_eigenvaluesInc_add (hH x) (isSymm_one.smul c) hn j
  have hc_le : c ≤ (isHermitian_iff_isSymm.mpr (isSymm_one.smul c)).eigenvaluesInc ⟨0, hn⟩ :=
    (smul_one_le_iff_le_eigenvaluesInc_zero (isSymm_one.smul c) hn c).mp le_rfl
  have h1 : (1 - γ) * hHx.eigenvaluesInc j = hHx.eigenvaluesInc j + c := by
    dsimp [c]; ring
  linarith

/-- **Geometric lower bound on `\lambda_j(H(x_k))` under the full-matrix constraint**
(Proposition 4.2, Eq. (24)): for `0 < γ ≤ 1` and any trajectory `(x_k, u_k)` satisfying
`x_{k+1} = f(x_k) + g(x_k) u_k` and `u_k ∈ fullMatrixAdmissibleSet f g H hH j γ (x_k)` for all `k`,
`(1 - γ)^k * \lambda_j(H(x_0)) ≤ \lambda_j(H(x_k))` for all `k : ℕ`. -/
theorem fullMatrix_eigenvalue_geometric_bound
    {f : (n → ℝ) → (n → ℝ)} {g : (n → ℝ) → Matrix n m ℝ}
    {H : (n → ℝ) → Matrix p p ℝ} {hH : ∀ x, (H x).IsSymm}
    {j : Fin (Fintype.card p)} {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    {x : ℕ → (n → ℝ)} {u : ℕ → (m → ℝ)}
    (hstep : ∀ k, x (k + 1) = controlAffineStep f g (x k) (u k))
    (hu : ∀ k, u k ∈ fullMatrixAdmissibleSet f g H hH j γ (x k)) (k : ℕ) :
    (1 - γ) ^ k * (isHermitian_iff_isSymm.mpr (hH (x 0))).eigenvaluesInc j ≤
      (isHermitian_iff_isSymm.mpr (hH (x k))).eigenvaluesInc j :=
  spectralFilter_eigenvalue_geometric_bound hγ1 hstep
    (fun t ↦ fullMatrixAdmissibleSet_subset_spectralFilterAdmissibleSet hγ0.le (hu t)) j le_rfl k

/-- **Forward invariance of `\mathcal{S}^{(j)}` under the full-matrix constraint** (Proposition 4.2,
Eq. (24)): for `0 < γ ≤ 1`, any trajectory `(x_k, u_k)` starting in `disjunctiveSafeSet H hH j`
and satisfying `u_k ∈ fullMatrixAdmissibleSet` at every step stays in `disjunctiveSafeSet H hH j`
for all `k : ℕ`. -/
theorem fullMatrix_forward_invariant
    {f : (n → ℝ) → (n → ℝ)} {g : (n → ℝ) → Matrix n m ℝ}
    {H : (n → ℝ) → Matrix p p ℝ} {hH : ∀ x, (H x).IsSymm}
    {j : Fin (Fintype.card p)} {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    {x : ℕ → (n → ℝ)} {u : ℕ → (m → ℝ)}
    (hstep : ∀ k, x (k + 1) = controlAffineStep f g (x k) (u k))
    (hu : ∀ k, u k ∈ fullMatrixAdmissibleSet f g H hH j γ (x k))
    (hx0 : x 0 ∈ disjunctiveSafeSet H hH j) :
    ∀ k, x k ∈ disjunctiveSafeSet H hH j :=
  spectralFilter_forward_invariant hγ1 hstep
    (fun t ↦ fullMatrixAdmissibleSet_subset_spectralFilterAdmissibleSet hγ0.le (hu t)) hx0

/-- State-feedback form of forward invariance under `fullMatrixAdmissibleSet` (Proposition 4.2):
for `0 < γ ≤ 1`, any feedback law `κ` selecting inputs in `fullMatrixAdmissibleSet` renders
`disjunctiveSafeSet H hH j` forward invariant. -/
theorem fullMatrix_isForwardInvariant
    {f : (n → ℝ) → (n → ℝ)} {g : (n → ℝ) → Matrix n m ℝ}
    {H : (n → ℝ) → Matrix p p ℝ} {hH : ∀ x, (H x).IsSymm}
    {j : Fin (Fintype.card p)} {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    {κ : (n → ℝ) → (m → ℝ)}
    (hκ : ∀ x, κ x ∈ fullMatrixAdmissibleSet f g H hH j γ x) :
    IsForwardInvariant f g κ (disjunctiveSafeSet H hH j) :=
  fun x₀ hx0 k ↦
    fullMatrix_forward_invariant hγ0 hγ1 (closedLoopTrajectory_succ f g κ x₀)
      (fun _ ↦ hκ _) hx0 k

end FullMatrixComparison

/-! ### 2. Rank-One Specialization at `j = p` (Section IV.D) -/

section ScalarSpecialization

/-- Unit eigenvector of a real symmetric matrix `A : Matrix p p ℝ` associated with its largest
ascending eigenvalue `\lambda_p(A)`, extracted as the single column of `topEigenvectors` at
`j = card p - 1` (Section IV.D). -/
noncomputable def leadingEigenvector {p : Type*} [Fintype p] [DecidableEq p]
    {A : Matrix p p ℝ} (hA : A.IsSymm) (hn : 0 < Fintype.card p) : p → ℝ :=
  fun i ↦ topEigenvectors hA ⟨Fintype.card p - 1, Nat.sub_lt hn zero_lt_one⟩ i ⟨0, by omega⟩

/-- Definitional characterization of `leadingEigenvector`. -/
theorem leadingEigenvector_def {p : Type*} [Fintype p] [DecidableEq p]
    {A : Matrix p p ℝ} (hA : A.IsSymm) (hn : 0 < Fintype.card p) (i : p) :
    leadingEigenvector hA hn i =
      topEigenvectors hA ⟨Fintype.card p - 1, Nat.sub_lt hn zero_lt_one⟩ i ⟨0, by omega⟩ := rfl

/-- `leadingEigenvector hA hn` has unit Euclidean norm (`v ⬝ᵥ v = 1`) (Section IV.D). -/
theorem leadingEigenvector_dotProduct_self {p : Type*} [Fintype p] [DecidableEq p]
    {A : Matrix p p ℝ} (hA : A.IsSymm) (hn : 0 < Fintype.card p) :
    leadingEigenvector hA hn ⬝ᵥ leadingEigenvector hA hn = 1 := by
  let jLast : Fin (Fintype.card p) := ⟨Fintype.card p - 1, Nat.sub_lt hn zero_lt_one⟩
  let k₀ : Fin (Fintype.card p - jLast.1) := ⟨0, by dsimp [jLast]; omega⟩
  have hortho := isOrthonormalCols_iff.mp (isOrthonormalCols_topEigenvectors hA jLast)
  have hentry := congrFun (congrFun hortho k₀) k₀
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, dotProduct,
    leadingEigenvector_def, jLast, k₀] using hentry

/-- `leadingEigenvector hA hn` is an eigenvector of `A` with eigenvalue `\lambda_p(A)`
(Section IV.D). -/
theorem mulVec_leadingEigenvector {p : Type*} [Fintype p] [DecidableEq p]
    {A : Matrix p p ℝ} (hA : A.IsSymm) (hn : 0 < Fintype.card p) :
    A *ᵥ leadingEigenvector hA hn =
      ((isHermitian_iff_isSymm.mpr hA).eigenvaluesInc
        ⟨Fintype.card p - 1, Nat.sub_lt hn zero_lt_one⟩) • leadingEigenvector hA hn := by
  let hAh := isHermitian_iff_isSymm.mpr hA
  let jLast : Fin (Fintype.card p) := ⟨Fintype.card p - 1, Nat.sub_lt hn zero_lt_one⟩
  let e : Fin (Fintype.card p) ≃ p := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card p))
  let jSum : Fin (Fintype.card p) := ⟨jLast.1 + 0, by omega⟩
  let idx : p := e jSum.rev
  have hvec : leadingEigenvector hA hn = ⇑(hAh.eigenvectorBasis idx) := by
    ext i
    exact topEigenvectors_def hA jLast i ⟨0, by dsimp [jLast]; omega⟩
  have heig : hAh.eigenvalues idx = hAh.eigenvaluesInc jLast := by
    rw [show idx = e jSum.rev from rfl, hAh.eigenvalues_apply_equivOfCardEq,
      ← hAh.eigenvaluesInc_def]
    congr 1
  rw [hvec, hAh.mulVec_eigenvectorBasis idx, heig]

/-- Quadratic form of `A` at `leadingEigenvector hA hn` equals `\lambda_p(A)` (Section IV.D). -/
theorem leadingEigenvector_dotProduct_mulVec {p : Type*} [Fintype p] [DecidableEq p]
    {A : Matrix p p ℝ} (hA : A.IsSymm) (hn : 0 < Fintype.card p) :
    leadingEigenvector hA hn ⬝ᵥ A *ᵥ leadingEigenvector hA hn =
      (isHermitian_iff_isSymm.mpr hA).eigenvaluesInc
        ⟨Fintype.card p - 1, Nat.sub_lt hn zero_lt_one⟩ := by
  rw [mulVec_leadingEigenvector hA hn, dotProduct_smul, smul_eq_mul,
    leadingEigenvector_dotProduct_self hA hn, mul_one]

/-- Scalar safety filter admissible set at `j = p` (`r = 1`), given by
`(1 - γ) \lambda_p(H(x)) ≤ v(x)ᵀ H(f(x) + g(x) u) v(x)` (Eq. (25)). -/
def scalarFilterAdmissibleSet {n m p : Type*} [Fintype m] [Fintype p] [DecidableEq p]
    (f : (n → ℝ) → (n → ℝ)) (g : (n → ℝ) → Matrix n m ℝ)
    (H : (n → ℝ) → Matrix p p ℝ) (hH : ∀ x, (H x).IsSymm)
    (hn : 0 < Fintype.card p) (γ : ℝ) (x : n → ℝ) : Set (m → ℝ) :=
  {u : m → ℝ |
    (1 - γ) * (isHermitian_iff_isSymm.mpr (hH x)).eigenvaluesInc
        ⟨Fintype.card p - 1, Nat.sub_lt hn zero_lt_one⟩ ≤
      leadingEigenvector (hH x) hn ⬝ᵥ
        H (controlAffineStep f g x u) *ᵥ leadingEigenvector (hH x) hn}

/-- Definitional characterization of `scalarFilterAdmissibleSet`. -/
theorem scalarFilterAdmissibleSet_def {n m p : Type*} [Fintype m] [Fintype p] [DecidableEq p]
    (f : (n → ℝ) → (n → ℝ)) (g : (n → ℝ) → Matrix n m ℝ)
    (H : (n → ℝ) → Matrix p p ℝ) (hH : ∀ x, (H x).IsSymm)
    (hn : 0 < Fintype.card p) (γ : ℝ) (x : n → ℝ) :
    scalarFilterAdmissibleSet f g H hH hn γ x =
      {u : m → ℝ |
        (1 - γ) * (isHermitian_iff_isSymm.mpr (hH x)).eigenvaluesInc
            ⟨Fintype.card p - 1, Nat.sub_lt hn zero_lt_one⟩ ≤
          leadingEigenvector (hH x) hn ⬝ᵥ
            H (controlAffineStep f g x u) *ᵥ leadingEigenvector (hH x) hn} := rfl

@[simp, grind =]
theorem mem_scalarFilterAdmissibleSet_iff {n m p : Type*} [Fintype m] [Fintype p] [DecidableEq p]
    {f : (n → ℝ) → (n → ℝ)} {g : (n → ℝ) → Matrix n m ℝ}
    {H : (n → ℝ) → Matrix p p ℝ} {hH : ∀ x, (H x).IsSymm}
    {hn : 0 < Fintype.card p} {γ : ℝ} {x : n → ℝ} {u : m → ℝ} :
    u ∈ scalarFilterAdmissibleSet f g H hH hn γ x ↔
      (1 - γ) * (isHermitian_iff_isSymm.mpr (hH x)).eigenvaluesInc
          ⟨Fintype.card p - 1, Nat.sub_lt hn zero_lt_one⟩ ≤
        leadingEigenvector (hH x) hn ⬝ᵥ
          H (controlAffineStep f g x u) *ᵥ leadingEigenvector (hH x) hn := Iff.rfl

/-- **Equivalence of the spectral compression filter at `j = p` and the scalar filter**
(Section IV.D, Eq. (25)): when `j = card p - 1` (`r = 1`), the matrix inequality
`(1 - γ) \Lambda(x) ≤ Y(x)ᵀ H(f(x) + g(x) u) Y(x)` coincides with the scalar quadratic constraint
`scalarFilterAdmissibleSet`. -/
theorem spectralFilterAdmissibleSet_last_eq_scalarFilterAdmissibleSet
    {n m p : Type*} [Fintype m] [Fintype p] [DecidableEq p]
    (f : (n → ℝ) → (n → ℝ)) (g : (n → ℝ) → Matrix n m ℝ)
    (H : (n → ℝ) → Matrix p p ℝ) (hH : ∀ x, (H x).IsSymm)
    (hn : 0 < Fintype.card p) (γ : ℝ) (x : n → ℝ) :
    spectralFilterAdmissibleSet f g H hH ⟨Fintype.card p - 1, Nat.sub_lt hn zero_lt_one⟩ γ x =
      scalarFilterAdmissibleSet f g H hH hn γ x := by
  let jLast : Fin (Fintype.card p) := ⟨Fintype.card p - 1, Nat.sub_lt hn zero_lt_one⟩
  have hm : Fintype.card p - jLast.1 = 1 := by dsimp [jLast]; omega
  let k₀ : Fin (Fintype.card p - jLast.1) := ⟨0, by omega⟩
  ext u
  rw [spectralFilterAdmissibleSet_def, mem_sdteAdmissibleSet_iff,
    mem_scalarFilterAdmissibleSet_iff, Matrix.le_iff]
  let x' := controlAffineStep f g x u
  have hsymm :
      (spectralSafeSubsetFn H hH jLast x' x -
          (1 - γ) • spectralSafeSubsetFn H hH jLast x x).IsSymm :=
    (isSymm_spectralSafeSubsetFn H hH jLast x' x).sub
      ((isSymm_spectralSafeSubsetFn H hH jLast x x).smul (1 - γ))
  rw [posSemidef_fin_eq_one_iff hm hsymm]
  have hrhs :
      spectralSafeSubsetFn H hH jLast x' x k₀ k₀ =
        leadingEigenvector (hH x) hn ⬝ᵥ H x' *ᵥ leadingEigenvector (hH x) hn := by
    rw [spectralSafeSubsetFn_def, selectedEigenvectors_def]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, mulVec,
      leadingEigenvector_def, jLast, k₀]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  have hlhs :
      ((1 - γ) • spectralSafeSubsetFn H hH jLast x x) k₀ k₀ =
        (1 - γ) * (isHermitian_iff_isSymm.mpr (hH x)).eigenvaluesInc jLast := by
    rw [Matrix.smul_apply, smul_eq_mul, spectralSafeSubsetFn_self,
      selectedEigenvalueDiag_eq_diagonal, Matrix.diagonal_apply_eq]
    congr 2
  change 0 ≤ spectralSafeSubsetFn H hH jLast x' x k₀ k₀ -
    ((1 - γ) • spectralSafeSubsetFn H hH jLast x x) k₀ k₀ ↔ _
  rw [hrhs, hlhs, sub_nonneg]

/-- **Convexity of `scalarFilterAdmissibleSet` under matrix concavity** (Section IV.D, Eq. (25)):
when `H` is matrix concave, `scalarFilterAdmissibleSet` is convex in `u` at every state `x`. -/
theorem convex_scalarFilterAdmissibleSet {n m p : Type*} [Fintype m] [Fintype p] [DecidableEq p]
    (f : (n → ℝ) → (n → ℝ)) (g : (n → ℝ) → Matrix n m ℝ)
    {H : (n → ℝ) → Matrix p p ℝ} (hH : IsMatrixConcave H)
    (hn : 0 < Fintype.card p) (γ : ℝ) (x : n → ℝ) :
    Convex ℝ (scalarFilterAdmissibleSet f g H hH.isSymm hn γ x) := by
  rw [← spectralFilterAdmissibleSet_last_eq_scalarFilterAdmissibleSet]
  exact convex_spectralFilterAdmissibleSet f g hH
    ⟨Fintype.card p - 1, Nat.sub_lt hn zero_lt_one⟩ γ x

private lemma leadingEigenvector_diagonal_quadratic_of_unique_max {ι : Type*}
    [Fintype ι] [DecidableEq ι] {d : ι → ℝ} (hn : 0 < Fintype.card ι) {iStar : ι}
    (hmax : ∀ i, i ≠ iStar → d i < d iStar)
    (hlam : (isHermitian_iff_isSymm.mpr (isSymm_diagonal d)).eigenvaluesInc
        ⟨Fintype.card ι - 1, Nat.sub_lt hn zero_lt_one⟩ = d iStar)
    (d' : ι → ℝ) :
    leadingEigenvector (isSymm_diagonal d) hn ⬝ᵥ
        Matrix.diagonal d' *ᵥ leadingEigenvector (isSymm_diagonal d) hn = d' iStar := by
  let v := leadingEigenvector (isSymm_diagonal d) hn
  have hv_eig := mulVec_leadingEigenvector (isSymm_diagonal d) hn
  rw [hlam] at hv_eig
  have hv_zero : ∀ i, i ≠ iStar → v i = 0 := fun i hi ↦ by
    have hcoord := congrFun hv_eig i
    simp only [mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hcoord
    have hsub : (d i - d iStar) * v i = 0 := by linarith
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr (ne_of_lt (hmax i hi)))
  have hv_norm : v ⬝ᵥ v = 1 := leadingEigenvector_dotProduct_self (isSymm_diagonal d) hn
  have hv_sq : v iStar * v iStar = 1 := by
    rw [dotProduct, Finset.sum_eq_single iStar
      (fun i _ hi ↦ by rw [hv_zero i hi, mul_zero])
      (fun h ↦ (h (Finset.mem_univ iStar)).elim)] at hv_norm
    exact hv_norm
  change v ⬝ᵥ Matrix.diagonal d' *ᵥ v = d' iStar
  rw [dotProduct, Finset.sum_eq_single iStar
    (fun i _ hi ↦ by simp [mulVec_diagonal, hv_zero i hi])
    (fun h ↦ (h (Finset.mem_univ iStar)).elim)]
  simp only [mulVec_diagonal]
  calc v iStar * (d' iStar * v iStar) = d' iStar * (v iStar * v iStar) := by ring
    _ = d' iStar := by rw [hv_sq, mul_one]

/-! ### 3. Specialization to Polytope, Spectrahedron, and Union Safe Sets -/

/-- At every state `x` (when `0 < Fintype.card p`), there exists a facet index `iStar : p` whose
standard basis vector `e_{iStar} = Pi.single iStar 1` is a unit eigenvector of
`polytopeBarrierMatrix a b x` achieving `\lambda_p(H_\mathrm{P}(x))` (Section IV.D, Eq. (12)). -/
theorem exists_polytope_maximizer_basis_eigenvector {n p : Type*}
    [Fintype n] [Fintype p] [DecidableEq p]
    (a : p → (n → ℝ)) (b : p → ℝ) (hn : 0 < Fintype.card p) (x : n → ℝ) :
    ∃ iStar : p,
      Pi.single iStar (1 : ℝ) ⬝ᵥ
          polytopeBarrierMatrix a b x *ᵥ Pi.single iStar (1 : ℝ) =
        (isHermitian_iff_isSymm.mpr
          ((isMatrixConcave_polytopeBarrierMatrix a b).isSymm x)).eigenvaluesInc
          ⟨Fintype.card p - 1, Nat.sub_lt hn zero_lt_one⟩ ∧
      polytopeBarrierMatrix a b x *ᵥ Pi.single iStar (1 : ℝ) =
        ((isHermitian_iff_isSymm.mpr
          ((isMatrixConcave_polytopeBarrierMatrix a b).isSymm x)).eigenvaluesInc
          ⟨Fintype.card p - 1, Nat.sub_lt hn zero_lt_one⟩) • Pi.single iStar (1 : ℝ) := by
  let hne : (Finset.univ : Finset p).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp hn)
  obtain ⟨iStar, _, hiStar⟩ := Finset.exists_mem_eq_sup' hne fun i ↦ a i ⬝ᵥ x - b i
  have hlam : (isHermitian_iff_isSymm.mpr
      ((isMatrixConcave_polytopeBarrierMatrix a b).isSymm x)).eigenvaluesInc
      ⟨Fintype.card p - 1, Nat.sub_lt hn zero_lt_one⟩ = a iStar ⬝ᵥ x - b iStar := by
    rw [eigenvaluesInc_last_polytopeBarrierMatrix a b hn x, hiStar]
  refine ⟨iStar, ?_, ?_⟩
  · rw [single_dotProduct_polytopeBarrierMatrix_mulVec, hlam]
  · rw [hlam, polytopeBarrierMatrix_def]
    ext j
    simp only [mulVec_diagonal, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    split_ifs with hji
    · subst hji; ring
    · ring

/-- **Polytope scalar constraint for a maximizing standard basis eigenvector** (Section IV.D,
Eq. (12)): if `v = Pi.single iStar 1` achieves `vᵀ H_\mathrm{P}(x) v = \lambda_p(H_\mathrm{P}(x))`,
then the scalar safety constraint at next state `x'` reduces to the single scalar inequality
`(1 - γ) (a_{iStar}ᵀ x - b_{iStar}) ≤ a_{iStar}ᵀ x' - b_{iStar}`. -/
theorem polytope_basis_eigenvector_constraint {n p : Type*}
    [Fintype n] [Fintype p] [DecidableEq p]
    (a : p → (n → ℝ)) (b : p → ℝ) (hn : 0 < Fintype.card p)
    (x x' : n → ℝ) (γ : ℝ) (iStar : p)
    (hiStar :
      Pi.single iStar (1 : ℝ) ⬝ᵥ polytopeBarrierMatrix a b x *ᵥ Pi.single iStar (1 : ℝ) =
        (isHermitian_iff_isSymm.mpr
          ((isMatrixConcave_polytopeBarrierMatrix a b).isSymm x)).eigenvaluesInc
          ⟨Fintype.card p - 1, Nat.sub_lt hn zero_lt_one⟩) :
    (1 - γ) *
        (isHermitian_iff_isSymm.mpr
          ((isMatrixConcave_polytopeBarrierMatrix a b).isSymm x)).eigenvaluesInc
          ⟨Fintype.card p - 1, Nat.sub_lt hn zero_lt_one⟩ ≤
      Pi.single iStar (1 : ℝ) ⬝ᵥ polytopeBarrierMatrix a b x' *ᵥ Pi.single iStar (1 : ℝ) ↔
    (1 - γ) * (a iStar ⬝ᵥ x - b iStar) ≤ a iStar ⬝ᵥ x' - b iStar := by
  rw [← hiStar, single_dotProduct_polytopeBarrierMatrix_mulVec,
    single_dotProduct_polytopeBarrierMatrix_mulVec]

/-- Explicit linear-in-`u` halfspace form of the polytope facet constraint along
`x' = f(x) + g(x) u` (Section IV.D, Eq. (12)). -/
theorem polytope_controlAffineStep_linear_iff {n m p : Type*} [Fintype n] [Fintype m]
    (f : (n → ℝ) → (n → ℝ)) (g : (n → ℝ) → Matrix n m ℝ)
    (a : p → (n → ℝ)) (b : p → ℝ) (x : n → ℝ) (u : m → ℝ) (γ : ℝ) (iStar : p) :
    (1 - γ) * (a iStar ⬝ᵥ x - b iStar) ≤
      a iStar ⬝ᵥ controlAffineStep f g x u - b iStar ↔
    (1 - γ) * (a iStar ⬝ᵥ x - b iStar) - (a iStar ⬝ᵥ f x - b iStar) ≤
      ((g x)ᵀ *ᵥ a iStar) ⬝ᵥ u := by
  have hlin : a iStar ⬝ᵥ controlAffineStep f g x u =
      a iStar ⬝ᵥ f x + ((g x)ᵀ *ᵥ a iStar) ⬝ᵥ u := by
    rw [controlAffineStep_def, dotProduct_add, dotProduct_mulVec, ← mulVec_transpose,
      dotProduct_comm ((g x)ᵀ *ᵥ a iStar) u]
  rw [hlin]
  constructor <;> intro h <;> linarith

/-- When facet `iStar` strictly maximizes `a_iᵀ x - b_i`, `scalarFilterAdmissibleSet` for
`polytopeBarrierMatrix a b` equals the single linear inequality on facet `iStar` (Section IV.D,
Eq. (12)). -/
theorem scalarFilterAdmissibleSet_polytope_eq_of_unique_max {n m p : Type*}
    [Fintype n] [Fintype m] [Fintype p] [DecidableEq p]
    (f : (n → ℝ) → (n → ℝ)) (g : (n → ℝ) → Matrix n m ℝ)
    (a : p → (n → ℝ)) (b : p → ℝ) (hn : 0 < Fintype.card p) (γ : ℝ) (x : n → ℝ)
    {iStar : p} (hmax : ∀ i, i ≠ iStar → a i ⬝ᵥ x - b i < a iStar ⬝ᵥ x - b iStar) :
    scalarFilterAdmissibleSet f g (polytopeBarrierMatrix a b)
        (fun z ↦ (isMatrixConcave_polytopeBarrierMatrix a b).isSymm z) hn γ x =
      {u : m → ℝ |
        (1 - γ) * (a iStar ⬝ᵥ x - b iStar) ≤
          a iStar ⬝ᵥ controlAffineStep f g x u - b iStar} := by
  have hle : ∀ i, a i ⬝ᵥ x - b i ≤ a iStar ⬝ᵥ x - b iStar := fun i ↦ by
    by_cases hi : i = iStar
    · subst hi; exact le_rfl
    · exact (hmax i hi).le
  have hlam : (isHermitian_iff_isSymm.mpr
      ((isMatrixConcave_polytopeBarrierMatrix a b).isSymm x)).eigenvaluesInc
      ⟨Fintype.card p - 1, Nat.sub_lt hn zero_lt_one⟩ = a iStar ⬝ᵥ x - b iStar := by
    rw [eigenvaluesInc_last_polytopeBarrierMatrix a b hn x]
    exact le_antisymm (Finset.sup'_le _ _ fun i _ ↦ hle i)
      (Finset.le_sup' (fun i ↦ a i ⬝ᵥ x - b i) (Finset.mem_univ iStar))
  ext u
  rw [mem_scalarFilterAdmissibleSet_iff, Set.mem_ofPred_eq, hlam]
  have hquad :
      leadingEigenvector ((isMatrixConcave_polytopeBarrierMatrix a b).isSymm x) hn ⬝ᵥ
          polytopeBarrierMatrix a b (controlAffineStep f g x u) *ᵥ
            leadingEigenvector ((isMatrixConcave_polytopeBarrierMatrix a b).isSymm x) hn =
        a iStar ⬝ᵥ controlAffineStep f g x u - b iStar := by
    simpa only [polytopeBarrierMatrix_def] using
      leadingEigenvector_diagonal_quadratic_of_unique_max hn hmax hlam
        (fun i ↦ a i ⬝ᵥ controlAffineStep f g x u - b i)
  rw [hquad]

/-- Explicit affine decomposition in `u` of `vᵀ H_\mathrm{Sp}(f(x) + g(x) u) v` (Section IV.D,
Eq. (14)). -/
theorem spectrahedronBarrierMatrix_quadratic_step {n m p : Type*}
    [Fintype n] [Fintype m] [Fintype p]
    (f : (n → ℝ) → (n → ℝ)) (g : (n → ℝ) → Matrix n m ℝ)
    (A₀ : Matrix p p ℝ) (A : n → Matrix p p ℝ)
    (x : n → ℝ) (u : m → ℝ) (v : p → ℝ) :
    v ⬝ᵥ spectrahedronBarrierMatrix A₀ A (controlAffineStep f g x u) *ᵥ v =
      v ⬝ᵥ spectrahedronBarrierMatrix A₀ A (f x) *ᵥ v -
        ((g x)ᵀ *ᵥ fun i ↦ v ⬝ᵥ A i *ᵥ v) ⬝ᵥ u := by
  have hmat :
      spectrahedronBarrierMatrix A₀ A (controlAffineStep f g x u) =
        spectrahedronBarrierMatrix A₀ A (f x) - ∑ i : n, ((g x *ᵥ u) i) • A i := by
    rw [spectrahedronBarrierMatrix_def, spectrahedronBarrierMatrix_def, spectrahedronMatrix_def,
      spectrahedronMatrix_def, controlAffineStep_def]
    have hsum : ∑ i : n, (f x + g x *ᵥ u) i • A i =
        (∑ i : n, f x i • A i) + ∑ i : n, ((g x *ᵥ u) i) • A i := by
      simp_rw [Pi.add_apply, add_smul]
      exact Finset.sum_add_distrib
    rw [hsum]
    abel
  have hsum_quad :
      v ⬝ᵥ (∑ i : n, ((g x *ᵥ u) i) • A i) *ᵥ v =
        ((g x)ᵀ *ᵥ fun i ↦ v ⬝ᵥ A i *ᵥ v) ⬝ᵥ u := by
    have hmul (w : n → ℝ) : (∑ i : n, w i • A i) *ᵥ v =
        ∑ i : n, w i • (A i *ᵥ v) := by
      ext r
      rw [Finset.sum_apply]
      simp only [mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, Pi.smul_apply,
        smul_eq_mul]
      simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
      rw [Finset.sum_comm]
    rw [hmul (g x *ᵥ u), dotProduct_sum]
    simp_rw [dotProduct_smul, smul_eq_mul]
    change (g x *ᵥ u) ⬝ᵥ (fun i ↦ v ⬝ᵥ A i *ᵥ v) = _
    rw [dotProduct_comm (g x *ᵥ u), dotProduct_mulVec, ← mulVec_transpose]
  rw [hmat, sub_mulVec, dotProduct_sub, hsum_quad]

/-- **Spectrahedron scalar safety constraint is an affine halfspace and convex in `u`**
(Section IV.D, Eq. (14)): for symmetric `A_0` and `A_i` and `0 < Fintype.card p`,
`scalarFilterAdmissibleSet` for `spectrahedronBarrierMatrix A₀ A` equals an explicit closed affine
halfspace in `u` and is convex. -/
theorem spectrahedron_scalar_constraint_affine {n m p : Type*}
    [Fintype n] [Fintype m] [Fintype p] [DecidableEq p]
    (f : (n → ℝ) → (n → ℝ)) (g : (n → ℝ) → Matrix n m ℝ)
    {A₀ : Matrix p p ℝ} {A : n → Matrix p p ℝ}
    (hA₀ : A₀.IsSymm) (hA : ∀ i, (A i).IsSymm)
    (hn : 0 < Fintype.card p) (γ : ℝ) (x : n → ℝ) :
    scalarFilterAdmissibleSet f g (spectrahedronBarrierMatrix A₀ A)
        (fun z ↦ (isMatrixConcave_spectrahedronBarrierMatrix hA₀ hA).isSymm z) hn γ x =
      {u : m → ℝ |
        ((g x)ᵀ *ᵥ fun i ↦
            leadingEigenvector
              ((isMatrixConcave_spectrahedronBarrierMatrix hA₀ hA).isSymm x) hn ⬝ᵥ
              A i *ᵥ
              leadingEigenvector
                ((isMatrixConcave_spectrahedronBarrierMatrix hA₀ hA).isSymm x) hn) ⬝ᵥ u ≤
          leadingEigenvector
              ((isMatrixConcave_spectrahedronBarrierMatrix hA₀ hA).isSymm x) hn ⬝ᵥ
            spectrahedronBarrierMatrix A₀ A (f x) *ᵥ
              leadingEigenvector
                ((isMatrixConcave_spectrahedronBarrierMatrix hA₀ hA).isSymm x) hn -
            (1 - γ) * (isHermitian_iff_isSymm.mpr
              ((isMatrixConcave_spectrahedronBarrierMatrix hA₀ hA).isSymm x)).eigenvaluesInc
              ⟨Fintype.card p - 1, Nat.sub_lt hn zero_lt_one⟩} ∧
    Convex ℝ
      (scalarFilterAdmissibleSet f g (spectrahedronBarrierMatrix A₀ A)
        (fun z ↦ (isMatrixConcave_spectrahedronBarrierMatrix hA₀ hA).isSymm z) hn γ x) := by
  refine ⟨?_, convex_scalarFilterAdmissibleSet f g
    (isMatrixConcave_spectrahedronBarrierMatrix hA₀ hA) hn γ x⟩
  ext u
  rw [mem_scalarFilterAdmissibleSet_iff, Set.mem_ofPred_eq,
    spectrahedronBarrierMatrix_quadratic_step]
  constructor <;> intro h <;> linarith

/-- At every state `x` (when `0 < Fintype.card Q`), there exists a component index `iStar : Q`
whose standard basis vector `e_{iStar} = Pi.single iStar 1` achieves
`e_{iStar}ᵀ H_\cup(x) e_{iStar} = \lambda_Q(H_\cup(x))` (Section IV.D, Eq. (16)). -/
theorem exists_union_maximizer_basis_eigenvector {E Q : Type*} {p : Q → Type*}
    [AddCommGroup E] [Module ℝ E] [Fintype Q] [DecidableEq Q]
    [∀ i, Fintype (p i)] [∀ i, DecidableEq (p i)]
    {H : ∀ i : Q, E → Matrix (p i) (p i) ℝ}
    (hQ : 0 < Fintype.card Q) (hpi : ∀ i : Q, 0 < Fintype.card (p i))
    (hH : ∀ i : Q, IsMatrixConcave (H i)) (x : E) :
    ∃ iStar : Q,
      Pi.single iStar (1 : ℝ) ⬝ᵥ
          unionBarrierMatrix hpi hH x *ᵥ Pi.single iStar (1 : ℝ) =
        (isHermitian_iff_isSymm.mpr
          ((isMatrixConcave_unionBarrierMatrix hpi hH).isSymm x)).eigenvaluesInc
          ⟨Fintype.card Q - 1, Nat.sub_lt hQ zero_lt_one⟩ := by
  let hne : (Finset.univ : Finset Q).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp hQ)
  obtain ⟨iStar, _, hiStar⟩ := Finset.exists_mem_eq_sup' hne
    fun i : Q ↦ (isHermitian_iff_isSymm.mpr ((hH i).isSymm x)).eigenvaluesInc ⟨0, hpi i⟩
  refine ⟨iStar, ?_⟩
  rw [single_dotProduct_unionBarrierMatrix_mulVec,
    eigenvaluesInc_last_unionBarrierMatrix hQ hpi hH x, hiStar]

/-- **Union-of-convex-sets scalar constraint equivalence to component LMI** (Section IV.D,
Eq. (16)): if `v = Pi.single iStar 1` achieves `vᵀ H_\cup(x) v = \lambda_Q(H_\cup(x))`, then
`(1 - γ) \lambda_Q(H_\cup(x)) ≤ vᵀ H_\cup(x') v` holds if and only if
`((1 - γ) h_{iStar}(x)) • I_{p_{iStar}} ≤ H_{iStar}(x')`. -/
theorem union_basis_eigenvector_constraint_iff_lmi {E Q : Type*} {p : Q → Type*}
    [AddCommGroup E] [Module ℝ E] [Fintype Q] [DecidableEq Q]
    [∀ i, Fintype (p i)] [∀ i, DecidableEq (p i)]
    {H : ∀ i : Q, E → Matrix (p i) (p i) ℝ}
    (hQ : 0 < Fintype.card Q) (hpi : ∀ i : Q, 0 < Fintype.card (p i))
    (hH : ∀ i : Q, IsMatrixConcave (H i))
    (x x' : E) (γ : ℝ) (iStar : Q)
    (hiStar :
      Pi.single iStar (1 : ℝ) ⬝ᵥ unionBarrierMatrix hpi hH x *ᵥ Pi.single iStar (1 : ℝ) =
        (isHermitian_iff_isSymm.mpr
          ((isMatrixConcave_unionBarrierMatrix hpi hH).isSymm x)).eigenvaluesInc
          ⟨Fintype.card Q - 1, Nat.sub_lt hQ zero_lt_one⟩) :
    (1 - γ) *
        (isHermitian_iff_isSymm.mpr
          ((isMatrixConcave_unionBarrierMatrix hpi hH).isSymm x)).eigenvaluesInc
          ⟨Fintype.card Q - 1, Nat.sub_lt hQ zero_lt_one⟩ ≤
      Pi.single iStar (1 : ℝ) ⬝ᵥ unionBarrierMatrix hpi hH x' *ᵥ Pi.single iStar (1 : ℝ) ↔
    ((1 - γ) * (isHermitian_iff_isSymm.mpr ((hH iStar).isSymm x)).eigenvaluesInc ⟨0, hpi iStar⟩) •
        (1 : Matrix (p iStar) (p iStar) ℝ) ≤ H iStar x' := by
  rw [← hiStar, single_dotProduct_unionBarrierMatrix_mulVec,
    single_dotProduct_unionBarrierMatrix_mulVec,
    smul_one_le_iff_le_eigenvaluesInc_zero ((hH iStar).isSymm x') (hpi iStar)]

/-- The component matrix inequality
`((1 - γ) h_{iStar}(x)) • I_{p_{iStar}} ≤ H_{iStar}(f(x) + g(x) u)` defines a convex admissible set
in `u` (Section IV.D, Eq. (16)). -/
theorem convex_union_component_lmi_admissibleSet {n m Q : Type*} {p : Q → Type*}
    [Fintype m] [∀ i, Fintype (p i)] [∀ i, DecidableEq (p i)]
    (f : (n → ℝ) → (n → ℝ)) (g : (n → ℝ) → Matrix n m ℝ)
    {H : ∀ i : Q, (n → ℝ) → Matrix (p i) (p i) ℝ}
    (hpi : ∀ i : Q, 0 < Fintype.card (p i))
    (hH : ∀ i : Q, IsMatrixConcave (H i)) (γ : ℝ) (x : n → ℝ) (iStar : Q) :
    Convex ℝ
      {u : m → ℝ |
        ((1 - γ) *
            (isHermitian_iff_isSymm.mpr ((hH iStar).isSymm x)).eigenvaluesInc ⟨0, hpi iStar⟩) •
          (1 : Matrix (p iStar) (p iStar) ℝ) ≤ H iStar (controlAffineStep f g x u)} := by
  have hcomp : IsMatrixConcave (fun u : m → ℝ ↦ H iStar (controlAffineStep f g x u)) := by
    simpa only [controlAffineStep_def, mulVecLin_apply, add_comm (f x)] using
      (hH iStar).comp_affine (g x).mulVecLin (f x)
  exact hcomp.convex_superlevel _

/-- When component `iStar` strictly maximizes `h_i(x) = \lambda_1(H_i(x))`,
`scalarFilterAdmissibleSet` for `unionBarrierMatrix hpi hH` equals the component LMI set on
`H_{iStar}` (Section IV.D, Eq. (16)). -/
theorem scalarFilterAdmissibleSet_union_eq_lmi_of_unique_max {n m Q : Type*} {p : Q → Type*}
    [Fintype m] [Fintype Q] [DecidableEq Q]
    [∀ i, Fintype (p i)] [∀ i, DecidableEq (p i)]
    (f : (n → ℝ) → (n → ℝ)) (g : (n → ℝ) → Matrix n m ℝ)
    {H : ∀ i : Q, (n → ℝ) → Matrix (p i) (p i) ℝ}
    (hQ : 0 < Fintype.card Q) (hpi : ∀ i : Q, 0 < Fintype.card (p i))
    (hH : ∀ i : Q, IsMatrixConcave (H i)) (γ : ℝ) (x : n → ℝ)
    {iStar : Q}
    (hmax : ∀ i : Q, i ≠ iStar →
      (isHermitian_iff_isSymm.mpr ((hH i).isSymm x)).eigenvaluesInc ⟨0, hpi i⟩ <
        (isHermitian_iff_isSymm.mpr ((hH iStar).isSymm x)).eigenvaluesInc ⟨0, hpi iStar⟩) :
    scalarFilterAdmissibleSet f g (unionBarrierMatrix hpi hH)
        (fun z ↦ (isMatrixConcave_unionBarrierMatrix hpi hH).isSymm z) hQ γ x =
      {u : m → ℝ |
        ((1 - γ) *
            (isHermitian_iff_isSymm.mpr ((hH iStar).isSymm x)).eigenvaluesInc ⟨0, hpi iStar⟩) •
          (1 : Matrix (p iStar) (p iStar) ℝ) ≤ H iStar (controlAffineStep f g x u)} := by
  let h : Q → (n → ℝ) → ℝ := fun i z ↦
    (isHermitian_iff_isSymm.mpr ((hH i).isSymm z)).eigenvaluesInc ⟨0, hpi i⟩
  have hle : ∀ i : Q, h i x ≤ h iStar x := fun i ↦ by
    by_cases hi : i = iStar
    · subst hi; exact le_rfl
    · exact (hmax i hi).le
  have hlam : (isHermitian_iff_isSymm.mpr
      ((isMatrixConcave_unionBarrierMatrix hpi hH).isSymm x)).eigenvaluesInc
      ⟨Fintype.card Q - 1, Nat.sub_lt hQ zero_lt_one⟩ = h iStar x := by
    rw [eigenvaluesInc_last_unionBarrierMatrix hQ hpi hH x]
    exact le_antisymm (Finset.sup'_le _ _ fun i _ ↦ hle i)
      (Finset.le_sup' (fun i ↦ h i x) (Finset.mem_univ iStar))
  ext u
  rw [mem_scalarFilterAdmissibleSet_iff, Set.mem_ofPred_eq, hlam]
  have hquad :
      leadingEigenvector ((isMatrixConcave_unionBarrierMatrix hpi hH).isSymm x) hQ ⬝ᵥ
          unionBarrierMatrix hpi hH (controlAffineStep f g x u) *ᵥ
            leadingEigenvector ((isMatrixConcave_unionBarrierMatrix hpi hH).isSymm x) hQ =
        h iStar (controlAffineStep f g x u) := by
    simpa only [unionBarrierMatrix_def, h] using
      leadingEigenvector_diagonal_quadratic_of_unique_max hQ hmax hlam
        (fun i ↦ h i (controlAffineStep f g x u))
  rw [hquad, smul_one_le_iff_le_eigenvaluesInc_zero
    ((hH iStar).isSymm (controlAffineStep f g x u)) (hpi iStar)]

end ScalarSpecialization

end Papers.arxiv_2610_12324
