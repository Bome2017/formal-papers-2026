module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Palitta, Mirjeta Pasha, "A Sketched
   Generalized Krylov Subspace Method for Large-Scale Regularization", arXiv:2606.18073 (v1),
   https://arxiv.org/abs/2606.18073. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Papers.arxiv_2606_18073.SketchedGKS

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Discrete Gradient Regularization, Dynamic CT Space-Time Operators, and Witnesses

Formalization of the structured discrete regularization and forward operators from Section 4,
together with reconstruction quality diagnostics and non-vacuity / sharpness witnesses:

1. **1D first-difference and 2D Kronecker-sum spatial gradient operators**: `firstDiffMatrix`,
   `spatialGradient2D`, exact constant-array kernel characterizations, and `HasJointTrivialKernel`
   for underdetermined forward operators paired with `spatialGradient2D`.
2. **Dynamic CT block-diagonal forward operator and 3D space-time regularization operator**:
   `dynamicForwardOp` (`Matrix.blockDiagonal`), frame-by-frame decoupling, `spaceTimeGradient3D`,
   and 3D constant-array kernel characterization.
3. **Noise level, relative change, and relative reconstruction error**: `noiseLevel`,
   `relativeChange`, `relativeReconError`, and basic bounds.
4. **Non-vacuity and sharpness witnesses**: concrete underdetermined `1 × 4` inverse problem
   with `spatialGradient2D 2 2` satisfying `HasJointTrivialKernel`, and a concrete counterexample
   demonstrating why Proposition 2 (`Prop_res_sketching`) requires `S_A` to embed
   `range(A * W_k) ⊔ (ℝ ∙ b)` rather than `range(A * W_k)` alone.

## Main declarations

- `Papers.«arxiv-2606.18073».firstDiffMatrix`,
  `Papers.«arxiv-2606.18073».firstDiffMatrix_mulVec_eq_zero_iff`,
  `Papers.«arxiv-2606.18073».spatialGradient2D`,
  `Papers.«arxiv-2606.18073».spatialGradient2D_mulVec_eq_zero_iff`,
  `Papers.«arxiv-2606.18073».hasJointTrivialKernel_spatialGradient2D`.
- `Papers.«arxiv-2606.18073».dynamicForwardOp`,
  `Papers.«arxiv-2606.18073».dynamicForwardOp_mulVec_apply`,
  `Papers.«arxiv-2606.18073».spaceTimeGradient3D`,
  `Papers.«arxiv-2606.18073».spaceTimeGradient3D_mulVec_eq_zero_iff`.
- `Papers.«arxiv-2606.18073».noiseLevel`, `Papers.«arxiv-2606.18073».relativeChange`,
  `Papers.«arxiv-2606.18073».relativeReconError`.
- `Papers.«arxiv-2606.18073».exists_hasJointTrivialKernel_spatialGradient2D_two_by_two`,
  `Papers.«arxiv-2606.18073».prop_res_sketching_requires_rhs_in_subspace`.

## Source correspondence

- `Current_GKSpreprint.tex` (`arXiv:2606.18073v1`), Section 4
  (Eqs. (19)–(20), Eqs. (22)–(23)) and Section 3.1 (Proposition 2).

## Formalization notes

- `Papers.«arxiv-2606.18073».prop_res_sketching_requires_rhs_in_subspace` formalizes the
  sharpness witness for Proposition 2 recorded in `Papers/arxiv-2606.18073/README.md`
  (`## Formalization Notes`).
-/

@[expose] public section

open scoped Matrix Kronecker InnerProductSpace

namespace Papers.arxiv_2606_18073

/-! ### 1. 1D First-Difference and 2D Kronecker-Sum Spatial Gradient Operators -/

section DiscreteOperators

/-- 1D first-difference matrix `D_n ∈ ℝ^{(n - 1) × n}` with `(i, i) ↦ -1` and `(i, i + 1) ↦ 1`. -/
def firstDiffMatrix (n : ℕ) : Matrix (Fin (n - 1)) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if (j : ℕ) = (i : ℕ) then -1
    else if (j : ℕ) = (i : ℕ) + 1 then 1
    else 0

/-- Definitional expansion of `firstDiffMatrix`. -/
theorem firstDiffMatrix_def (n : ℕ) :
    firstDiffMatrix n = Matrix.of fun (i : Fin (n - 1)) (j : Fin n) ↦
      if (j : ℕ) = (i : ℕ) then -1
      else if (j : ℕ) = (i : ℕ) + 1 then 1
      else 0 := rfl

/-- Action of `firstDiffMatrix n` on a vector `x : Fin n → ℝ`:
`(D_n *ᵥ x) i = x (i + 1) - x i`. -/
theorem firstDiffMatrix_mulVec_apply (n : ℕ) (x : Fin n → ℝ) (i : Fin (n - 1)) :
    (firstDiffMatrix n *ᵥ x) i = x ⟨(i : ℕ) + 1, by omega⟩ - x ⟨(i : ℕ), by omega⟩ := by
  let idx0 : Fin n := ⟨(i : ℕ), by omega⟩
  let idx1 : Fin n := ⟨(i : ℕ) + 1, by omega⟩
  have hne : idx0 ≠ idx1 := fun h ↦ by
    have := congrArg Fin.val h
    dsimp [idx0, idx1] at this
    omega
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_add idx0 idx1 hne]
  · simp [firstDiffMatrix, idx0, idx1]
    ring
  · intro j _ ⟨hj0, hj1⟩
    have hj0' : (j : ℕ) ≠ (i : ℕ) := fun h ↦ hj0 (Fin.ext h)
    have hj1' : (j : ℕ) ≠ (i : ℕ) + 1 := fun h ↦ hj1 (Fin.ext h)
    simp [firstDiffMatrix, hj0', hj1']
  · intro h; exact absurd (Finset.mem_univ idx0) h
  · intro h; exact absurd (Finset.mem_univ idx1) h

/-- Kernel of `firstDiffMatrix n`: `D_n *ᵥ x = 0` if and only if `x` is constant. -/
theorem firstDiffMatrix_mulVec_eq_zero_iff (n : ℕ) (x : Fin n → ℝ) :
    firstDiffMatrix n *ᵥ x = 0 ↔ ∀ i j : Fin n, x i = x j := by
  constructor
  · intro h0
    have hadj : ∀ k : ℕ, (hk : k + 1 < n) → x ⟨k + 1, hk⟩ = x ⟨k, by omega⟩ := by
      intro k hk
      have hi := congrFun h0 ⟨k, by omega⟩
      rw [firstDiffMatrix_mulVec_apply, Pi.zero_apply, sub_eq_zero] at hi
      exact hi
    have hzero : ∀ k : ℕ, (hk : k < n) → x ⟨k, hk⟩ = x ⟨0, by omega⟩ := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        rw [hadj k hk, ih (by omega)]
    intro i j
    rw [hzero i.val i.isLt, hzero j.val j.isLt]
  · intro hconst
    ext i
    rw [firstDiffMatrix_mulVec_apply, Pi.zero_apply, sub_eq_zero]
    exact hconst _ _

/-- 2D Kronecker-sum discrete gradient regularization operator
`L = [I_{n_y} ⊗ D_{n_x}; D_{n_y} ⊗ I_{n_x}]`. -/
def spatialGradient2D (nx ny : ℕ) :
    Matrix ((Fin ny × Fin (nx - 1)) ⊕ (Fin (ny - 1) × Fin nx)) (Fin ny × Fin nx) ℝ :=
  Matrix.fromRows (1 ⊗ₖ firstDiffMatrix nx) (firstDiffMatrix ny ⊗ₖ 1)

/-- Action of the horizontal block `(I_{n_y} ⊗ D_{n_x})` of `spatialGradient2D`. -/
theorem spatialGradient2D_mulVec_inl (nx ny : ℕ) (x : Fin ny × Fin nx → ℝ)
    (iy : Fin ny) (ix : Fin (nx - 1)) :
    (spatialGradient2D nx ny *ᵥ x) (Sum.inl (iy, ix)) =
      x (iy, ⟨(ix : ℕ) + 1, by omega⟩) - x (iy, ⟨(ix : ℕ), by omega⟩) := by
  simp only [spatialGradient2D, Matrix.mulVec, dotProduct, Matrix.fromRows_apply_inl,
    Matrix.kroneckerMap_apply, Matrix.one_apply]
  rw [Fintype.sum_prod_type]
  have hsum_y : ∑ y : Fin ny, ∑ j : Fin nx,
      ((if iy = y then (1 : ℝ) else 0) * firstDiffMatrix nx ix j) * x (y, j) =
      ∑ j : Fin nx, firstDiffMatrix nx ix j * x (iy, j) := by
    rw [Finset.sum_eq_single iy]
    · simp
    · intro y _ hy
      simp [Ne.symm hy]
    · intro h; exact absurd (Finset.mem_univ iy) h
  rw [hsum_y]
  exact firstDiffMatrix_mulVec_apply nx (fun j ↦ x (iy, j)) ix

/-- Action of the vertical block `(D_{n_y} ⊗ I_{n_x})` of `spatialGradient2D`. -/
theorem spatialGradient2D_mulVec_inr (nx ny : ℕ) (x : Fin ny × Fin nx → ℝ)
    (iy : Fin (ny - 1)) (ix : Fin nx) :
    (spatialGradient2D nx ny *ᵥ x) (Sum.inr (iy, ix)) =
      x (⟨(iy : ℕ) + 1, by omega⟩, ix) - x (⟨(iy : ℕ), by omega⟩, ix) := by
  simp only [spatialGradient2D, Matrix.mulVec, dotProduct, Matrix.fromRows_apply_inr,
    Matrix.kroneckerMap_apply, Matrix.one_apply]
  rw [Fintype.sum_prod_type]
  have hsum_x : ∑ y : Fin ny, ∑ j : Fin nx,
      (firstDiffMatrix ny iy y * (if ix = j then (1 : ℝ) else 0)) * x (y, j) =
      ∑ y : Fin ny, firstDiffMatrix ny iy y * x (y, ix) := by
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.sum_eq_single ix]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · intro h; exact absurd (Finset.mem_univ ix) h
  rw [hsum_x]
  exact firstDiffMatrix_mulVec_apply ny (fun y ↦ x (y, ix)) iy

/-- Kernel of `spatialGradient2D nx ny`: `L *ᵥ x = 0` iff `x` is constant across the 2D grid. -/
theorem spatialGradient2D_mulVec_eq_zero_iff (nx ny : ℕ) (x : Fin ny × Fin nx → ℝ) :
    spatialGradient2D nx ny *ᵥ x = 0 ↔ ∀ p q : Fin ny × Fin nx, x p = x q := by
  constructor
  · intro h0
    have hrow : ∀ iy : Fin ny, ∀ j₁ j₂ : Fin nx, x (iy, j₁) = x (iy, j₂) := by
      intro iy
      refine (firstDiffMatrix_mulVec_eq_zero_iff nx (fun j ↦ x (iy, j))).mp ?_
      ext ix
      have h := congrFun h0 (Sum.inl (iy, ix))
      rw [spatialGradient2D_mulVec_inl, Pi.zero_apply] at h
      rw [firstDiffMatrix_mulVec_apply, Pi.zero_apply]
      exact h
    have hcol : ∀ ix : Fin nx, ∀ i₁ i₂ : Fin ny, x (i₁, ix) = x (i₂, ix) := by
      intro ix
      refine (firstDiffMatrix_mulVec_eq_zero_iff ny (fun i ↦ x (i, ix))).mp ?_
      ext iy
      have h := congrFun h0 (Sum.inr (iy, ix))
      rw [spatialGradient2D_mulVec_inr, Pi.zero_apply] at h
      rw [firstDiffMatrix_mulVec_apply, Pi.zero_apply]
      exact h
    intro p q
    exact (hrow p.1 p.2 q.2).trans (hcol q.2 p.1 q.1)
  · intro hconst
    ext idx
    rcases idx with ⟨iy, ix⟩ | ⟨iy, ix⟩
    · rw [spatialGradient2D_mulVec_inl, Pi.zero_apply, sub_eq_zero]
      exact hconst _ _
    · rw [spatialGradient2D_mulVec_inr, Pi.zero_apply, sub_eq_zero]
      exact hconst _ _

/-- Any forward operator `A` that does not annihilate nonzero constant arrays forms a
trivial joint kernel pair with `spatialGradient2D nx ny`. -/
theorem hasJointTrivialKernel_spatialGradient2D {m : Type*} {nx ny : ℕ}
    (A : Matrix m (Fin ny × Fin nx) ℝ)
    (hconst : ∀ c : ℝ, c ≠ 0 → A *ᵥ (fun _ ↦ c) ≠ 0) :
    Matrix.HasJointTrivialKernel A (spatialGradient2D nx ny) := by
  intro x hAx hLx
  by_cases hne : IsEmpty (Fin ny × Fin nx)
  · ext p; exact hne.elim p
  · rw [not_isEmpty_iff] at hne
    obtain ⟨p₀⟩ := hne
    have hx_const := (spatialGradient2D_mulVec_eq_zero_iff nx ny x).mp hLx
    have hx_eq : x = fun _ ↦ x p₀ := funext fun p ↦ hx_const p p₀
    by_cases hc : x p₀ = 0
    · rw [hx_eq, hc]; rfl
    · exact absurd (hx_eq ▸ hAx) (hconst (x p₀) hc)

end DiscreteOperators

/-! ### 2. Dynamic CT Block-Diagonal Forward Operator and 3D Space-Time Gradient -/

section DynamicCT

/-- Dynamic CT block-diagonal forward operator `A = blkdiag(A_1, ..., A_{n_t})`. -/
def dynamicForwardOp {nt ms ns : ℕ} (A : Fin nt → Matrix (Fin ms) (Fin ns) ℝ) :
    Matrix (Fin ms × Fin nt) (Fin ns × Fin nt) ℝ :=
  Matrix.blockDiagonal A

/-- Frame-by-frame decoupling of `dynamicForwardOp`: `(A *ᵥ x) (i, t) = (A t *ᵥ x_t) i`. -/
theorem dynamicForwardOp_mulVec_apply {nt ms ns : ℕ}
    (A : Fin nt → Matrix (Fin ms) (Fin ns) ℝ)
    (x : Fin ns × Fin nt → ℝ) (i : Fin ms) (t : Fin nt) :
    (dynamicForwardOp A *ᵥ x) (i, t) = (A t *ᵥ (fun j ↦ x (j, t))) i := by
  simp only [dynamicForwardOp, Matrix.mulVec, dotProduct]
  rw [Fintype.sum_prod_type_right]
  rw [Finset.sum_eq_single t]
  · simp [Matrix.blockDiagonal_apply_eq]
  · intro s _ hs
    simp [Matrix.blockDiagonal_apply_ne A i _ hs.symm]
  · intro h; exact absurd (Finset.mem_univ t) h

/-- 3D space-time discrete gradient operator
`Ψ = [I_{n_t} ⊗ I_{n_y} ⊗ L_x; I_{n_t} ⊗ L_y ⊗ I_{n_x}; L_t ⊗ I_{n_y} ⊗ I_{n_x}]`. -/
def spaceTimeGradient3D (nt ny nx : ℕ) :
    Matrix ((Fin nt × Fin ny × Fin (nx - 1)) ⊕
      ((Fin nt × Fin (ny - 1) × Fin nx) ⊕ (Fin (nt - 1) × Fin ny × Fin nx)))
      (Fin nt × Fin ny × Fin nx) ℝ :=
  Matrix.fromRows (1 ⊗ₖ (1 ⊗ₖ firstDiffMatrix nx))
    (Matrix.fromRows (1 ⊗ₖ (firstDiffMatrix ny ⊗ₖ 1)) (firstDiffMatrix nt ⊗ₖ (1 ⊗ₖ 1)))

/-- Action of the `x`-difference block of `spaceTimeGradient3D`. -/
theorem spaceTimeGradient3D_mulVec_x (nt ny nx : ℕ) (x : Fin nt × Fin ny × Fin nx → ℝ)
    (it : Fin nt) (iy : Fin ny) (ix : Fin (nx - 1)) :
    (spaceTimeGradient3D nt ny nx *ᵥ x) (Sum.inl (it, iy, ix)) =
      x (it, iy, ⟨(ix : ℕ) + 1, by omega⟩) - x (it, iy, ⟨(ix : ℕ), by omega⟩) := by
  simp only [spaceTimeGradient3D, Matrix.mulVec, dotProduct, Matrix.fromRows_apply_inl,
    Matrix.kroneckerMap_apply, Matrix.one_apply]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single it]
  · simp only [↓reduceIte, one_mul]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single iy]
    · simp only [↓reduceIte, one_mul]
      exact firstDiffMatrix_mulVec_apply nx (fun j ↦ x (it, iy, j)) ix
    · intro y _ hy; simp [Ne.symm hy]
    · intro h; exact absurd (Finset.mem_univ iy) h
  · intro t _ ht; simp [Ne.symm ht]
  · intro h; exact absurd (Finset.mem_univ it) h

/-- Action of the `y`-difference block of `spaceTimeGradient3D`. -/
theorem spaceTimeGradient3D_mulVec_y (nt ny nx : ℕ) (x : Fin nt × Fin ny × Fin nx → ℝ)
    (it : Fin nt) (iy : Fin (ny - 1)) (ix : Fin nx) :
    (spaceTimeGradient3D nt ny nx *ᵥ x) (Sum.inr (Sum.inl (it, iy, ix))) =
      x (it, ⟨(iy : ℕ) + 1, by omega⟩, ix) - x (it, ⟨(iy : ℕ), by omega⟩, ix) := by
  simp only [spaceTimeGradient3D, Matrix.mulVec, dotProduct, Matrix.fromRows_apply_inr,
    Matrix.fromRows_apply_inl, Matrix.kroneckerMap_apply, Matrix.one_apply]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single it]
  · simp only [↓reduceIte, one_mul]
    rw [Fintype.sum_prod_type]
    have hsum_x : ∑ y : Fin ny, ∑ j : Fin nx,
        (firstDiffMatrix ny iy y * (if ix = j then (1 : ℝ) else 0)) * x (it, y, j) =
        ∑ y : Fin ny, firstDiffMatrix ny iy y * x (it, y, ix) := by
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Finset.sum_eq_single ix]
      · simp
      · intro j _ hj; simp [Ne.symm hj]
      · intro h; exact absurd (Finset.mem_univ ix) h
    rw [hsum_x]
    exact firstDiffMatrix_mulVec_apply ny (fun y ↦ x (it, y, ix)) iy
  · intro t _ ht; simp [Ne.symm ht]
  · intro h; exact absurd (Finset.mem_univ it) h

/-- Action of the temporal `t`-difference block of `spaceTimeGradient3D`. -/
theorem spaceTimeGradient3D_mulVec_t (nt ny nx : ℕ) (x : Fin nt × Fin ny × Fin nx → ℝ)
    (it : Fin (nt - 1)) (iy : Fin ny) (ix : Fin nx) :
    (spaceTimeGradient3D nt ny nx *ᵥ x) (Sum.inr (Sum.inr (it, iy, ix))) =
      x (⟨(it : ℕ) + 1, by omega⟩, iy, ix) - x (⟨(it : ℕ), by omega⟩, iy, ix) := by
  simp only [spaceTimeGradient3D, Matrix.mulVec, dotProduct, Matrix.fromRows_apply_inr,
    Matrix.kroneckerMap_apply, Matrix.one_apply]
  rw [Fintype.sum_prod_type]
  have hsum_t : ∑ t : Fin nt, ∑ p : Fin ny × Fin nx,
      (firstDiffMatrix nt it t *
        ((if iy = p.1 then (1 : ℝ) else 0) * if ix = p.2 then (1 : ℝ) else 0)) * x (t, p) =
      ∑ t : Fin nt, firstDiffMatrix nt it t * x (t, iy, ix) := by
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Fintype.sum_prod_type, Finset.sum_eq_single iy]
    · rw [Finset.sum_eq_single ix]
      · simp
      · intro j _ hj; simp [Ne.symm hj]
      · intro h; exact absurd (Finset.mem_univ ix) h
    · intro y _ hy; simp [Ne.symm hy]
    · intro h; exact absurd (Finset.mem_univ iy) h
  rw [hsum_t]
  exact firstDiffMatrix_mulVec_apply nt (fun t ↦ x (t, iy, ix)) it

/-- Kernel of `spaceTimeGradient3D nt ny nx`: `Ψ *ᵥ x = 0` iff `x` is constant across all
space-time coordinates `(t, y, x)`. -/
theorem spaceTimeGradient3D_mulVec_eq_zero_iff (nt ny nx : ℕ) (x : Fin nt × Fin ny × Fin nx → ℝ) :
    spaceTimeGradient3D nt ny nx *ᵥ x = 0 ↔ ∀ p q : Fin nt × Fin ny × Fin nx, x p = x q := by
  constructor
  · intro h0
    have hspatial : ∀ it : Fin nt, ∀ a b : Fin ny × Fin nx, x (it, a) = x (it, b) := by
      intro it
      refine (spatialGradient2D_mulVec_eq_zero_iff nx ny (fun a ↦ x (it, a))).mp ?_
      ext idx
      rcases idx with ⟨iy, ix⟩ | ⟨iy, ix⟩
      · have h := congrFun h0 (Sum.inl (it, iy, ix))
        rw [spaceTimeGradient3D_mulVec_x, Pi.zero_apply] at h
        rw [spatialGradient2D_mulVec_inl, Pi.zero_apply]
        exact h
      · have h := congrFun h0 (Sum.inr (Sum.inl (it, iy, ix)))
        rw [spaceTimeGradient3D_mulVec_y, Pi.zero_apply] at h
        rw [spatialGradient2D_mulVec_inr, Pi.zero_apply]
        exact h
    have htemporal : ∀ a : Fin ny × Fin nx, ∀ t₁ t₂ : Fin nt, x (t₁, a) = x (t₂, a) := by
      intro ⟨iy, ix⟩
      refine (firstDiffMatrix_mulVec_eq_zero_iff nt (fun t ↦ x (t, iy, ix))).mp ?_
      ext it
      have h := congrFun h0 (Sum.inr (Sum.inr (it, iy, ix)))
      rw [spaceTimeGradient3D_mulVec_t, Pi.zero_apply] at h
      rw [firstDiffMatrix_mulVec_apply, Pi.zero_apply]
      exact h
    intro p q
    exact (hspatial p.1 p.2 q.2).trans (htemporal q.2 p.1 q.1)
  · intro hconst
    ext idx
    rcases idx with ⟨it, iy, ix⟩ | ⟨it, iy, ix⟩ | ⟨it, iy, ix⟩
    · rw [spaceTimeGradient3D_mulVec_x, Pi.zero_apply, sub_eq_zero]; exact hconst _ _
    · rw [spaceTimeGradient3D_mulVec_y, Pi.zero_apply, sub_eq_zero]; exact hconst _ _
    · rw [spaceTimeGradient3D_mulVec_t, Pi.zero_apply, sub_eq_zero]; exact hconst _ _

end DynamicCT

/-! ### 3. Reconstruction Diagnostics -/

section Diagnostics

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Relative noise level `σ = ‖e‖₂ / ‖A x‖₂`. -/
noncomputable def noiseLevel [DecidableEq n] (A : Matrix m n ℝ) (x : EuclideanSpace ℝ n)
    (e : EuclideanSpace ℝ m) : ℝ :=
  ‖e‖ / ‖A.toEuclideanLin x‖

/-- Relative iterate change `RC_k = ‖x_k - x_{k-1}‖₂ / ‖x_{k-1}‖₂`. -/
noncomputable def relativeChange (x_prev x_curr : EuclideanSpace ℝ n) : ℝ :=
  ‖x_curr - x_prev‖ / ‖x_prev‖

/-- Relative reconstruction error `RRE = ‖x_est - x_true‖₂ / ‖x_true‖₂`. -/
noncomputable def relativeReconError (x_true x_est : EuclideanSpace ℝ n) : ℝ :=
  ‖x_est - x_true‖ / ‖x_true‖

theorem noiseLevel_nonneg [DecidableEq n] (A : Matrix m n ℝ) (x : EuclideanSpace ℝ n)
    (e : EuclideanSpace ℝ m) :
    0 ≤ noiseLevel A x e :=
  div_nonneg (norm_nonneg _) (norm_nonneg _)

omit [Fintype m] in
theorem relativeChange_nonneg (x_prev x_curr : EuclideanSpace ℝ n) :
    0 ≤ relativeChange x_prev x_curr :=
  div_nonneg (norm_nonneg _) (norm_nonneg _)

omit [Fintype m] in
@[simp, grind =]
theorem relativeChange_self (x : EuclideanSpace ℝ n) :
    relativeChange x x = 0 := by
  simp [relativeChange]

omit [Fintype m] in
theorem relativeReconError_nonneg (x_true x_est : EuclideanSpace ℝ n) :
    0 ≤ relativeReconError x_true x_est :=
  div_nonneg (norm_nonneg _) (norm_nonneg _)

omit [Fintype m] in
@[simp, grind =]
theorem relativeReconError_self (x : EuclideanSpace ℝ n) :
    relativeReconError x x = 0 := by
  simp [relativeReconError]

end Diagnostics

/-! ### 4. Intended-Domain Non-Vacuity and Proposition 2 Sharpness Witness -/

section Witnesses

/-- **Intended-domain non-vacuity witness**: on a `2 × 2` grid (`4` unknowns), the underdetermined
single-row projection `A = [1, 0, 0, 0]` paired with `spatialGradient2D 2 2` has trivial joint
kernel (`HasJointTrivialKernel`), making `tikhonovMinimizer`, GKS, and sGKS strictly convex and
uniquely solvable despite `A` having a 3-dimensional nullspace. -/
theorem exists_hasJointTrivialKernel_spatialGradient2D_two_by_two :
    ∃ (A : Matrix (Fin 1) (Fin 2 × Fin 2) ℝ),
      ¬ Function.Injective A.mulVec ∧
      Matrix.HasJointTrivialKernel A (spatialGradient2D 2 2) := by
  let A : Matrix (Fin 1) (Fin 2 × Fin 2) ℝ :=
    Matrix.of fun _ p ↦ if p = (0, 0) then 1 else 0
  refine ⟨A, fun hinj ↦ ?_, hasJointTrivialKernel_spatialGradient2D A fun c hc h0 ↦ ?_⟩
  · have h01 : A *ᵥ (Pi.single ((0, 1) : Fin 2 × Fin 2) (1 : ℝ)) = A *ᵥ 0 := by
      ext i; fin_cases i
      simp [A, Matrix.mulVec, dotProduct]
    have heq := hinj h01
    simpa using congrFun heq ((0, 1) : Fin 2 × Fin 2)
  · have hi := congrFun h0 0
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two] at hi
    simp only [A, Matrix.of_apply, ↓reduceIte, Prod.mk.injEq, Fin.isValue, one_ne_zero, and_false,
      false_and, zero_mul, Finset.sum_const_zero, Pi.zero_apply] at hi
    exact hc (by linarith)

/-- **Sharpness counterexample for Proposition 2 (`Prop_res_sketching`)**:
If `S_A` is only required to be an `ε_A`-subspace embedding of
`LinearMap.range (A * W).toEuclideanLin` (without including the right-hand side `b`),
Proposition 2 can fail even for `ε_A = ε_L = 0`:
for `A = !![1; 0]`, `W = !![1]`, `b = (0, 10)`, `L = !![0]`, `lam = 1`, `S_A = !![1, 100]`,
`S_L = !![1]`, both `S_A` and `S_L` are exact `0`-subspace embeddings of `range(A * W)` and
`range(L * W)`, yet the sketched minimizer `y_sk = (1000)` has unsketched objective `1000100`
whereas the true minimizer `y₀ = (0)` has objective `100`
(`1000100 > ((1 + 0) / (1 - 0)) * 100`). -/
theorem prop_res_sketching_requires_rhs_in_subspace :
    ∃ (A : Matrix (Fin 2) (Fin 1) ℝ) (L : Matrix (Fin 1) (Fin 1) ℝ)
      (W : Matrix (Fin 1) (Fin 1) ℝ) (b : EuclideanSpace ℝ (Fin 2))
      (S_A : Matrix (Fin 1) (Fin 2) ℝ) (S_L : Matrix (Fin 1) (Fin 1) ℝ),
      S_A.IsSubspaceEmbedding (LinearMap.range (A * W).toEuclideanLin) 0 ∧
      S_L.IsSubspaceEmbedding (LinearMap.range (L * W).toEuclideanLin) 0 ∧
      let y_sk := tikhonovMinimizer (S_A * A * W) (S_L * L * W) (S_A.toEuclideanLin b) 1
      let y₀ := tikhonovMinimizer (A * W) (L * W) b 1
      ((1 + (0 : ℝ)) / (1 - (0 : ℝ))) * tikhonovVal (A * W) (L * W) b 1 y₀ <
        tikhonovVal (A * W) (L * W) b 1 y_sk := by
  let A : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  let L : Matrix (Fin 1) (Fin 1) ℝ := 0
  let W : Matrix (Fin 1) (Fin 1) ℝ := 1
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun i ↦ if i = 0 then 0 else 10)
  let S_A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 100
  let S_L : Matrix (Fin 1) (Fin 1) ℝ := 1
  refine ⟨A, L, W, b, S_A, S_L, ?_, ?_, ?_⟩
  · refine ⟨le_rfl, zero_lt_one, ?_⟩
    rintro _ ⟨y, rfl⟩
    rw [sub_zero, add_zero, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp [A, W, S_A, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply]
  · refine ⟨le_rfl, zero_lt_one, ?_⟩
    rintro _ ⟨y, rfl⟩
    simp [L, S_L]
  · dsimp only
    have hy_sk : (tikhonovMinimizer (S_A * A * W) (S_L * L * W) (S_A.toEuclideanLin b) 1).ofLp 0 =
        1000 := by
      have hnorm_eq : (S_A * A * W)ᵀ * (S_A * A * W) + (S_L * L * W)ᵀ * (S_L * L * W) =
          (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
        ext i j; fin_cases i; fin_cases j
        simp [A, L, W, S_A, S_L, Matrix.mul_apply, Fin.sum_univ_two]
      have hrhs_eq : ((S_A * A * W)ᵀ *ᵥ (S_A.toEuclideanLin b).ofLp) 0 = 1000 := by
        simp [A, W, S_A, b, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
          Fin.sum_univ_two]
        norm_num
      simp only [tikhonovMinimizer_def, Matrix.genTikhonovSol_def, Matrix.genTikhonovNormal_def,
        Matrix.genTikhonovRHS_def, inv_one, one_smul, Matrix.mulVec_zero, add_zero]
      rw [hnorm_eq, inv_one, Matrix.one_mulVec, hrhs_eq]
    have hy₀ : (tikhonovMinimizer (A * W) (L * W) b 1).ofLp 0 = 0 := by
      have hnorm_eq : (A * W)ᵀ * (A * W) + (L * W)ᵀ * (L * W) =
          (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
        ext i j; fin_cases i; fin_cases j
        simp [A, L, W, Matrix.mul_apply]
      have hrhs_eq : ((A * W)ᵀ *ᵥ b.ofLp) 0 = 0 := by
        simp [A, W, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      simp only [tikhonovMinimizer_def, Matrix.genTikhonovSol_def, Matrix.genTikhonovNormal_def,
        Matrix.genTikhonovRHS_def, inv_one, one_smul, Matrix.mulVec_zero, add_zero]
      rw [hnorm_eq, inv_one, Matrix.one_mulVec, hrhs_eq]
    rw [tikhonovVal_def, tikhonovVal_def, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Real.norm_eq_abs, sq_abs]
    rw [hy₀]
    have hy_sk' : (tikhonovMinimizer (S_A * A * W) (S_L * L * W)
        (WithLp.toLp 2 (S_A *ᵥ b.ofLp)) 1).ofLp 0 = 1000 := hy_sk
    rw [hy_sk']
    simp only [A, L, W, b, Matrix.of_apply, Matrix.mul_apply, Matrix.zero_apply, ↓reduceIte,
      Fin.isValue, one_ne_zero, zero_mul, Finset.sum_const_zero, sq, mul_zero, add_zero]
    norm_num

end Witnesses

end Papers.arxiv_2606_18073
