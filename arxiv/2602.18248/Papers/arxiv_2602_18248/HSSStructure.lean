module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pietro Sittoni, Emanuele Zangrando, Angelo
   A. Casulli, Nicola Guglielmi, Francesco Tudisco, "Neural-HSS: Hierarchical Semi-Separable
   Neural PDE Solver", arXiv:2602.18248 (v1), https://arxiv.org/abs/2602.18248. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_18248.Defs

import TauCeti.LinearAlgebra.Matrix.Rank
import PaperLib.NumericalAnalysis.LinearAlgebra.HSSMatrix

/-!
# HSS Forward Pass, Off-Diagonal Rank Equivalence, and Algebraic Closure (`arXiv:2602.18248v1`)

Recursive HSS forward evaluation, multilevel `Matrix.H2Mat` correspondence, linear-in-`d * r`
parameter complexity on balanced cluster trees, equivalence between telescopic HSS decompositions
and off-diagonal Hankel block rank bounds across all tree levels, and algebraic closure of `IsHSS`
under rank monotonicity, identity, block-diagonal matrices, scalar multiples, sums, rank-one outer
products, matrix products, reverse layer products, and matrix inversion for *Neural-HSS:
Hierarchical Semi-Separable Neural PDE Solver* (`arXiv:2602.18248v1`), verified under standard
Lean axioms.

## Main declarations

- **Recursive HSS forward pass and `Matrix.H2Mat` bridge**: `TelescopicDecomp.forward`,
  `TelescopicDecomp.forward_eq_mulVec`, `TelescopicDecomp.toH2Mat`,
  `TelescopicDecomp.toH2Mat_toMatrix`, `TelescopicDecomp.toH2Mat_depth`,
  `TelescopicDecomp.toH2Mat_downwardSweep`, `TelescopicDecomp.paramCount`,
  `TelescopicDecomp.paramCount_add_twelve_mul_sq`,
  `TelescopicDecomp.paramCount_balanced_two_mul_le`, `TelescopicDecomp.forwardFlopCount`,
  `TelescopicDecomp.forwardFlopCount_balanced_two_mul_le`, and `TelescopicDecomp.transpose`.
- **Off-diagonal block-rank equivalence**: `offDiagRowSubmatrix`, `offDiagColSubmatrix`,
  `IsOffDiagRankLe`, and `isHSS_iff_isOffDiagRankLe`.
- **Algebraic closure of `IsHSS`**: `IsHSS.transpose`, `IsHSS.mono`, `blkDiagSquare_isHSS`,
  `one_isHSS`, `isHSS_of_dim_le`, `isHSS_leaf`, `IsHSS.smul`, `IsHSS.add`, `isHSS_vecMulVec`,
  `IsHSS.mul`, `isHSS_listProd`, `isHSS_inv_iff`, and `IsHSS.inv`.

## Source correspondence

From `arxiv_preprint.tex`:
- `\label{def:telesc-decomp}`: `offDiagRowSubmatrix`, `offDiagColSubmatrix`, `IsOffDiagRankLe`,
  `isHSS_iff_isOffDiagRankLe`, `isHSS_inv_iff`.
- `\label{proof:global_minima}`: `IsHSS.mono`, `one_isHSS`, `IsHSS.mul`, `isHSS_listProd`,
  `isHSS_inv_iff`.
- `\label{sec:forward_pass}` and `\label{alg:hss_linear}`: `TelescopicDecomp.forward`,
  `TelescopicDecomp.forward_eq_mulVec`, `TelescopicDecomp.toH2Mat`,
  `TelescopicDecomp.toH2Mat_downwardSweep`, `TelescopicDecomp.paramCount`,
  `TelescopicDecomp.paramCount_balanced_two_mul_le`, `TelescopicDecomp.forwardFlopCount`,
  `TelescopicDecomp.forwardFlopCount_balanced_two_mul_le`.
-/

public section

namespace Papers.arxiv_2602_18248

open scoped Matrix

/-! ### 1. Recursive Forward Pass, `Matrix.H2Mat` Bridge, and Parameter Count -/

private theorem blkDiagSquare_transpose {L d : ℕ} (t : ClusterTree L d)
    (D : ∀ i : Fin (2 ^ L), Matrix (Fin (t.leafSize i)) (Fin (t.leafSize i)) ℝ) :
    (t.blkDiagSquare D)ᵀ = t.blkDiagSquare fun i ↦ (D i)ᵀ := by
  ext p q
  obtain ⟨⟨i, a⟩, rfl⟩ := t.indexEquiv.symm.surjective p
  obtain ⟨⟨j, b⟩, rfl⟩ := t.indexEquiv.symm.surjective q
  by_cases hij : i = j
  · subst hij; simp
  · rw [Matrix.transpose_apply, t.blkDiagSquare_apply_ne D (by simpa using Ne.symm hij),
      t.blkDiagSquare_apply_ne _ (by simpa using hij)]

private theorem blkDiagCols_mul_transpose {L d : ℕ} (t : ClusterTree (L + 1) d) (r : ℕ)
    (U : ∀ i : Fin (2 ^ (L + 1)), Matrix (Fin (t.leafSize i)) (Fin r) ℝ) :
    t.blkDiagCols r U * (t.blkDiagCols r U)ᵀ = t.blkDiagSquare fun i ↦ U i * (U i)ᵀ := by
  ext p q
  obtain ⟨⟨i, a⟩, rfl⟩ := t.indexEquiv.symm.surjective p
  obtain ⟨⟨j, b⟩, rfl⟩ := t.indexEquiv.symm.surjective q
  rw [Matrix.mul_apply, ← (ClusterTree.coarseLeafEquiv (L + 1) r).symm.sum_comp,
    ← Finset.univ_sigma_univ, Finset.sum_sigma]
  by_cases hij : i = j
  · subst hij
    rw [t.blkDiagSquare_apply_symm, Fintype.sum_eq_single i]
    · simp [Matrix.mul_apply]
    · intro k hk
      exact Finset.sum_eq_zero fun _ _ ↦ by
        rw [t.blkDiagCols_apply_ne r U (p := t.indexEquiv.symm ⟨i, a⟩)
          (by simpa using Ne.symm hk), zero_mul]
  · rw [t.blkDiagSquare_apply_ne _ (by simpa using hij)]
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun c _ ↦ ?_
    by_cases hik : i = k
    · subst hik
      rw [Matrix.transpose_apply, t.blkDiagCols_apply_ne r U (p := t.indexEquiv.symm ⟨j, b⟩)
        (by simpa using Ne.symm hij), mul_zero]
    · rw [t.blkDiagCols_apply_ne r U (p := t.indexEquiv.symm ⟨i, a⟩)
        (by simpa using hik), zero_mul]

namespace TelescopicDecomp

/-- Recursive Neural-HSS linear forward pass (`Algorithm 1`) evaluating `A *ᵥ x` along a
telescopic HSS decomposition `td : TelescopicDecomp r t A`. -/
noncomputable def forward {r : ℕ} :
    ∀ {L d : ℕ} {t : ClusterTree L d} {A : Matrix (Fin d) (Fin d) ℝ},
      TelescopicDecomp r t A → (Fin d → ℝ) → (Fin d → ℝ)
  | 0, _, .leaf _, _, td, x => td.D *ᵥ x
  | L + 1, _, .split left right, _, td, x =>
    let t := ClusterTree.split left right
    let xLeaf : ∀ i : Fin (2 ^ (L + 1)), Fin (t.leafSize i) → ℝ :=
      fun i a ↦ x (t.indexEquiv.symm ⟨i, a⟩)
    let z : Fin (2 ^ (L + 1) * r) → ℝ := fun k ↦
      let p := ClusterTree.coarseLeafEquiv (L + 1) r k
      ((td.V p.1)ᵀ *ᵥ xLeaf p.1) p.2
    let yCoarse : Fin (2 ^ (L + 1) * r) → ℝ := td.td_coarse.forward z
    let yLeaf : ∀ i : Fin (2 ^ (L + 1)), Fin (t.leafSize i) → ℝ := fun i ↦
      td.U i *ᵥ (fun b ↦ yCoarse ((ClusterTree.coarseLeafEquiv (L + 1) r).symm ⟨i, b⟩)) +
        td.D i *ᵥ xLeaf i
    fun p ↦ let q := t.indexEquiv p; yLeaf q.1 q.2

@[simp, grind =] theorem forward_leaf {r d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (td : TelescopicDecomp r (ClusterTree.leaf d) A) (x : Fin d → ℝ) :
    td.forward x = td.D *ᵥ x := by rfl

/-- Exactness of the recursive forward pass: `td.forward x = A *ᵥ x`. -/
theorem forward_eq_mulVec {r : ℕ} :
    ∀ {L d : ℕ} {t : ClusterTree L d} {A : Matrix (Fin d) (Fin d) ℝ}
      (td : TelescopicDecomp r t A) (x : Fin d → ℝ), td.forward x = A *ᵥ x
  | 0, _, .leaf _, _, td, x => by rw [forward_leaf]; exact congrArg (· *ᵥ x) td.hEq.symm
  | L + 1, _, .split left right, A, td, x => by
    let t := ClusterTree.split left right
    let xLeaf : ∀ i : Fin (2 ^ (L + 1)), Fin (t.leafSize i) → ℝ :=
      fun i a ↦ x (t.indexEquiv.symm ⟨i, a⟩)
    let z : Fin (2 ^ (L + 1) * r) → ℝ := fun k ↦
      let p := ClusterTree.coarseLeafEquiv (L + 1) r k
      ((td.V p.1)ᵀ *ᵥ xLeaf p.1) p.2
    have hz : z = (t.blkDiagCols r td.V)ᵀ *ᵥ x := by
      ext k
      obtain ⟨⟨i, b⟩, rfl⟩ := (ClusterTree.coarseLeafEquiv (L + 1) r).symm.surjective k
      let ce := ClusterTree.coarseLeafEquiv (L + 1) r
      change (let p := ce (ce.symm ⟨i, b⟩); ((td.V p.1)ᵀ *ᵥ xLeaf p.1) p.2) = _
      rw [Equiv.apply_symm_apply, t.blkDiagCols_transpose_mulVec]
    let yCoarse : Fin (2 ^ (L + 1) * r) → ℝ := td.td_coarse.forward z
    have hyc : yCoarse = td.A_coarse *ᵥ ((t.blkDiagCols r td.V)ᵀ *ᵥ x) := by
      dsimp [yCoarse]; rw [forward_eq_mulVec td.td_coarse, hz]
    ext p
    obtain ⟨⟨i, a⟩, rfl⟩ := t.indexEquiv.symm.surjective p
    change (let q := t.indexEquiv (t.indexEquiv.symm ⟨i, a⟩)
      (td.U q.1 *ᵥ (fun b ↦ yCoarse ((ClusterTree.coarseLeafEquiv (L + 1) r).symm ⟨q.1, b⟩)) +
        td.D q.1 *ᵥ xLeaf q.1) q.2) = (A *ᵥ x) (t.indexEquiv.symm ⟨i, a⟩)
    rw [Equiv.apply_symm_apply]
    simp only [Pi.add_apply, xLeaf, ← t.blkDiagCols_mulVec, ← t.blkDiagSquare_mulVec, hyc]
    conv_rhs => rw [td.hRecon]
    rw [Matrix.add_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Pi.add_apply, add_comm]

/-- Convert a telescopic HSS decomposition `td : TelescopicDecomp r t A` into a multilevel
`Matrix.H2Mat ℝ (Fin d)` tree. -/
noncomputable def toH2Mat {r : ℕ} :
    ∀ {L d : ℕ} {t : ClusterTree L d} {A : Matrix (Fin d) (Fin d) ℝ},
      TelescopicDecomp r t A → Matrix.H2Mat ℝ (Fin d)
  | 0, _, .leaf _, _, td => Matrix.H2Mat.leaf td.D
  | _ + 1, _, .split left right, _, td =>
    let t := ClusterTree.split left right
    Matrix.H2Mat.split (t.blkDiagSquare td.D) (t.blkDiagCols r td.U)
      (t.blkDiagCols r td.V)ᵀ td.td_coarse.toH2Mat

@[simp, grind =] theorem toH2Mat_leaf {r d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (td : TelescopicDecomp r (ClusterTree.leaf d) A) :
    td.toH2Mat = Matrix.H2Mat.leaf td.D := by rfl

@[simp, grind =] theorem toH2Mat_split {r L d₁ d₂ : ℕ} {left : ClusterTree L d₁}
    {right : ClusterTree L d₂} {A : Matrix (Fin (d₁ + d₂)) (Fin (d₁ + d₂)) ℝ}
    (td : TelescopicDecomp r (ClusterTree.split left right) A) :
    td.toH2Mat =
      Matrix.H2Mat.split ((ClusterTree.split left right).blkDiagSquare td.D)
        ((ClusterTree.split left right).blkDiagCols r td.U)
        ((ClusterTree.split left right).blkDiagCols r td.V)ᵀ td.td_coarse.toH2Mat := by rfl

/-- The dense matrix represented by `td.toH2Mat` equals `A`. -/
@[simp, grind =] theorem toH2Mat_toMatrix {r : ℕ} :
    ∀ {L d : ℕ} {t : ClusterTree L d} {A : Matrix (Fin d) (Fin d) ℝ}
      (td : TelescopicDecomp r t A), td.toH2Mat.toMatrix = A
  | 0, _, .leaf _, _, td => by rw [toH2Mat_leaf, Matrix.H2Mat.toMatrix_leaf]; exact td.hEq.symm
  | _ + 1, _, .split _ _, _, td => by
    rw [toH2Mat_split, Matrix.H2Mat.toMatrix_split, toH2Mat_toMatrix td.td_coarse]
    exact td.hRecon.symm

/-- The tree depth of `td.toH2Mat` equals the cluster tree depth `L`. -/
@[simp, grind =] theorem toH2Mat_depth {r : ℕ} :
    ∀ {L d : ℕ} {t : ClusterTree L d} {A : Matrix (Fin d) (Fin d) ℝ}
      (td : TelescopicDecomp r t A), td.toH2Mat.depth = L
  | 0, _, .leaf _, _, _ => by rw [toH2Mat_leaf, Matrix.H2Mat.depth_leaf]
  | _ + 1, _, .split _ _, _, td => by
    rw [toH2Mat_split, Matrix.H2Mat.depth_split, toH2Mat_depth td.td_coarse]

/-- `Matrix.H2Mat.downwardSweep` on `td.toH2Mat` agrees identically with `td.forward`. -/
theorem toH2Mat_downwardSweep {r L d : ℕ} {t : ClusterTree L d} {A : Matrix (Fin d) (Fin d) ℝ}
    (td : TelescopicDecomp r t A) (x : Fin d → ℝ) :
    td.toH2Mat.downwardSweep x = td.forward x := by
  rw [Matrix.H2Mat.downwardSweep_eq_toMatrix_mulVec, td.toH2Mat_toMatrix, td.forward_eq_mulVec]

/-- Total number of stored scalar entries across all levels of `td : TelescopicDecomp r t A`. -/
noncomputable def paramCount {r : ℕ} :
    ∀ {L d : ℕ} {t : ClusterTree L d} {A : Matrix (Fin d) (Fin d) ℝ},
      TelescopicDecomp r t A → ℕ
  | 0, d, .leaf _, _, _ => d * d
  | L + 1, _, .split left right, _, td =>
    let t := ClusterTree.split left right
    (∑ i : Fin (2 ^ (L + 1)), (t.leafSize i ^ 2 + 2 * t.leafSize i * r)) + td.td_coarse.paramCount

@[simp, grind =] theorem paramCount_leaf {r d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (td : TelescopicDecomp r (ClusterTree.leaf d) A) : td.paramCount = d * d := by rfl

@[simp, grind =] theorem paramCount_split {r L d₁ d₂ : ℕ} {left : ClusterTree L d₁}
    {right : ClusterTree L d₂} {A : Matrix (Fin (d₁ + d₂)) (Fin (d₁ + d₂)) ℝ}
    (td : TelescopicDecomp r (ClusterTree.split left right) A) :
    td.paramCount =
      (∑ i : Fin (2 ^ (L + 1)), ((ClusterTree.split left right).leafSize i ^ 2 +
        2 * (ClusterTree.split left right).leafSize i * r)) + td.td_coarse.paramCount := by rfl

/-- Exact storage identity on any cluster tree whose leaves all have size `2 * r`:
`td.paramCount + 12 * r ^ 2 = 8 * (2 ^ L * (2 * r)) * r`. -/
theorem paramCount_add_twelve_mul_sq {r : ℕ} :
    ∀ {L d : ℕ} {t : ClusterTree L d} {A : Matrix (Fin d) (Fin d) ℝ}
      (td : TelescopicDecomp r t A), (∀ i : Fin (2 ^ L), t.leafSize i = 2 * r) →
      td.paramCount + 12 * r ^ 2 = 8 * (2 ^ L * (2 * r)) * r
  | 0, d, .leaf _, _, td, hleaf => by
    have hd : d = 2 * r := by simpa [ClusterTree.leafSize_leaf] using hleaf 0
    rw [paramCount_leaf, hd]; ring
  | L + 1, _, .split left right, _, td, hleaf => by
    rw [paramCount_split]
    have hsum : (∑ i : Fin (2 ^ (L + 1)), ((ClusterTree.split left right).leafSize i ^ 2 +
        2 * (ClusterTree.split left right).leafSize i * r)) =
        2 ^ (L + 1) * ((2 * r) ^ 2 + 2 * (2 * r) * r) := by simp [hleaf]
    have hc := paramCount_add_twelve_mul_sq td.td_coarse
      ((ClusterTree.split left right).leafSize_coarseTree r)
    rw [hsum, add_assoc, hc]; ring

/-- Linear-in-`d * r` parameter complexity bound on `ClusterTree.balanced L (2 * r)`
(`d = 2 ^ L * (2 * r)`): `td.paramCount ≤ 8 * (2 ^ L * (2 * r)) * r`. -/
theorem paramCount_balanced_two_mul_le {r L : ℕ}
    {A : Matrix (Fin (2 ^ L * (2 * r))) (Fin (2 ^ L * (2 * r))) ℝ}
    (td : TelescopicDecomp r (ClusterTree.balanced L (2 * r)) A) :
    td.paramCount ≤ 8 * (2 ^ L * (2 * r)) * r := by
  have h := td.paramCount_add_twelve_mul_sq (ClusterTree.leafSize_balanced L (2 * r))
  omega

/-- Arithmetic operation count (scalar multiplications plus additions) of `TelescopicDecomp.forward`
(`Algorithm 1`), matching the `O(d r)` matrix-vector product complexity analysis. -/
noncomputable def forwardFlopCount {r : ℕ} :
    ∀ {L d : ℕ} {t : ClusterTree L d} {A : Matrix (Fin d) (Fin d) ℝ},
      TelescopicDecomp r t A → ℕ
  | 0, d, .leaf _, _, _ => 2 * (d * d)
  | L + 1, _, .split left right, _, td =>
    let t := ClusterTree.split left right
    (∑ i : Fin (2 ^ (L + 1)), (2 * t.leafSize i ^ 2 + 4 * t.leafSize i * r + t.leafSize i)) +
      td.td_coarse.forwardFlopCount

@[simp, grind =] theorem forwardFlopCount_leaf {r d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (td : TelescopicDecomp r (ClusterTree.leaf d) A) :
    td.forwardFlopCount = 2 * (d * d) := by rfl

@[simp, grind =] theorem forwardFlopCount_split {r L d₁ d₂ : ℕ} {left : ClusterTree L d₁}
    {right : ClusterTree L d₂} {A : Matrix (Fin (d₁ + d₂)) (Fin (d₁ + d₂)) ℝ}
    (td : TelescopicDecomp r (ClusterTree.split left right) A) :
    td.forwardFlopCount =
      (∑ i : Fin (2 ^ (L + 1)), (2 * (ClusterTree.split left right).leafSize i ^ 2 +
        4 * (ClusterTree.split left right).leafSize i * r +
        (ClusterTree.split left right).leafSize i)) + td.td_coarse.forwardFlopCount := by rfl

/-- Exact `O(d * r)` arithmetic-operation identity on any cluster tree with uniform leaf size
`2 * r`: `td.forwardFlopCount + 24 * r ^ 2 + 4 * r = 16 * d * r + 2 * d`. -/
theorem forwardFlopCount_add_rem_eq {r : ℕ} :
    ∀ {L d : ℕ} {t : ClusterTree L d} {A : Matrix (Fin d) (Fin d) ℝ}
      (td : TelescopicDecomp r t A), (∀ i : Fin (2 ^ L), t.leafSize i = 2 * r) →
      td.forwardFlopCount + (24 * r ^ 2 + 4 * r) =
        16 * (2 ^ L * (2 * r)) * r + 2 * (2 ^ L * (2 * r))
  | 0, d, .leaf _, _, td, hleaf => by
    have hd : d = 2 * r := by simpa [ClusterTree.leafSize_leaf] using hleaf 0
    rw [forwardFlopCount_leaf, hd]; ring
  | L + 1, _, .split left right, _, td, hleaf => by
    rw [forwardFlopCount]
    have hsum : (∑ i : Fin (2 ^ (L + 1)),
        (2 * (ClusterTree.split left right).leafSize i ^ 2 +
          4 * (ClusterTree.split left right).leafSize i * r +
          (ClusterTree.split left right).leafSize i)) =
        2 ^ (L + 1) * (2 * (2 * r) ^ 2 + 4 * (2 * r) * r + 2 * r) := by simp [hleaf]
    have hc := forwardFlopCount_add_rem_eq td.td_coarse
      ((ClusterTree.split left right).leafSize_coarseTree r)
    rw [hsum, add_assoc, hc]; ring

/-- Linear-in-`d * r` forward-pass matrix-vector product operation bound on
`ClusterTree.balanced L (2 * r)` (`1 ≤ r`):
`td.forwardFlopCount ≤ 18 * (2 ^ L * (2 * r)) * r`. -/
theorem forwardFlopCount_balanced_two_mul_le {r L : ℕ} (hr : 1 ≤ r)
    {A : Matrix (Fin (2 ^ L * (2 * r))) (Fin (2 ^ L * (2 * r))) ℝ}
    (td : TelescopicDecomp r (ClusterTree.balanced L (2 * r)) A) :
    td.forwardFlopCount ≤ 18 * (2 ^ L * (2 * r)) * r := by
  have h := td.forwardFlopCount_add_rem_eq (ClusterTree.leafSize_balanced L (2 * r))
  have h2 : 2 * (2 ^ L * (2 * r)) ≤ 2 * (2 ^ L * (2 * r)) * r :=
    Nat.le_mul_of_pos_right _ hr
  have h1 : 16 * (2 ^ L * (2 * r)) * r + 2 * (2 ^ L * (2 * r)) ≤
      18 * (2 ^ L * (2 * r)) * r := by
    calc
      16 * (2 ^ L * (2 * r)) * r + 2 * (2 ^ L * (2 * r))
        ≤ 16 * (2 ^ L * (2 * r)) * r + 2 * (2 ^ L * (2 * r)) * r := Nat.add_le_add_left h2 _
      _ = 18 * (2 ^ L * (2 * r)) * r := by ring
  omega

/-- Transpose of a telescopic HSS decomposition, swapping leaf/coarse `U` and `V` generators. -/
noncomputable def transpose {r : ℕ} :
    ∀ {L d : ℕ} {t : ClusterTree L d} {A : Matrix (Fin d) (Fin d) ℝ},
      TelescopicDecomp r t A → TelescopicDecomp r t Aᵀ
  | 0, _, .leaf _, A, td =>
    TelescopicDecomp.leaf Aᵀ td.Dᵀ (congrArg Matrix.transpose td.hEq)
  | _ + 1, _, .split left right, A, td =>
    TelescopicDecomp.split left right Aᵀ (fun i ↦ (td.D i)ᵀ) td.V td.U td.A_coarseᵀ
      td.td_coarse.transpose
      (by simpa [Matrix.transpose_add, Matrix.transpose_mul, Matrix.mul_assoc,
            blkDiagSquare_transpose] using congrArg Matrix.transpose td.hRecon)
      (by simpa [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.mul_assoc,
            blkDiagSquare_transpose] using congrArg Matrix.transpose td.hProj)

end TelescopicDecomp

/-- `IsHSS` is preserved under matrix transposition. -/
theorem IsHSS.transpose {r L d : ℕ} {t : ClusterTree L d} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : IsHSS r t A) : IsHSS r t Aᵀ := by
  rw [isHSS_iff] at hA ⊢; exact let ⟨td⟩ := hA; ⟨td.transpose⟩

/-! ### 2. Off-Diagonal Hankel Block-Rank Characterization of `IsHSS` -/

/-- Off-diagonal HSS row block `A(τ, I \ τ)` for node `σ : Fin (2 ^ ℓ)` at depth `ℓ ≤ L`. -/
noncomputable def offDiagRowSubmatrix {L d : ℕ} (t : ClusterTree L d) {ℓ : ℕ} (hℓ : ℓ ≤ L)
    (σ : Fin (2 ^ ℓ)) (A : Matrix (Fin d) (Fin d) ℝ) :
    Matrix {p : Fin d // p ∈ t.nodeIndices hℓ σ} {q : Fin d // q ∉ t.nodeIndices hℓ σ} ℝ :=
  A.submatrix Subtype.val Subtype.val

theorem offDiagRowSubmatrix_def {L d : ℕ} (t : ClusterTree L d) {ℓ : ℕ} (hℓ : ℓ ≤ L)
    (σ : Fin (2 ^ ℓ)) (A : Matrix (Fin d) (Fin d) ℝ) :
    offDiagRowSubmatrix t hℓ σ A = A.submatrix Subtype.val Subtype.val := by rfl

@[simp, grind =] theorem offDiagRowSubmatrix_apply {L d : ℕ} (t : ClusterTree L d) {ℓ : ℕ}
    (hℓ : ℓ ≤ L) (σ : Fin (2 ^ ℓ)) (A : Matrix (Fin d) (Fin d) ℝ)
    (p : {p : Fin d // p ∈ t.nodeIndices hℓ σ}) (q : {q : Fin d // q ∉ t.nodeIndices hℓ σ}) :
    offDiagRowSubmatrix t hℓ σ A p q = A p.1 q.1 := by rfl

/-- Off-diagonal HSS column block `A(I \ τ, τ)` for node `σ : Fin (2 ^ ℓ)` at depth `ℓ ≤ L`. -/
noncomputable def offDiagColSubmatrix {L d : ℕ} (t : ClusterTree L d) {ℓ : ℕ} (hℓ : ℓ ≤ L)
    (σ : Fin (2 ^ ℓ)) (A : Matrix (Fin d) (Fin d) ℝ) :
    Matrix {p : Fin d // p ∉ t.nodeIndices hℓ σ} {q : Fin d // q ∈ t.nodeIndices hℓ σ} ℝ :=
  A.submatrix Subtype.val Subtype.val

theorem offDiagColSubmatrix_def {L d : ℕ} (t : ClusterTree L d) {ℓ : ℕ} (hℓ : ℓ ≤ L)
    (σ : Fin (2 ^ ℓ)) (A : Matrix (Fin d) (Fin d) ℝ) :
    offDiagColSubmatrix t hℓ σ A = A.submatrix Subtype.val Subtype.val := by rfl

@[simp, grind =] theorem offDiagColSubmatrix_apply {L d : ℕ} (t : ClusterTree L d) {ℓ : ℕ}
    (hℓ : ℓ ≤ L) (σ : Fin (2 ^ ℓ)) (A : Matrix (Fin d) (Fin d) ℝ)
    (p : {p : Fin d // p ∉ t.nodeIndices hℓ σ}) (q : {q : Fin d // q ∈ t.nodeIndices hℓ σ}) :
    offDiagColSubmatrix t hℓ σ A p q = A p.1 q.1 := by rfl

private theorem offDiagColSubmatrix_transpose {L d : ℕ} (t : ClusterTree L d) {ℓ : ℕ}
    (hℓ : ℓ ≤ L) (σ : Fin (2 ^ ℓ)) (A : Matrix (Fin d) (Fin d) ℝ) :
    (offDiagColSubmatrix t hℓ σ A)ᵀ = offDiagRowSubmatrix t hℓ σ Aᵀ := by rfl

private theorem rank_offDiagColSubmatrix_eq_rank_offDiagRowSubmatrix_transpose {L d : ℕ}
    (t : ClusterTree L d) {ℓ : ℕ} (hℓ : ℓ ≤ L) (σ : Fin (2 ^ ℓ)) (A : Matrix (Fin d) (Fin d) ℝ) :
    (offDiagColSubmatrix t hℓ σ A).rank = (offDiagRowSubmatrix t hℓ σ Aᵀ).rank := by
  rw [← offDiagColSubmatrix_transpose, Matrix.rank_transpose]

/-- Off-diagonal Hankel block-rank predicate: at every non-root tree level `1 ≤ ℓ ≤ L` and node
`σ : Fin (2 ^ ℓ)`, both `offDiagRowSubmatrix` and `offDiagColSubmatrix` have rank at most `r`. -/
def IsOffDiagRankLe (r : ℕ) {L d : ℕ} (t : ClusterTree L d) (A : Matrix (Fin d) (Fin d) ℝ) :
    Prop :=
  ∀ ℓ : ℕ, 1 ≤ ℓ → ∀ (hℓ : ℓ ≤ L) (σ : Fin (2 ^ ℓ)),
    (offDiagRowSubmatrix t hℓ σ A).rank ≤ r ∧ (offDiagColSubmatrix t hℓ σ A).rank ≤ r

theorem isOffDiagRankLe_def (r : ℕ) {L d : ℕ} (t : ClusterTree L d) (A : Matrix (Fin d) (Fin d) ℝ) :
    IsOffDiagRankLe r t A ↔ ∀ ℓ : ℕ, 1 ≤ ℓ → ∀ (hℓ : ℓ ≤ L) (σ : Fin (2 ^ ℓ)),
      (offDiagRowSubmatrix t hℓ σ A).rank ≤ r ∧ (offDiagColSubmatrix t hℓ σ A).rank ≤ r := Iff.rfl

@[simp, grind =] theorem isOffDiagRankLe_iff (r : ℕ) {L d : ℕ} (t : ClusterTree L d)
    (A : Matrix (Fin d) (Fin d) ℝ) :
    IsOffDiagRankLe r t A ↔ ∀ ℓ : ℕ, 1 ≤ ℓ → ∀ (hℓ : ℓ ≤ L) (σ : Fin (2 ^ ℓ)),
      (offDiagRowSubmatrix t hℓ σ A).rank ≤ r ∧ (offDiagColSubmatrix t hℓ σ A).rank ≤ r := Iff.rfl

private theorem IsOffDiagRankLe.transpose {r L d : ℕ} {t : ClusterTree L d}
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : IsOffDiagRankLe r t A) : IsOffDiagRankLe r t Aᵀ := by
  intro ℓ h1 hℓ σ
  obtain ⟨hrow, hcol⟩ := hA ℓ h1 hℓ σ
  exact ⟨by rwa [rank_offDiagColSubmatrix_eq_rank_offDiagRowSubmatrix_transpose] at hcol,
    by simpa [rank_offDiagColSubmatrix_eq_rank_offDiagRowSubmatrix_transpose] using hrow⟩

private theorem leaf_ne_of_mem_notMem_nodeIndices {L d : ℕ} (t : ClusterTree L d) {ℓ : ℕ}
    (hℓ : ℓ ≤ L) (σ : Fin (2 ^ ℓ)) {p q : Fin d} (hp : p ∈ t.nodeIndices hℓ σ)
    (hq : q ∉ t.nodeIndices hℓ σ) : (t.indexEquiv p).1 ≠ (t.indexEquiv q).1 := fun heq ↦
  hq (by rw [ClusterTree.mem_nodeIndices_iff] at hp ⊢; rwa [← heq])

private theorem offDiagRowSubmatrix_add_blkDiagSquare {L d : ℕ} (t : ClusterTree L d) {ℓ : ℕ}
    (hℓ : ℓ ≤ L) (σ : Fin (2 ^ ℓ)) (M : Matrix (Fin d) (Fin d) ℝ)
    (D : ∀ i : Fin (2 ^ L), Matrix (Fin (t.leafSize i)) (Fin (t.leafSize i)) ℝ) :
    offDiagRowSubmatrix t hℓ σ (t.blkDiagSquare D + M) = offDiagRowSubmatrix t hℓ σ M := by
  ext p q; simp [t.blkDiagSquare_apply_ne D (leaf_ne_of_mem_notMem_nodeIndices t hℓ σ p.2 q.2)]

private theorem offDiagRowSubmatrix_sub_blkDiagSquare {L d : ℕ} (t : ClusterTree L d) {ℓ : ℕ}
    (hℓ : ℓ ≤ L) (σ : Fin (2 ^ ℓ)) (M : Matrix (Fin d) (Fin d) ℝ)
    (D : ∀ i : Fin (2 ^ L), Matrix (Fin (t.leafSize i)) (Fin (t.leafSize i)) ℝ) :
    offDiagRowSubmatrix t hℓ σ (M - t.blkDiagSquare D) = offDiagRowSubmatrix t hℓ σ M := by
  ext p q; simp [t.blkDiagSquare_apply_ne D (leaf_ne_of_mem_notMem_nodeIndices t hℓ σ p.2 q.2)]

private theorem rank_submatrix_mul_mul_le {m n : ℕ} (S₁ : Finset (Fin m)) (S₂ : Finset (Fin n))
    (M₁ : Matrix (Fin m) (Fin n) ℝ) (M₂ : Matrix (Fin n) (Fin n) ℝ)
    (M₃ : Matrix (Fin n) (Fin m) ℝ)
    (h₁ : ∀ p ∈ S₁, ∀ q ∉ S₂, M₁ p q = 0) (h₃ : ∀ p ∈ S₂, ∀ q ∉ S₁, M₃ p q = 0) :
    ((M₁ * M₂ * M₃).submatrix (Subtype.val : {p // p ∈ S₁} → Fin m)
      (Subtype.val : {q // q ∉ S₁} → Fin m)).rank ≤
      (M₂.submatrix (Subtype.val : {p // p ∈ S₂} → Fin n)
        (Subtype.val : {q // q ∉ S₂} → Fin n)).rank := by
  let Usub : Matrix {p // p ∈ S₁} {k // k ∈ S₂} ℝ := M₁.submatrix Subtype.val Subtype.val
  let Vsub : Matrix {k // k ∉ S₂} {q // q ∉ S₁} ℝ := M₃.submatrix Subtype.val Subtype.val
  have hfac : (M₁ * M₂ * M₃).submatrix (Subtype.val : {p // p ∈ S₁} → Fin m)
      (Subtype.val : {q // q ∉ S₁} → Fin m) =
      Usub * M₂.submatrix Subtype.val Subtype.val * Vsub := by
    ext p q
    simp only [Matrix.submatrix_apply, Matrix.mul_apply, Usub, Vsub]
    classical
    rw [← Fintype.sum_subtype_add_sum_subtype (· ∉ S₂)]
    have hzero₂ : (∑ x : {x // ¬ x ∉ S₂}, (∑ k, M₁ p.1 k * M₂ k x.1) * M₃ x.1 q.1) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by rw [h₃ x.1 (not_not.mp x.2) q.1 q.2, mul_zero]
    rw [hzero₂, add_zero]
    refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
    congr 1
    rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ S₂)]
    have hzero₁ : (∑ x : {x // x ∉ S₂}, M₁ p.1 x.1 * M₂ x.1 k₂.1) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by rw [h₁ p.1 p.2 x.1 x.2, zero_mul]
    rw [hzero₁, add_zero]; convert rfl
  rw [hfac]
  exact (Matrix.rank_mul_le_left _ Vsub).trans (Matrix.rank_mul_le_right Usub _)

private theorem rank_offDiagRowSubmatrix_le_of_telescopicDecomp {r : ℕ} :
    ∀ {L d : ℕ} {t : ClusterTree L d} {A : Matrix (Fin d) (Fin d) ℝ},
      TelescopicDecomp r t A → ∀ {ℓ : ℕ}, 1 ≤ ℓ → ∀ (hℓ : ℓ ≤ L) (σ : Fin (2 ^ ℓ)),
        (offDiagRowSubmatrix t hℓ σ A).rank ≤ r
  | 0, _, .leaf _, _, _, _, h1, hℓ, _ => absurd (h1.trans hℓ) (Nat.not_succ_le_zero 0)
  | L + 1, _, .split left right, _, td, ℓ, h1, hℓ, σ => by
    let t := ClusterTree.split left right
    rw [td.hRecon, offDiagRowSubmatrix_add_blkDiagSquare]
    rcases Nat.eq_or_lt_of_le hℓ with rfl | hlt
    · have hself : hℓ = le_rfl := rfl
      rw [hself]
      let B := td.A_coarse * (t.blkDiagCols r td.V)ᵀ
      let P : Matrix {p : Fin _ // p ∈ t.nodeIndices le_rfl σ} (Fin r) ℝ := Matrix.of fun p b ↦
        t.blkDiagCols r td.U p.1 ((ClusterTree.coarseLeafEquiv (L + 1) r).symm ⟨σ, b⟩)
      let Q : Matrix (Fin r) {q : Fin _ // q ∉ t.nodeIndices le_rfl σ} ℝ := Matrix.of fun b q ↦
        B ((ClusterTree.coarseLeafEquiv (L + 1) r).symm ⟨σ, b⟩) q.1
      have hfac : offDiagRowSubmatrix t le_rfl σ (t.blkDiagCols r td.U * B) = P * Q := by
        ext p q
        simp only [offDiagRowSubmatrix_apply, Matrix.mul_apply, P, Q, Matrix.of_apply]
        rw [← (ClusterTree.coarseLeafEquiv (L + 1) r).symm.sum_comp,
          ← Finset.univ_sigma_univ, Finset.sum_sigma, Fintype.sum_eq_single σ]
        intro j hj
        have hpσ : (t.indexEquiv p.1).1 = σ := (t.mem_nodeIndices_self_iff σ p.1).mp p.2
        exact Finset.sum_eq_zero fun b _ ↦ by
          rw [t.blkDiagCols_apply_ne r td.U (by simpa [hpσ] using hj.symm), zero_mul]
      rw [Matrix.mul_assoc, hfac]
      exact (Matrix.rank_le_iff_exists_eq_mul (P * Q) r).mpr ⟨P, Q, rfl⟩
    · have hℓ' : ℓ ≤ L := Nat.le_of_lt_succ hlt
      have hh : hℓ = Nat.le_succ_of_le hℓ' := rfl
      rw [hh, offDiagRowSubmatrix_def]
      exact (rank_submatrix_mul_mul_le (t.nodeIndices (Nat.le_succ_of_le hℓ') σ)
        ((t.coarseTree r).nodeIndices hℓ' σ) (t.blkDiagCols r td.U) td.A_coarse
        (t.blkDiagCols r td.V)ᵀ
        (fun _ hp _ hq ↦ t.blkDiagCols_apply_eq_zero_of_mem_notMem r hℓ' σ td.U hp hq)
        (fun _ hp _ hq ↦ t.blkDiagCols_apply_eq_zero_of_notMem_mem r hℓ' σ td.V hq hp)).trans
        (rank_offDiagRowSubmatrix_le_of_telescopicDecomp td.td_coarse h1 hℓ' σ)

private theorem exists_mul_transpose_mul_eq_of_rank_le {m : ℕ} {J : Type} [Fintype J]
    (M : Matrix (Fin m) J ℝ) {r : ℕ} (hr : M.rank ≤ r) :
    ∃ U : Matrix (Fin m) (Fin r) ℝ, U * Uᵀ * M = M := by
  classical
  let e : (Fin m → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin m) := (EuclideanSpace.equiv (Fin m) ℝ).symm
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin m)) := (LinearMap.range M.mulVecLin).map e.toLinearMap
  have hfin : Module.finrank ℝ W ≤ r := (LinearEquiv.finrank_map_eq e _).le.trans hr
  let k := Module.finrank ℝ W
  let b : OrthonormalBasis (Fin k) ℝ W := stdOrthonormalBasis ℝ W
  let uVec : Fin k → Fin m → ℝ := fun i ↦ EuclideanSpace.equiv (Fin m) ℝ (b i : W).1
  let U : Matrix (Fin m) (Fin r) ℝ :=
    Matrix.of fun a l ↦ if hl : l.1 < k then uVec ⟨l.1, hl⟩ a else 0
  refine ⟨U, ?_⟩
  ext a j
  have hcol : e (fun c ↦ M c j) ∈ W := ⟨fun c ↦ M c j, ⟨Pi.single j 1, by ext c; simp⟩, rfl⟩
  let w : W := ⟨e (fun c ↦ M c j), hcol⟩
  have hval := congrArg (fun u : W ↦ (EuclideanSpace.equiv (Fin m) ℝ) u.1 a) (b.sum_repr w)
  simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, map_sum, map_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hval
  have hw_apply : ∀ c : Fin m, (EuclideanSpace.equiv (Fin m) ℝ) w.1 c = M c j := fun c ↦ by
    simp [w, e]
  rw [hw_apply a] at hval
  have hinner : ∀ i : Fin k, (b.repr w).ofLp i = ∑ c : Fin m, uVec i c * M c j := fun i ↦ by
    rw [b.repr_apply_apply w i, Submodule.coe_inner, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hc1 : ((b i : W).1).ofLp c = uVec i c := rfl
    have hc2 : (w.1).ofLp c = M c j := hw_apply c
    rw [RCLike.inner_apply, conj_trivial, hc1, hc2, mul_comm]
  rw [Matrix.mul_assoc]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, U, Matrix.of_apply]
  let emb : Fin k ↪ Fin r :=
    ⟨fun i ↦ ⟨i.1, i.2.trans_le hfin⟩, fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
  · rw [Finset.sum_map]
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hval
    have hi : (emb i).1 < k := i.2
    have heq : (⟨(emb i).1, hi⟩ : Fin k) = i := rfl
    simp only [hi, ↓reduceDIte, heq]
    rw [← hinner i, mul_comm]
  · intro l _ hl
    have hnl : ¬ l.1 < k := fun hlt ↦
      hl (Finset.mem_map.mpr ⟨⟨l.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    simp [hnl]

private theorem exists_blkDiagCols_proj_eq_of_rowRank {r L d : ℕ} (t : ClusterTree (L + 1) d)
    (A : Matrix (Fin d) (Fin d) ℝ)
    (hrow : ∀ i : Fin (2 ^ (L + 1)), (offDiagRowSubmatrix t le_rfl i A).rank ≤ r)
    (D : ∀ i : Fin (2 ^ (L + 1)), Matrix (Fin (t.leafSize i)) (Fin (t.leafSize i)) ℝ)
    (hD : ∀ i a b, D i a b = A (t.indexEquiv.symm ⟨i, a⟩) (t.indexEquiv.symm ⟨i, b⟩)) :
    ∃ U : ∀ i : Fin (2 ^ (L + 1)), Matrix (Fin (t.leafSize i)) (Fin r) ℝ,
      t.blkDiagCols r U * (t.blkDiagCols r U)ᵀ * (A - t.blkDiagSquare D) =
        A - t.blkDiagSquare D := by
  have hex : ∀ i : Fin (2 ^ (L + 1)), ∃ Ui : Matrix (Fin (t.leafSize i)) (Fin r) ℝ,
      Ui * Uiᵀ * Matrix.of (fun a (q : {q : Fin d // q ∉ t.nodeIndices le_rfl i}) ↦
        A (t.indexEquiv.symm ⟨i, a⟩) q.1) =
      Matrix.of (fun a (q : {q : Fin d // q ∉ t.nodeIndices le_rfl i}) ↦
        A (t.indexEquiv.symm ⟨i, a⟩) q.1) := fun i ↦ by
    let rowMap : Fin (t.leafSize i) → {p : Fin d // p ∈ t.nodeIndices le_rfl i} := fun a ↦
      ⟨t.indexEquiv.symm ⟨i, a⟩, (t.mem_nodeIndices_self_iff i _).mpr (by simp)⟩
    let Mi : Matrix (Fin (t.leafSize i)) {q : Fin d // q ∉ t.nodeIndices le_rfl i} ℝ :=
      Matrix.of fun a q ↦ A (t.indexEquiv.symm ⟨i, a⟩) q.1
    have hrange : LinearMap.range Mi.mulVecLin =
        (LinearMap.range (offDiagRowSubmatrix t le_rfl i A).mulVecLin).map
          (LinearMap.funLeft ℝ ℝ rowMap) := by
      ext y; simp only [LinearMap.mem_range, Submodule.mem_map]
      exact ⟨fun ⟨v, hv⟩ ↦ ⟨_, ⟨v, rfl⟩, hv⟩, fun ⟨_, ⟨v, rfl⟩, hv⟩ ↦ ⟨v, hv⟩⟩
    have hMi_rank : Mi.rank ≤ r := by
      rw [Matrix.rank, hrange]; exact (Submodule.finrank_map_le _ _).trans (hrow i)
    exact exists_mul_transpose_mul_eq_of_rank_le Mi hMi_rank
  choose U hU using hex
  refine ⟨U, ?_⟩
  rw [blkDiagCols_mul_transpose]
  let Rmat := A - t.blkDiagSquare D
  ext p q
  obtain ⟨⟨i, a⟩, rfl⟩ := t.indexEquiv.symm.surjective p
  have hmulVec : (t.blkDiagSquare (fun j ↦ U j * (U j)ᵀ) * Rmat) (t.indexEquiv.symm ⟨i, a⟩) q =
      ((U i * (U i)ᵀ) *ᵥ fun c ↦ Rmat (t.indexEquiv.symm ⟨i, c⟩) q) a :=
    t.blkDiagSquare_mulVec (fun j ↦ U j * (U j)ᵀ) (fun p' ↦ Rmat p' q) i a
  rw [hmulVec]
  by_cases hq : q ∈ t.nodeIndices le_rfl i
  · obtain ⟨⟨j, b⟩, rfl⟩ := t.indexEquiv.symm.surjective q
    have hij : j = i := by simpa using (t.mem_nodeIndices_self_iff i _).mp hq
    subst hij
    have hzero : (fun c ↦ Rmat (t.indexEquiv.symm ⟨j, c⟩) (t.indexEquiv.symm ⟨j, b⟩)) = 0 := by
      ext c; simp [Rmat, hD]
    rw [hzero, Matrix.mulVec_zero]; dsimp [Rmat]; simp [hD]
  · have hcol_eq : (fun c ↦ Rmat (t.indexEquiv.symm ⟨i, c⟩) q) =
        fun c ↦ A (t.indexEquiv.symm ⟨i, c⟩) q := by
      ext c
      have hne : (t.indexEquiv (t.indexEquiv.symm ⟨i, c⟩)).1 ≠ (t.indexEquiv q).1 := fun heq ↦
        hq ((t.mem_nodeIndices_self_iff i q).mpr (by simpa using heq.symm))
      dsimp [Rmat]; simp [t.blkDiagSquare_apply_ne D hne]
    change ((U i * (U i)ᵀ) *ᵥ fun c ↦ Rmat (t.indexEquiv.symm ⟨i, c⟩) q) a =
      Rmat (t.indexEquiv.symm ⟨i, a⟩) q
    rw [hcol_eq, congrFun hcol_eq a]
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrArg (fun M ↦ M a ⟨q, hq⟩) (hU i)

private theorem rank_offDiagRowSubmatrix_coarse_le {r L d : ℕ} (t : ClusterTree (L + 1) d)
    (A : Matrix (Fin d) (Fin d) ℝ)
    (D : ∀ i : Fin (2 ^ (L + 1)), Matrix (Fin (t.leafSize i)) (Fin (t.leafSize i)) ℝ)
    (U V : ∀ i : Fin (2 ^ (L + 1)), Matrix (Fin (t.leafSize i)) (Fin r) ℝ)
    {ℓ : ℕ} (hℓ : ℓ ≤ L) (σ : Fin (2 ^ ℓ))
    (hrank : (offDiagRowSubmatrix t (Nat.le_succ_of_le hℓ) σ A).rank ≤ r) :
    (offDiagRowSubmatrix (t.coarseTree r) hℓ σ
      ((t.blkDiagCols r U)ᵀ * (A - t.blkDiagSquare D) * t.blkDiagCols r V)).rank ≤ r := by
  rw [offDiagRowSubmatrix_def]
  refine (rank_submatrix_mul_mul_le ((t.coarseTree r).nodeIndices hℓ σ)
    (t.nodeIndices (Nat.le_succ_of_le hℓ) σ) (t.blkDiagCols r U)ᵀ (A - t.blkDiagSquare D)
    (t.blkDiagCols r V)
    (fun _ hp _ hq ↦ t.blkDiagCols_apply_eq_zero_of_notMem_mem r hℓ σ U hq hp)
    (fun _ hp _ hq ↦ t.blkDiagCols_apply_eq_zero_of_mem_notMem r hℓ σ V hp hq)).trans ?_
  rw [← offDiagRowSubmatrix_def, offDiagRowSubmatrix_sub_blkDiagSquare]
  exact hrank

private theorem isHSS_of_isOffDiagRankLe (r : ℕ) :
    ∀ {L d : ℕ} (t : ClusterTree L d) (A : Matrix (Fin d) (Fin d) ℝ),
      IsOffDiagRankLe r t A → IsHSS r t A
  | 0, _, .leaf _, A, _ => (isHSS_iff r _ A).mpr ⟨TelescopicDecomp.leaf A A rfl⟩
  | L + 1, _, .split left right, A, hA => by
    let t := ClusterTree.split left right
    let D : ∀ i : Fin (2 ^ (L + 1)), Matrix (Fin (t.leafSize i)) (Fin (t.leafSize i)) ℝ :=
      fun i ↦ Matrix.of fun a b ↦ A (t.indexEquiv.symm ⟨i, a⟩) (t.indexEquiv.symm ⟨i, b⟩)
    obtain ⟨U, hU⟩ := exists_blkDiagCols_proj_eq_of_rowRank t A
      (fun i ↦ (hA (L + 1) (Nat.succ_pos L) le_rfl i).1) D (fun _ _ _ ↦ rfl)
    obtain ⟨V, hVt⟩ := exists_blkDiagCols_proj_eq_of_rowRank t Aᵀ
      (fun i ↦ (hA.transpose (L + 1) (Nat.succ_pos L) le_rfl i).1) (fun i ↦ (D i)ᵀ)
      (fun _ _ _ ↦ rfl)
    have hV : (A - t.blkDiagSquare D) * (t.blkDiagCols r V * (t.blkDiagCols r V)ᵀ) =
        A - t.blkDiagSquare D := by
      simpa [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.mul_assoc,
        blkDiagSquare_transpose] using congrArg Matrix.transpose hVt
    let A_coarse := (t.blkDiagCols r U)ᵀ * (A - t.blkDiagSquare D) * t.blkDiagCols r V
    have hRecon : A = t.blkDiagSquare D + t.blkDiagCols r U * A_coarse * (t.blkDiagCols r V)ᵀ := by
      have hprod : t.blkDiagCols r U * A_coarse * (t.blkDiagCols r V)ᵀ = A - t.blkDiagSquare D :=
        calc
          t.blkDiagCols r U * A_coarse * (t.blkDiagCols r V)ᵀ
            = (t.blkDiagCols r U * (t.blkDiagCols r U)ᵀ * (A - t.blkDiagSquare D)) *
                (t.blkDiagCols r V * (t.blkDiagCols r V)ᵀ) := by
              dsimp [A_coarse]; simp only [Matrix.mul_assoc]
          _ = A - t.blkDiagSquare D := by rw [hU, hV]
      rw [hprod, add_sub_cancel]
    have hAc_rank : IsOffDiagRankLe r (t.coarseTree r) A_coarse := fun ℓ h1 hℓ σ ↦ by
      refine ⟨rank_offDiagRowSubmatrix_coarse_le t A D U V hℓ σ
          (hA ℓ h1 (Nat.le_succ_of_le hℓ) σ).1, ?_⟩
      rw [rank_offDiagColSubmatrix_eq_rank_offDiagRowSubmatrix_transpose]
      have hAct : A_coarseᵀ =
          (t.blkDiagCols r V)ᵀ * (Aᵀ - t.blkDiagSquare fun i ↦ (D i)ᵀ) * t.blkDiagCols r U := by
        dsimp [A_coarse]
        simp [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.mul_assoc, blkDiagSquare_transpose]
      rw [hAct]
      exact rank_offDiagRowSubmatrix_coarse_le t Aᵀ (fun i ↦ (D i)ᵀ) V U hℓ σ
        (hA.transpose ℓ h1 (Nat.le_succ_of_le hℓ) σ).1
    obtain ⟨tdc⟩ := (isHSS_iff r (t.coarseTree r) A_coarse).mp
      (isHSS_of_isOffDiagRankLe r (t.coarseTree r) A_coarse hAc_rank)
    exact (isHSS_iff r t A).mpr ⟨TelescopicDecomp.split left right A D U V A_coarse tdc hRecon rfl⟩

/-- **Equivalence between telescopic HSS structure and off-diagonal Hankel block rank**:
a matrix `A` admits a rank-`r` telescopic HSS decomposition on `t` if and only if all off-diagonal
row and column blocks across levels `1 ≤ ℓ ≤ L` have rank at most `r`. -/
theorem isHSS_iff_isOffDiagRankLe (r : ℕ) {L d : ℕ} (t : ClusterTree L d)
    (A : Matrix (Fin d) (Fin d) ℝ) : IsHSS r t A ↔ IsOffDiagRankLe r t A := by
  refine ⟨fun hA ℓ h1 hℓ σ ↦ ?_, isHSS_of_isOffDiagRankLe r t A⟩
  obtain ⟨td⟩ := (isHSS_iff r t A).mp hA
  refine ⟨rank_offDiagRowSubmatrix_le_of_telescopicDecomp td h1 hℓ σ, ?_⟩
  rw [rank_offDiagColSubmatrix_eq_rank_offDiagRowSubmatrix_transpose]
  exact rank_offDiagRowSubmatrix_le_of_telescopicDecomp td.transpose h1 hℓ σ

/-! ### 3. Algebraic Closure Properties of `IsHSS` -/

/-- Monotonicity of `IsHSS` in the HSS rank parameter `r₁ ≤ r₂`. -/
theorem IsHSS.mono {r₁ r₂ L d : ℕ} {t : ClusterTree L d} {A : Matrix (Fin d) (Fin d) ℝ}
    (hr : r₁ ≤ r₂) (hA : IsHSS r₁ t A) : IsHSS r₂ t A := by
  rw [isHSS_iff_isOffDiagRankLe] at hA ⊢
  exact fun ℓ h1 hℓ σ ↦ ⟨(hA ℓ h1 hℓ σ).1.trans hr, (hA ℓ h1 hℓ σ).2.trans hr⟩

/-- Any leaf-block-diagonal matrix `t.blkDiagSquare D` is `IsHSS` of every rank `r`. -/
theorem blkDiagSquare_isHSS (r : ℕ) :
    ∀ {L d : ℕ} (t : ClusterTree L d)
      (D : ∀ i : Fin (2 ^ L), Matrix (Fin (t.leafSize i)) (Fin (t.leafSize i)) ℝ),
      IsHSS r t (t.blkDiagSquare D)
  | 0, _, .leaf _, _ => (isHSS_iff r _ _).mpr ⟨TelescopicDecomp.leaf _ _ rfl⟩
  | _ + 1, _, .split left right, D => by
    obtain ⟨tdc⟩ := (isHSS_iff r ((ClusterTree.split left right).coarseTree r) 0).mp
      (zero_isHSS r ((ClusterTree.split left right).coarseTree r))
    exact (isHSS_iff r _ _).mpr
      ⟨TelescopicDecomp.split left right _ D 0 0 0 tdc (by simp) (by simp)⟩

/-- The identity matrix `1` is `IsHSS` of every rank `r` on every cluster tree `t`. -/
theorem one_isHSS (r : ℕ) {L d : ℕ} (t : ClusterTree L d) : IsHSS r t 1 := by
  rw [← t.blkDiagSquare_one]; exact blkDiagSquare_isHSS r t fun _ ↦ 1

/-- Every `d × d` matrix with `d ≤ r` is `IsHSS` of rank `r` on every cluster tree `t`. -/
theorem isHSS_of_dim_le {r L d : ℕ} (t : ClusterTree L d) (A : Matrix (Fin d) (Fin d) ℝ)
    (hd : d ≤ r) : IsHSS r t A := by
  classical
  rw [isHSS_iff_isOffDiagRankLe]
  exact fun ℓ _ hℓ σ ↦
    ⟨(Matrix.rank_le_card_width _).trans ((Fintype.card_subtype_le _).trans (by simpa using hd)),
      (Matrix.rank_le_card_width _).trans ((Fintype.card_subtype_le _).trans (by simpa using hd))⟩

/-- Every `d × d` matrix is `IsHSS` of every rank `r` on a depth-`0` leaf cluster tree. -/
theorem isHSS_leaf (r d : ℕ) (A : Matrix (Fin d) (Fin d) ℝ) : IsHSS r (ClusterTree.leaf d) A :=
  (isHSS_iff r _ A).mpr ⟨TelescopicDecomp.leaf A A rfl⟩

/-- `IsHSS` is closed under scalar multiplication. -/
theorem IsHSS.smul {r L d : ℕ} {t : ClusterTree L d} {A : Matrix (Fin d) (Fin d) ℝ}
    (c : ℝ) (hA : IsHSS r t A) : IsHSS r t (c • A) := by
  by_cases hc : c = 0
  · subst hc; rw [zero_smul]; exact zero_isHSS r t
  · rw [isHSS_iff_isOffDiagRankLe] at hA ⊢
    intro ℓ h1 hℓ σ
    obtain ⟨hrow, hcol⟩ := hA ℓ h1 hℓ σ
    have hsmul_le : ∀ {α β : Type} [Fintype β] (M : Matrix α β ℝ), (c • M).rank ≤ M.rank := by
      intro α β _ M
      apply Submodule.finrank_mono
      rintro _ ⟨v, rfl⟩
      exact ⟨c • v, by ext i; simp [Matrix.mulVec, dotProduct]⟩
    exact ⟨(hsmul_le (offDiagRowSubmatrix t hℓ σ A)).trans hrow,
      (hsmul_le (offDiagColSubmatrix t hℓ σ A)).trans hcol⟩

/-- `IsHSS` rank is subadditive under matrix addition. -/
theorem IsHSS.add {r₁ r₂ L d : ℕ} {t : ClusterTree L d} {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : IsHSS r₁ t A) (hB : IsHSS r₂ t B) : IsHSS (r₁ + r₂) t (A + B) := by
  rw [isHSS_iff_isOffDiagRankLe] at hA hB ⊢
  intro ℓ h1 hℓ σ
  obtain ⟨hrowA, hcolA⟩ := hA ℓ h1 hℓ σ
  obtain ⟨hrowB, hcolB⟩ := hB ℓ h1 hℓ σ
  exact ⟨(Matrix.rank_add_le (offDiagRowSubmatrix t hℓ σ A) _).trans (Nat.add_le_add hrowA hrowB),
    (Matrix.rank_add_le (offDiagColSubmatrix t hℓ σ A) _).trans (Nat.add_le_add hcolA hcolB)⟩

/-- Rank-one outer products `Matrix.vecMulVec u v` satisfy `IsHSS r t` for every `1 ≤ r`. -/
theorem isHSS_vecMulVec {r L d : ℕ} (t : ClusterTree L d) (u v : Fin d → ℝ) (hr : 1 ≤ r) :
    IsHSS r t (Matrix.vecMulVec u v) := by
  rw [isHSS_iff_isOffDiagRankLe]
  intro ℓ _ hℓ σ
  have houter : ∀ {α β : Type} [Fintype β] (x : α → ℝ) (y : β → ℝ),
      (Matrix.vecMulVec x y).rank ≤ 1 := fun x y ↦
    (Matrix.rank_le_iff_exists_eq_mul _ 1).mpr
      ⟨Matrix.of fun i _ ↦ x i, Matrix.of fun _ j ↦ y j, by
        ext i j; simp [Matrix.vecMulVec_apply, Matrix.mul_apply]⟩
  have hrow : offDiagRowSubmatrix t hℓ σ (Matrix.vecMulVec u v) =
      Matrix.vecMulVec (fun p : {p // p ∈ t.nodeIndices hℓ σ} ↦ u p.1)
        (fun q : {q // q ∉ t.nodeIndices hℓ σ} ↦ v q.1) := by ext p q; rfl
  have hcol : offDiagColSubmatrix t hℓ σ (Matrix.vecMulVec u v) =
      Matrix.vecMulVec (fun p : {p // p ∉ t.nodeIndices hℓ σ} ↦ u p.1)
        (fun q : {q // q ∈ t.nodeIndices hℓ σ} ↦ v q.1) := by ext p q; rfl
  rw [hrow, hcol]; exact ⟨(houter _ _).trans hr, (houter _ _).trans hr⟩

private theorem rank_offDiagRowSubmatrix_mul_le {r₁ r₂ L d : ℕ} {t : ClusterTree L d}
    {A B : Matrix (Fin d) (Fin d) ℝ} (hA : IsOffDiagRankLe r₁ t A)
    (hB : IsOffDiagRankLe r₂ t B) {ℓ : ℕ} (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ L) (σ : Fin (2 ^ ℓ)) :
    (offDiagRowSubmatrix t hℓ σ (A * B)).rank ≤ r₁ + r₂ := by
  let S := t.nodeIndices hℓ σ
  let A_in : Matrix {p // p ∈ S} {k // k ∈ S} ℝ := A.submatrix Subtype.val Subtype.val
  let B_out : Matrix {k // k ∉ S} {q // q ∉ S} ℝ := B.submatrix Subtype.val Subtype.val
  have hsplit : offDiagRowSubmatrix t hℓ σ (A * B) =
      offDiagRowSubmatrix t hℓ σ A * B_out + A_in * offDiagRowSubmatrix t hℓ σ B := by
    ext p q
    simp only [offDiagRowSubmatrix_apply, Matrix.add_apply, Matrix.mul_apply, A_in, B_out,
      Matrix.submatrix_apply, S]
    rw [add_comm]
    classical
    convert (Fintype.sum_subtype_add_sum_subtype (· ∈ t.nodeIndices hℓ σ)
      fun j ↦ A p.1 j * B j q.1).symm
  rw [hsplit]
  exact (Matrix.rank_add_le _ _).trans (Nat.add_le_add
    ((Matrix.rank_mul_le_left _ B_out).trans (hA ℓ h1 hℓ σ).1)
    ((Matrix.rank_mul_le_right A_in _).trans (hB ℓ h1 hℓ σ).1))

/-- `IsHSS` rank is subadditive under matrix multiplication. -/
theorem IsHSS.mul {r₁ r₂ L d : ℕ} {t : ClusterTree L d} {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : IsHSS r₁ t A) (hB : IsHSS r₂ t B) : IsHSS (r₁ + r₂) t (A * B) := by
  rw [isHSS_iff_isOffDiagRankLe] at hA hB ⊢
  intro ℓ h1 hℓ σ
  refine ⟨rank_offDiagRowSubmatrix_mul_le hA hB h1 hℓ σ, ?_⟩
  rw [rank_offDiagColSubmatrix_eq_rank_offDiagRowSubmatrix_transpose, Matrix.transpose_mul,
    Nat.add_comm]
  exact rank_offDiagRowSubmatrix_mul_le hB.transpose hA.transpose h1 hℓ σ

/-- Reverse product `W_{ℓ - 1} * ... * W_0` of `ℓ` HSS layer matrices with ranks `r i` is `IsHSS`
with rank `∑ i, r i`. -/
theorem isHSS_listProd {L d : ℕ} (t : ClusterTree L d) :
    ∀ {ℓ : ℕ} (r : Fin ℓ → ℕ) (W : Fin ℓ → Matrix (Fin d) (Fin d) ℝ),
      (∀ i : Fin ℓ, IsHSS (r i) t (W i)) → IsHSS (∑ i : Fin ℓ, r i) t ((List.ofFn W).reverse.prod)
  | 0, _, _, _ => by simpa using one_isHSS 0 t
  | ℓ + 1, r, W, hW => by
    rw [List.ofFn_succ, List.reverse_cons, List.prod_append, List.prod_singleton,
      Fin.sum_univ_succ, add_comm]
    exact (isHSS_listProd t (Fin.tail r) (Fin.tail W) fun j ↦ hW j.succ).mul (hW 0)

/-- Exact rank preservation of `IsHSS` under matrix inversion (`A⁻¹` is rank-`r` HSS iff `A` is). -/
theorem isHSS_inv_iff (r : ℕ) {L d : ℕ} (t : ClusterTree L d) {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : IsUnit A) : IsHSS r t A⁻¹ ↔ IsHSS r t A := by
  have hAt : IsUnit Aᵀ := by
    rwa [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det]
  have hrow_eq : ∀ {B : Matrix (Fin d) (Fin d) ℝ} (hB : IsUnit B) {ℓ : ℕ} (hℓ : ℓ ≤ L)
      (σ : Fin (2 ^ ℓ)),
      (offDiagRowSubmatrix t hℓ σ B⁻¹).rank = (offDiagRowSubmatrix t hℓ σ B).rank := by
    intro B hB ℓ hℓ σ; classical
    rw [offDiagRowSubmatrix_def, offDiagRowSubmatrix_def]
    convert Matrix.rank_submatrix_inv_compl_symm hB (· ∈ t.nodeIndices hℓ σ)
  have hcol_eq : ∀ {ℓ : ℕ} (hℓ : ℓ ≤ L) (σ : Fin (2 ^ ℓ)),
      (offDiagColSubmatrix t hℓ σ A⁻¹).rank = (offDiagColSubmatrix t hℓ σ A).rank := fun hℓ σ ↦ by
    rw [rank_offDiagColSubmatrix_eq_rank_offDiagRowSubmatrix_transpose,
      rank_offDiagColSubmatrix_eq_rank_offDiagRowSubmatrix_transpose, Matrix.transpose_nonsing_inv]
    exact hrow_eq hAt hℓ σ
  rw [isHSS_iff_isOffDiagRankLe, isHSS_iff_isOffDiagRankLe]
  constructor <;> intro h ℓ h1 hℓ σ <;> obtain ⟨hr, hc⟩ := h ℓ h1 hℓ σ
  · rw [hrow_eq hA hℓ σ] at hr; rw [hcol_eq hℓ σ] at hc; exact ⟨hr, hc⟩
  · exact ⟨by rwa [hrow_eq hA hℓ σ], by rwa [hcol_eq hℓ σ]⟩

/-- Invertible rank-`r` HSS matrices have rank-`r` HSS inverses. -/
theorem IsHSS.inv {r L d : ℕ} {t : ClusterTree L d} {A : Matrix (Fin d) (Fin d) ℝ}
    (hUnit : IsUnit A) (hA : IsHSS r t A) : IsHSS r t A⁻¹ :=
  (isHSS_inv_iff r t hUnit).mpr hA

end Papers.arxiv_2602_18248
