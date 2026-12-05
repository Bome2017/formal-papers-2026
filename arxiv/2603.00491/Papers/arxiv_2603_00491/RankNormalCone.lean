module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xianchao Xiu, Shenghao Sun, Xinrong Li,
   Jiyuan Tao, "Heaviside Low-Rank Support Matrix Machine", arXiv:2603.00491 (v1),
   https://arxiv.org/abs/2603.00491. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.NormalConeCalculus
public import Papers.arxiv_2603_00491.Defs

import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
import TauCeti.LinearAlgebra.Matrix.Rank.Closed

/-!
# Regular Normal Cone to the Rank Constraint Set (`arXiv:2603.00491v1`)

This module formalizes Lemma 2 (`\label{def3}`, Normal cone of $\mathcal{R}$) from Section 2
(`manuscript.tex`, lines 346–365) of Xianchao Xiu, Shenghao Sun,
Xinrong Li, and Jiyuan Tao, *Heaviside Low-Rank Support Matrix Machine* (`arXiv:2603.00491v1`),
together with the quadratic Frobenius inner-product bound for vectors in the regular normal cone.

## Main declarations

- `Papers.«arxiv-2603.00491».rankRegularNormalCone_of_rank_eq`,
  `Papers.«arxiv-2603.00491».rankRegularNormalCone_of_rank_lt`,
  `Papers.«arxiv-2603.00491».rankRegularNormalCone_of_lt_rank`.
- `Papers.«arxiv-2603.00491».mem_rankRegularNormalCone_iff_forall_mul_eq_zero`,
  `Papers.«arxiv-2603.00491».mem_rankRegularNormalCone_iff_lowRankTangentProj_eq_zero`.
- `Papers.«arxiv-2603.00491».frobenius_inner_eq_zero_of_mem_rankConstraintSet_zero`,
  `Papers.«arxiv-2603.00491».abs_frobenius_inner_le_of_mem_rankRegularNormalCone`.
- `Papers.«arxiv-2603.00491».innerFrechetNormalCone_rankConstraintSet_eq`.

## Source correspondence

- `\label{def3}` (`manuscript.tex`, lines 346–365): Explicit SVD
  representation of the regular normal cone $\mathrm{N}_{\mathcal{R}}(\mathbf{W})$ at any
  feasible matrix $\mathbf{W} \in \mathcal{R} = \{\mathbf{W} \in \mathbb{R}^{p \times q} \mid
  \mathrm{rank}(\mathbf{W}) \le r\}$, and the resulting quadratic normal-cone inequality on
  $\mathcal{R}$.
-/

@[expose] public section

namespace Papers.arxiv_2603_00491

open Filter Set
open scoped InnerProductSpace Matrix Topology

/-! ### Regular Normal Cone to the Rank Constraint Set $\mathcal{R}$ -/

section RankNormalCone

private def truncDiag (n r : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i : Fin n ↦ if (i : ℕ) < r then 1 else 0
private lemma truncDiag_transpose (n r : ℕ) : (truncDiag n r)ᵀ = truncDiag n r :=
  Matrix.diagonal_transpose _
private lemma rank_truncDiag_le (n r : ℕ) : (truncDiag n r).rank ≤ r := by
  let L : Matrix (Fin n) (Fin (min n r)) ℝ := Matrix.of fun i k ↦ if i.1 = k.1 then 1 else 0
  let R : Matrix (Fin (min n r)) (Fin n) ℝ := Matrix.of fun k j ↦ if k.1 = j.1 then 1 else 0
  have hLR : truncDiag n r = L * R := by
    ext i j; rw [truncDiag, Matrix.diagonal_apply, Matrix.mul_apply]
    by_cases hij : i = j
    · subst hij; by_cases hir : (i : ℕ) < r
      · rw [Fintype.sum_eq_single (⟨i.1, Nat.lt_min.mpr ⟨i.2, hir⟩⟩ : Fin (min n r))]
        · simp [L, R, hir]
        · intro k hk; have hne : i.1 ≠ k.1 := fun h ↦ hk (Fin.ext h.symm); simp [L, hne]
      · simp only [hir, ↓reduceIte]
        refine (Finset.sum_eq_zero fun k _ ↦ ?_).symm
        have hne : i.1 ≠ k.1 := fun h ↦ hir (h ▸ (Nat.lt_min.mp k.2).2); simp [L, hne]
    · rw [ite_eq_right hij]; refine (Finset.sum_eq_zero fun k _ ↦ ?_).symm
      by_cases hik : i.1 = k.1
      · have hkj : k.1 ≠ j.1 := fun h ↦ hij (Fin.ext (hik.trans h)); simp [R, hkj]
      · simp [L, hik]
  rw [hLR]
  exact ((Matrix.rank_mul_le_left L R).trans
    ((Matrix.rank_le_card_width (A := L)).trans_eq (Fintype.card_fin _))).trans (min_le_right n r)
private lemma fullSVD_s_pos_iff_lt_rank {p q : ℕ} {D : Matrix.FullSVD p q}
    {W : Matrix (Fin p) (Fin q) ℝ} (hD : D.IsFullSVD W) (k : Fin (min p q)) :
    0 < D.s k ↔ (k : ℕ) < W.rank :=
  hD.toOrderedThinSVD.singularValues_pos_iff_lt_rank k
private lemma fullSVD_s_eq_zero_iff_rank_le {p q : ℕ} {D : Matrix.FullSVD p q}
    {W : Matrix (Fin p) (Fin q) ℝ} (hD : D.IsFullSVD W) (k : Fin (min p q)) :
    D.s k = 0 ↔ W.rank ≤ (k : ℕ) := by
  have hnonneg : 0 ≤ D.s k := ((Matrix.FullSVD.isFullSVD_def D W).mp hD).2.2.1 k
  rw [← not_lt, ← fullSVD_s_pos_iff_lt_rank hD k]
  exact ⟨fun h0 ↦ by rw [h0]; exact lt_irrefl 0, fun hnot ↦ le_antisymm (not_lt.mp hnot) hnonneg⟩
private lemma truncDiag_mul_sigmaMatrix_of_rank_le {p q r : ℕ} {D : Matrix.FullSVD p q}
    {W : Matrix (Fin p) (Fin q) ℝ} (hD : D.IsFullSVD W) (hW : W.rank ≤ r) :
    truncDiag p r * D.sigmaMatrix = D.sigmaMatrix := by
  ext i j; rw [truncDiag, Matrix.diagonal_mul, Matrix.FullSVD.sigmaMatrix_apply]
  by_cases hij : i.1 = j.1
  · rw [dite_eq_left hij]; by_cases hr : (i : ℕ) < r
    · rw [ite_eq_left hr, one_mul]
    · rw [ite_eq_right hr, zero_mul,
        (fullSVD_s_eq_zero_iff_rank_le hD _).mpr (hW.trans (not_lt.mp hr))]
  · rw [dite_eq_right hij, mul_zero]
private lemma sigmaMatrix_mul_truncDiag_of_rank_le {p q r : ℕ} {D : Matrix.FullSVD p q}
    {W : Matrix (Fin p) (Fin q) ℝ} (hD : D.IsFullSVD W) (hW : W.rank ≤ r) :
    D.sigmaMatrix * truncDiag q r = D.sigmaMatrix := by
  ext i j; rw [truncDiag, Matrix.mul_diagonal, Matrix.FullSVD.sigmaMatrix_apply]
  by_cases hij : i.1 = j.1
  · rw [dite_eq_left hij]; by_cases hr : (j : ℕ) < r
    · rw [ite_eq_left hr, mul_one]
    · rw [ite_eq_right hr, mul_zero,
        (fullSVD_s_eq_zero_iff_rank_le hD _).mpr (hW.trans (by dsimp; omega))]
  · rw [dite_eq_right hij, zero_mul]

private lemma mul_colProj_eq_zero_of_mul_eq_zero {p q : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    {W : Matrix (Fin p) (Fin q) ℝ} (h : A * W = 0) : A * Matrix.colProj W = 0 := by
  apply Matrix.toEuclideanLin.injective; refine LinearMap.ext fun x ↦ ?_
  have hmem : (Matrix.colProj W).toEuclideanLin x ∈ LinearMap.range W.toEuclideanLin := by
    rw [Matrix.toEuclideanLin_colProj]; exact Submodule.starProjection_apply_mem _ x
  rcases hmem with ⟨y, hy⟩
  have hcomp : ∀ {k} (B : Matrix (Fin p) (Fin k) ℝ) (v),
      (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := fun B v ↦ by
    rw [Matrix.toEuclideanLin, Matrix.toLpLin_mul, LinearMap.comp_apply]
  rw [hcomp, ← hy, ← hcomp, h, map_zero, LinearMap.zero_apply, map_zero, LinearMap.zero_apply]

private lemma colProj_eq_of_isFullSVD_of_rank_eq {p q r : ℕ} {D : Matrix.FullSVD p q}
    {W : Matrix (Fin p) (Fin q) ℝ} (hD : D.IsFullSVD W) (hW : W.rank = r) :
    Matrix.colProj W = D.U * truncDiag p r * D.Uᵀ := by
  rcases (Matrix.FullSVD.isFullSVD_def D W).mp hD with ⟨hU, hV, -, -, hWeval⟩
  have hUtU : D.Uᵀ * D.U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin p) ℝ).mp hU
  have hVtV : D.Vᵀ * D.V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin q) ℝ).mp hV
  have hr_le : r ≤ min p q := hW ▸ le_min
    (by simpa only [Fintype.card_fin] using W.rank_le_card_height)
    (by simpa only [Fintype.card_fin] using W.rank_le_card_width)
  let PU : Matrix (Fin p) (Fin p) ℝ := D.U * truncDiag p r * D.Uᵀ
  have hPU_symm : PUᵀ = PU := by
    dsimp [PU]; rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      truncDiag_transpose, Matrix.mul_assoc]
  have hPU_W : PU * W = W := by
    dsimp [PU]; rw [hWeval, Matrix.FullSVD.eval_def]
    calc (D.U * truncDiag p r * D.Uᵀ) * (D.U * D.sigmaMatrix * D.Vᵀ)
        = D.U * (truncDiag p r * (D.Uᵀ * D.U) * D.sigmaMatrix) * D.Vᵀ := by
            simp only [Matrix.mul_assoc]
      _ = D.U * D.sigmaMatrix * D.Vᵀ := by
            rw [hUtU, Matrix.mul_one, truncDiag_mul_sigmaMatrix_of_rank_le hD hW.le]
  have h1 : PU * Matrix.colProj W = Matrix.colProj W := by
    have hzero := mul_colProj_eq_zero_of_mul_eq_zero (A := 1 - PU)
      (by rw [Matrix.sub_mul, Matrix.one_mul, hPU_W, sub_self])
    rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at hzero; exact hzero.symm
  let Spinv : Matrix (Fin q) (Fin p) ℝ := Matrix.of fun j i ↦
    if h : i.1 = j.1 ∧ (i : ℕ) < r then (D.s ⟨i.1, lt_of_lt_of_le h.2 hr_le⟩)⁻¹ else 0
  have hS_mul : D.sigmaMatrix * Spinv = truncDiag p r := by
    ext i i'; rw [Matrix.mul_apply, truncDiag, Matrix.diagonal_apply]
    by_cases hi : (i : ℕ) < r
    · rw [Finset.sum_eq_single ⟨i.1, lt_of_lt_of_le hi (hr_le.trans (min_le_right p q))⟩]
      · simp only [Matrix.FullSVD.sigmaMatrix_apply, ↓reduceDIte, Spinv, Matrix.of_apply]
        by_cases hii' : i = i'
        · subst hii'
          have hpos := (fullSVD_s_pos_iff_lt_rank hD ⟨i.1, lt_of_lt_of_le hi hr_le⟩).mpr
            (by simpa [hW])
          rw [dite_eq_left ⟨rfl, hi⟩, ite_eq_left rfl, ite_eq_left hi, mul_inv_cancel₀ hpos.ne']
        · rw [dite_eq_right (fun h ↦ hii' (Fin.ext h.1.symm)), ite_eq_right hii', mul_zero]
      · intro j _ hj; have hne : i.1 ≠ j.1 := fun h ↦ hj (Fin.ext h.symm)
        simp [Matrix.FullSVD.sigmaMatrix_apply, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_zero]
      · by_cases hii' : i = i'
        · subst hii'; rw [ite_eq_left rfl, ite_eq_right hi]
        · rw [ite_eq_right hii']
      · intro j _; by_cases hij : i.1 = j.1
        · simp only [Matrix.FullSVD.sigmaMatrix_apply, Spinv, Matrix.of_apply]
          by_cases hi'j : i'.1 = j.1 ∧ (i' : ℕ) < r
          · exact absurd ((hij.trans hi'j.1.symm) ▸ hi'j.2) hi
          · rw [dite_eq_right hi'j, mul_zero]
        · simp [Matrix.FullSVD.sigmaMatrix_apply, hij]
  have hW_factor : W * (D.V * Spinv * D.Uᵀ) = PU := by
    rw [hWeval, Matrix.FullSVD.eval_def]
    calc (D.U * D.sigmaMatrix * D.Vᵀ) * (D.V * Spinv * D.Uᵀ)
        = D.U * (D.sigmaMatrix * (D.Vᵀ * D.V) * Spinv) * D.Uᵀ := by simp only [Matrix.mul_assoc]
      _ = PU := by rw [hVtV, Matrix.mul_one, hS_mul]
  have hcol_PU : Matrix.colProj W * PU = PU := by
    rw [← hW_factor, ← Matrix.mul_assoc, Matrix.colProj_mul_self_matrix]
  have h2 : PU * Matrix.colProj W = PU := by
    have htr := congrArg Matrix.transpose hcol_PU
    have hcol_symm : (Matrix.colProj W)ᵀ = Matrix.colProj W := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.conjTranspose_colProj W
    rwa [Matrix.transpose_mul, hPU_symm, hcol_symm] at htr
  exact h1.symm.trans h2

private lemma rowProj_eq_of_isFullSVD_of_rank_eq {p q r : ℕ} {D : Matrix.FullSVD p q}
    {W : Matrix (Fin p) (Fin q) ℝ} (hD : D.IsFullSVD W) (hW : W.rank = r) :
    Matrix.rowProj W = D.V * truncDiag q r * D.Vᵀ := by
  rw [Matrix.rowProj_def, Matrix.conjTranspose_eq_transpose_of_trivial,
    colProj_eq_of_isFullSVD_of_rank_eq hD.transpose (by rw [Matrix.rank_transpose, hW]),
    Matrix.FullSVD.transpose_U]

/-- When $\mathrm{rank}(\mathbf{W}) = r$, `rankRegularNormalCone r D W` consists of all matrices
of the form `svdNormalConeBlock D r M`. -/
theorem rankRegularNormalCone_of_rank_eq {p q : ℕ} {r : ℕ} (D : Matrix.FullSVD p q)
    {W : Matrix (Fin p) (Fin q) ℝ} (hW : W.rank = r) :
    rankRegularNormalCone r D W =
      {G | ∃ M : Matrix {i : Fin p // r ≤ (i : ℕ)} {j : Fin q // r ≤ (j : ℕ)} ℝ,
        G = svdNormalConeBlock D r M} := by
  rw [rankRegularNormalCone_def, ite_eq_left hW]

/-- When $\mathrm{rank}(\mathbf{W}) < r$, `rankRegularNormalCone r D W = {0}`. -/
theorem rankRegularNormalCone_of_rank_lt {p q : ℕ} {r : ℕ} (D : Matrix.FullSVD p q)
    {W : Matrix (Fin p) (Fin q) ℝ} (hW : W.rank < r) :
    rankRegularNormalCone r D W = {0} := by
  rw [rankRegularNormalCone_def, ite_eq_right hW.ne, ite_eq_left hW]

/-- Outside the feasible set ($\mathrm{rank}(\mathbf{W}) > r$),
`rankRegularNormalCone r D W = ∅`. -/
theorem rankRegularNormalCone_of_lt_rank {p q : ℕ} {r : ℕ} (D : Matrix.FullSVD p q)
    {W : Matrix (Fin p) (Fin q) ℝ} (hW : r < W.rank) :
    rankRegularNormalCone r D W = ∅ := by
  rw [rankRegularNormalCone_def, ite_eq_right hW.ne', ite_eq_right (not_lt.mpr hW.le)]

private lemma transpose_mul_svdNormalConeBlock_mul {p q : ℕ} {D : Matrix.FullSVD p q}
    (hU : D.U ∈ Matrix.orthogonalGroup (Fin p) ℝ)
    (hV : D.V ∈ Matrix.orthogonalGroup (Fin q) ℝ) (s : ℕ)
    (M : Matrix {i : Fin p // s ≤ (i : ℕ)} {j : Fin q // s ≤ (j : ℕ)} ℝ)
    (i : Fin p) (j : Fin q) :
    (D.Uᵀ * svdNormalConeBlock D s M * D.V) i j =
      if h : s ≤ (i : ℕ) ∧ s ≤ (j : ℕ) then M ⟨i, h.1⟩ ⟨j, h.2⟩ else 0 := by
  have hUtU : D.Uᵀ * D.U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin p) ℝ).mp hU
  have hVtV : D.Vᵀ * D.V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin q) ℝ).mp hV
  have hleft : ∀ (a : Fin p) (b : {i : Fin p // s ≤ (i : ℕ)}),
      (D.Uᵀ * D.U.submatrix id Subtype.val) a b = if a = b.1 then 1 else 0 := fun a b ↦ by
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
      Matrix.one_apply] using congrFun (congrFun hUtU a) b.1
  have hright : ∀ (a : {j : Fin q // s ≤ (j : ℕ)}) (b : Fin q),
      ((D.V.submatrix id Subtype.val)ᵀ * D.V) a b = if a.1 = b then 1 else 0 := fun a b ↦ by
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
      Matrix.one_apply] using congrFun (congrFun hVtV a.1) b
  have hassoc : D.Uᵀ * svdNormalConeBlock D s M * D.V =
      ((D.Uᵀ * D.U.submatrix id Subtype.val) * M) * ((D.V.submatrix id Subtype.val)ᵀ * D.V) := by
    rw [svdNormalConeBlock_def]; simp only [Matrix.mul_assoc]
  rw [hassoc, Matrix.mul_apply]; by_cases hj : s ≤ (j : ℕ)
  · rw [Fintype.sum_eq_single ⟨j, hj⟩ (fun b hb ↦ by
      rw [hright b j, ite_eq_right (fun h ↦ hb (Subtype.ext h)), mul_zero])]
    rw [hright ⟨j, hj⟩ j, ite_eq_left rfl, mul_one, Matrix.mul_apply]; by_cases hi : s ≤ (i : ℕ)
    · rw [Fintype.sum_eq_single ⟨i, hi⟩ (fun a ha ↦ by
        rw [hleft i a, ite_eq_right (fun h ↦ ha (Subtype.ext h.symm)), zero_mul])]
      rw [hleft i ⟨i, hi⟩, ite_eq_left rfl, one_mul, dite_eq_left ⟨hi, hj⟩]
    · rw [Finset.sum_eq_zero (fun a _ ↦ by
        have hne : i ≠ a.1 := fun h ↦ by have := a.2; have := congrArg Fin.val h; omega
        rw [hleft i a, ite_eq_right hne, zero_mul]), dite_eq_right (fun h ↦ hi h.1)]
  · rw [Finset.sum_eq_zero (fun b _ ↦ by
      have hne : b.1 ≠ j := fun h ↦ by have := b.2; have := congrArg Fin.val h; omega
      rw [hright b j, ite_eq_right hne, mul_zero]), dite_eq_right (fun h ↦ hj h.2)]

/-- Characterization of `rankRegularNormalCone r D W` at a boundary point
$\mathrm{rank}(\mathbf{W}) = r$ via vanishing of the leading $r$ rows and leading $r$ columns of
$\mathbf{U}^\top \mathbf{G} \mathbf{V}$. -/
theorem mem_rankRegularNormalCone_iff_forall_mul_eq_zero {p q r : ℕ} {D : Matrix.FullSVD p q}
    {W G : Matrix (Fin p) (Fin q) ℝ} (hD : D.IsFullSVD W) (hW : W.rank = r) :
    G ∈ rankRegularNormalCone r D W ↔
      ∀ (i : Fin p) (j : Fin q), ((i : ℕ) < r ∨ (j : ℕ) < r) → (D.Uᵀ * G * D.V) i j = 0 := by
  rcases (Matrix.FullSVD.isFullSVD_def D W).mp hD with ⟨hU, hV, -, -, -⟩
  have hUUt : D.U * D.Uᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin p) ℝ).mp hU
  have hVVt : D.V * D.Vᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin q) ℝ).mp hV
  rw [rankRegularNormalCone_of_rank_eq D hW, mem_ofPred_eq]; constructor
  · rintro ⟨M, rfl⟩ i j hij; rw [transpose_mul_svdNormalConeBlock_mul hU hV r M i j]
    exact dite_eq_right (by rcases hij with hi | hj <;> intro h <;> omega)
  · intro hzero
    let M : Matrix {i : Fin p // r ≤ (i : ℕ)} {j : Fin q // r ≤ (j : ℕ)} ℝ :=
      Matrix.of fun i j ↦ (D.Uᵀ * G * D.V) i.1 j.1
    refine ⟨M, ?_⟩
    have hconj : D.Uᵀ * G * D.V = D.Uᵀ * svdNormalConeBlock D r M * D.V := by
      ext i j; rw [transpose_mul_svdNormalConeBlock_mul hU hV r M i j]
      by_cases h : r ≤ (i : ℕ) ∧ r ≤ (j : ℕ)
      · rw [dite_eq_left h]; rfl
      · rw [dite_eq_right h]; apply hzero i j; by_contra hnot; push Not at hnot; exact h hnot
    calc G = (D.U * D.Uᵀ) * G * (D.V * D.Vᵀ) := by rw [hUUt, hVVt, Matrix.one_mul, Matrix.mul_one]
      _ = D.U * (D.Uᵀ * G * D.V) * D.Vᵀ := by simp only [Matrix.mul_assoc]
      _ = D.U * (D.Uᵀ * svdNormalConeBlock D r M * D.V) * D.Vᵀ := by rw [hconj]
      _ = (D.U * D.Uᵀ) * svdNormalConeBlock D r M * (D.V * D.Vᵀ) := by simp only [Matrix.mul_assoc]
      _ = svdNormalConeBlock D r M := by rw [hUUt, hVVt, Matrix.one_mul, Matrix.mul_one]

/-- When $\mathrm{rank}(\mathbf{W}) = r$ and `D.IsFullSVD W`, a matrix $\mathbf{G}$ belongs to
`rankRegularNormalCone r D W` if and only if its tangent space projection
`Matrix.lowRankTangentProj W G` vanishes. -/
theorem mem_rankRegularNormalCone_iff_lowRankTangentProj_eq_zero {p q r : ℕ}
    {D : Matrix.FullSVD p q} {W G : Matrix (Fin p) (Fin q) ℝ}
    (hD : D.IsFullSVD W) (hW : W.rank = r) :
    G ∈ rankRegularNormalCone r D W ↔ Matrix.lowRankTangentProj W G = 0 := by
  rcases (Matrix.FullSVD.isFullSVD_def D W).mp hD with ⟨hU, hV, -, -, -⟩
  have hUtU : D.Uᵀ * D.U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin p) ℝ).mp hU
  have hUUt : D.U * D.Uᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin p) ℝ).mp hU
  have hVtV : D.Vᵀ * D.V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin q) ℝ).mp hV
  have hVVt : D.V * D.Vᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin q) ℝ).mp hV
  rw [mem_rankRegularNormalCone_iff_forall_mul_eq_zero hD hW]
  have hcompl : D.Uᵀ * (G - Matrix.lowRankTangentProj W G) * D.V =
      (1 - truncDiag p r) * (D.Uᵀ * G * D.V) * (1 - truncDiag q r) := by
    rw [Matrix.sub_lowRankTangentProj_eq, colProj_eq_of_isFullSVD_of_rank_eq hD hW,
      rowProj_eq_of_isFullSVD_of_rank_eq hD hW]
    have hL : D.Uᵀ * (1 - D.U * truncDiag p r * D.Uᵀ) = (1 - truncDiag p r) * D.Uᵀ := by
      simp only [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, ← Matrix.mul_assoc,
        hUtU]
    have hR : (1 - D.V * truncDiag q r * D.Vᵀ) * D.V = D.V * (1 - truncDiag q r) := by
      simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc,
        hVtV]
    calc D.Uᵀ * ((1 - D.U * truncDiag p r * D.Uᵀ) * G * (1 - D.V * truncDiag q r * D.Vᵀ)) * D.V
        = (D.Uᵀ * (1 - D.U * truncDiag p r * D.Uᵀ)) * G *
            ((1 - D.V * truncDiag q r * D.Vᵀ) * D.V) := by simp only [Matrix.mul_assoc]
      _ = (1 - truncDiag p r) * (D.Uᵀ * G * D.V) * (1 - truncDiag q r) := by
          rw [hL, hR]; simp only [Matrix.mul_assoc]
  have hentry (i : Fin p) (j : Fin q) :
      (((1 - truncDiag p r) * (D.Uᵀ * G * D.V) * (1 - truncDiag q r) :
        Matrix (Fin p) (Fin q) ℝ) i j) =
      (if (i : ℕ) < r then 0 else 1) * (D.Uᵀ * G * D.V) i j *
        (if (j : ℕ) < r then 0 else 1) := by
    have hdiag (n : ℕ) : (1 - truncDiag n r) =
        Matrix.diagonal fun a : Fin n ↦ if (a : ℕ) < r then 0 else 1 := by
      ext a b; rw [Matrix.sub_apply, Matrix.one_apply, truncDiag, Matrix.diagonal_apply,
        Matrix.diagonal_apply]; by_cases hab : a = b
      · subst hab; split_ifs <;> ring
      · simp [hab]
    rw [hdiag p, hdiag q, Matrix.mul_diagonal, Matrix.diagonal_mul]
  constructor
  · intro hzero
    have hdiff : D.Uᵀ * (G - Matrix.lowRankTangentProj W G) * D.V = D.Uᵀ * G * D.V := by
      rw [hcompl]; ext i j; rw [hentry]; by_cases hi : (i : ℕ) < r
      · rw [ite_eq_left hi, hzero i j (Or.inl hi), zero_mul, zero_mul]
      · by_cases hj : (j : ℕ) < r
        · rw [ite_eq_left hj, hzero i j (Or.inr hj), mul_zero]
        · rw [ite_eq_right hi, ite_eq_right hj, one_mul, mul_one]
    have hGeq : G - Matrix.lowRankTangentProj W G = G := by
      calc G - Matrix.lowRankTangentProj W G
          = (D.U * D.Uᵀ) * (G - Matrix.lowRankTangentProj W G) * (D.V * D.Vᵀ) := by
              rw [hUUt, hVVt, Matrix.one_mul, Matrix.mul_one]
        _ = D.U * (D.Uᵀ * (G - Matrix.lowRankTangentProj W G) * D.V) * D.Vᵀ := by
              simp only [Matrix.mul_assoc]
        _ = (D.U * D.Uᵀ) * G * (D.V * D.Vᵀ) := by rw [hdiff]; simp only [Matrix.mul_assoc]
        _ = G := by rw [hUUt, hVVt, Matrix.one_mul, Matrix.mul_one]
    exact sub_eq_self.mp hGeq
  · intro hproj i j hij
    have hdiff : (1 - truncDiag p r) * (D.Uᵀ * G * D.V) * (1 - truncDiag q r) =
        D.Uᵀ * G * D.V := by rw [← hcompl, hproj, sub_zero]
    rw [← hdiff, hentry]; rcases hij with hi | hj
    · rw [ite_eq_left hi, zero_mul, zero_mul]
    · rw [ite_eq_left hj, mul_zero]

private lemma eq_zero_of_mem_rankConstraintSet_zero {p q : ℕ}
    {X : Matrix (Fin p) (Fin q) ℝ} (hX : X ∈ rankConstraintSet p q 0) : X = 0 :=
  Matrix.matrixFrobNorm_eq_zero_iff.mp <| le_antisymm
    (by simpa [Nat.eq_zero_of_le_zero (mem_rankConstraintSet_iff.mp hX)] using
      Matrix.matrixFrobNorm_le_sqrt_rank_mul_l2_opNorm X)
    (Matrix.matrixFrobNorm_nonneg X)

/-- When $r = 0$, every matrix in `rankConstraintSet p q 0` vanishes, so the Frobenius inner
product $\langle \mathbf{G}, \mathbf{Y} - \mathbf{W} \rangle$ is identically zero for
$\mathbf{W}, \mathbf{Y} \in \mathcal{R}$. -/
theorem frobenius_inner_eq_zero_of_mem_rankConstraintSet_zero {p q : ℕ}
    {W G Y : Matrix (Fin p) (Fin q) ℝ} (hW : W ∈ rankConstraintSet p q 0)
    (hY : Y ∈ rankConstraintSet p q 0) :
    (open scoped Matrix.Norms.Frobenius in ⟪G, Y - W⟫_ℝ) = 0 := by
  open scoped Matrix.Norms.Frobenius in
  rw [eq_zero_of_mem_rankConstraintSet_zero hW, eq_zero_of_mem_rankConstraintSet_zero hY,
    sub_self, inner_zero_right]

/-- Quadratic Frobenius inner-product bound for regular normal vectors on $\mathcal{R}$: when
$\mathrm{rank}(\mathbf{W}) = r \ge 1$, `D.IsFullSVD W`, $\mathbf{G} \in
\mathrm{N}_{\mathcal{R}}(\mathbf{W})$, $\mathbf{Y} \in \mathcal{R}$, and
$\|\mathbf{Y} - \mathbf{W}\|_F < \sigma_r(\mathbf{W}) / 2$, we have
$|\langle \mathbf{G}, \mathbf{Y} - \mathbf{W} \rangle| \le
\frac{2 \|\mathbf{G}\|_F}{\sigma_r(\mathbf{W})} \|\mathbf{Y} - \mathbf{W}\|_F^2$. -/
theorem abs_frobenius_inner_le_of_mem_rankRegularNormalCone {p q r : ℕ} {D : Matrix.FullSVD p q}
    {W G Y : Matrix (Fin p) (Fin q) ℝ} (hW : W.rank = r) (hr : 1 ≤ r) (hD : D.IsFullSVD W)
    (hG : G ∈ rankRegularNormalCone r D W) (hY : Y ∈ rankConstraintSet p q r)
    (hYW : Matrix.matrixFrobNorm (Y - W) < W.minPosSingularValue / 2) :
    (open scoped Matrix.Norms.Frobenius in |⟪G, Y - W⟫_ℝ|) ≤
      (2 * Matrix.matrixFrobNorm G / W.minPosSingularValue) *
        Matrix.matrixFrobNorm (Y - W) ^ 2 := by
  open scoped Matrix.Norms.Frobenius in
  have hproj : Matrix.lowRankTangentProj W G = 0 :=
    (mem_rankRegularNormalCone_iff_lowRankTangentProj_eq_zero hD hW).mp hG
  have hσ : 0 < W.minPosSingularValue := Matrix.minPosSingularValue_pos_iff_rank_pos.mpr (hW ▸ hr)
  have hFrob_eq (A : Matrix (Fin p) (Fin q) ℝ) : Matrix.matrixFrobNorm A = ‖A‖ :=
    Matrix.matrixFrobNorm_eq_frobenius_norm A
  have hlt_half : ‖Y - W‖ < W.minPosSingularValue / 2 := by rwa [← hFrob_eq]
  have hOp_le : (open scoped Matrix.Norms.L2Operator in ‖Y - W‖) ≤ ‖Y - W‖ := by
    rw [← hFrob_eq]; exact Matrix.l2_opNorm_le_matrixFrobNorm (Y - W)
  have hYrk : Y.rank = r := Matrix.rank_eq_of_rank_le_of_norm_sub_lt_minPosSingularValue hW
    hr (mem_rankConstraintSet_iff.mp hY) (hOp_le.trans_lt (hlt_half.trans (half_lt_self hσ)))
  have hYσ : W.minPosSingularValue / 2 ≤ Y.minPosSingularValue := by
    have hrm1 : r - 1 < min p q := by
      have hr_le : r ≤ min p q := hW ▸ le_min
        (by simpa only [Fintype.card_fin] using W.rank_le_card_height)
        (by simpa only [Fintype.card_fin] using W.rank_le_card_width)
      omega
    let idx : Fin (min p q) := ⟨r - 1, hrm1⟩
    have hDW := Matrix.isOrderedThinSVD_canonicalThinSVD W
    have hDY := Matrix.isOrderedThinSVD_canonicalThinSVD Y
    have hW_rth : W.minPosSingularValue = (Matrix.canonicalThinSVD W).s idx := by
      rw [Matrix.minPosSingularValue_eq_rthSingularValue_rank (hW ▸ hr), hW,
        Matrix.rthSingularValue_of_one_le hr, hDW.singularValues_eq idx]
    have hY_rth : Y.minPosSingularValue = (Matrix.canonicalThinSVD Y).s idx := by
      rw [Matrix.minPosSingularValue_eq_rthSingularValue_rank (hYrk ▸ hr), hYrk,
        Matrix.rthSingularValue_of_one_le hr, hDY.singularValues_eq idx]
    have hweyl := hDW.abs_sub_le_frobenius hDY idx
    have hsqrt_eq : Real.sqrt (∑ a, ∑ b, (W a b - Y a b) ^ 2) = ‖Y - W‖ := by
      rw [← hFrob_eq, ← neg_sub W Y, Matrix.matrixFrobNorm_neg, Matrix.matrixFrobNorm_def]
      congr 1; exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
        rw [Matrix.sub_apply, Real.norm_eq_abs, sq_abs]
    rw [← hW_rth, ← hY_rth, hsqrt_eq] at hweyl
    linarith [(abs_le.mp (hweyl.trans hlt_half.le)).2]
  have hcurv : ‖Y - Matrix.lowRankTangentProj W Y‖ ≤ 2 * ‖Y - W‖ ^ 2 / W.minPosSingularValue := by
    rw [← hFrob_eq, ← hFrob_eq]
    have hc := Matrix.matrixFrobNorm_sub_lowRankTangentProj_le_sq_div_minPosSingularValue W (X := Y)
      (hYrk ▸ hr)
    rw [← neg_sub Y W, Matrix.matrixFrobNorm_neg] at hc
    refine hc.trans ?_
    rw [div_le_div_iff₀ (lt_of_lt_of_le (half_pos hσ) hYσ) hσ]
    nlinarith [sq_nonneg (Matrix.matrixFrobNorm (Y - W))]
  have horth : ⟪G, Matrix.lowRankTangentProj W Y - W⟫_ℝ = 0 := by
    have hsub : Matrix.lowRankTangentProj W Y - W = Matrix.lowRankTangentProj W (Y - W) := by
      rw [Matrix.lowRankTangentProj_sub, Matrix.lowRankTangentProj_self]
    rw [hsub, ← Matrix.frobenius_inner_lowRankTangentProj_left, hproj, inner_zero_left]
  have hsplit : Y - W = (Y - Matrix.lowRankTangentProj W Y) + (Matrix.lowRankTangentProj W Y - W) :=
    by abel
  conv_lhs => rw [hsplit, inner_add_right, horth, add_zero]
  rw [hFrob_eq, hFrob_eq]
  calc |⟪G, Y - Matrix.lowRankTangentProj W Y⟫_ℝ|
      ≤ ‖G‖ * ‖Y - Matrix.lowRankTangentProj W Y‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖G‖ * (2 * ‖Y - W‖ ^ 2 / W.minPosSingularValue) :=
        mul_le_mul_of_nonneg_left hcurv (norm_nonneg G)
    _ = (2 * ‖G‖ / W.minPosSingularValue) * ‖Y - W‖ ^ 2 := by ring

private lemma rank_single_le_one {p q : ℕ} (i : Fin p) (j : Fin q) (c : ℝ) :
    (Matrix.single i j c).rank ≤ 1 := by
  let L : Matrix (Fin p) (Fin 1) ℝ := Matrix.of fun a _ ↦ if i = a then c else 0
  let R : Matrix (Fin 1) (Fin q) ℝ := Matrix.of fun _ b ↦ if j = b then 1 else 0
  have hLR : Matrix.single i j c = L * R := by
    ext a b; dsimp [L, R]; rw [Matrix.single, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_one,
      Matrix.of_apply, Matrix.of_apply]
    by_cases ha : i = a <;> by_cases hb : j = b <;> simp [ha, hb]
  rw [hLR]; exact (Matrix.rank_mul_le_left L R).trans
    ((Matrix.rank_le_card_width (A := L)).trans_eq (Fintype.card_fin 1))

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_inner_smul_right {p q : ℕ} (G E : Matrix (Fin p) (Fin q) ℝ) (c : ℝ) :
    ⟪G, c • E⟫_ℝ = c * ⟪G, E⟫_ℝ := by
  simp only [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
    mul_left_comm]

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_inner_eq_zero_of_mem_innerFrechetNormalCone {p q r : ℕ}
    {W G E : Matrix (Fin p) (Fin q) ℝ}
    (hG : G ∈ VariationalAnalysis.innerFrechetNormalCone (rankConstraintSet p q r) W)
    (hE : ∀ t : ℝ, (W + t • E).rank ≤ r) : ⟪G, E⟫_ℝ = 0 := by
  rcases eq_or_ne E 0 with rfl | hE0
  · exact inner_zero_right G
  have hEnorm : 0 < ‖E‖ := norm_pos_iff.mpr hE0
  rcases VariationalAnalysis.mem_innerFrechetNormalCone_iff_exists_pos.mp hG with ⟨_, hball⟩
  have hle_eps (ε : ℝ) (hε : 0 < ε) : |⟪G, E⟫_ℝ| ≤ ε := by
    obtain ⟨δ, hδ, hδ_ineq⟩ := hball (ε / ‖E‖) (div_pos hε hEnorm)
    let t : ℝ := δ / (2 * ‖E‖)
    have ht : 0 < t := div_pos hδ (by positivity)
    have htnorm : ‖t • E‖ < δ := by
      have heq : ‖t • E‖ = δ / 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]; dsimp [t]; field_simp [hEnorm.ne']
      exact heq ▸ half_lt_self hδ
    have hpos := hδ_ineq (W + t • E) (hE t) (by simpa only [add_sub_cancel_left] using htnorm)
    have hneg := hδ_ineq (W + (-t) • E) (hE (-t))
      (by simpa only [add_sub_cancel_left, neg_smul, norm_neg] using htnorm)
    rw [add_sub_cancel_left, frobenius_inner_smul_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos ht] at hpos
    rw [add_sub_cancel_left, frobenius_inner_smul_right, norm_smul, Real.norm_eq_abs,
      abs_of_neg (neg_lt_zero.mpr ht), neg_neg] at hneg
    have hcalc : (ε / ‖E‖) * (t * ‖E‖) = t * ε := by field_simp [hEnorm.ne']
    rw [hcalc] at hpos hneg; exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  exact abs_eq_zero.mp (le_antisymm
    (le_of_forall_pos_le_add fun ε hε ↦ by simpa only [zero_add] using hle_eps ε hε)
    (abs_nonneg _))

open scoped Matrix.Norms.Frobenius in
private lemma eq_zero_of_mem_innerFrechetNormalCone_of_rank_lt {p q r : ℕ}
    {W G : Matrix (Fin p) (Fin q) ℝ} (hW : W.rank < r)
    (hG : G ∈ VariationalAnalysis.innerFrechetNormalCone (rankConstraintSet p q r) W) :
    G = 0 := by
  ext i j
  have hinner := frobenius_inner_eq_zero_of_mem_innerFrechetNormalCone hG
    (E := Matrix.single i j (1 : ℝ)) fun t ↦ by
      have hsingle : t • Matrix.single i j (1 : ℝ) = Matrix.single i j t := by
        ext a b; simp [Matrix.single]
      calc (W + t • Matrix.single i j (1 : ℝ)).rank
          ≤ W.rank + (t • Matrix.single i j (1 : ℝ)).rank := Matrix.rank_add_le _ _
        _ ≤ W.rank + 1 := by rw [hsingle]; exact Nat.add_le_add_left (rank_single_le_one i j t) _
        _ ≤ r := hW
  rw [Matrix.frobenius_real_inner_eq_sum_mul] at hinner
  rw [Fintype.sum_eq_single i (fun a ha ↦ Finset.sum_eq_zero fun b _ ↦ by
    simp [Matrix.single, Ne.symm ha])] at hinner
  rw [Fintype.sum_eq_single j (fun b hb ↦ by simp [Matrix.single, Ne.symm hb])] at hinner
  simpa [Matrix.single] using hinner

open scoped Matrix.Norms.Frobenius in
private lemma mul_eq_zero_of_mem_innerFrechetNormalCone_of_rank_le {p q r : ℕ}
    {D : Matrix.FullSVD p q} {W G : Matrix (Fin p) (Fin q) ℝ}
    (hD : D.IsFullSVD W) (hW : W.rank ≤ r)
    (hG : G ∈ VariationalAnalysis.innerFrechetNormalCone (rankConstraintSet p q r) W)
    (i : Fin p) (j : Fin q) (hij : (i : ℕ) < r ∨ (j : ℕ) < r) :
    (D.Uᵀ * G * D.V) i j = 0 := by
  have hWeval : W = D.eval := ((Matrix.FullSVD.isFullSVD_def D W).mp hD).2.2.2.2
  let E : Matrix (Fin p) (Fin q) ℝ := D.U * Matrix.single i j (1 : ℝ) * D.Vᵀ
  have hinner := frobenius_inner_eq_zero_of_mem_innerFrechetNormalCone hG (E := E) fun t ↦ ?_
  · have hE_entry (a : Fin p) (b : Fin q) : E a b = D.U a i * D.V b j := by
      dsimp [E]; rw [Matrix.mul_apply, Fintype.sum_eq_single j]
      · rw [Matrix.transpose_apply, Matrix.mul_apply, Fintype.sum_eq_single i]
        · simp [Matrix.single]
        · intro x hx; simp [Matrix.single, Ne.symm hx]
      · intro y hy; rw [Matrix.mul_apply]
        exact mul_eq_zero_of_left (Finset.sum_eq_zero fun x _ ↦ by
          simp [Matrix.single, Ne.symm hy]) _
    have htr : ⟪G, E⟫_ℝ = (D.Uᵀ * G * D.V) i j := by
      rw [Matrix.frobenius_real_inner_eq_sum_mul]; simp_rw [hE_entry]
      rw [Finset.sum_comm, Matrix.mul_apply]; refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Matrix.mul_apply, Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Matrix.transpose_apply]; ring
    exact htr ▸ hinner
  · let S : Matrix (Fin p) (Fin q) ℝ := D.sigmaMatrix + t • Matrix.single i j (1 : ℝ)
    have hfactor : W + t • E = D.U * S * D.Vᵀ := by
      dsimp [E, S]; rw [hWeval, Matrix.FullSVD.eval_def, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_smul, Matrix.smul_mul]
    rw [hfactor]
    refine (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans ?_)
    rcases hij with hi | hj
    · have hS : truncDiag p r * S = S := by
        dsimp [S]; rw [Matrix.mul_add, truncDiag_mul_sigmaMatrix_of_rank_le hD hW, Matrix.mul_smul]
        congr 2; ext a b; rw [truncDiag, Matrix.diagonal_mul, Matrix.single, Matrix.of_apply]
        by_cases hab : i = a ∧ j = b
        · rw [ite_eq_left hab, ← hab.1, ite_eq_left hi, one_mul]
        · rw [ite_eq_right hab, mul_zero]
      rw [← hS]; exact (Matrix.rank_mul_le_left _ _).trans (rank_truncDiag_le p r)
    · have hS : S * truncDiag q r = S := by
        dsimp [S]; rw [Matrix.add_mul, sigmaMatrix_mul_truncDiag_of_rank_le hD hW, Matrix.smul_mul]
        congr 2; ext a b; rw [truncDiag, Matrix.mul_diagonal, Matrix.single, Matrix.of_apply]
        by_cases hab : i = a ∧ j = b
        · rw [ite_eq_left hab, ← hab.2, ite_eq_left hj, mul_one]
        · rw [ite_eq_right hab, zero_mul]
      rw [← hS]; exact (Matrix.rank_mul_le_right _ _).trans (rank_truncDiag_le q r)

/-- **Lemma 2 (`\label{def3}`, Regular normal cone to $\mathcal{R}$)**: for every feasible matrix
$\mathbf{W} \in \mathcal{R}$ ($\mathrm{rank}(\mathbf{W}) \le r$) and every full SVD `D :
Matrix.FullSVD p q` with `D.IsFullSVD W`, the Riesz-identified Fréchet normal cone
`VariationalAnalysis.innerFrechetNormalCone (rankConstraintSet p q r) W` (with respect to the
Frobenius inner product) equals `rankRegularNormalCone r D W`. -/
theorem innerFrechetNormalCone_rankConstraintSet_eq {p q r : ℕ} {D : Matrix.FullSVD p q}
    {W : Matrix (Fin p) (Fin q) ℝ} (hW : W ∈ rankConstraintSet p q r) (hD : D.IsFullSVD W) :
    (open scoped Matrix.Norms.Frobenius in
      VariationalAnalysis.innerFrechetNormalCone (rankConstraintSet p q r) W) =
      rankRegularNormalCone r D W := by
  open scoped Matrix.Norms.Frobenius in
  rcases lt_or_eq_of_le (mem_rankConstraintSet_iff.mp hW) with hlt | heq
  · rw [rankRegularNormalCone_of_rank_lt D hlt]; ext G; rw [mem_singleton_iff]
    exact ⟨eq_zero_of_mem_innerFrechetNormalCone_of_rank_lt hlt, fun h ↦ h ▸
      VariationalAnalysis.zero_mem_innerFrechetNormalCone_iff.mpr hW⟩
  · ext G
    refine ⟨fun hG ↦ (mem_rankRegularNormalCone_iff_forall_mul_eq_zero hD heq).mpr
      (mul_eq_zero_of_mem_innerFrechetNormalCone_of_rank_le hD heq.le hG), fun hG ↦ ?_⟩
    rw [VariationalAnalysis.mem_innerFrechetNormalCone_iff_exists_pos]
    refine ⟨hW, fun ε hε ↦ ?_⟩
    rcases Nat.eq_zero_or_pos r with rfl | hrpos
    · refine ⟨1, zero_lt_one, fun Y hY _ ↦ ?_⟩
      rw [frobenius_inner_eq_zero_of_mem_rankConstraintSet_zero hW hY]
      exact mul_nonneg hε.le (norm_nonneg _)
    · have hσ : 0 < W.minPosSingularValue :=
        Matrix.minPosSingularValue_pos_iff_rank_pos.mpr (heq ▸ hrpos)
      let δ : ℝ := min (W.minPosSingularValue / 2) (ε * W.minPosSingularValue / (2 * ‖G‖ + 1))
      have hδ : 0 < δ := lt_min (half_pos hσ) (div_pos (mul_pos hε hσ) (by positivity))
      refine ⟨δ, hδ, fun Y hY hYnorm ↦ ?_⟩
      have hlt_eps : ‖Y - W‖ < ε * W.minPosSingularValue / (2 * ‖G‖ + 1) :=
        hYnorm.trans_le (min_le_right _ _)
      have hFrob_eq (A : Matrix (Fin p) (Fin q) ℝ) : Matrix.matrixFrobNorm A = ‖A‖ :=
        Matrix.matrixFrobNorm_eq_frobenius_norm A
      have habs := abs_frobenius_inner_le_of_mem_rankRegularNormalCone heq hrpos hD hG hY
        (by rw [hFrob_eq]; exact hYnorm.trans_le (min_le_left _ _))
      rw [hFrob_eq, hFrob_eq] at habs
      have h2G : 2 * ‖G‖ ≤ 2 * ‖G‖ + 1 := by linarith
      have hpos2G : 0 < 2 * ‖G‖ + 1 := by positivity
      have hmul_eps : (2 * ‖G‖) * ‖Y - W‖ ≤ ε * W.minPosSingularValue := by
        calc (2 * ‖G‖) * ‖Y - W‖
            ≤ (2 * ‖G‖ + 1) * ‖Y - W‖ := mul_le_mul_of_nonneg_right h2G (norm_nonneg _)
          _ ≤ (2 * ‖G‖ + 1) * (ε * W.minPosSingularValue / (2 * ‖G‖ + 1)) :=
              mul_le_mul_of_nonneg_left hlt_eps.le hpos2G.le
          _ = ε * W.minPosSingularValue := mul_div_cancel₀ _ hpos2G.ne'
      calc ⟪G, Y - W⟫_ℝ
          ≤ |⟪G, Y - W⟫_ℝ| := le_abs_self _
        _ ≤ (2 * ‖G‖ / W.minPosSingularValue) * ‖Y - W‖ ^ 2 := habs
        _ = ((2 * ‖G‖ * ‖Y - W‖) / W.minPosSingularValue) * ‖Y - W‖ := by ring
        _ ≤ ((ε * W.minPosSingularValue) / W.minPosSingularValue) * ‖Y - W‖ :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hmul_eps hσ.le) (norm_nonneg _)
        _ = ε * ‖Y - W‖ := by rw [mul_div_cancel_right₀ _ hσ.ne']

end RankNormalCone

end Papers.arxiv_2603_00491
