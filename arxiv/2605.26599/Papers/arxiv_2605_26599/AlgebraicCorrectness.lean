module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruiyi Zhan, Dajun Huang, Lu Shi, Shaoshuai
   Zhang, "Revisiting Eigenvalue-Only Divide-and-Conquer Tridiagonal Eigensolver from
   Algorithmic Perspective", arXiv:2605.26599 (v2), https://arxiv.org/abs/2605.26599. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_26599.RowSelectionAndSplit

/-!
# Tree-Level Algebraic Equivalence and Spectral Correctness (`arXiv:2605.26599v2`)

Tree-level algebraic equivalence between Boundary-Row Divide-and-Conquer (`brDC`) and
conventional full-eigenvector Divide-and-Conquer (`convDC`), exact orthogonal spectral
diagonalization, and unconditional canonical symmetric eigensolver instantiation for Ruiyi Zhan,
Dajun Huang, Lu Shi, and Shaoshuai Zhang, *"Revisiting Eigenvalue-Only Divide-and-Conquer
Tridiagonal Eigensolver from Algorithmic Perspective"* (`arXiv:2605.26599v2`), proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2605_26599.convDC`, `Papers.arxiv_2605_26599.convNodeSecularProblem`.
- `Papers.arxiv_2605_26599.leftChildRowMap`, `Papers.arxiv_2605_26599.rightChildRowMap`,
  `Papers.arxiv_2605_26599.assembleBlockSelectedRows`, `Papers.arxiv_2605_26599.brDC`,
  `Papers.arxiv_2605_26599.brNodeSecularProblem`, `Papers.arxiv_2605_26599.brDCEigenvalues`.
- `Papers.arxiv_2605_26599.brDC_spec`, `Papers.arxiv_2605_26599.brDC_secularProblem_eq`,
  `Papers.arxiv_2605_26599.brDCEigenvalues_eq_convDC`.
- `Papers.arxiv_2605_26599.IsExactOrthogonalSolver`,
  `Papers.arxiv_2605_26599.convDC_spectral_correct`,
  `Papers.arxiv_2605_26599.brDCEigenvalues_spectral_correct`,
  `Papers.arxiv_2605_26599.symmetricMatrixSolve`,
  `Papers.arxiv_2605_26599.canonicalMergeSolver`,
  `Papers.arxiv_2605_26599.MergeTree.AllLeavesSymmetric`,
  `Papers.arxiv_2605_26599.canonicalMergeSolver_isExact`,
  `Papers.arxiv_2605_26599.canonical_brDCEigenvalues_spectral_correct`,
  `Papers.arxiv_2605_26599.MergeTree.AllLeavesTridiagonal`,
  `Papers.arxiv_2605_26599.MergeTree.toMatrix_isTridiagonal`,
  `Papers.arxiv_2605_26599.MergeTree.toMatrix_isHermitian`.

## Source correspondence

- `sections/method.tex` Algorithm 1 (`leftChildRowMap`, `rightChildRowMap`,
  `assembleBlockSelectedRows`, `brDC`, `brNodeSecularProblem`, `brDCEigenvalues`),
  Equation (3) (`convDC`, `convNodeSecularProblem`), Theorem 3.3
  (`brDC_spec`, `brDC_secularProblem_eq`, `brDCEigenvalues_eq_convDC`,
  `IsExactOrthogonalSolver`, `convDC_spectral_correct`, `brDCEigenvalues_spectral_correct`,
  `canonicalMergeSolver`, `canonical_brDCEigenvalues_spectral_correct`), and lines 9–29
  (`MergeTree.AllLeavesSymmetric`, `MergeTree.AllLeavesTridiagonal`,
  `MergeTree.toMatrix_isTridiagonal`, `MergeTree.toMatrix_isHermitian`).
-/

public section

namespace Papers.arxiv_2605_26599

/-! ### Conventional full-matrix D&C and Boundary-Row D&C over `MergeTree` -/

section TreeAlgorithms

private def treeMeasure : MergeTree → ℕ
  | .leaf _ _ _ => 1
  | .node left right _ => treeMeasure left + treeMeasure right + 2

private theorem treeMeasure_pos : ∀ t : MergeTree, 0 < treeMeasure t
  | .leaf _ _ _ => Nat.zero_lt_one
  | .node left right _ => by simp only [treeMeasure]; omega

mutual

/-- Conventional full-eigenvector divide-and-conquer traversal over `MergeTree`, materializing
the full `t.size × t.size` eigenvector matrix at every internal merge node. -/
def convDC (cfg : MergeSolver) :
    (t : MergeTree) → (Fin t.size → ℝ) × Matrix (Fin t.size) (Fin t.size) ℝ
  | .leaf n hn mat => cfg.leafSolve n hn mat
  | .node left right rho =>
      let P := convNodeSecularProblem cfg left right rho
      let resM := cfg.mergeSolve (left.size + right.size) P
      (resM.1, blockDiagMatrix (convDC cfg left).2 (convDC cfg right).2 * resM.2)
  termination_by t => treeMeasure t
  decreasing_by all_goals simp only [treeMeasure]; omega

/-- Secular problem `(D, z, ρ)` constructed at an internal merge node `MergeTree.node left right
rho` by conventional full-eigenvector divide-and-conquer. -/
def convNodeSecularProblem (cfg : MergeSolver) (left right : MergeTree) (rho : ℝ) :
    SecularProblem (left.size + right.size) :=
  ⟨Fin.append (convDC cfg left).1 (convDC cfg right).1,
    Fin.append (bhi left.pos_size (convDC cfg left).2)
      (blo right.pos_size (convDC cfg right).2),
    rho⟩
  termination_by treeMeasure left + treeMeasure right + 1
  decreasing_by
    · have h := treeMeasure_pos right; omega
    · have h := treeMeasure_pos left; omega

end

@[simp, grind =] theorem convDC_leaf (cfg : MergeSolver) (n : ℕ) (hn : 0 < n)
    (mat : Matrix (Fin n) (Fin n) ℝ) :
    convDC cfg (.leaf n hn mat) = cfg.leafSolve n hn mat := by
  rw [convDC]

@[simp, grind =] theorem convDC_node (cfg : MergeSolver) (left right : MergeTree) (rho : ℝ) :
    convDC cfg (.node left right rho) =
      let resM := cfg.mergeSolve (left.size + right.size)
        (convNodeSecularProblem cfg left right rho)
      (resM.1, blockDiagMatrix (convDC cfg left).2 (convDC cfg right).2 * resM.2) := by
  rw [convDC]; rfl

theorem convNodeSecularProblem_def (cfg : MergeSolver) (left right : MergeTree) (rho : ℝ) :
    convNodeSecularProblem cfg left right rho =
      ⟨Fin.append (convDC cfg left).1 (convDC cfg right).1,
        Fin.append (bhi left.pos_size (convDC cfg left).2)
          (blo right.pos_size (convDC cfg right).2),
        rho⟩ := by
  rw [convNodeSecularProblem]

@[simp, grind =] theorem convNodeSecularProblem_poles (cfg : MergeSolver)
    (left right : MergeTree) (rho : ℝ) :
    (convNodeSecularProblem cfg left right rho).poles =
      Fin.append (convDC cfg left).1 (convDC cfg right).1 := by
  rw [convNodeSecularProblem_def]

@[simp, grind =] theorem convNodeSecularProblem_vec (cfg : MergeSolver)
    (left right : MergeTree) (rho : ℝ) :
    (convNodeSecularProblem cfg left right rho).vec =
      Fin.append (bhi left.pos_size (convDC cfg left).2)
        (blo right.pos_size (convDC cfg right).2) := by
  rw [convNodeSecularProblem_def]

@[simp, grind =] theorem convNodeSecularProblem_rho (cfg : MergeSolver)
    (left right : MergeTree) (rho : ℝ) :
    (convNodeSecularProblem cfg left right rho).rho = rho := by
  rw [convNodeSecularProblem_def]

/-- Maps parent row requests `σ : Fin r → Fin (nL + nR)` together with the left split-boundary
request `nL - 1` at `Fin.last r` to a left-child row request list of length `r + 1`. -/
def leftChildRowMap {nL nR r : ℕ} (hnL : 0 < nL)
    (σ : Fin r → Fin (nL + nR)) : Fin (r + 1) → Fin nL :=
  Fin.snoc
    (fun k : Fin r ↦
      match finSumFinEquiv.symm (σ k) with
      | Sum.inl iL => iL
      | Sum.inr _ => ⟨nL - 1, Nat.sub_lt hnL zero_lt_one⟩)
    ⟨nL - 1, Nat.sub_lt hnL zero_lt_one⟩

theorem leftChildRowMap_def {nL nR r : ℕ} (hnL : 0 < nL) (σ : Fin r → Fin (nL + nR)) :
    leftChildRowMap hnL σ =
      Fin.snoc
        (fun k : Fin r ↦
          match finSumFinEquiv.symm (σ k) with
          | Sum.inl iL => iL
          | Sum.inr _ => ⟨nL - 1, Nat.sub_lt hnL zero_lt_one⟩)
        ⟨nL - 1, Nat.sub_lt hnL zero_lt_one⟩ := by rfl

@[simp, grind =] theorem leftChildRowMap_last {nL nR r : ℕ} (hnL : 0 < nL)
    (σ : Fin r → Fin (nL + nR)) :
    leftChildRowMap hnL σ (Fin.last r) = ⟨nL - 1, Nat.sub_lt hnL zero_lt_one⟩ := by
  simp [leftChildRowMap_def]

/-- Maps parent row requests `σ : Fin r → Fin (nL + nR)` together with the right split-boundary
request `0` at `Fin.last r` to a right-child row request list of length `r + 1`. -/
def rightChildRowMap {nL nR r : ℕ} (hnR : 0 < nR)
    (σ : Fin r → Fin (nL + nR)) : Fin (r + 1) → Fin nR :=
  Fin.snoc
    (fun k : Fin r ↦
      match finSumFinEquiv.symm (σ k) with
      | Sum.inl _ => ⟨0, hnR⟩
      | Sum.inr iR => iR)
    ⟨0, hnR⟩

theorem rightChildRowMap_def {nL nR r : ℕ} (hnR : 0 < nR) (σ : Fin r → Fin (nL + nR)) :
    rightChildRowMap hnR σ =
      Fin.snoc
        (fun k : Fin r ↦
          match finSumFinEquiv.symm (σ k) with
          | Sum.inl _ => ⟨0, hnR⟩
          | Sum.inr iR => iR)
        ⟨0, hnR⟩ := by rfl

@[simp, grind =] theorem rightChildRowMap_last {nL nR r : ℕ} (hnR : 0 < nR)
    (σ : Fin r → Fin (nL + nR)) :
    rightChildRowMap hnR σ (Fin.last r) = ⟨0, hnR⟩ := by
  simp [rightChildRowMap_def]

/-- Assembles the selected parent rows `(Q_L ⊕ Q_R)_σ` directly from selected child row blocks
`rowsL : Matrix (Fin (r + 1)) (Fin nL) ℝ` and `rowsR : Matrix (Fin (r + 1)) (Fin nR) ℝ` without
materializing unrequested rows of `Q_L` or `Q_R`. -/
def assembleBlockSelectedRows {r nL nR : ℕ} (σ : Fin r → Fin (nL + nR))
    (rowsL : Matrix (Fin (r + 1)) (Fin nL) ℝ)
    (rowsR : Matrix (Fin (r + 1)) (Fin nR) ℝ) : Matrix (Fin r) (Fin (nL + nR)) ℝ :=
  Matrix.of fun k c ↦
    match finSumFinEquiv.symm (σ k), finSumFinEquiv.symm c with
    | Sum.inl _, Sum.inl jL => rowsL k.castSucc jL
    | Sum.inr _, Sum.inr jR => rowsR k.castSucc jR
    | _, _ => 0

theorem assembleBlockSelectedRows_def {r nL nR : ℕ} (σ : Fin r → Fin (nL + nR))
    (rowsL : Matrix (Fin (r + 1)) (Fin nL) ℝ)
    (rowsR : Matrix (Fin (r + 1)) (Fin nR) ℝ) :
    assembleBlockSelectedRows σ rowsL rowsR =
      Matrix.of fun k c ↦
        match finSumFinEquiv.symm (σ k), finSumFinEquiv.symm c with
        | Sum.inl _, Sum.inl jL => rowsL k.castSucc jL
        | Sum.inr _, Sum.inr jR => rowsR k.castSucc jR
        | _, _ => 0 := by rfl

@[simp, grind =] theorem assembleBlockSelectedRows_apply {r nL nR : ℕ}
    (σ : Fin r → Fin (nL + nR)) (rowsL : Matrix (Fin (r + 1)) (Fin nL) ℝ)
    (rowsR : Matrix (Fin (r + 1)) (Fin nR) ℝ) (k : Fin r) (c : Fin (nL + nR)) :
    assembleBlockSelectedRows σ rowsL rowsR k c =
      match finSumFinEquiv.symm (σ k), finSumFinEquiv.symm c with
      | Sum.inl _, Sum.inl jL => rowsL k.castSucc jL
      | Sum.inr _, Sum.inr jR => rowsR k.castSucc jR
      | _, _ => 0 := by rfl

private theorem assembleBlockSelectedRows_eq_rowSelect {r nL nR : ℕ}
    (hnL : 0 < nL) (hnR : 0 < nR) (σ : Fin r → Fin (nL + nR))
    (Q_L : Matrix (Fin nL) (Fin nL) ℝ) (Q_R : Matrix (Fin nR) (Fin nR) ℝ) :
    assembleBlockSelectedRows σ
        (rowSelect Q_L (leftChildRowMap hnL σ))
        (rowSelect Q_R (rightChildRowMap hnR σ)) =
      rowSelect (blockDiagMatrix Q_L Q_R) σ := by
  ext k c
  rw [assembleBlockSelectedRows_apply, rowSelect_apply]
  induction c using Fin.addCases with
  | left jL =>
      rcases hσ : finSumFinEquiv.symm (σ k) with iL | iR
      · have hσk : σ k = Fin.castAdd nR iL := by
          simpa using
            (finSumFinEquiv.apply_symm_apply (σ k)).symm.trans (congrArg finSumFinEquiv hσ)
        rw [hσk]; simp [leftChildRowMap_def, hσ]
      · have hσk : σ k = Fin.natAdd nL iR := by
          simpa using
            (finSumFinEquiv.apply_symm_apply (σ k)).symm.trans (congrArg finSumFinEquiv hσ)
        rw [hσk]; simp
  | right jR =>
      rcases hσ : finSumFinEquiv.symm (σ k) with iL | iR
      · have hσk : σ k = Fin.castAdd nR iL := by
          simpa using
            (finSumFinEquiv.apply_symm_apply (σ k)).symm.trans (congrArg finSumFinEquiv hσ)
        rw [hσk]; simp
      · have hσk : σ k = Fin.natAdd nL iR := by
          simpa using
            (finSumFinEquiv.apply_symm_apply (σ k)).symm.trans (congrArg finSumFinEquiv hσ)
        rw [hσk]; simp [rightChildRowMap_def, hσ]

mutual

/-- Boundary-row divide-and-conquer traversal over `MergeTree`: given requested local rows
`σ : Fin r → Fin t.size`, computes the eigenvalues of `t` together with the selected eigenvector
rows `(Q_t)_σ` by propagating only requested rows and split-boundary rows across merges. -/
def brDC (cfg : MergeSolver) :
    (t : MergeTree) → {r : ℕ} → (Fin r → Fin t.size) →
      (Fin t.size → ℝ) × Matrix (Fin r) (Fin t.size) ℝ
  | .leaf n hn mat, _, σ =>
      let res := cfg.leafSolve n hn mat
      (res.1, rowSelect res.2 σ)
  | .node left right rho, _, σ =>
      let rowsL := (brDC cfg left (leftChildRowMap left.pos_size σ)).2
      let rowsR := (brDC cfg right (rightChildRowMap right.pos_size σ)).2
      let P := brNodeSecularProblem cfg left right rho σ
      let resM := cfg.mergeSolve (left.size + right.size) P
      (resM.1, assembleBlockSelectedRows σ rowsL rowsR * resM.2)
  termination_by t => treeMeasure t
  decreasing_by all_goals simp only [treeMeasure]; omega

/-- Secular problem `(D, z, ρ)` constructed at an internal merge node `MergeTree.node left right
rho` by boundary-row divide-and-conquer from the propagated boundary rows at `Fin.last r`. -/
def brNodeSecularProblem (cfg : MergeSolver) (left right : MergeTree) (rho : ℝ)
    {r : ℕ} (σ : Fin r → Fin (left.size + right.size)) :
    SecularProblem (left.size + right.size) :=
  let resL := brDC cfg left (leftChildRowMap left.pos_size σ)
  let resR := brDC cfg right (rightChildRowMap right.pos_size σ)
  ⟨Fin.append resL.1 resR.1,
    Fin.append (resL.2 (Fin.last r)) (resR.2 (Fin.last r)),
    rho⟩
  termination_by treeMeasure left + treeMeasure right + 1
  decreasing_by
    · have h := treeMeasure_pos right; omega
    · have h := treeMeasure_pos left; omega

end

@[simp, grind =] theorem brDC_leaf (cfg : MergeSolver) (n : ℕ) (hn : 0 < n)
    (mat : Matrix (Fin n) (Fin n) ℝ) {r : ℕ} (σ : Fin r → Fin n) :
    brDC cfg (.leaf n hn mat) σ =
      ((cfg.leafSolve n hn mat).1, rowSelect (cfg.leafSolve n hn mat).2 σ) :=
  brDC.eq_1 cfg r n hn mat σ

@[simp, grind =] theorem brDC_node (cfg : MergeSolver) (left right : MergeTree) (rho : ℝ)
    {r : ℕ} (σ : Fin r → Fin (left.size + right.size)) :
    brDC cfg (.node left right rho) σ =
      let rowsL := (brDC cfg left (leftChildRowMap left.pos_size σ)).2
      let rowsR := (brDC cfg right (rightChildRowMap right.pos_size σ)).2
      let resM := cfg.mergeSolve (left.size + right.size)
        (brNodeSecularProblem cfg left right rho σ)
      (resM.1, assembleBlockSelectedRows σ rowsL rowsR * resM.2) :=
  brDC.eq_2 cfg r left right rho σ

theorem brNodeSecularProblem_def (cfg : MergeSolver) (left right : MergeTree) (rho : ℝ)
    {r : ℕ} (σ : Fin r → Fin (left.size + right.size)) :
    brNodeSecularProblem cfg left right rho σ =
      let resL := brDC cfg left (leftChildRowMap left.pos_size σ)
      let resR := brDC cfg right (rightChildRowMap right.pos_size σ)
      ⟨Fin.append resL.1 resR.1,
        Fin.append (resL.2 (Fin.last r)) (resR.2 (Fin.last r)),
        rho⟩ := by
  rw [brNodeSecularProblem]

/-- Top-level eigenvalue-only boundary-row divide-and-conquer driver requesting zero eigenvector
rows (`Fin.elim0`) at the root and returning the root eigenvalue vector. -/
def brDCEigenvalues (cfg : MergeSolver) (t : MergeTree) : Fin t.size → ℝ :=
  (brDC cfg t Fin.elim0).1

theorem brDCEigenvalues_def (cfg : MergeSolver) (t : MergeTree) :
    brDCEigenvalues cfg t = (brDC cfg t Fin.elim0).1 := by rfl

/-- Exact tree-level equivalence between `brDC` and `convDC`: for every subtree `t` and any row
request map `σ : Fin r → Fin t.size`, boundary-row divide-and-conquer returns the exact same
eigenvalues and the exact same selected eigenvector rows `rowSelect (convDC cfg t).2 σ` as
conventional full-matrix divide-and-conquer. -/
theorem brDC_spec (cfg : MergeSolver) :
    ∀ (t : MergeTree) {r : ℕ} (σ : Fin r → Fin t.size),
      (brDC cfg t σ).1 = (convDC cfg t).1 ∧
        (brDC cfg t σ).2 = rowSelect (convDC cfg t).2 σ
  | .leaf n hn mat, r, σ => by
      let σ' : Fin r → Fin n := σ
      change (brDC cfg (.leaf n hn mat) σ').1 = (convDC cfg (.leaf n hn mat)).1 ∧
        (brDC cfg (.leaf n hn mat) σ').2 = rowSelect (convDC cfg (.leaf n hn mat)).2 σ'
      rw [brDC_leaf, convDC_leaf]
      exact ⟨rfl, rfl⟩
  | .node left right rho, r, σ => by
      let σ' : Fin r → Fin (left.size + right.size) := σ
      change (brDC cfg (.node left right rho) σ').1 = (convDC cfg (.node left right rho)).1 ∧
        (brDC cfg (.node left right rho) σ').2 =
          rowSelect (convDC cfg (.node left right rho)).2 σ'
      have ihL := brDC_spec cfg left (leftChildRowMap left.pos_size σ')
      have ihR := brDC_spec cfg right (rightChildRowMap right.pos_size σ')
      have hbhi : (brDC cfg left (leftChildRowMap left.pos_size σ')).2 (Fin.last r) =
          bhi left.pos_size (convDC cfg left).2 := by
        ext j; rw [ihL.2, rowSelect_apply, leftChildRowMap_last, bhi_apply]
      have hblo : (brDC cfg right (rightChildRowMap right.pos_size σ')).2 (Fin.last r) =
          blo right.pos_size (convDC cfg right).2 := by
        ext j; rw [ihR.2, rowSelect_apply, rightChildRowMap_last, blo_apply]
      have hP : brNodeSecularProblem cfg left right rho σ' =
          convNodeSecularProblem cfg left right rho := by
        rw [brNodeSecularProblem_def, convNodeSecularProblem_def]
        dsimp only
        rw [ihL.1, ihR.1, hbhi, hblo]
      rw [brDC_node, convDC_node]
      dsimp only
      rw [hP, ihL.2, ihR.2,
        assembleBlockSelectedRows_eq_rowSelect left.pos_size right.pos_size σ'
          (convDC cfg left).2 (convDC cfg right).2,
        ← rowSelect_mul]
      exact ⟨rfl, rfl⟩

/-- Exact secular-problem equivalence at every internal merge node: for any row request map `σ`,
the secular problem constructed by `brDC` coincides with that constructed by `convDC`. -/
theorem brDC_secularProblem_eq (cfg : MergeSolver) (left right : MergeTree) (rho : ℝ)
    {r : ℕ} (σ : Fin r → Fin (left.size + right.size)) :
    brNodeSecularProblem cfg left right rho σ = convNodeSecularProblem cfg left right rho := by
  have ihL := brDC_spec cfg left (leftChildRowMap left.pos_size σ)
  have ihR := brDC_spec cfg right (rightChildRowMap right.pos_size σ)
  have hbhi : (brDC cfg left (leftChildRowMap left.pos_size σ)).2 (Fin.last r) =
      bhi left.pos_size (convDC cfg left).2 := by
    ext j; rw [ihL.2, rowSelect_apply, leftChildRowMap_last, bhi_apply]
  have hblo : (brDC cfg right (rightChildRowMap right.pos_size σ)).2 (Fin.last r) =
      blo right.pos_size (convDC cfg right).2 := by
    ext j; rw [ihR.2, rowSelect_apply, rightChildRowMap_last, blo_apply]
  rw [brNodeSecularProblem_def, convNodeSecularProblem_def]
  dsimp only
  rw [ihL.1, ihR.1, hbhi, hblo]

/-- Exact root eigenvalue equivalence: the root eigenvalues returned by `brDCEigenvalues cfg t`
coincide with those returned by conventional full-matrix divide-and-conquer `(convDC cfg t).1`. -/
theorem brDCEigenvalues_eq_convDC (cfg : MergeSolver) (t : MergeTree) :
    brDCEigenvalues cfg t = (convDC cfg t).1 :=
  (brDC_spec cfg t Fin.elim0).1

end TreeAlgorithms

/-! ### Orthogonal spectral correctness and canonical symmetric eigensolver instantiation -/

section SpectralCorrectness

/-- Predicate asserting that `cfg : MergeSolver` returns orthogonal eigenvector transforms in
`Matrix.orthogonalGroup` that diagonalize every leaf matrix and every internal secular matrix
encountered on `t : MergeTree`. -/
def IsExactOrthogonalSolver (cfg : MergeSolver) : MergeTree → Prop
  | .leaf n hn mat =>
      let res := cfg.leafSolve n hn mat
      res.2 ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧
        res.2.transpose * mat * res.2 = Matrix.diagonal res.1
  | .node left right rho =>
      IsExactOrthogonalSolver cfg left ∧
      IsExactOrthogonalSolver cfg right ∧
      let P := convNodeSecularProblem cfg left right rho
      let resM := cfg.mergeSolve (left.size + right.size) P
      resM.2 ∈ Matrix.orthogonalGroup (Fin (left.size + right.size)) ℝ ∧
        resM.2.transpose * secularMatrix P * resM.2 = Matrix.diagonal resM.1

@[simp, grind =] theorem isExactOrthogonalSolver_leaf (cfg : MergeSolver) (n : ℕ) (hn : 0 < n)
    (mat : Matrix (Fin n) (Fin n) ℝ) :
    IsExactOrthogonalSolver cfg (.leaf n hn mat) ↔
      (cfg.leafSolve n hn mat).2 ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧
        (cfg.leafSolve n hn mat).2.transpose * mat * (cfg.leafSolve n hn mat).2 =
          Matrix.diagonal (cfg.leafSolve n hn mat).1 := by rfl

@[simp, grind =] theorem isExactOrthogonalSolver_node (cfg : MergeSolver)
    (left right : MergeTree) (rho : ℝ) :
    IsExactOrthogonalSolver cfg (.node left right rho) ↔
      IsExactOrthogonalSolver cfg left ∧
      IsExactOrthogonalSolver cfg right ∧
      let P := convNodeSecularProblem cfg left right rho
      let resM := cfg.mergeSolve (left.size + right.size) P
      resM.2 ∈ Matrix.orthogonalGroup (Fin (left.size + right.size)) ℝ ∧
        resM.2.transpose * secularMatrix P * resM.2 = Matrix.diagonal resM.1 := by rfl

/-- Spectral correctness of `convDC`: whenever `IsExactOrthogonalSolver cfg t` holds,
`(convDC cfg t).2` belongs to `Matrix.orthogonalGroup (Fin t.size) ℝ` and diagonalizes
`t.toMatrix 1` with diagonal entries `(convDC cfg t).1`. -/
theorem convDC_spectral_correct (cfg : MergeSolver) :
    ∀ t : MergeTree, IsExactOrthogonalSolver cfg t →
      (convDC cfg t).2 ∈ Matrix.orthogonalGroup (Fin t.size) ℝ ∧
        (convDC cfg t).2.transpose * t.toMatrix 1 * (convDC cfg t).2 =
          Matrix.diagonal (convDC cfg t).1
  | .leaf n hn mat, h => by
      rw [convDC_leaf, MergeTree.toMatrix_leaf]
      exact h
  | .node left right rho, ⟨hL, hR, hM⟩ => by
      obtain ⟨hQL_orth, hQL_diag⟩ := convDC_spectral_correct cfg left hL
      obtain ⟨hQR_orth, hQR_diag⟩ := convDC_spectral_correct cfg right hR
      obtain ⟨hS_orth, hS_diag⟩ := hM
      have hQ_orth := blockDiagMatrix_mem_orthogonalGroup hQL_orth hQR_orth
      rw [convDC_node, MergeTree.toMatrix_node]
      dsimp only
      set Q := blockDiagMatrix (convDC cfg left).2 (convDC cfg right).2
      set P := convNodeSecularProblem cfg left right rho
      set S := (cfg.mergeSolve (left.size + right.size) P).2
      refine ⟨Submonoid.mul_mem _ hQ_orth hS_orth, ?_⟩
      have hred : Q.transpose *
          dcSplitMatrix (left.toMatrix 1) (right.toMatrix 1)
            left.pos_size right.pos_size rho 1 * Q = secularMatrix P := by
        rw [dcSplit_orthogonal_reduction left.pos_size right.pos_size rho 1 hQL_diag hQR_diag]
        simp only [P, convNodeSecularProblem_def, one_mul]
      calc (Q * S).transpose *
            dcSplitMatrix (left.toMatrix 1) (right.toMatrix 1)
              left.pos_size right.pos_size rho 1 * (Q * S)
          = S.transpose * (Q.transpose *
              dcSplitMatrix (left.toMatrix 1) (right.toMatrix 1)
                left.pos_size right.pos_size rho 1 * Q) * S := by
              rw [Matrix.transpose_mul]
              simp only [Matrix.mul_assoc]
        _ = S.transpose * secularMatrix P * S := by rw [hred]
        _ = Matrix.diagonal (cfg.mergeSolve (left.size + right.size) P).1 := hS_diag

/-- End-to-end spectral factorization for `brDCEigenvalues`: under `IsExactOrthogonalSolver cfg t`,
`t.toMatrix 1 = Q * Matrix.diagonal (brDCEigenvalues cfg t) * Qᵀ` for the orthogonal matrix
`Q = (convDC cfg t).2`. -/
theorem brDCEigenvalues_spectral_correct (cfg : MergeSolver) (t : MergeTree)
    (h : IsExactOrthogonalSolver cfg t) :
    t.toMatrix 1 =
      (convDC cfg t).2 * Matrix.diagonal (brDCEigenvalues cfg t) *
        (convDC cfg t).2.transpose := by
  obtain ⟨hQ_orth, hQ_diag⟩ := convDC_spectral_correct cfg t h
  have hQ_mul : (convDC cfg t).2 * (convDC cfg t).2.transpose = 1 := by
    rwa [Matrix.mem_orthogonalGroup_iff] at hQ_orth
  rw [brDCEigenvalues_eq_convDC]
  calc t.toMatrix 1
      = ((convDC cfg t).2 * (convDC cfg t).2.transpose) * t.toMatrix 1 *
          ((convDC cfg t).2 * (convDC cfg t).2.transpose) := by
          rw [hQ_mul, Matrix.one_mul, Matrix.mul_one]
    _ = (convDC cfg t).2 *
          ((convDC cfg t).2.transpose * t.toMatrix 1 * (convDC cfg t).2) *
          (convDC cfg t).2.transpose := by
          simp only [Matrix.mul_assoc]
    _ = (convDC cfg t).2 * Matrix.diagonal (convDC cfg t).1 * (convDC cfg t).2.transpose := by
          rw [hQ_diag]

/-- Canonical exact eigensolver for real symmetric (`Matrix.IsHermitian`) matrices backed by the
real spectral theorem (`Matrix.IsHermitian.eigenvalues` and
`Matrix.IsHermitian.eigenvectorUnitary`), defaulting to `(0, 1)` outside the symmetric locus. -/
noncomputable def symmetricMatrixSolve {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ :=
  @dite ((Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ) A.IsHermitian
    (Classical.propDecidable A.IsHermitian)
    (fun hA ↦ (hA.eigenvalues, (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)))
    (fun _ ↦ (0, 1))

theorem symmetricMatrixSolve_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    symmetricMatrixSolve A =
      @dite ((Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ) A.IsHermitian
        (Classical.propDecidable A.IsHermitian)
        (fun hA ↦ (hA.eigenvalues, (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)))
        (fun _ ↦ (0, 1)) := by rfl

/-- Evaluation of `symmetricMatrixSolve` on a real symmetric (`Matrix.IsHermitian`) matrix. -/
@[grind =] theorem symmetricMatrixSolve_of_isHermitian {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    symmetricMatrixSolve A =
      (hA.eigenvalues, (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)) := by
  rw [symmetricMatrixSolve_def]
  split_ifs
  rfl

private theorem symmetricMatrixSolve_spec {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) :
    (symmetricMatrixSolve A).2 ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧
      (symmetricMatrixSolve A).2.transpose * A * (symmetricMatrixSolve A).2 =
        Matrix.diagonal (symmetricMatrixSolve A).1 := by
  rw [symmetricMatrixSolve_of_isHermitian hA]
  dsimp only
  set U := hA.eigenvectorUnitary
  have hU_mem : (U : Matrix (Fin n) (Fin n) ℝ) * star (U : Matrix (Fin n) (Fin n) ℝ) = 1 :=
    Matrix.mem_unitaryGroup_iff.mp U.2
  have hU_mem' : star (U : Matrix (Fin n) (Fin n) ℝ) * (U : Matrix (Fin n) (Fin n) ℝ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp U.2
  have hU_star : star (U : Matrix (Fin n) (Fin n) ℝ) =
      (U : Matrix (Fin n) (Fin n) ℝ).transpose := by
    ext i j; simp
  refine ⟨?_, ?_⟩
  · rw [Matrix.mem_orthogonalGroup_iff, ← hU_star]
    exact hU_mem
  · have hspec := hA.spectral_theorem
    have hconj : ((Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ)) U)
        (Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues)) =
        (U : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal hA.eigenvalues *
          (U : Matrix (Fin n) (Fin n) ℝ).transpose := by
      simp [Unitary.conjStarAlgAut_apply, hU_star]
    rw [hconj] at hspec
    have h1 : (U : Matrix (Fin n) (Fin n) ℝ).transpose *
        (U : Matrix (Fin n) (Fin n) ℝ) = 1 := by
      rwa [← hU_star]
    calc (U : Matrix (Fin n) (Fin n) ℝ).transpose * A * (U : Matrix (Fin n) (Fin n) ℝ)
        = (U : Matrix (Fin n) (Fin n) ℝ).transpose *
            ((U : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal hA.eigenvalues *
              (U : Matrix (Fin n) (Fin n) ℝ).transpose) *
            (U : Matrix (Fin n) (Fin n) ℝ) := by rw [← hspec]
      _ = ((U : Matrix (Fin n) (Fin n) ℝ).transpose * (U : Matrix (Fin n) (Fin n) ℝ)) *
            Matrix.diagonal hA.eigenvalues *
            ((U : Matrix (Fin n) (Fin n) ℝ).transpose * (U : Matrix (Fin n) (Fin n) ℝ)) := by
            simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal hA.eigenvalues := by
            rw [h1, Matrix.one_mul, Matrix.mul_one]

/-- Canonical `MergeSolver` solving both leaf subproblems and internal secular problems via
`symmetricMatrixSolve`. -/
noncomputable def canonicalMergeSolver : MergeSolver where
  leafSolve _ _ mat := symmetricMatrixSolve mat
  mergeSolve _ P := symmetricMatrixSolve (secularMatrix P)

@[simp, grind =] theorem canonicalMergeSolver_leafSolve (n : ℕ) (hn : 0 < n)
    (mat : Matrix (Fin n) (Fin n) ℝ) :
    canonicalMergeSolver.leafSolve n hn mat = symmetricMatrixSolve mat := by rfl

@[simp, grind =] theorem canonicalMergeSolver_mergeSolve (K : ℕ) (P : SecularProblem K) :
    canonicalMergeSolver.mergeSolve K P = symmetricMatrixSolve (secularMatrix P) := by rfl

/-- Predicate asserting that every leaf matrix in a `MergeTree` is real symmetric
(`Matrix.IsHermitian`). -/
def MergeTree.AllLeavesSymmetric : MergeTree → Prop
  | .leaf _ _ mat => mat.IsHermitian
  | .node left right _ => left.AllLeavesSymmetric ∧ right.AllLeavesSymmetric

@[simp, grind =] theorem MergeTree.allLeavesSymmetric_leaf (n : ℕ) (hn : 0 < n)
    (mat : Matrix (Fin n) (Fin n) ℝ) :
    (MergeTree.leaf n hn mat).AllLeavesSymmetric ↔ mat.IsHermitian := by rfl

@[simp, grind =] theorem MergeTree.allLeavesSymmetric_node (left right : MergeTree) (rho : ℝ) :
    (MergeTree.node left right rho).AllLeavesSymmetric ↔
      left.AllLeavesSymmetric ∧ right.AllLeavesSymmetric := by rfl

/-- On every `MergeTree` with symmetric leaf blocks, `canonicalMergeSolver` satisfies
`IsExactOrthogonalSolver`. -/
theorem canonicalMergeSolver_isExact :
    ∀ t : MergeTree, t.AllLeavesSymmetric → IsExactOrthogonalSolver canonicalMergeSolver t
  | .leaf _ _ _, h => symmetricMatrixSolve_spec h
  | .node left right rho, ⟨hL, hR⟩ =>
      ⟨canonicalMergeSolver_isExact left hL,
        canonicalMergeSolver_isExact right hR,
        symmetricMatrixSolve_spec
          (secularMatrix_isHermitian (convNodeSecularProblem canonicalMergeSolver left right rho))⟩

/-- Unconditional spectral correctness of boundary-row divide-and-conquer under
`canonicalMergeSolver`: for every `MergeTree` with symmetric leaves, `(convDC canonicalMergeSolver
t).2` is orthogonal, `brDCEigenvalues canonicalMergeSolver t` equals `(convDC canonicalMergeSolver
t).1`, and `t.toMatrix 1` is orthogonally diagonalized by `brDCEigenvalues canonicalMergeSolver t`.
-/
theorem canonical_brDCEigenvalues_spectral_correct (t : MergeTree) (h : t.AllLeavesSymmetric) :
    (convDC canonicalMergeSolver t).2 ∈ Matrix.orthogonalGroup (Fin t.size) ℝ ∧
      brDCEigenvalues canonicalMergeSolver t = (convDC canonicalMergeSolver t).1 ∧
      t.toMatrix 1 =
        (convDC canonicalMergeSolver t).2 *
          Matrix.diagonal (brDCEigenvalues canonicalMergeSolver t) *
          (convDC canonicalMergeSolver t).2.transpose := by
  have hexact := canonicalMergeSolver_isExact t h
  exact ⟨(convDC_spectral_correct canonicalMergeSolver t hexact).1,
    brDCEigenvalues_eq_convDC canonicalMergeSolver t,
    brDCEigenvalues_spectral_correct canonicalMergeSolver t hexact⟩

/-- Predicate asserting that every leaf matrix in a `MergeTree` is tridiagonal
(`Matrix.IsTridiagonal`). -/
def MergeTree.AllLeavesTridiagonal : MergeTree → Prop
  | .leaf _ _ mat => mat.IsTridiagonal
  | .node left right _ => left.AllLeavesTridiagonal ∧ right.AllLeavesTridiagonal

@[simp, grind =] theorem MergeTree.allLeavesTridiagonal_leaf (n : ℕ) (hn : 0 < n)
    (mat : Matrix (Fin n) (Fin n) ℝ) :
    (MergeTree.leaf n hn mat).AllLeavesTridiagonal ↔ mat.IsTridiagonal := by rfl

@[simp, grind =] theorem MergeTree.allLeavesTridiagonal_node (left right : MergeTree) (rho : ℝ) :
    (MergeTree.node left right rho).AllLeavesTridiagonal ↔
      left.AllLeavesTridiagonal ∧ right.AllLeavesTridiagonal := by rfl

/-- Every `MergeTree` whose leaf matrices are tridiagonal represents a tridiagonal global matrix
`t.toMatrix signL`. -/
theorem MergeTree.toMatrix_isTridiagonal (signL : ℝ := 1) :
    ∀ t : MergeTree, t.AllLeavesTridiagonal → (t.toMatrix signL).IsTridiagonal
  | .leaf _ _ _, h => by
      rw [MergeTree.toMatrix_leaf]
      exact h
  | .node left right rho, ⟨hL, hR⟩ => by
      rw [MergeTree.toMatrix_node]
      exact dcSplitMatrix_isTridiagonal left.pos_size right.pos_size
        (left.toMatrix_isTridiagonal signL hL) (right.toMatrix_isTridiagonal signL hR) rho signL

/-- Every `MergeTree` whose leaf matrices are real symmetric represents a real symmetric global
matrix `t.toMatrix signL`. -/
theorem MergeTree.toMatrix_isHermitian (signL : ℝ := 1) :
    ∀ t : MergeTree, t.AllLeavesSymmetric → (t.toMatrix signL).IsHermitian
  | .leaf _ _ _, h => by
      rw [MergeTree.toMatrix_leaf]
      exact h
  | .node left right rho, ⟨hL, hR⟩ => by
      rw [MergeTree.toMatrix_node]
      exact dcSplitMatrix_isHermitian left.pos_size right.pos_size
        (left.toMatrix_isHermitian signL hL) (right.toMatrix_isHermitian signL hR) rho signL

end SpectralCorrectness

end Papers.arxiv_2605_26599
