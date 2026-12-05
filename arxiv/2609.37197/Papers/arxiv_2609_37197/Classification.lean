module

public import Papers.arxiv_2609_37197.NonsymmetricRankOne
public import Papers.arxiv_2609_37197.SymmetricRankOne

/-!
# Classification of Rank-One $Q_0$ Multiplicative Maps and Sharpness Examples

This module completes the characterization of the $Q_0$-property within the family of rank-one
multiplicative maps $M_A(X) = A X A^\top$ on `Matrix.SymmFrobenius n` and formalizes the explicit
$3 \times 3$ illustrative and counterexample benchmarks:

1. **Complete rank-one $Q_0$ classification**: for a rank-one real matrix `A : Matrix n n ℝ`, the
   multiplicative map `Papers.arxiv_2609_37197.multiplicativeMap A` possesses the $Q_0$-property
   (`Papers.arxiv_2609_37197.HasQ0Property`) if and only if `A` is symmetric
   (`Papers.arxiv_2609_37197.hasQ0Property_multiplicativeMap_iff_isSymm_of_rank_eq_one`),
   equivalently if and only if $M_A = M_{u u^\top}$ for some nonzero vector `u : n → ℝ`
   (`hasQ0Property_multiplicativeMap_iff_exists_vecMulVec_self_of_rank_eq_one`),
   and for nonzero outer products `A = Matrix.vecMulVec x y` if and only if `x` and `y` are
   linearly dependent
   (`Papers.arxiv_2609_37197.hasQ0Property_multiplicativeMap_vecMulVec_iff_not_linearIndependent`).
   In dimension `2 ≤ Fintype.card n`, every symmetric rank-one multiplicative map has the
   $Q_0$-property while failing the $Q$-property (see
   `hasQ0Property_and_not_hasQProperty_multiplicativeMap_of_isSymm_of_rank_eq_one`).
2. **Illustrative $3 \times 3$ semidefinite pencil and joint non-vacuity**: for the singular
   indefinite symmetric matrix `Papers.arxiv_2609_37197.sivakumarSDPMatrix` and vector
   `Papers.arxiv_2609_37197.sivakumarSDPVec`, evaluating $u^\top Q^\dagger u = u^\top x = -2$ via
   the particular solution `Papers.arxiv_2609_37197.sivakumarSDPSol` avoids computing $Q^\dagger$
   explicitly and yields the feasible ray $\Gamma_{Q, u} = [1/2, \infty)$, the leading $2 \times 2$
   minor determinant $6 \lambda - 3$, positive semidefiniteness at $\lambda_0 = 1/2$, a unique
   negative eigenvalue of `Q`, and the explicit Moore–Penrose solution to
   $\mathrm{SDLCP}(M_{u u^\top}, Q)$.
3. **Rank-two symmetric singular counterexample**: for the diagonal symmetric rank-two singular
   matrix `Papers.arxiv_2609_37197.sivakumarRankTwoMatrix` ($\mathrm{diag}(1, -1, 0)$) and
   symmetric data `Papers.arxiv_2609_37197.sivakumarRankTwoQ`, the problem $\mathrm{SDLCP}(M_A, Q)$
   is feasible at `Papers.arxiv_2609_37197.sivakumarRankTwoFeasiblePt` yet admits no complementary
   solution (`Papers.arxiv_2609_37197.not_isSDLCPSolvable_sivakumarRankTwo`), proving that the
   symmetric rank-one $Q_0$ theorem does not extend to symmetric singular matrices of rank `2`
   (`Papers.arxiv_2609_37197.not_hasQ0Property_sivakumarRankTwo`,
   `Papers.arxiv_2609_37197.exists_isSymm_not_isUnit_rank_two_not_hasQ0Property`).

## Main declarations

All declarations are placed in `namespace Papers.arxiv_2609_37197`:

- **Rank-one $Q_0$ classification**:
  `hasQ0Property_multiplicativeMap_iff_isSymm_of_rank_eq_one`,
  `hasQ0Property_multiplicativeMap_iff_exists_vecMulVec_self_of_rank_eq_one`,
  `hasQ0Property_multiplicativeMap_vecMulVec_iff_not_linearIndependent`,
  `hasQ0Property_and_not_hasQProperty_multiplicativeMap_of_isSymm_of_rank_eq_one`.
- **Illustrative $3 \times 3$ semidefinite program and SDLCP witness**:
  `sivakumarSDPMatrix`, `sivakumarSDPMatrix_def`, `sivakumarSDPMatrix_apply`,
  `sivakumarSDPVec`, `sivakumarSDPVec_def`, `sivakumarSDPVec_apply`,
  `sivakumarSDPSol`, `sivakumarSDPSol_def`, `sivakumarSDPSol_apply`,
  `isSymm_sivakumarSDPMatrix`, `not_posSemidef_sivakumarSDPMatrix`,
  `sivakumarSDPVec_ne_zero`, `sivakumarSDPMatrix_mulVec_sol`,
  `dotProduct_pinv_sivakumarSDPVec`, `sivakumarSDPMatrix_add_smul`,
  `det_leadingMinor_sivakumarSDPMatrix_add_smul`, `sivakumarSDPMatrix_add_half_smul`,
  `posSemidef_sivakumarSDPMatrix_add_half_smul`,
  `nonempty_rankOneFeasibleRay_sivakumarSDPMatrix`,
  `isLeast_rankOneFeasibleRay_sivakumarSDPMatrix`,
  `rankOneFeasibleRay_sivakumarSDPMatrix_eq_Ici`,
  `existsUnique_neg_eigenvalue_sivakumarSDPMatrix`, `sivakumarSDPSymmQ`,
  `sivakumarSDPSymmQ_def`, `toMatrix_sivakumarSDPSymmQ`,
  `isSDLCPFeasible_sivakumarSDP`, `isSDLCPSolution_sivakumarSDP`.
- **Rank-two symmetric singular counterexample**:
  `sivakumarRankTwoMatrix`, `sivakumarRankTwoMatrix_def`,
  `sivakumarRankTwoMatrix_apply`, `isSymm_sivakumarRankTwoMatrix`,
  `det_sivakumarRankTwoMatrix`, `not_isUnit_sivakumarRankTwoMatrix`,
  `rank_sivakumarRankTwoMatrix`, `sivakumarRankTwoQ`,
  `sivakumarRankTwoQ_def`, `toMatrix_sivakumarRankTwoQ`,
  `sivakumarRankTwoFeasiblePt`, `sivakumarRankTwoFeasiblePt_def`,
  `toMatrix_sivakumarRankTwoFeasiblePt`,
  `toMatrix_multiplicativeMap_sivakumarRankTwoMatrix`,
  `toMatrix_multiplicativeMap_sivakumarRankTwoMatrix_add_Q`,
  `toMatrix_sivakumarRankTwo_slack_feasiblePt`,
  `isSDLCPFeasiblePt_sivakumarRankTwo`,
  `isSDLCPFeasible_sivakumarRankTwo`,
  `not_isSDLCPSolvable_sivakumarRankTwo`,
  `not_hasQ0Property_sivakumarRankTwo`,
  `exists_isSymm_not_isUnit_rank_two_not_hasQ0Property`.

## Source correspondence

- `arXiv:2609.37197v1`, Abstract, Section 1 ("Introduction"), and Subsection 2.3 summary:
  `hasQ0Property_multiplicativeMap_iff_isSymm_of_rank_eq_one`,
  `hasQ0Property_multiplicativeMap_iff_exists_vecMulVec_self_of_rank_eq_one`,
  `hasQ0Property_multiplicativeMap_vecMulVec_iff_not_linearIndependent`,
  `hasQ0Property_and_not_hasQProperty_multiplicativeMap_of_isSymm_of_rank_eq_one`.
- `arXiv:2609.37197v1`, Section 4 illustrative example (Example 4.1):
  `sivakumarSDPMatrix`, `sivakumarSDPVec`, `sivakumarSDPSol`, `isSymm_sivakumarSDPMatrix`,
  `not_posSemidef_sivakumarSDPMatrix`, `sivakumarSDPVec_ne_zero`,
  `sivakumarSDPMatrix_mulVec_sol`, `dotProduct_pinv_sivakumarSDPVec`,
  `sivakumarSDPMatrix_add_smul`, `det_leadingMinor_sivakumarSDPMatrix_add_smul`,
  `sivakumarSDPMatrix_add_half_smul`, `posSemidef_sivakumarSDPMatrix_add_half_smul`,
  `nonempty_rankOneFeasibleRay_sivakumarSDPMatrix`,
  `isLeast_rankOneFeasibleRay_sivakumarSDPMatrix`,
  `rankOneFeasibleRay_sivakumarSDPMatrix_eq_Ici`,
  `existsUnique_neg_eigenvalue_sivakumarSDPMatrix`, `sivakumarSDPSymmQ`,
  `isSDLCPFeasible_sivakumarSDP`, `isSDLCPSolution_sivakumarSDP`.
- `arXiv:2609.37197v1`, Section 4 rank-two counterexample (Example 4.2, `\label{counter1}`):
  `sivakumarRankTwoMatrix`, `isSymm_sivakumarRankTwoMatrix`, `det_sivakumarRankTwoMatrix`,
  `not_isUnit_sivakumarRankTwoMatrix`, `rank_sivakumarRankTwoMatrix`, `sivakumarRankTwoQ`,
  `sivakumarRankTwoFeasiblePt`, `toMatrix_multiplicativeMap_sivakumarRankTwoMatrix`,
  `toMatrix_multiplicativeMap_sivakumarRankTwoMatrix_add_Q`,
  `toMatrix_sivakumarRankTwo_slack_feasiblePt`, `isSDLCPFeasiblePt_sivakumarRankTwo`,
  `isSDLCPFeasible_sivakumarRankTwo`, `not_isSDLCPSolvable_sivakumarRankTwo`,
  `not_hasQ0Property_sivakumarRankTwo`, `exists_isSymm_not_isUnit_rank_two_not_hasQ0Property`.
-/

@[expose] public section

namespace Papers.arxiv_2609_37197

open Matrix Complementarity

/-! ### Complete characterization of rank-one $Q_0$ multiplicative maps -/

section RankOneClassification

variable {n : Type*} [Fintype n]

/-- For any rank-one real matrix `A : Matrix n n ℝ`, the multiplicative map
$M_A(X) = A X A^\top$ on `Matrix.SymmFrobenius n` has the $Q_0$-property if and only if `A` is
symmetric. -/
theorem hasQ0Property_multiplicativeMap_iff_isSymm_of_rank_eq_one {A : Matrix n n ℝ}
    (hA_rank : A.rank = 1) :
    HasQ0Property (multiplicativeMap A) ↔ A.IsSymm :=
  ⟨fun hQ0 ↦ by_contra fun hnot ↦
      not_hasQ0Property_multiplicativeMap_of_rank_eq_one_of_not_isSymm hA_rank hnot hQ0,
    fun hsymm ↦ hasQ0Property_multiplicativeMap_of_isSymm_of_rank_eq_one hsymm hA_rank⟩

/-- Within the family of rank-one multiplicative maps (`A.rank = 1`), $M_A$ has the $Q_0$-property
if and only if $M_A = M_{u u^\top}$ for some nonzero vector `u : n → ℝ`. -/
theorem hasQ0Property_multiplicativeMap_iff_exists_vecMulVec_self_of_rank_eq_one
    {A : Matrix n n ℝ} (hA_rank : A.rank = 1) :
    HasQ0Property (multiplicativeMap A) ↔
      ∃ u : n → ℝ, u ≠ 0 ∧
        multiplicativeMap A = multiplicativeMap (Matrix.vecMulVec u u) := by
  refine ⟨fun hQ0 ↦ ?_, fun ⟨u, _, hmap⟩ ↦ ?_⟩
  · have hsymm : A.IsSymm :=
      (hasQ0Property_multiplicativeMap_iff_isSymm_of_rank_eq_one hA_rank).mp hQ0
    obtain ⟨u, hu, rfl | rfl⟩ :=
      IsSymm.exists_eq_vecMulVec_or_neg_of_rank_eq_one hsymm hA_rank
    · exact ⟨u, hu, rfl⟩
    · exact ⟨u, hu, multiplicativeMap_neg _⟩
  · rw [hmap]
    exact hasQ0Property_multiplicativeMap_vecMulVec_self u

/-- For nonzero vectors `x, y : n → ℝ`, the rank-one multiplicative map $M_{x y^\top}$ possesses the
$Q_0$-property if and only if `x` and `y` are linearly dependent over `ℝ`. -/
theorem hasQ0Property_multiplicativeMap_vecMulVec_iff_not_linearIndependent
    {x y : n → ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    HasQ0Property (multiplicativeMap (Matrix.vecMulVec x y)) ↔
      ¬ LinearIndependent ℝ ![x, y] := by
  rw [hasQ0Property_multiplicativeMap_iff_isSymm_of_rank_eq_one
    (rank_vecMulVec_of_ne_zero hx hy),
    isSymm_vecMulVec_iff_not_linearIndependent hx hy]

/-- In dimension `2 ≤ Fintype.card n`, every symmetric rank-one matrix `A` gives a multiplicative
map $M_A$ that possesses the $Q_0$-property while failing to possess the $Q$-property. -/
theorem hasQ0Property_and_not_hasQProperty_multiplicativeMap_of_isSymm_of_rank_eq_one
    {A : Matrix n n ℝ} (hA_symm : A.IsSymm) (hA_rank : A.rank = 1) (hn : 2 ≤ Fintype.card n) :
    HasQ0Property (multiplicativeMap A) ∧ ¬ HasQProperty (multiplicativeMap A) :=
  ⟨hasQ0Property_multiplicativeMap_of_isSymm_of_rank_eq_one hA_symm hA_rank,
    not_hasQProperty_multiplicativeMap_of_rank_eq_one hA_rank hn⟩

end RankOneClassification

/-! ### Illustrative $3 \times 3$ semidefinite pencil and joint non-vacuity on `Fin 3` -/

section SivakumarSDPExample

/-- The $3 \times 3$ singular indefinite symmetric matrix
$Q = \begin{pmatrix} 1 & 2 & 1 \\ 2 & 1 & 1 \\ 1 & 1 & 2/3 \end{pmatrix}$ used to illustrate the
Moore–Penrose feasible-ray minimization formula without computing $Q^\dagger$ explicitly. -/
noncomputable def sivakumarSDPMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, 2, 1], ![2, 1, 1], ![1, 1, 2 / 3]]
/-- Definitional matrix formula for `sivakumarSDPMatrix`. -/
theorem sivakumarSDPMatrix_def :
    sivakumarSDPMatrix = Matrix.of ![![(1 : ℝ), 2, 1], ![2, 1, 1], ![1, 1, 2 / 3]] := rfl
/-- Entrywise evaluation of `sivakumarSDPMatrix`. -/
@[simp, grind =] theorem sivakumarSDPMatrix_apply (i j : Fin 3) :
    sivakumarSDPMatrix i j = ![![(1 : ℝ), 2, 1], ![2, 1, 1], ![1, 1, 2 / 3]] i j := rfl

/-- The rank-one perturbation vector $u = (1, 5, 2)^\top$ paired with `sivakumarSDPMatrix`. -/
def sivakumarSDPVec : Fin 3 → ℝ := ![1, 5, 2]
/-- Definitional formula for `sivakumarSDPVec`. -/
theorem sivakumarSDPVec_def : sivakumarSDPVec = ![(1 : ℝ), 5, 2] := rfl
/-- Coordinatewise evaluation of `sivakumarSDPVec`. -/
@[simp, grind =] theorem sivakumarSDPVec_apply (i : Fin 3) :
    sivakumarSDPVec i = ![(1 : ℝ), 5, 2] i := rfl

/-- Particular solution $x = (4, 0, -3)^\top$ to `sivakumarSDPMatrix *ᵥ x = sivakumarSDPVec`. -/
def sivakumarSDPSol : Fin 3 → ℝ := ![4, 0, -3]
/-- Definitional formula for `sivakumarSDPSol`. -/
theorem sivakumarSDPSol_def : sivakumarSDPSol = ![(4 : ℝ), 0, -3] := rfl
/-- Coordinatewise evaluation of `sivakumarSDPSol`. -/
@[simp, grind =] theorem sivakumarSDPSol_apply (i : Fin 3) :
    sivakumarSDPSol i = ![(4 : ℝ), 0, -3] i := rfl

/-- `sivakumarSDPMatrix` is symmetric. -/
theorem isSymm_sivakumarSDPMatrix : sivakumarSDPMatrix.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num

/-- `sivakumarSDPMatrix` is not positive semidefinite (witnessed on $(1, -1, 0)^\top$). -/
theorem not_posSemidef_sivakumarSDPMatrix : ¬ sivakumarSDPMatrix.PosSemidef := by
  intro hpsd
  have hnn := hpsd.dotProduct_mulVec_nonneg ![(1 : ℝ), -1, 0]
  norm_num [mulVec, dotProduct, Fin.sum_univ_three] at hnn

/-- The perturbation vector `sivakumarSDPVec` is nonzero. -/
theorem sivakumarSDPVec_ne_zero : sivakumarSDPVec ≠ 0 := by
  intro h0
  have h00 : sivakumarSDPVec 0 = 0 := congrFun h0 0
  norm_num at h00

/-- `sivakumarSDPSol` solves `sivakumarSDPMatrix *ᵥ sivakumarSDPSol = sivakumarSDPVec`. -/
theorem sivakumarSDPMatrix_mulVec_sol :
    sivakumarSDPMatrix *ᵥ sivakumarSDPSol = sivakumarSDPVec := by
  ext i
  fin_cases i <;> norm_num [mulVec, dotProduct, Fin.sum_univ_three]

/-- Via `IsSymm.dotProduct_pinv_mulVec_of_mulVec_eq` and the particular solution
`sivakumarSDPSol`, the Moore–Penrose quadratic form $u^\top Q^\dagger u$ equals `-2`. -/
theorem dotProduct_pinv_sivakumarSDPVec :
    sivakumarSDPVec ⬝ᵥ (sivakumarSDPMatrix.pinv *ᵥ sivakumarSDPVec) = -2 := by
  rw [IsSymm.dotProduct_pinv_mulVec_of_mulVec_eq isSymm_sivakumarSDPMatrix
    sivakumarSDPMatrix_mulVec_sol]
  norm_num [dotProduct, Fin.sum_univ_three]

/-- Explicit $3 \times 3$ entry formula for the rank-one pencil $Q + r u u^\top$. -/
theorem sivakumarSDPMatrix_add_smul (r : ℝ) :
    sivakumarSDPMatrix + r • Matrix.vecMulVec sivakumarSDPVec sivakumarSDPVec =
      Matrix.of ![![1 + r, 2 + 5 * r, 1 + 2 * r],
        ![2 + 5 * r, 1 + 25 * r, 1 + 10 * r],
        ![1 + 2 * r, 1 + 10 * r, 2 / 3 + 4 * r]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [vecMulVec_apply] <;> ring

/-- The leading $2 \times 2$ principal submatrix of $Q + r u u^\top$ has determinant $6 r - 3$. -/
theorem det_leadingMinor_sivakumarSDPMatrix_add_smul (r : ℝ) :
    (Matrix.submatrix (sivakumarSDPMatrix + r • Matrix.vecMulVec sivakumarSDPVec sivakumarSDPVec)
      Fin.castSucc Fin.castSucc).det = 6 * r - 3 := by
  rw [sivakumarSDPMatrix_add_smul, det_fin_two]
  simp only [submatrix_apply, Fin.castSucc_zero, Fin.castSucc_one, of_apply, cons_val_zero,
    cons_val_one]
  ring

/-- Exact $3 \times 3$ matrix evaluation of $Q + \frac{1}{2} u u^\top$ at the optimal scalar
$r = 1 / 2$. -/
theorem sivakumarSDPMatrix_add_half_smul :
    sivakumarSDPMatrix + (1 / 2 : ℝ) • Matrix.vecMulVec sivakumarSDPVec sivakumarSDPVec =
      Matrix.of ![![3 / 2, 9 / 2, 2], ![9 / 2, 27 / 2, 6], ![2, 6, 8 / 3]] := by
  rw [sivakumarSDPMatrix_add_smul]; ext i j; fin_cases i <;> fin_cases j <;> norm_num

/-- At $r = 1 / 2$, the pencil matrix $Q + \frac{1}{2} u u^\top$ factors as
$\frac{1}{6} (3, 9, 4)^\top (3, 9, 4)$ and is therefore positive semidefinite. -/
theorem posSemidef_sivakumarSDPMatrix_add_half_smul :
    (sivakumarSDPMatrix +
      (1 / 2 : ℝ) • Matrix.vecMulVec sivakumarSDPVec sivakumarSDPVec).PosSemidef := by
  have hfac : sivakumarSDPMatrix +
      (1 / 2 : ℝ) • Matrix.vecMulVec sivakumarSDPVec sivakumarSDPVec =
      (1 / 6 : ℝ) • (SymmFrobenius.outerSelf (WithLp.toLp 2 ![(3 : ℝ), 9, 4])).toMatrix := by
    rw [sivakumarSDPMatrix_add_half_smul]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [SymmFrobenius.toMatrix_outerSelf_apply]
  rw [hfac]
  exact (SymmFrobenius.posSemidef_toMatrix_outerSelf _).smul (by norm_num)

/-- Joint intended-domain non-vacuity on `Fin 3`: `rankOneFeasibleRay sivakumarSDPMatrix
sivakumarSDPVec` is nonempty (witnessed by `1 / 2`), simultaneously satisfying `IsSymm`,
`¬ PosSemidef`, `u ≠ 0`, and feasible-ray nonemptiness. -/
theorem nonempty_rankOneFeasibleRay_sivakumarSDPMatrix :
    (rankOneFeasibleRay sivakumarSDPMatrix sivakumarSDPVec).Nonempty :=
  ⟨1 / 2, mem_rankOneFeasibleRay_iff.mpr
    (by rw [add_comm]; exact posSemidef_sivakumarSDPMatrix_add_half_smul)⟩

/-- `1 / 2` is the least element of `rankOneFeasibleRay sivakumarSDPMatrix sivakumarSDPVec`. -/
theorem isLeast_rankOneFeasibleRay_sivakumarSDPMatrix :
    IsLeast (rankOneFeasibleRay sivakumarSDPMatrix sivakumarSDPVec) (1 / 2) := by
  have hleast := isLeast_rankOneFeasibleRay isSymm_sivakumarSDPMatrix
    not_posSemidef_sivakumarSDPMatrix nonempty_rankOneFeasibleRay_sivakumarSDPMatrix
  rwa [dotProduct_pinv_sivakumarSDPVec, show (-1 : ℝ) / -2 = 1 / 2 by norm_num] at hleast

/-- Closed-ray identification $\Gamma_{Q, u} = [1/2, \infty)$ for `sivakumarSDPMatrix` and
`sivakumarSDPVec`. -/
theorem rankOneFeasibleRay_sivakumarSDPMatrix_eq_Ici :
    rankOneFeasibleRay sivakumarSDPMatrix sivakumarSDPVec = Set.Ici (1 / 2) := by
  rw [rankOneFeasibleRay_eq_Ici isSymm_sivakumarSDPMatrix not_posSemidef_sivakumarSDPMatrix
    nonempty_rankOneFeasibleRay_sivakumarSDPMatrix, dotProduct_pinv_sivakumarSDPVec]
  norm_num

/-- `sivakumarSDPMatrix` has a unique negative eigenvalue in its indexed spectral family on
`Fin 3`. -/
theorem existsUnique_neg_eigenvalue_sivakumarSDPMatrix :
    ∃! i : Fin 3, (Matrix.isHermitian_iff_isSymm.mpr isSymm_sivakumarSDPMatrix).eigenvalues i < 0 :=
  existsUnique_neg_eigenvalue_index_of_rankOneFeasibleRay_nonempty isSymm_sivakumarSDPMatrix
    not_posSemidef_sivakumarSDPMatrix nonempty_rankOneFeasibleRay_sivakumarSDPMatrix

end SivakumarSDPExample

section SivakumarSDPSDLCP

/-- `sivakumarSDPMatrix` bundled in `Matrix.SymmFrobenius (Fin 3)`. -/
noncomputable def sivakumarSDPSymmQ : Matrix.SymmFrobenius (Fin 3) :=
  Matrix.SymmFrobenius.ofIsSymm sivakumarSDPMatrix isSymm_sivakumarSDPMatrix
/-- Definitional expansion of `sivakumarSDPSymmQ`. -/
theorem sivakumarSDPSymmQ_def :
    sivakumarSDPSymmQ =
      Matrix.SymmFrobenius.ofIsSymm sivakumarSDPMatrix isSymm_sivakumarSDPMatrix := rfl
/-- Underlying matrix of `sivakumarSDPSymmQ`. -/
@[simp, grind =] theorem toMatrix_sivakumarSDPSymmQ :
    sivakumarSDPSymmQ.toMatrix = sivakumarSDPMatrix :=
  Matrix.SymmFrobenius.toMatrix_ofIsSymm _ _

/-- The semidefinite linear complementarity problem $\mathrm{SDLCP}(M_{u u^\top}, Q)$ associated
with `sivakumarSDPVec` and `sivakumarSDPSymmQ` is feasible on `Fin 3`. -/
theorem isSDLCPFeasible_sivakumarSDP :
    IsSDLCPFeasible
      (multiplicativeMap (Matrix.vecMulVec sivakumarSDPVec sivakumarSDPVec))
      sivakumarSDPSymmQ := by
  rw [isSDLCPFeasible_iff]
  let X : Matrix.SymmFrobenius (Fin 3) :=
    (1 / 2 : ℝ) • Matrix.SymmFrobenius.outerSelf (WithLp.toLp 2 ![(1 : ℝ), 0, 0])
  refine ⟨X, isSDLCPFeasiblePt_iff.mpr ⟨?_, ?_⟩⟩
  · rw [show X.toMatrix =
        (1 / 2 : ℝ) • (Matrix.SymmFrobenius.outerSelf (WithLp.toLp 2 ![(1 : ℝ), 0, 0])).toMatrix
      from map_smul _ _ _]
    exact (Matrix.SymmFrobenius.posSemidef_toMatrix_outerSelf _).smul (by norm_num)
  · have hquad : sivakumarSDPVec ⬝ᵥ (X.toMatrix *ᵥ sivakumarSDPVec) = 1 / 2 := by
      norm_num [X, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Matrix.SymmFrobenius.toMatrix_outerSelf_apply]
    rw [map_add, toMatrix_multiplicativeMap_vecMulVec, hquad,
      toMatrix_sivakumarSDPSymmQ, add_comm]
    exact posSemidef_sivakumarSDPMatrix_add_half_smul

/-- Explicit complementary solution
$X_0 = \frac{1}{8} (Q^\dagger u)(Q^\dagger u)^\top$ to $\mathrm{SDLCP}(M_{u u^\top}, Q)$ for
`sivakumarSDPVec` and `sivakumarSDPSymmQ`, obtained from
`isSDLCPSolution_multiplicativeMap_vecMulVec_self_pinv` with $\lambda_0 = 1/2$. -/
theorem isSDLCPSolution_sivakumarSDP :
    IsSDLCPSolution
      (multiplicativeMap (Matrix.vecMulVec sivakumarSDPVec sivakumarSDPVec))
      sivakumarSDPSymmQ
      ((1 / 8 : ℝ) • Matrix.SymmFrobenius.outerSelf
        (WithLp.toLp 2 (sivakumarSDPMatrix.pinv *ᵥ sivakumarSDPVec))) := by
  have hQ_not_psd : ¬ sivakumarSDPSymmQ.toMatrix.PosSemidef := by
    rw [toMatrix_sivakumarSDPSymmQ]
    exact not_posSemidef_sivakumarSDPMatrix
  have hsol := isSDLCPSolution_multiplicativeMap_vecMulVec_self_pinv hQ_not_psd
    isSDLCPFeasible_sivakumarSDP
  simpa only [toMatrix_sivakumarSDPSymmQ, dotProduct_pinv_sivakumarSDPVec,
    show ((-1 : ℝ) / -2) ^ 3 = 1 / 8 by norm_num] using hsol

end SivakumarSDPSDLCP

/-! ### Rank-two symmetric singular counterexample on `Fin 3` -/

section SivakumarRankTwoCounterexample

/-- The $3 \times 3$ diagonal symmetric singular matrix $A = \mathrm{diag}(1, -1, 0)$ of rank `2`
whose multiplicative map fails to satisfy the $Q_0$-property. -/
def sivakumarRankTwoMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, 0, 0], ![0, -1, 0], ![0, 0, 0]]
/-- Definitional matrix formula for `sivakumarRankTwoMatrix`. -/
theorem sivakumarRankTwoMatrix_def :
    sivakumarRankTwoMatrix = Matrix.of ![![(1 : ℝ), 0, 0], ![0, -1, 0], ![0, 0, 0]] := rfl
/-- Entrywise evaluation of `sivakumarRankTwoMatrix`. -/
@[simp, grind =] theorem sivakumarRankTwoMatrix_apply (i j : Fin 3) :
    sivakumarRankTwoMatrix i j = ![![(1 : ℝ), 0, 0], ![0, -1, 0], ![0, 0, 0]] i j := rfl

/-- `sivakumarRankTwoMatrix` is symmetric. -/
theorem isSymm_sivakumarRankTwoMatrix : sivakumarRankTwoMatrix.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num

/-- `sivakumarRankTwoMatrix` has determinant `0`. -/
theorem det_sivakumarRankTwoMatrix : sivakumarRankTwoMatrix.det = 0 := by
  rw [det_fin_three]; norm_num

/-- `sivakumarRankTwoMatrix` is singular (`¬ IsUnit`). -/
theorem not_isUnit_sivakumarRankTwoMatrix : ¬ IsUnit sivakumarRankTwoMatrix := by
  rw [isUnit_iff_isUnit_det, det_sivakumarRankTwoMatrix]; exact not_isUnit_zero

/-- `sivakumarRankTwoMatrix` has rank `2`. -/
theorem rank_sivakumarRankTwoMatrix : sivakumarRankTwoMatrix.rank = 2 := by
  let e : Fin 2 → Fin 3 → ℝ := ![![(1 : ℝ), 0, 0], ![0, 1, 0]]
  have hlin : LinearIndependent ℝ e := by
    rw [linearIndependent_fin2]
    simp only [e, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    refine ⟨fun h0 ↦ one_ne_zero (α := ℝ) (by simpa using congrFun h0 (1 : Fin 3)), fun a ha ↦ ?_⟩
    exact zero_ne_one (α := ℝ) (by simpa using congrFun ha (0 : Fin 3))
  have hrange : LinearMap.range sivakumarRankTwoMatrix.mulVecLin =
      Submodule.span ℝ (Set.range e) := by
    refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
    · rintro _ ⟨v, rfl⟩
      have hmv : sivakumarRankTwoMatrix.mulVecLin v = v 0 • e 0 + (-v 1) • e 1 := by
        ext i
        fin_cases i <;> norm_num [e, mulVecLin_apply, mulVec, dotProduct, Fin.sum_univ_three]
      rw [hmv]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
    · rintro _ ⟨k, rfl⟩
      fin_cases k
      · refine ⟨![1, 0, 0], ?_⟩
        ext i
        fin_cases i <;> norm_num [e, mulVecLin_apply, mulVec, dotProduct, Fin.sum_univ_three]
      · refine ⟨![0, -1, 0], ?_⟩
        ext i
        fin_cases i <;> norm_num [e, mulVecLin_apply, mulVec, dotProduct, Fin.sum_univ_three]
  rw [Matrix.rank, hrange, finrank_span_eq_card hlin, Fintype.card_fin]

/-- The indefinite symmetric data matrix
$Q = \begin{pmatrix} -1 & 2 & 0 \\ 2 & -1 & 0 \\ 0 & 0 & 1 \end{pmatrix}$ in
`Matrix.SymmFrobenius (Fin 3)` for the rank-two counterexample. -/
def sivakumarRankTwoQ : Matrix.SymmFrobenius (Fin 3) :=
  Matrix.SymmFrobenius.ofIsSymm (Matrix.of ![![(-1 : ℝ), 2, 0], ![2, -1, 0], ![0, 0, 1]])
    (by ext i j; fin_cases i <;> fin_cases j <;> norm_num)
/-- Definitional expansion of `sivakumarRankTwoQ`. -/
theorem sivakumarRankTwoQ_def :
    sivakumarRankTwoQ =
      Matrix.SymmFrobenius.ofIsSymm (Matrix.of ![![(-1 : ℝ), 2, 0], ![2, -1, 0], ![0, 0, 1]])
        (by ext i j; fin_cases i <;> fin_cases j <;> norm_num) := rfl
/-- Underlying $3 \times 3$ matrix of `sivakumarRankTwoQ`. -/
@[simp, grind =] theorem toMatrix_sivakumarRankTwoQ :
    sivakumarRankTwoQ.toMatrix = Matrix.of ![![(-1 : ℝ), 2, 0], ![2, -1, 0], ![0, 0, 1]] :=
  Matrix.SymmFrobenius.toMatrix_ofIsSymm _ _

/-- The positive semidefinite witness
$X_0 = \begin{pmatrix} 5 & 2 & 0 \\ 2 & 5 & 0 \\ 0 & 0 & 0 \end{pmatrix}$ establishing feasibility
of $\mathrm{SDLCP}(M_A, Q)$ in the rank-two counterexample. -/
def sivakumarRankTwoFeasiblePt : Matrix.SymmFrobenius (Fin 3) :=
  Matrix.SymmFrobenius.ofIsSymm (Matrix.of ![![(5 : ℝ), 2, 0], ![2, 5, 0], ![0, 0, 0]])
    (by ext i j; fin_cases i <;> fin_cases j <;> norm_num)
/-- Definitional expansion of `sivakumarRankTwoFeasiblePt`. -/
theorem sivakumarRankTwoFeasiblePt_def :
    sivakumarRankTwoFeasiblePt =
      Matrix.SymmFrobenius.ofIsSymm (Matrix.of ![![(5 : ℝ), 2, 0], ![2, 5, 0], ![0, 0, 0]])
        (by ext i j; fin_cases i <;> fin_cases j <;> norm_num) := rfl
/-- Underlying $3 \times 3$ matrix of `sivakumarRankTwoFeasiblePt`. -/
@[simp, grind =] theorem toMatrix_sivakumarRankTwoFeasiblePt :
    sivakumarRankTwoFeasiblePt.toMatrix = Matrix.of ![![(5 : ℝ), 2, 0], ![2, 5, 0], ![0, 0, 0]] :=
  Matrix.SymmFrobenius.toMatrix_ofIsSymm _ _

/-- Explicit block action of $M_A(X) = A X A^\top$ for `A = sivakumarRankTwoMatrix` and any
`X : Matrix.SymmFrobenius (Fin 3)`. -/
theorem toMatrix_multiplicativeMap_sivakumarRankTwoMatrix (X : Matrix.SymmFrobenius (Fin 3)) :
    (multiplicativeMap sivakumarRankTwoMatrix X).toMatrix =
      Matrix.of ![![X.toMatrix 0 0, -X.toMatrix 0 1, 0],
        ![-X.toMatrix 0 1, X.toMatrix 1 1, 0], ![0, 0, 0]] := by
  rw [toMatrix_multiplicativeMap]
  have h10 : X.toMatrix 1 0 = X.toMatrix 0 1 := X.toMatrix_apply_comm 1 0
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, h10]

/-- Explicit matrix formula for the slack $W = M_A(X) + Q$ in the rank-two counterexample. -/
theorem toMatrix_multiplicativeMap_sivakumarRankTwoMatrix_add_Q
    (X : Matrix.SymmFrobenius (Fin 3)) :
    (multiplicativeMap sivakumarRankTwoMatrix X +
      sivakumarRankTwoQ).toMatrix =
      Matrix.of ![![X.toMatrix 0 0 - 1, -X.toMatrix 0 1 + 2, 0],
        ![-X.toMatrix 0 1 + 2, X.toMatrix 1 1 - 1, 0], ![0, 0, 1]] := by
  rw [map_add, toMatrix_multiplicativeMap_sivakumarRankTwoMatrix, toMatrix_sivakumarRankTwoQ]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- At `X₀ = sivakumarRankTwoFeasiblePt`, the slack matrix $W_0 = M_A(X_0) + Q$ evaluates to
$\mathrm{diag}(4, 4, 1)$. -/
theorem toMatrix_sivakumarRankTwo_slack_feasiblePt :
    (multiplicativeMap sivakumarRankTwoMatrix sivakumarRankTwoFeasiblePt +
      sivakumarRankTwoQ).toMatrix =
      Matrix.of ![![4, 0, 0], ![0, 4, 0], ![0, 0, 1]] := by
  rw [toMatrix_multiplicativeMap_sivakumarRankTwoMatrix_add_Q, toMatrix_sivakumarRankTwoFeasiblePt]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num

/-- `sivakumarRankTwoFeasiblePt` is a feasible point for
$\mathrm{SDLCP}(M_A, Q)$ with `A = sivakumarRankTwoMatrix` and `Q = sivakumarRankTwoQ`. -/
theorem isSDLCPFeasiblePt_sivakumarRankTwo :
    IsSDLCPFeasiblePt (multiplicativeMap sivakumarRankTwoMatrix)
      sivakumarRankTwoQ sivakumarRankTwoFeasiblePt := by
  rw [isSDLCPFeasiblePt_iff]
  refine ⟨?_, ?_⟩
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      sivakumarRankTwoFeasiblePt.isHermitian_toMatrix fun v ↦ ?_
    rw [star_trivial, toMatrix_sivakumarRankTwoFeasiblePt]
    have hq : v ⬝ᵥ (Matrix.of ![![(5 : ℝ), 2, 0], ![2, 5, 0], ![0, 0, 0]] *ᵥ v) =
        3 * (v 0) ^ 2 + 3 * (v 1) ^ 2 + 2 * (v 0 + v 1) ^ 2 := by
      simp only [mulVec, dotProduct, Fin.sum_univ_three, of_apply, cons_val_zero, cons_val_one,
        cons_val]
      ring
    rw [hq]
    positivity
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (multiplicativeMap sivakumarRankTwoMatrix sivakumarRankTwoFeasiblePt +
        sivakumarRankTwoQ).isHermitian_toMatrix fun v ↦ ?_
    rw [star_trivial, toMatrix_sivakumarRankTwo_slack_feasiblePt]
    have hq : v ⬝ᵥ (Matrix.of ![![(4 : ℝ), 0, 0], ![0, 4, 0], ![0, 0, 1]] *ᵥ v) =
        4 * (v 0) ^ 2 + 4 * (v 1) ^ 2 + (v 2) ^ 2 := by
      simp only [mulVec, dotProduct, Fin.sum_univ_three, of_apply, cons_val_zero, cons_val_one,
        cons_val]
      ring
    rw [hq]
    positivity

/-- The problem $\mathrm{SDLCP}(M_A, Q)$ for `sivakumarRankTwoMatrix` and `sivakumarRankTwoQ` is
feasible. -/
theorem isSDLCPFeasible_sivakumarRankTwo :
    IsSDLCPFeasible (multiplicativeMap sivakumarRankTwoMatrix)
      sivakumarRankTwoQ :=
  isSDLCPFeasible_iff.mpr ⟨sivakumarRankTwoFeasiblePt, isSDLCPFeasiblePt_sivakumarRankTwo⟩

/-- Despite being feasible, $\mathrm{SDLCP}(M_A, Q)$ for `sivakumarRankTwoMatrix` and
`sivakumarRankTwoQ` admits no complementary solution. -/
theorem not_isSDLCPSolvable_sivakumarRankTwo :
    ¬ IsSDLCPSolvable (multiplicativeMap sivakumarRankTwoMatrix)
      sivakumarRankTwoQ := by
  rw [isSDLCPSolvable_iff]
  rintro ⟨X, hsol⟩
  set x : ℝ := X.toMatrix 0 0
  set y : ℝ := X.toMatrix 0 1
  set z : ℝ := X.toMatrix 1 1
  have h10 : X.toMatrix 1 0 = y := X.toMatrix_apply_comm 1 0
  let W := multiplicativeMap sivakumarRankTwoMatrix X + sivakumarRankTwoQ
  have hW_mat : W.toMatrix =
      Matrix.of ![![x - 1, -y + 2, 0], ![-y + 2, z - 1, 0], ![0, 0, 1]] :=
    toMatrix_multiplicativeMap_sivakumarRankTwoMatrix_add_Q X
  have hmul : X.toMatrix * W.toMatrix = 0 := hsol.mul_eq_zero
  have heq00 : x * (x - 1) + y * (-y + 2) = 0 := by
    have h := congrFun (congrFun hmul 0) 0
    simpa [hW_mat, Matrix.mul_apply, Fin.sum_univ_three, x, y] using h
  have heq01 : x * (-y + 2) + y * (z - 1) = 0 := by
    have h := congrFun (congrFun hmul 0) 1
    simpa [hW_mat, Matrix.mul_apply, Fin.sum_univ_three, x, y, z] using h
  have heq11 : y * (-y + 2) + z * (z - 1) = 0 := by
    have h := congrFun (congrFun hmul 1) 1
    simpa [hW_mat, Matrix.mul_apply, Fin.sum_univ_three, h10, y, z] using h
  have hx1 : 0 ≤ x - 1 := by
    have h := hsol.posSemidef_add.dotProduct_mulVec_nonneg ![(1 : ℝ), 0, 0]
    simpa [W, hW_mat, mulVec, dotProduct, Fin.sum_univ_three] using h
  have hz1 : 0 ≤ z - 1 := by
    have h := hsol.posSemidef_add.dotProduct_mulVec_nonneg ![(0 : ℝ), 1, 0]
    simpa [W, hW_mat, mulVec, dotProduct, Fin.sum_univ_three] using h
  have hX_quad : 0 ≤ x - 2 * y + z := by
    have h := hsol.posSemidef_left.dotProduct_mulVec_nonneg ![(1 : ℝ), -1, 0]
    have hval : star ![(1 : ℝ), -1, 0] ⬝ᵥ (X.toMatrix *ᵥ ![(1 : ℝ), -1, 0]) = x - 2 * y + z := by
      simp only [star_trivial, mulVec, dotProduct, Fin.sum_univ_three, cons_val_zero,
        cons_val_one, cons_val, h10, x, y, z]
      ring
    linarith
  have hzx_fac : (z - x) * (x + z - 1) = 0 := by linarith
  have hzx : z = x := by nlinarith
  have hy2x : y = 2 * x := by
    rw [hzx] at heq01
    linarith [show x * (-y + 2) + y * (x - 1) = 2 * x - y by ring]
  have hx_eq : x = 1 := by
    rw [hy2x] at heq00
    have hfac : x * (x - 1) + 2 * x * (-(2 * x) + 2) = -3 * x * (x - 1) := by ring
    rw [hfac] at heq00
    nlinarith
  linarith

/-- The multiplicative map $M_A$ associated with the symmetric singular rank-two matrix
`sivakumarRankTwoMatrix` fails to possess the $Q_0$-property. -/
theorem not_hasQ0Property_sivakumarRankTwo :
    ¬ HasQ0Property (multiplicativeMap sivakumarRankTwoMatrix) :=
  fun hQ0 ↦ not_isSDLCPSolvable_sivakumarRankTwo
    (hasQ0Property_iff.mp hQ0 sivakumarRankTwoQ isSDLCPFeasible_sivakumarRankTwo)

/-- Sharpness of the rank-one hypothesis in
`hasQ0Property_multiplicativeMap_of_isSymm_of_rank_eq_one`: on `Fin 3`, there
exists a symmetric singular (`¬ IsUnit`) real matrix `A` of rank `2` whose multiplicative map $M_A$
fails to have the $Q_0$-property. -/
theorem exists_isSymm_not_isUnit_rank_two_not_hasQ0Property :
    ∃ A : Matrix (Fin 3) (Fin 3) ℝ,
      A.IsSymm ∧ ¬ IsUnit A ∧ A.rank = 2 ∧
        ¬ HasQ0Property (multiplicativeMap A) :=
  ⟨sivakumarRankTwoMatrix, isSymm_sivakumarRankTwoMatrix, not_isUnit_sivakumarRankTwoMatrix,
    rank_sivakumarRankTwoMatrix, not_hasQ0Property_sivakumarRankTwo⟩

end SivakumarRankTwoCounterexample

end Papers.arxiv_2609_37197
