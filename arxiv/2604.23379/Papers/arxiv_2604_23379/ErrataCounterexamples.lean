module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lillian Ates, Zachary Chapman, John Estes,
   Tyler Jackson, "Average Steps until Absorption on Random Walks on Sea Dragon Trees",
   arXiv:2604.23379v1, https://arxiv.org/abs/2604.23379. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_23379.SeaDragons

/-!
# Explicit Counterexamples for Source Discrepancies (`arXiv:2604.23379v1`)

Constructive, kernel-verified Lean counterexamples on canonical graphs witnessing the three
mathematical discrepancies in the compiled text of Ates–Chapman–Estes–Jackson
(`arXiv:2604.23379v1`):

1. **Transient matrix limit (`chapters/introduction.tex:25`)**: The text states that
   `lim_{k → ∞} Q^k = N = (I - Q)⁻¹`. In reality `lim_{k → ∞} Q^k = 0` on every connected finite
   graph (`Papers.arxiv_2604_23379.tendsto_transientMatrix_pow_zero`), whereas `∑' k, Q^k = N`.
   Verified on `pathGraph 2` absorbing at vertex `1`, where `Q^k → 0` while `N ⟨0, _⟩ ⟨0, _⟩ = 1
   ≠ 0`.
2. **Introductory example graph and matrices (`chapters/introduction.tex:29`, Figures
   `fig:c4umatrix` and `fig:c4N`)**: Row `v_3` (`index 2`) of the printed matrix `A` in
   `fig:c4umatrix` swaps columns `v_2` and `v_4`, making `A` asymmetric and `D * A ≠ T`, while
   `T` itself is the genuine transition matrix of the undirected 5-vertex graph `introExampleGraph`
   with edges `{0, 1}, {0, 2}, {1, 3}, {2, 3}, {2, 4}` absorbing at `4`. Consequently `fig:c4N`
   solves `(I - Q_{D·A})⁻¹ · [1] = [13, 14, 10, 13]` (sum `50`), whereas the true ASUAs of
   `introExampleGraph` are `[12, 13, 9, 12]` (sum `46`).
3. **SD2 and SD3 left-of-hub ASUA formulas (`chapters/sd4_sd2sd3.tex:6–30`, Theorems `thm_sd2`
   and `thm_sd3`)**: For `1 ≤ i ≤ k - 1`, both statements print `+(k + 1)^2 - (i - 1)^2` instead
   of `+(k - 1)^2 - (i - 1)^2`, exceeding the true ASUA by `4k`. Disproved concretely on the
   genuine sea-dragon trees `sd2Graph 3 ⟨1, _⟩ 2` and `sd3Graph 3 ⟨1, _⟩ 2`, both of which have
   true ASUA `8` at `v_1` (`i = 0`) vs the printed formula value `16`.

## Main declarations

- `Papers.arxiv_2604_23379.pathGraph2_transientMatrix_pow_tendsto_zero`,
  `Papers.arxiv_2604_23379.pathGraph2_fundamentalMatrix_apply`,
  `Papers.arxiv_2604_23379.pathGraph2_not_tendsto_fundamentalMatrix`.
- `Papers.arxiv_2604_23379.introExampleGraph`, `Papers.arxiv_2604_23379.introExampleGraph_adj`,
  `Papers.arxiv_2604_23379.connected_introExampleGraph`, `Papers.arxiv_2604_23379.figC4DMatrix`,
  `Papers.arxiv_2604_23379.figC4AMatrix`, `Papers.arxiv_2604_23379.figC4TMatrix`,
  `Papers.arxiv_2604_23379.figC4NMatrix`, `Papers.arxiv_2604_23379.figC4QDAMatrix`,
  `Papers.arxiv_2604_23379.figC4QTMatrix`, `Papers.arxiv_2604_23379.figC4AMatrix_not_symmetric`,
  `Papers.arxiv_2604_23379.figC4D_mul_figC4A_ne_figC4T`,
  `Papers.arxiv_2604_23379.figC4_I_sub_QDA_mul_N`,
  `Papers.arxiv_2604_23379.figC4_N_mul_I_sub_QDA`,
  `Papers.arxiv_2604_23379.figC4_I_sub_QT_mul_N_ne_one`,
  `Papers.arxiv_2604_23379.introTransientEquiv`,
  `Papers.arxiv_2604_23379.absorbingTransitionMatrix_introExampleGraph`,
  `Papers.arxiv_2604_23379.asua_introExampleGraph`,
  `Papers.arxiv_2604_23379.totalASUA_introExampleGraph`,
  `Papers.arxiv_2604_23379.figC4NMatrix_mulVec_one`,
  `Papers.arxiv_2604_23379.asua_introExampleGraph_ne_figC4`.
- `Papers.arxiv_2604_23379.printedSD23Formula`, `Papers.arxiv_2604_23379.repairedSD23Formula`,
  `Papers.arxiv_2604_23379.printedSD23Formula_sub_repairedSD23Formula`,
  `Papers.arxiv_2604_23379.sd2Counterexample`, `Papers.arxiv_2604_23379.sd3Counterexample`,
  `Papers.arxiv_2604_23379.sd2Counterexample_spec`,
  `Papers.arxiv_2604_23379.sd3Counterexample_spec`.
-/

public section

open scoped Matrix
open SimpleGraph

namespace Papers.arxiv_2604_23379

/-! ### 1. Discrepancy 1: `lim_{k → ∞} Q^k = 0 ≠ N` (`chapters/introduction.tex:25`) -/

section LimitCounterexample

/-- On `pathGraph 2` with absorbing vertex `1`, `Q^k → 0`. -/
theorem pathGraph2_transientMatrix_pow_tendsto_zero :
    Filter.Tendsto (fun k : ℕ ↦ (transientMatrix (pathGraph 2) 1) ^ k)
      Filter.atTop (nhds 0) :=
  tendsto_transientMatrix_pow_zero (connected_pathGraph_add_one 1) 1

/-- On `pathGraph 2` with absorbing vertex `1`, `Q = 0` so `N = (I - Q)⁻¹ = I` and
`N ⟨0, _⟩ ⟨0, _⟩ = 1`. -/
theorem pathGraph2_fundamentalMatrix_apply :
    fundamentalMatrix (pathGraph 2) 1 ⟨0, by decide⟩ ⟨0, by decide⟩ = 1 := by
  have hQ0 : transientMatrix (pathGraph 2) 1 = 0 := by
    ext x y
    have hx : x.1 = 0 := Fin.ext (by
      have hx_lt := x.1.isLt
      have hx_ne : x.1.val ≠ 1 := fun h ↦ x.2 (Fin.ext h)
      omega)
    have hy : y.1 = 0 := Fin.ext (by
      have hy_lt := y.1.isLt
      have hy_ne : y.1.val ≠ 1 := fun h ↦ y.2 (Fin.ext h)
      omega)
    have hnot : ¬ (pathGraph 2).Adj x.1 y.1 := by
      rw [hx, hy]
      exact (pathGraph 2).loopless.irrefl 0
    rw [transientMatrix_apply_of_not_adj hnot, Matrix.zero_apply]
  rw [fundamentalMatrix_def, hQ0, sub_zero, inv_one, Matrix.one_apply_eq]

/-- Counterexample refuting `lim_{k → ∞} Q^k = N` on `pathGraph 2` absorbed at `1`. -/
theorem pathGraph2_not_tendsto_fundamentalMatrix :
    ¬ Filter.Tendsto (fun k : ℕ ↦ (transientMatrix (pathGraph 2) 1) ^ k)
      Filter.atTop (nhds (fundamentalMatrix (pathGraph 2) 1)) := by
  intro hlim
  have heq : (0 : Matrix {v : Fin 2 // v ≠ 1} {v : Fin 2 // v ≠ 1} ℝ) =
      fundamentalMatrix (pathGraph 2) 1 :=
    tendsto_nhds_unique pathGraph2_transientMatrix_pow_tendsto_zero hlim
  have h01 := congrArg (fun M : Matrix {v : Fin 2 // v ≠ 1} {v : Fin 2 // v ≠ 1} ℝ ↦
    M ⟨0, by decide⟩ ⟨0, by decide⟩) heq
  rw [Matrix.zero_apply, pathGraph2_fundamentalMatrix_apply] at h01
  norm_num at h01

end LimitCounterexample

/-! ### 2. Discrepancy 2: `fig:c4umatrix` & `fig:c4N` (`chapters/introduction.tex:29–97`) -/

section IntroExampleCounterexample

/-- Introductory undirected graph on `Fin 5` (`v_1..v_5` indexed `0..4`) with edges
`{0, 1}, {0, 2}, {1, 3}, {2, 3}, {2, 4}`, matching `fig:c4umatrix`'s transition matrix `T`. -/
@[nolint defsWithUnderscore]
def introExampleGraph : SimpleGraph (Fin 5) where
  Adj u v :=
    (min u.val v.val = 0 ∧ max u.val v.val = 1) ∨
    (min u.val v.val = 0 ∧ max u.val v.val = 2) ∨
    (min u.val v.val = 1 ∧ max u.val v.val = 3) ∨
    (min u.val v.val = 2 ∧ max u.val v.val = 3) ∨
    (min u.val v.val = 2 ∧ max u.val v.val = 4)
  symm := ⟨fun u v h ↦ by
    simp only [min_comm v.val u.val, max_comm v.val u.val]
    exact h⟩
  loopless := ⟨fun u h ↦ by
    simp only [min_self, max_self] at h
    omega⟩

/-- Explicit adjacency characterization of `introExampleGraph`. -/
theorem introExampleGraph_adj (u v : Fin 5) :
    introExampleGraph.Adj u v ↔
      (min u.val v.val = 0 ∧ max u.val v.val = 1) ∨
      (min u.val v.val = 0 ∧ max u.val v.val = 2) ∨
      (min u.val v.val = 1 ∧ max u.val v.val = 3) ∨
      (min u.val v.val = 2 ∧ max u.val v.val = 3) ∨
      (min u.val v.val = 2 ∧ max u.val v.val = 4) :=
  Iff.rfl

@[nolint defsWithUnderscore]
instance : DecidableRel introExampleGraph.Adj :=
  fun u v ↦ decidable_of_iff' _ (introExampleGraph_adj u v)

/-- `introExampleGraph` is connected. -/
theorem connected_introExampleGraph : introExampleGraph.Connected := by
  refine Connected.mk fun u v ↦ ?_
  suffices h2 : ∀ x : Fin 5, introExampleGraph.Reachable 2 x from
    (h2 u).symm.trans (h2 v)
  intro x
  have h20 : introExampleGraph.Adj 2 0 := by simp [introExampleGraph_adj]
  have h01 : introExampleGraph.Adj 0 1 := by simp [introExampleGraph_adj]
  have h23 : introExampleGraph.Adj 2 3 := by simp [introExampleGraph_adj]
  have h24 : introExampleGraph.Adj 2 4 := by simp [introExampleGraph_adj]
  fin_cases x
  · exact h20.reachable
  · exact h20.reachable.trans h01.reachable
  · exact Reachable.refl 2
  · exact h23.reachable
  · exact h24.reachable

private noncomputable def figC4DRow : Fin 5 → Fin 5 → ℝ
  | 0, 0 => 1 / 2
  | 1, 1 => 1 / 2
  | 2, 2 => 1 / 3
  | 3, 3 => 1 / 2
  | 4, 4 => 1
  | _, _ => 0

private def figC4ARow : Fin 5 → Fin 5 → ℝ
  | 0 => ![0, 1, 1, 0, 0]
  | 1 => ![1, 0, 0, 1, 0]
  | 2 => ![1, 1, 0, 0, 1]
  | 3 => ![0, 1, 1, 0, 0]
  | 4 => ![0, 0, 0, 0, 1]

private noncomputable def figC4TRow : Fin 5 → Fin 5 → ℝ
  | 0 => ![0, 1 / 2, 1 / 2, 0, 0]
  | 1 => ![1 / 2, 0, 0, 1 / 2, 0]
  | 2 => ![1 / 3, 0, 0, 1 / 3, 1 / 3]
  | 3 => ![0, 1 / 2, 1 / 2, 0, 0]
  | 4 => ![0, 0, 0, 0, 1]

private noncomputable def figC4NRow : Fin 4 → Fin 4 → ℝ
  | 0 => ![4, 4, 3, 2]
  | 1 => ![7 / 2, 5, 3, 5 / 2]
  | 2 => ![5 / 2, 3, 3, 3 / 2]
  | 3 => ![3, 4, 3, 3]

/-- Printed inverse-degree diagonal matrix `D` in Figure `fig:c4umatrix`. -/
@[nolint defsWithUnderscore]
noncomputable def figC4DMatrix : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of figC4DRow

/-- Printed adjacency matrix `A` in Figure `fig:c4umatrix` (with row `2` having `1` at col `1`
and `0` at col `3`). -/
@[nolint defsWithUnderscore]
def figC4AMatrix : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of figC4ARow

/-- Printed transition matrix `T` in Figure `fig:c4umatrix`. -/
@[nolint defsWithUnderscore]
noncomputable def figC4TMatrix : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of figC4TRow

/-- Printed fundamental matrix `N` in Figure `fig:c4N`. -/
@[nolint defsWithUnderscore]
noncomputable def figC4NMatrix : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of figC4NRow

/-- `figC4AMatrix` is not symmetric (`A 2 1 = 1 ≠ 0 = A 1 2`). -/
theorem figC4AMatrix_not_symmetric : figC4AMatrixᵀ ≠ figC4AMatrix := by
  intro h
  have h12 := congrArg (fun M : Matrix (Fin 5) (Fin 5) ℝ ↦ M 1 2) h
  have hL : figC4AMatrixᵀ 1 2 = 1 := by simp [Matrix.transpose_apply, figC4AMatrix, figC4ARow]
  have hR : figC4AMatrix 1 2 = 0 := by simp [figC4AMatrix, figC4ARow]
  rw [hL, hR] at h12
  norm_num at h12

/-- Printed `D * A` does not equal printed `T` (`(D * A) 2 1 = 1/3 ≠ 0 = T 2 1`). -/
theorem figC4D_mul_figC4A_ne_figC4T : figC4DMatrix * figC4AMatrix ≠ figC4TMatrix := by
  intro h
  have h21 := congrArg (fun M : Matrix (Fin 5) (Fin 5) ℝ ↦ M 2 1) h
  rw [Matrix.mul_apply, Fin.sum_univ_five] at h21
  simp only [figC4DMatrix, figC4AMatrix, figC4TMatrix, Matrix.of_apply,
    figC4DRow, figC4ARow, figC4TRow] at h21
  norm_num at h21

private noncomputable def figC4QDARow : Fin 4 → Fin 4 → ℝ
  | 0 => ![0, 1 / 2, 1 / 2, 0]
  | 1 => ![1 / 2, 0, 0, 1 / 2]
  | 2 => ![1 / 3, 1 / 3, 0, 0]
  | 3 => ![0, 1 / 2, 1 / 2, 0]

/-- Top-left `4 × 4` transient block `Q_{D·A}` of the printed matrix product `D * A` from
Figure `fig:c4umatrix` (using `A`'s printed row `2`). -/
@[nolint defsWithUnderscore]
noncomputable def figC4QDAMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ (figC4DMatrix * figC4AMatrix) i.castSucc j.castSucc

/-- Top-left `4 × 4` transient block `Q_T` of the printed transition matrix `T` from
Figure `fig:c4umatrix`. -/
@[nolint defsWithUnderscore]
noncomputable def figC4QTMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ figC4TMatrix i.castSucc j.castSucc

private lemma figC4QDAMatrix_eq : figC4QDAMatrix = Matrix.of figC4QDARow := by
  ext i j
  rw [figC4QDAMatrix, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_five]
  fin_cases i <;> fin_cases j <;>
    simp [figC4DMatrix, figC4AMatrix, figC4DRow, figC4ARow, figC4QDARow]

/-- Figure `fig:c4N`'s matrix `N` is the exact right inverse of `I - Q_{D·A}` from the printed
matrices `D` and `A` of Figure `fig:c4umatrix`. -/
theorem figC4_I_sub_QDA_mul_N : (1 - figC4QDAMatrix) * figC4NMatrix = 1 := by
  rw [figC4QDAMatrix_eq]
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.sub_apply, figC4QDARow, figC4NMatrix, figC4NRow] <;>
    norm_num

/-- Figure `fig:c4N`'s matrix `N` is the exact left inverse of `I - Q_{D·A}` from the printed
matrices `D` and `A` of Figure `fig:c4umatrix`. -/
theorem figC4_N_mul_I_sub_QDA : figC4NMatrix * (1 - figC4QDAMatrix) = 1 := by
  rw [figC4QDAMatrix_eq]
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.sub_apply, figC4QDARow, figC4NMatrix, figC4NRow] <;>
    norm_num

/-- Figure `fig:c4N`'s matrix `N` is not the inverse of `I - Q_T` for the printed transition
matrix `T` (`((I - Q_T) * N) 2 0 = 1 / 6 ≠ 0`). -/
theorem figC4_I_sub_QT_mul_N_ne_one : (1 - figC4QTMatrix) * figC4NMatrix ≠ 1 := by
  intro h
  have h20 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ ↦ M 2 0) h
  rw [Matrix.mul_apply, Fin.sum_univ_four] at h20
  simp only [Matrix.sub_apply, Matrix.one_apply, figC4QTMatrix, figC4TMatrix, figC4NMatrix,
    Matrix.of_apply, figC4TRow, figC4NRow] at h20
  norm_num at h20

/-- Canonical bijection from the absorbing state space `{v : Fin 5 // v ≠ 4} ⊕ Unit` to `Fin 5`. -/
@[nolint defsWithUnderscore]
def introTransientEquiv : ({v : Fin 5 // v ≠ 4} ⊕ Unit) ≃ Fin 5 where
  toFun := Sum.elim Subtype.val (fun _ ↦ 4)
  invFun i := if h : i = 4 then .inr () else .inl ⟨i, h⟩
  left_inv x := by
    rcases x with ⟨i, hi⟩ | ⟨⟩
    · simp [hi]
    · simp
  right_inv i := by
    by_cases h : i = 4 <;> simp [h]

private lemma ncard_neighborSet_intro (i : Fin 5) :
    (introExampleGraph.neighborSet i).ncard = ![2, 2, 3, 2, 1] i := by
  rw [introExampleGraph.ncard_neighborSet, ← card_neighborFinset_eq_degree]
  fin_cases i <;> decide

/-- The printed transition matrix `figC4TMatrix` equals
`absorbingTransitionMatrix introExampleGraph 4` under `introTransientEquiv`. -/
theorem absorbingTransitionMatrix_introExampleGraph (a b : {v : Fin 5 // v ≠ 4} ⊕ Unit) :
    absorbingTransitionMatrix introExampleGraph 4 a b =
      figC4TMatrix (introTransientEquiv a) (introTransientEquiv b) := by
  rcases a with ⟨i, hi⟩ | ⟨⟩ <;> rcases b with ⟨j, hj⟩ | ⟨⟩
  · simp only [absorbingTransitionMatrix_inl_inl, transientMatrix_apply, ncard_neighborSet_intro,
      introTransientEquiv, Equiv.coe_fn_mk, Sum.elim_inl, figC4TMatrix, Matrix.of_apply]
    fin_cases i <;> fin_cases j <;>
      first
        | exact absurd rfl hi
        | exact absurd rfl hj
        | simp [figC4TRow, introExampleGraph_adj]
  · simp only [absorbingTransitionMatrix_inl_inr, absorptionVector_apply, ncard_neighborSet_intro,
      introTransientEquiv, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr,
      figC4TMatrix, Matrix.of_apply]
    fin_cases i <;>
      first
        | exact absurd rfl hi
        | simp [figC4TRow, introExampleGraph_adj]
  · fin_cases j <;>
      first
        | exact absurd rfl hj
        | simp [absorbingTransitionMatrix_inr_inl, introTransientEquiv, figC4TMatrix, figC4TRow]
  · simp [absorbingTransitionMatrix_inr_inr, introTransientEquiv, figC4TMatrix, figC4TRow]

/-- True ASUAs of `introExampleGraph` absorbing at `4`: `[12, 13, 9, 12, 0]`. -/
theorem asua_introExampleGraph (v : Fin 5) :
    asua introExampleGraph v 4 = ![12, 13, 9, 12, 0] v := by
  let f : Fin 5 → ℝ := ![12, 13, 9, 12, 0]
  have hzero : f 4 = 0 := by rfl
  have hpoisson : ∀ w ≠ 4, f w =
      1 + (introExampleGraph.degree w : ℝ)⁻¹ *
        ∑ z ∈ introExampleGraph.neighborFinset w, f z := fun w hw ↦ by
    have hval : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 := by fin_cases w <;> decide
    rcases hval with rfl | rfl | rfl | rfl | rfl
    · have hN : introExampleGraph.neighborFinset 0 = {1, 2} := by decide
      have hdeg : introExampleGraph.degree 0 = 2 := by decide
      rw [hN, hdeg, Finset.sum_pair (by decide)]
      dsimp only [f]
      norm_num
    · have hN : introExampleGraph.neighborFinset 1 = {0, 3} := by decide
      have hdeg : introExampleGraph.degree 1 = 2 := by decide
      rw [hN, hdeg, Finset.sum_pair (by decide)]
      dsimp only [f]
      norm_num
    · have hN : introExampleGraph.neighborFinset 2 = {0, 3, 4} := by decide
      have hdeg : introExampleGraph.degree 2 = 3 := by decide
      have hsum : ∑ z ∈ ({0, 3, 4} : Finset (Fin 5)), f z = f 0 + f 3 + f 4 := by
        rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
        ring
      rw [hN, hdeg, hsum]
      dsimp only [f]
      norm_num
    · have hN : introExampleGraph.neighborFinset 3 = {1, 2} := by decide
      have hdeg : introExampleGraph.degree 3 = 2 := by decide
      rw [hN, hdeg, Finset.sum_pair (by decide)]
      dsimp only [f]
      norm_num
    · exact absurd rfl hw
  exact (asua_eq_of_poisson_neighborFinset connected_introExampleGraph hzero hpoisson v).symm

/-- Total ASUA of `introExampleGraph` absorbing at `4` is `46`. -/
theorem totalASUA_introExampleGraph : totalASUA introExampleGraph 4 = 46 := by
  rw [totalASUA_def, Fin.sum_univ_five]
  simp only [asua_introExampleGraph]
  norm_num

/-- Multiplying Figure `fig:c4N`'s matrix `figC4NMatrix` by `[1]` yields `[13, 14, 10, 13]`
(matching the ASUA column vector in Figure `fig:c4N`). -/
theorem figC4NMatrix_mulVec_one :
    figC4NMatrix *ᵥ (1 : Fin 4 → ℝ) = ![13, 14, 10, 13] := by
  ext i
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  fin_cases i <;> simp [figC4NMatrix, figC4NRow] <;> norm_num

/-- Every transient vertex ASUA of `introExampleGraph` disagrees with the printed vector
`[13, 14, 10, 13]`, and the total ASUA (`46`) disagrees with its row-sum (`50`). -/
theorem asua_introExampleGraph_ne_figC4 :
    asua introExampleGraph 0 4 ≠ 13 ∧
    asua introExampleGraph 1 4 ≠ 14 ∧
    asua introExampleGraph 2 4 ≠ 10 ∧
    asua introExampleGraph 3 4 ≠ 13 ∧
    totalASUA introExampleGraph 4 ≠ ∑ i : Fin 4, (figC4NMatrix *ᵥ (1 : Fin 4 → ℝ)) i := by
  simp only [asua_introExampleGraph, totalASUA_introExampleGraph, figC4NMatrix_mulVec_one,
    Fin.sum_univ_four]
  norm_num

end IntroExampleCounterexample

/-! ### 3. Discrepancy 3: Printed `(k + 1)^2` in `thm_sd2` & `thm_sd3` (`chapters/sd4_sd2sd3.tex`)
-/

section SD2SD3Counterexample

/-- Formula printed in `chapters/sd4_sd2sd3.tex` (`thm_sd2` and `thm_sd3`) for `1 ≤ i ≤ k - 1`
in `1`-indexed spine coordinates (`n, k, d, i`). -/
@[nolint defsWithUnderscore]
def printedSD23Formula (n k d i : ℕ) : ℝ :=
  (n : ℝ) ^ 2 - (k : ℝ) ^ 2 + 2 * ((d : ℝ) - 1) * ((n : ℝ) - (k : ℝ)) +
    ((k : ℝ) + 1) ^ 2 - ((i : ℝ) - 1) ^ 2

/-- Repaired formula with `+(k - 1)^2` in place of `+(k + 1)^2` for `1 ≤ i ≤ k - 1`
in `1`-indexed spine coordinates (`n, k, d, i`). -/
@[nolint defsWithUnderscore]
def repairedSD23Formula (n k d i : ℕ) : ℝ :=
  (n : ℝ) ^ 2 - (k : ℝ) ^ 2 + 2 * ((d : ℝ) - 1) * ((n : ℝ) - (k : ℝ)) +
    ((k : ℝ) - 1) ^ 2 - ((i : ℝ) - 1) ^ 2

/-- Definitional expansion of `printedSD23Formula`. -/
theorem printedSD23Formula_def (n k d i : ℕ) :
    printedSD23Formula n k d i =
      (n : ℝ) ^ 2 - (k : ℝ) ^ 2 + 2 * ((d : ℝ) - 1) * ((n : ℝ) - (k : ℝ)) +
        ((k : ℝ) + 1) ^ 2 - ((i : ℝ) - 1) ^ 2 := by
  rfl

/-- Definitional expansion of `repairedSD23Formula`. -/
theorem repairedSD23Formula_def (n k d i : ℕ) :
    repairedSD23Formula n k d i =
      (n : ℝ) ^ 2 - (k : ℝ) ^ 2 + 2 * ((d : ℝ) - 1) * ((n : ℝ) - (k : ℝ)) +
        ((k : ℝ) - 1) ^ 2 - ((i : ℝ) - 1) ^ 2 := by
  rfl

/-- Exact discrepancy between the printed and true SD2/SD3 left-of-hub formulas: `4 * k`. -/
theorem printedSD23Formula_sub_repairedSD23Formula (n k d i : ℕ) :
    printedSD23Formula n k d i - repairedSD23Formula n k d i = 4 * (k : ℝ) := by
  rw [printedSD23Formula_def, repairedSD23Formula_def]
  ring

/-- Concrete SD2 counterexample tree `T(3, (2, 2))` (`n = 3`, `0`-indexed hub `k = 1`, `b = 2`). -/
@[nolint defsWithUnderscore]
def sd2Counterexample : SimpleGraph (Fin 3 ⊕ Fin 2) := sd2Graph 3 ⟨1, by omega⟩ 2

/-- Concrete SD3 counterexample tree `T(3, 2^{(2)})` (`n = 3`, `0`-indexed hub `k = 1`,
stem length `c = 2`). -/
@[nolint defsWithUnderscore]
def sd3Counterexample : SimpleGraph (Fin 3 ⊕ Fin 2) := sd3Graph 3 ⟨1, by omega⟩ 2

private lemma sd2Counterexample_def :
    sd2Counterexample = sd2Graph 3 ⟨1, by omega⟩ 2 := rfl

private lemma sd3Counterexample_def :
    sd3Counterexample = sd3Graph 3 ⟨1, by omega⟩ 2 := rfl

@[nolint defsWithUnderscore]
instance : DecidableRel sd2Counterexample.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((sd2Graph 3 ⟨1, by omega⟩ 2).Adj u v))

@[nolint defsWithUnderscore]
instance : DecidableRel sd3Counterexample.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((sd3Graph 3 ⟨1, by omega⟩ 2).Adj u v))

private lemma sd2CE_neighborFinset_inl0 :
    sd2Counterexample.neighborFinset (Sum.inl 0) = {Sum.inl 1} := by
  ext w
  rw [mem_neighborFinset, Finset.mem_singleton]
  rcases w with j | s
  · rw [sd2Counterexample_def, sd2Graph_adj_inl_inl, pathGraph_adj]
    fin_cases j <;> simp
  · fin_cases s <;> simp [sd2Counterexample_def]

private lemma sd2CE_neighborFinset_inl1 :
    sd2Counterexample.neighborFinset (Sum.inl 1) =
      {Sum.inl 0, Sum.inl 2, Sum.inr 0, Sum.inr 1} := by
  ext w
  rw [mem_neighborFinset, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert,
    Finset.mem_singleton]
  rcases w with j | s
  · rw [sd2Counterexample_def, sd2Graph_adj_inl_inl, pathGraph_adj]
    fin_cases j <;> simp
  · fin_cases s <;> simp [sd2Counterexample_def]

private lemma sd2CE_neighborFinset_inr (s : Fin 2) :
    sd2Counterexample.neighborFinset (Sum.inr s) = {Sum.inl 1} := by
  ext w
  rw [mem_neighborFinset, Finset.mem_singleton]
  rcases w with j | t
  · rw [sd2Counterexample_def, sd2Graph_adj_inr_inl]
    fin_cases j <;> simp
  · simp [sd2Counterexample_def]

/-- Concrete refutation of printed `thm_sd2`: `sd2Counterexample` is a genuine SD2 sea-dragon tree
whose true ASUA at `v_1` (`.inl 0`) absorbing at `v_3` (`.inl 2`) is `8`, whereas
`printedSD23Formula 3 2 2 1 = 16`. -/
theorem sd2Counterexample_spec :
    sd2Counterexample.IsTree ∧
      IsSeaDragon sd2Counterexample ∧
      asua sd2Counterexample (.inl 0) (.inl 2) = 8 ∧
      printedSD23Formula 3 2 2 1 = 16 ∧
      asua sd2Counterexample (.inl 0) (.inl 2) ≠ printedSD23Formula 3 2 2 1 := by
  let f : Fin 3 ⊕ Fin 2 → ℝ
    | .inl 0 => 8
    | .inl 1 => 7
    | .inl 2 => 0
    | .inr _ => 8
  have hzero : f (.inl 2) = 0 := rfl
  have hpoisson : ∀ w ≠ (.inl 2 : Fin 3 ⊕ Fin 2), f w =
      1 + (sd2Counterexample.degree w : ℝ)⁻¹ *
        ∑ z ∈ sd2Counterexample.neighborFinset w, f z := fun w hw ↦ by
    rcases w with j | s
    · have hj : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> decide
      rcases hj with rfl | rfl | rfl
      · have hdeg : sd2Counterexample.degree (.inl 0) = 1 := by
          rw [← card_neighborFinset_eq_degree, sd2CE_neighborFinset_inl0, Finset.card_singleton]
        rw [hdeg, sd2CE_neighborFinset_inl0, Finset.sum_singleton]
        dsimp only [f]
        norm_num
      · have hdeg : sd2Counterexample.degree (.inl 1) = 4 := by
          rw [← card_neighborFinset_eq_degree, sd2CE_neighborFinset_inl1,
            Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp),
            Finset.card_insert_of_notMem (by simp), Finset.card_singleton]
        have hsum : ∑ z ∈ ({.inl 0, .inl 2, .inr 0, .inr 1} : Finset (Fin 3 ⊕ Fin 2)), f z =
            f (.inl 0) + f (.inl 2) + f (.inr 0) + f (.inr 1) := by
          rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp),
            Finset.sum_insert (by simp), Finset.sum_singleton]
          ring
        rw [hdeg, sd2CE_neighborFinset_inl1, hsum]
        dsimp only [f]
        norm_num
      · exact absurd rfl hw
    · have hdeg : sd2Counterexample.degree (.inr s) = 1 := by
        rw [← card_neighborFinset_eq_degree, sd2CE_neighborFinset_inr s, Finset.card_singleton]
      rw [hdeg, sd2CE_neighborFinset_inr s, Finset.sum_singleton]
      dsimp only [f]
      norm_num
  have hasua : asua sd2Counterexample (.inl 0) (.inl 2) = 8 :=
    (asua_eq_of_poisson_neighborFinset (connected_sd2Graph 3 ⟨1, by omega⟩ 2)
      hzero hpoisson (.inl 0)).symm
  have hprint : printedSD23Formula 3 2 2 1 = 16 := by
    rw [printedSD23Formula_def]
    norm_num
  have htree : sd2Counterexample.IsTree := isTree_sd2Graph 3 ⟨1, by omega⟩ 2
  have hsd : IsSeaDragon sd2Counterexample := by
    let e : sd2Counterexample ≃g sd2Graph 3 ⟨1, by omega⟩ 2 :=
      { toEquiv := Equiv.refl _
        map_rel_iff' := Iff.rfl }
    exact (Iso.isSeaDragon_iff e).mpr (isSeaDragon_sd2Graph 3 ⟨1, by omega⟩ 2)
  refine ⟨htree, hsd, hasua, hprint, ?_⟩
  rw [hasua, hprint]
  norm_num

private lemma sd3CE_neighborFinset_inl0 :
    sd3Counterexample.neighborFinset (Sum.inl 0) = {Sum.inl 1} := by
  ext w
  rw [mem_neighborFinset, Finset.mem_singleton]
  rcases w with j | s
  · rw [sd3Counterexample_def, sd3Graph_adj_inl_inl, pathGraph_adj]
    fin_cases j <;> simp
  · fin_cases s <;> simp [sd3Counterexample_def]

private lemma sd3CE_neighborFinset_inl1 :
    sd3Counterexample.neighborFinset (Sum.inl 1) = {Sum.inl 0, Sum.inl 2, Sum.inr 1} := by
  ext w
  rw [mem_neighborFinset, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
  rcases w with j | s
  · rw [sd3Counterexample_def, sd3Graph_adj_inl_inl, pathGraph_adj]
    fin_cases j <;> simp
  · fin_cases s <;> simp [sd3Counterexample_def]

private lemma sd3CE_neighborFinset_inr0 :
    sd3Counterexample.neighborFinset (Sum.inr 0) = {Sum.inr 1} := by
  ext w
  rw [mem_neighborFinset, Finset.mem_singleton]
  rcases w with j | s
  · simp [sd3Counterexample_def]
  · rw [sd3Counterexample_def, sd3Graph_adj_inr_inr, pathGraph_adj]
    fin_cases s <;> simp

private lemma sd3CE_neighborFinset_inr1 :
    sd3Counterexample.neighborFinset (Sum.inr 1) = {Sum.inl 1, Sum.inr 0} := by
  ext w
  rw [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
  rcases w with j | s
  · rw [sd3Counterexample_def, sd3Graph_adj_inr_inl]
    fin_cases j <;> simp
  · rw [sd3Counterexample_def, sd3Graph_adj_inr_inr, pathGraph_adj]
    fin_cases s <;> simp

/-- Concrete refutation of printed `thm_sd3`: `sd3Counterexample` is a genuine SD3 sea-dragon tree
whose true ASUA at `v_1` (`.inl 0`) absorbing at `v_3` (`.inl 2`) is `8`, whereas
`printedSD23Formula 3 2 2 1 = 16`. -/
theorem sd3Counterexample_spec :
    sd3Counterexample.IsTree ∧
      IsSeaDragon sd3Counterexample ∧
      asua sd3Counterexample (.inl 0) (.inl 2) = 8 ∧
      printedSD23Formula 3 2 2 1 = 16 ∧
      asua sd3Counterexample (.inl 0) (.inl 2) ≠ printedSD23Formula 3 2 2 1 := by
  let f : Fin 3 ⊕ Fin 2 → ℝ
    | .inl 0 => 8
    | .inl 1 => 7
    | .inl 2 => 0
    | .inr 0 => 11
    | .inr 1 => 10
  have hzero : f (.inl 2) = 0 := rfl
  have hpoisson : ∀ w ≠ (.inl 2 : Fin 3 ⊕ Fin 2), f w =
      1 + (sd3Counterexample.degree w : ℝ)⁻¹ *
        ∑ z ∈ sd3Counterexample.neighborFinset w, f z := fun w hw ↦ by
    rcases w with j | s
    · have hj : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> decide
      rcases hj with rfl | rfl | rfl
      · have hdeg : sd3Counterexample.degree (.inl 0) = 1 := by
          rw [← card_neighborFinset_eq_degree, sd3CE_neighborFinset_inl0, Finset.card_singleton]
        rw [hdeg, sd3CE_neighborFinset_inl0, Finset.sum_singleton]
        dsimp only [f]
        norm_num
      · have hdeg : sd3Counterexample.degree (.inl 1) = 3 := by
          rw [← card_neighborFinset_eq_degree, sd3CE_neighborFinset_inl1,
            Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp),
            Finset.card_singleton]
        have hsum : ∑ z ∈ ({.inl 0, .inl 2, .inr 1} : Finset (Fin 3 ⊕ Fin 2)), f z =
            f (.inl 0) + f (.inl 2) + f (.inr 1) := by
          rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
          ring
        rw [hdeg, sd3CE_neighborFinset_inl1, hsum]
        dsimp only [f]
        norm_num
      · exact absurd rfl hw
    · have hs : s = 0 ∨ s = 1 := by fin_cases s <;> decide
      rcases hs with rfl | rfl
      · have hdeg : sd3Counterexample.degree (.inr 0) = 1 := by
          rw [← card_neighborFinset_eq_degree, sd3CE_neighborFinset_inr0, Finset.card_singleton]
        rw [hdeg, sd3CE_neighborFinset_inr0, Finset.sum_singleton]
        dsimp only [f]
        norm_num
      · have hdeg : sd3Counterexample.degree (.inr 1) = 2 := by
          rw [← card_neighborFinset_eq_degree, sd3CE_neighborFinset_inr1,
            Finset.card_pair (by simp)]
        rw [hdeg, sd3CE_neighborFinset_inr1, Finset.sum_pair (by simp)]
        dsimp only [f]
        norm_num
  have hasua : asua sd3Counterexample (.inl 0) (.inl 2) = 8 :=
    (asua_eq_of_poisson_neighborFinset (connected_sd3Graph 3 ⟨1, by omega⟩ 2)
      hzero hpoisson (.inl 0)).symm
  have hprint : printedSD23Formula 3 2 2 1 = 16 := by
    rw [printedSD23Formula_def]
    norm_num
  have htree : sd3Counterexample.IsTree := isTree_sd3Graph 3 ⟨1, by omega⟩ 2
  have hsd : IsSeaDragon sd3Counterexample := by
    let e : sd3Counterexample ≃g sd3Graph 3 ⟨1, by omega⟩ 2 :=
      { toEquiv := Equiv.refl _
        map_rel_iff' := Iff.rfl }
    exact (Iso.isSeaDragon_iff e).mpr (isSeaDragon_sd3Graph 3 ⟨1, by omega⟩ 2)
  refine ⟨htree, hsd, hasua, hprint, ?_⟩
  rw [hasua, hprint]
  norm_num

end SD2SD3Counterexample

end Papers.arxiv_2604_23379

end
