module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wen Chang, QuanYu Tang, "Obstructions to
   Jacobi-Finiteness of Quivers with Potentials", arXiv:2609.11200,
   https://arxiv.org/abs/2609.11200. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RepresentationTheory.Quiver.CompletedPath.Distance

/-!
# Obstruction Matrices, Coarse Minimality, and Circulant Step Quivers

This module formalizes the matrix obstruction inequalities, the coarse minimality bound for
simply-laced `2`-acyclic quivers, and the regular and circulant quiver evaluations used in the
completed Golod--Shafarevich--Vinberg obstructions to Jacobi-finiteness:

1. **Coarse and return obstruction matrices**:
   `Papers.arxiv_2609_11200.coarseObstructionMatrix` (`I - ρ Mᵀ + ρ ^ 2 M`) and
   `Papers.arxiv_2609_11200.returnObstructionMatrix` (`I - ρ Mᵀ + C_Q(ρ)`), together with their
   entrywise evaluation lemmas, entrywise monotonicity
   `Papers.arxiv_2609_11200.returnObstructionMatrix_le_coarseObstructionMatrix` for `2`-acyclic
   quivers when `0 ≤ ρ ≤ 1`, and vector-matrix monotonicity
   `Papers.arxiv_2609_11200.vecMul_returnObstructionMatrix_le_coarseObstructionMatrix`.
2. **Regular quiver evaluation**:
   `Papers.arxiv_2609_11200.vecMul_one_coarseObstructionMatrix_of_isRegular` proves that for any
   finite `d`-regular quiver `Q`, `vecMul 1 (coarseObstructionMatrix Q (1 / 2))` evaluates
   constantly to `1 - (d : ℝ) / 4`, which is `≤ 0` whenever `4 ≤ d`.
3. **Coarse minimality for simply-laced `2`-acyclic quivers**:
   `Papers.arxiv_2609_11200.dotProduct_vecMul_coarseObstructionMatrix` reduces the quadratic form
   to `∑ i, u i ^ 2 - (ρ * (1 - ρ) / 2) * (u ᵥ* (M + Mᵀ) ⬝ᵥ u)`. Using the elementary undirected
   adjacency bound `Papers.arxiv_2609_11200.dotProduct_vecMul_symAdj_le`,
   `Papers.arxiv_2609_11200.dotProduct_vecMul_coarseObstructionMatrix_pos_of_card_le_eight` proves
   positive definiteness on at most `8` vertices, yielding
   `Papers.arxiv_2609_11200.nine_le_card_of_vecMul_coarseObstructionMatrix_le_zero`
   (`9 ≤ Fintype.card Q`).
4. **Circulant quiver evaluations and sharpness witnesses**:
   column-sum formula `Papers.arxiv_2609_11200.sum_col_returnMatrix_circulantStepQuiver` and
   evaluations for `Quiver.CirculantStepQuiver 9 3` at `ρ = 1 / 2` (vanishing identically) and
   `Quiver.CirculantStepQuiver n 2` for `n ≥ 10` at `ρ = 2 / 3` (strictly negative, `≤ -1 / 243`),
   together with sharpness witnesses on `Quiver.CirculantStepQuiver 9 4`,
   `Papers.arxiv_2609_11200.FourRegularTriangle` on `3` vertices, and
   `Quiver.CirculantStepQuiver 5 4` on `5` vertices.

## Main declarations

- `Papers.arxiv_2609_11200.coarseObstructionMatrix`,
  `Papers.arxiv_2609_11200.coarseObstructionMatrix_def`,
  `Papers.arxiv_2609_11200.coarseObstructionMatrix_apply`.
- `Papers.arxiv_2609_11200.returnObstructionMatrix`,
  `Papers.arxiv_2609_11200.returnObstructionMatrix_def`,
  `Papers.arxiv_2609_11200.returnObstructionMatrix_apply`.
- `Papers.arxiv_2609_11200.returnObstructionMatrix_le_coarseObstructionMatrix`,
  `Papers.arxiv_2609_11200.vecMul_returnObstructionMatrix_le_coarseObstructionMatrix`,
  `Papers.arxiv_2609_11200.vecMul_one_coarseObstructionMatrix_apply`,
  `Papers.arxiv_2609_11200.vecMul_one_returnObstructionMatrix_apply`.
- `Papers.arxiv_2609_11200.vecMul_one_coarseObstructionMatrix_of_isRegular_param`,
  `Papers.arxiv_2609_11200.vecMul_one_coarseObstructionMatrix_of_isRegular`,
  `Papers.arxiv_2609_11200.vecMul_one_coarseObstructionMatrix_le_zero_of_isRegular`.
- `Papers.arxiv_2609_11200.dotProduct_vecMul_coarseObstructionMatrix`,
  `Papers.arxiv_2609_11200.arrowAdjMatrix_add_transpose_le_one`,
  `Papers.arxiv_2609_11200.dotProduct_vecMul_symAdj_le`,
  `Papers.arxiv_2609_11200.dotProduct_vecMul_coarseObstructionMatrix_pos_of_card_le_eight`,
  `Papers.arxiv_2609_11200.nine_le_card_of_vecMul_coarseObstructionMatrix_le_zero`.
- `Papers.arxiv_2609_11200.sum_col_returnMatrix_circulantStepQuiver`,
  `Papers.arxiv_2609_11200.vecMul_one_returnObstructionMatrix_circulantStepQuiver`,
  `Papers.arxiv_2609_11200.vecMul_one_returnObstructionMatrix_circulantStepQuiver_nine_three`,
  `Papers.arxiv_2609_11200.vecMul_one_returnObstructionMatrix_circulantStepQuiver_ten_two`,
  `Papers.arxiv_2609_11200.vecMul_one_returnObstructionMatrix_circulantStepQuiver_ge_ten_le`,
  `Papers.arxiv_2609_11200.vecMul_one_returnObstructionMatrix_circulantStepQuiver_ge_ten_lt`,
  `Papers.arxiv_2609_11200.vecMul_one_returnObstructionMatrix_circulantStepQuiver_ge_ten`.
- `Papers.arxiv_2609_11200.FourRegularTriangle`,
  `Papers.arxiv_2609_11200.coarseObstructionMatrix_sharpness_circulantStepQuiver_nine_four`,
  `Papers.arxiv_2609_11200.coarseObstructionMatrix_circulantStepQuiver_nine_three_pos`,
  `Papers.arxiv_2609_11200.coarseObstructionMatrix_circulantStepQuiver_two_n_pos`,
  `Papers.arxiv_2609_11200.coarseMinimality_sharpness_witnesses`.

## Source correspondence

- `20260910.tex` (`arXiv:2609.11200v1`):
  -  and  (lines 953--1020):
    `Papers.arxiv_2609_11200.vecMul_one_coarseObstructionMatrix_of_isRegular`,
    `Papers.arxiv_2609_11200.vecMul_one_coarseObstructionMatrix_le_zero_of_isRegular`,
    `Papers.arxiv_2609_11200.FourRegularTriangle`.
  -  (lines 1064--1096):
    `Papers.arxiv_2609_11200.nine_le_card_of_vecMul_coarseObstructionMatrix_le_zero`.
  - Lines 1152--1183 (nine-vertex sparse example):
    `Papers.arxiv_2609_11200.vecMul_one_returnObstructionMatrix_circulantStepQuiver_nine_three`.
  -  and  (lines 1253--1292):
    `Papers.arxiv_2609_11200.vecMul_one_returnObstructionMatrix_circulantStepQuiver_ten_two`,
    `Papers.arxiv_2609_11200.vecMul_one_returnObstructionMatrix_circulantStepQuiver_ge_ten_lt`,
    `Papers.arxiv_2609_11200.vecMul_one_returnObstructionMatrix_circulantStepQuiver_ge_ten`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_11200

open scoped Matrix

universe u v

/-! ### Obstruction matrices and entrywise comparison -/

section ObstructionMatrices

/-- The coarse quadratic obstruction matrix `1 - ρ • Mᵀ + (ρ ^ 2) • M` associated to a locally
finite quiver `Q` and parameter `ρ : ℝ`, where `M = Quiver.arrowAdjMatrix Q ℝ`. -/
def coarseObstructionMatrix (Q : Type u) [Quiver.{v} Q] [DecidableEq Q]
    [∀ i j : Q, Fintype (i ⟶ j)] (ρ : ℝ) : Matrix Q Q ℝ :=
  1 - ρ • (Quiver.arrowAdjMatrix Q ℝ)ᵀ + (ρ ^ 2) • Quiver.arrowAdjMatrix Q ℝ

/-- Definitional unfolding of `Papers.arxiv_2609_11200.coarseObstructionMatrix`. -/
theorem coarseObstructionMatrix_def (Q : Type u) [Quiver.{v} Q] [DecidableEq Q]
    [∀ i j : Q, Fintype (i ⟶ j)] (ρ : ℝ) :
    coarseObstructionMatrix Q ρ =
      1 - ρ • (Quiver.arrowAdjMatrix Q ℝ)ᵀ + (ρ ^ 2) • Quiver.arrowAdjMatrix Q ℝ := by
  rfl

@[simp, grind =]
theorem coarseObstructionMatrix_apply (Q : Type u) [Quiver.{v} Q] [DecidableEq Q]
    [∀ i j : Q, Fintype (i ⟶ j)] (ρ : ℝ) (i j : Q) :
    coarseObstructionMatrix Q ρ i j =
      (if i = j then (1 : ℝ) else 0) - ρ * (Fintype.card (j ⟶ i) : ℝ) +
        ρ ^ 2 * (Fintype.card (i ⟶ j) : ℝ) := by
  simp [coarseObstructionMatrix_def, Matrix.one_apply]

/-- The return-distance obstruction matrix `1 - ρ • Mᵀ + C_Q(ρ)` associated to a locally finite
quiver `Q` and parameter `ρ : ℝ`, where `M = Quiver.arrowAdjMatrix Q ℝ` and
`C_Q(ρ) = Quiver.returnMatrix Q ρ`. -/
noncomputable def returnObstructionMatrix (Q : Type u) [Quiver.{v} Q] [DecidableEq Q]
    [∀ i j : Q, Fintype (i ⟶ j)] (ρ : ℝ) : Matrix Q Q ℝ :=
  1 - ρ • (Quiver.arrowAdjMatrix Q ℝ)ᵀ + Quiver.returnMatrix Q ρ

/-- Definitional unfolding of `Papers.arxiv_2609_11200.returnObstructionMatrix`. -/
theorem returnObstructionMatrix_def (Q : Type u) [Quiver.{v} Q] [DecidableEq Q]
    [∀ i j : Q, Fintype (i ⟶ j)] (ρ : ℝ) :
    returnObstructionMatrix Q ρ =
      1 - ρ • (Quiver.arrowAdjMatrix Q ℝ)ᵀ + Quiver.returnMatrix Q ρ := by
  rfl

@[simp, grind =]
theorem returnObstructionMatrix_apply (Q : Type u) [Quiver.{v} Q] [DecidableEq Q]
    [∀ i j : Q, Fintype (i ⟶ j)] (ρ : ℝ) (i j : Q) :
    returnObstructionMatrix Q ρ i j =
      (if i = j then (1 : ℝ) else 0) - ρ * (Fintype.card (j ⟶ i) : ℝ) +
        ∑ a : i ⟶ j, Quiver.rhoPow ρ (Quiver.returnDist a) := by
  simp [returnObstructionMatrix_def, Matrix.one_apply]

/-- Entrywise comparison between `Papers.arxiv_2609_11200.returnObstructionMatrix` and
`Papers.arxiv_2609_11200.coarseObstructionMatrix` for any `2`-acyclic quiver when `0 ≤ ρ ≤ 1`. -/
theorem returnObstructionMatrix_le_coarseObstructionMatrix
    {Q : Type u} [Quiver.{v} Q] [DecidableEq Q] [∀ i j : Q, Fintype (i ⟶ j)]
    (hQ : Quiver.IsTwoAcyclic Q) {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (i j : Q) :
    returnObstructionMatrix Q ρ i j ≤ coarseObstructionMatrix Q ρ i j := by
  rw [returnObstructionMatrix_def, coarseObstructionMatrix_def]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.transpose_apply,
    smul_eq_mul]
  have hret := Quiver.returnMatrix_le_sq_smul_arrowAdjMatrix hQ hρ₀ hρ₁ i j
  simp only [Matrix.smul_apply, smul_eq_mul] at hret
  linarith

private lemma vecMul_le_vecMul_of_le {Q : Type u} [Fintype Q] {A B : Matrix Q Q ℝ}
    {u : Q → ℝ} (hu : 0 ≤ u) (hAB : ∀ i j : Q, A i j ≤ B i j) :
    Matrix.vecMul u A ≤ Matrix.vecMul u B := by
  intro j
  simp only [Matrix.vecMul_apply_eq_sum]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hAB i j) (hu i)

/-- Left multiplication by a nonnegative vector preserves the dominance of
`Papers.arxiv_2609_11200.returnObstructionMatrix` over
`Papers.arxiv_2609_11200.coarseObstructionMatrix` for any finite `2`-acyclic quiver when
`0 ≤ ρ ≤ 1`. -/
theorem vecMul_returnObstructionMatrix_le_coarseObstructionMatrix
    {Q : Type u} [Fintype Q] [Quiver.{v} Q] [DecidableEq Q] [∀ i j : Q, Fintype (i ⟶ j)]
    (hQ : Quiver.IsTwoAcyclic Q) {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    {u : Q → ℝ} (hu : 0 ≤ u) :
    Matrix.vecMul u (returnObstructionMatrix Q ρ) ≤
      Matrix.vecMul u (coarseObstructionMatrix Q ρ) :=
  vecMul_le_vecMul_of_le hu (returnObstructionMatrix_le_coarseObstructionMatrix hQ hρ₀ hρ₁)

/-- Coordinate evaluation of `vecMul (fun _ ↦ 1) (coarseObstructionMatrix Q ρ)` in terms of
vertex out-degree and in-degree. -/
theorem vecMul_one_coarseObstructionMatrix_apply
    (Q : Type u) [Quiver.{v} Q] [Fintype Q] [DecidableEq Q] [∀ i j : Q, Fintype (i ⟶ j)]
    (ρ : ℝ) (j : Q) :
    Matrix.vecMul (fun _ : Q ↦ (1 : ℝ)) (coarseObstructionMatrix Q ρ) j =
      1 - ρ * (Quiver.outDegree Q j : ℝ) + ρ ^ 2 * (Quiver.inDegree Q j : ℝ) := by
  rw [Matrix.vecMul_apply_eq_sum]
  simp only [one_mul, coarseObstructionMatrix_apply, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum]
  have hout : ∑ i : Q, (Fintype.card (j ⟶ i) : ℝ) = (Quiver.outDegree Q j : ℝ) := by
    simpa [Quiver.arrowAdjMatrix_apply] using Quiver.sum_arrowAdjMatrix_eq_outDegree ℝ j
  have hin : ∑ i : Q, (Fintype.card (i ⟶ j) : ℝ) = (Quiver.inDegree Q j : ℝ) := by
    simpa [Quiver.arrowAdjMatrix_apply] using
      Quiver.sum_arrowAdjMatrix_transpose_eq_inDegree ℝ j
  rw [hout, hin]

/-- Coordinate evaluation of `vecMul (fun _ ↦ 1) (returnObstructionMatrix Q ρ)` in terms of
vertex out-degree and the `j`-th column sum of `Quiver.returnMatrix Q ρ`. -/
theorem vecMul_one_returnObstructionMatrix_apply
    (Q : Type u) [Quiver.{v} Q] [Fintype Q] [DecidableEq Q] [∀ i j : Q, Fintype (i ⟶ j)]
    (ρ : ℝ) (j : Q) :
    Matrix.vecMul (fun _ : Q ↦ (1 : ℝ)) (returnObstructionMatrix Q ρ) j =
      1 - ρ * (Quiver.outDegree Q j : ℝ) + ∑ i : Q, Quiver.returnMatrix Q ρ i j := by
  rw [Matrix.vecMul_apply_eq_sum]
  simp only [one_mul, returnObstructionMatrix_apply, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum]
  have hout : ∑ i : Q, (Fintype.card (j ⟶ i) : ℝ) = (Quiver.outDegree Q j : ℝ) := by
    simpa [Quiver.arrowAdjMatrix_apply] using Quiver.sum_arrowAdjMatrix_eq_outDegree ℝ j
  rw [hout]
  simp only [Quiver.returnMatrix_apply]

end ObstructionMatrices

/-! ### Regular quiver evaluation -/

section Regular

/-- On any finite `d`-regular quiver `Q`, left multiplication of `coarseObstructionMatrix Q ρ`
by the all-ones vector evaluates constantly to `1 - ρ * d + ρ ^ 2 * d`. -/
theorem vecMul_one_coarseObstructionMatrix_of_isRegular_param
    {Q : Type u} [Quiver.{v} Q] [Fintype Q] [DecidableEq Q] [∀ i j : Q, Fintype (i ⟶ j)]
    {d : ℕ} (hQ : Quiver.IsRegular Q d) (ρ : ℝ) :
    Matrix.vecMul (fun _ : Q ↦ (1 : ℝ)) (coarseObstructionMatrix Q ρ) =
      fun _ ↦ 1 - ρ * (d : ℝ) + ρ ^ 2 * (d : ℝ) := by
  ext j
  have hj := (Quiver.isRegular_iff Q d).mp hQ j
  rw [vecMul_one_coarseObstructionMatrix_apply, hj.1, hj.2]

/-- On any finite `d`-regular quiver `Q`, left multiplication of
`coarseObstructionMatrix Q (1 / 2)` by the all-ones vector equals `fun _ ↦ 1 - (d : ℝ) / 4`. -/
theorem vecMul_one_coarseObstructionMatrix_of_isRegular
    {Q : Type u} [Quiver.{v} Q] [Fintype Q] [DecidableEq Q] [∀ i j : Q, Fintype (i ⟶ j)]
    {d : ℕ} (hQ : Quiver.IsRegular Q d) :
    Matrix.vecMul (fun _ : Q ↦ (1 : ℝ)) (coarseObstructionMatrix Q (1 / 2)) =
      fun _ ↦ 1 - (d : ℝ) / 4 := by
  rw [vecMul_one_coarseObstructionMatrix_of_isRegular_param hQ (1 / 2)]
  ext _
  ring

/-- For any finite `d`-regular quiver `Q` with `4 ≤ d`, the all-ones vector satisfies the coarse
obstruction inequality at `ρ = 1 / 2`. -/
theorem vecMul_one_coarseObstructionMatrix_le_zero_of_isRegular
    {Q : Type u} [Quiver.{v} Q] [Fintype Q] [DecidableEq Q] [∀ i j : Q, Fintype (i ⟶ j)]
    {d : ℕ} (hQ : Quiver.IsRegular Q d) (hd : 4 ≤ d) :
    Matrix.vecMul (fun _ : Q ↦ (1 : ℝ)) (coarseObstructionMatrix Q (1 / 2)) ≤ 0 := by
  rw [vecMul_one_coarseObstructionMatrix_of_isRegular hQ]
  intro _
  simp only [Pi.zero_apply]
  have hd' : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  linarith

end Regular

/-! ### Quadratic form identity and coarse minimality -/

section CoarseMinimality

/-- Quadratic-form identity for `Papers.arxiv_2609_11200.coarseObstructionMatrix`:
`u ᵥ* coarseObstructionMatrix Q ρ ⬝ᵥ u = ∑ i, u i ^ 2 - (ρ * (1 - ρ) / 2) * (u ᵥ* (M + Mᵀ) ⬝ᵥ u)`,
where `M = Quiver.arrowAdjMatrix Q ℝ`. -/
theorem dotProduct_vecMul_coarseObstructionMatrix
    (Q : Type u) [Quiver.{v} Q] [Fintype Q] [DecidableEq Q] [∀ i j : Q, Fintype (i ⟶ j)]
    (ρ : ℝ) (u : Q → ℝ) :
    dotProduct (Matrix.vecMul u (coarseObstructionMatrix Q ρ)) u =
      (∑ i : Q, u i ^ 2) -
        (ρ * (1 - ρ) / 2) *
          dotProduct (Matrix.vecMul u (Quiver.arrowAdjMatrix Q ℝ + (Quiver.arrowAdjMatrix Q ℝ)ᵀ))
            u := by
  set M := Quiver.arrowAdjMatrix Q ℝ
  have hvec :
      Matrix.vecMul u (coarseObstructionMatrix Q ρ) =
        u - ρ • Matrix.vecMul u Mᵀ + (ρ ^ 2) • Matrix.vecMul u M := by
    rw [coarseObstructionMatrix_def, Matrix.vecMul_add, Matrix.vecMul_sub, Matrix.vecMul_one,
      Matrix.vecMul_smul, Matrix.vecMul_smul]
  have hsym : dotProduct (Matrix.vecMul u Mᵀ) u = dotProduct (Matrix.vecMul u M) u :=
    Matrix.dotProduct_vecMul_transpose M u u
  have hsum :
      dotProduct (Matrix.vecMul u (M + Mᵀ)) u = 2 * dotProduct (Matrix.vecMul u M) u := by
    rw [Matrix.vecMul_add, add_dotProduct, hsym, two_mul]
  have huu : dotProduct u u = ∑ i : Q, u i ^ 2 := by
    simp [dotProduct, sq]
  rw [hvec, add_dotProduct, sub_dotProduct, smul_dotProduct, smul_dotProduct, hsym, huu, hsum,
    smul_eq_mul, smul_eq_mul]
  ring

/-- For a simply laced `2`-acyclic quiver `Q`, every entry of `M + Mᵀ` (the undirected adjacency
matrix) is at most `1`. -/
theorem arrowAdjMatrix_add_transpose_le_one
    {Q : Type u} [Quiver.{v} Q] [∀ i j : Q, Fintype (i ⟶ j)]
    (hsl : Quiver.IsSimplyLaced Q) (h2a : Quiver.IsTwoAcyclic Q) (i j : Q) :
    (Quiver.arrowAdjMatrix Q ℝ + (Quiver.arrowAdjMatrix Q ℝ)ᵀ) i j ≤ 1 := by
  simp only [Matrix.add_apply, Matrix.transpose_apply]
  have hij : Quiver.arrowAdjMatrix Q ℝ i j ≤ 1 :=
    Quiver.arrowAdjMatrix_le_one_of_isSimplyLaced hsl ℝ i j
  have hji : Quiver.arrowAdjMatrix Q ℝ j i ≤ 1 :=
    Quiver.arrowAdjMatrix_le_one_of_isSimplyLaced hsl ℝ j i
  by_cases hne : Nonempty (i ⟶ j)
  · obtain ⟨a⟩ := hne
    have hempty : IsEmpty (j ⟶ i) := h2a.isEmpty_hom_of_hom a
    have h0 : Quiver.arrowAdjMatrix Q ℝ j i = 0 := by
      rw [Quiver.arrowAdjMatrix_apply, Fintype.card_eq_zero_iff.mpr hempty, Nat.cast_zero]
    linarith
  · have hempty : IsEmpty (i ⟶ j) := not_nonempty_iff.mp hne
    have h0 : Quiver.arrowAdjMatrix Q ℝ i j = 0 := by
      rw [Quiver.arrowAdjMatrix_apply, Fintype.card_eq_zero_iff.mpr hempty, Nat.cast_zero]
    linarith

/-- For any finite simply laced `2`-acyclic quiver `Q` and any vector `u : Q → ℝ`, the quadratic
form of the undirected adjacency matrix `M + Mᵀ` satisfies
`u ᵥ* (M + Mᵀ) ⬝ᵥ u ≤ (Fintype.card Q - 1) * ∑ i, u i ^ 2`. -/
theorem dotProduct_vecMul_symAdj_le
    {Q : Type u} [Quiver.{v} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
    (hsl : Quiver.IsSimplyLaced Q) (h2a : Quiver.IsTwoAcyclic Q) (u : Q → ℝ) :
    dotProduct (Matrix.vecMul u (Quiver.arrowAdjMatrix Q ℝ + (Quiver.arrowAdjMatrix Q ℝ)ᵀ)) u ≤
      ((Fintype.card Q : ℝ) - 1) * ∑ i : Q, u i ^ 2 := by
  classical
  set A := Quiver.arrowAdjMatrix Q ℝ + (Quiver.arrowAdjMatrix Q ℝ)ᵀ
  have hdiag : ∀ i : Q, A i i = 0 := fun i ↦ by
    simp only [A, Matrix.add_apply, Matrix.transpose_apply]
    rw [Quiver.arrowAdjMatrix_apply_self_eq_zero_of_isLoopless h2a.isLoopless ℝ i, add_zero]
  have hnonneg : ∀ i j : Q, 0 ≤ A i j := fun i j ↦ by
    simp only [A, Matrix.add_apply, Matrix.transpose_apply, Quiver.arrowAdjMatrix_apply]
    positivity
  have hle : ∀ i j : Q, A i j ≤ 1 := arrowAdjMatrix_add_transpose_le_one hsl h2a
  have hterm : ∀ j i : Q,
      u i * A i j * u j ≤ (u i ^ 2 + u j ^ 2) / 2 - (if i = j then u j ^ 2 else 0) := by
    intro j i
    by_cases hij : i = j
    · subst hij
      rw [hdiag i]
      simp only [mul_zero, zero_mul, ↓reduceIte]
      linarith
    · simp only [hij, ↓reduceIte, sub_zero]
      have hamgm : u i * u j ≤ (u i ^ 2 + u j ^ 2) / 2 := by
        nlinarith [sq_nonneg (u i - u j)]
      have hsqnn : 0 ≤ (u i ^ 2 + u j ^ 2) / 2 := by positivity
      calc u i * A i j * u j = A i j * (u i * u j) := by ring
        _ ≤ A i j * ((u i ^ 2 + u j ^ 2) / 2) := mul_le_mul_of_nonneg_left hamgm (hnonneg i j)
        _ ≤ 1 * ((u i ^ 2 + u j ^ 2) / 2) := mul_le_mul_of_nonneg_right (hle i j) hsqnn
        _ = (u i ^ 2 + u j ^ 2) / 2 := one_mul _
  calc dotProduct (Matrix.vecMul u A) u
      = ∑ j : Q, ∑ i : Q, u i * A i j * u j := by
        simp [dotProduct, Matrix.vecMul_apply_eq_sum, Finset.sum_mul]
    _ ≤ ∑ j : Q, ∑ i : Q, ((u i ^ 2 + u j ^ 2) / 2 - (if i = j then u j ^ 2 else 0)) :=
        Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i _ ↦ hterm j i
    _ = ((Fintype.card Q : ℝ) - 1) * ∑ i : Q, u i ^ 2 := by
        simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
          Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum]
        ring

/-- For a finite simply laced `2`-acyclic quiver `Q` on at most `8` vertices and `0 < ρ < 1`, the
quadratic form associated to `Papers.arxiv_2609_11200.coarseObstructionMatrix Q ρ` is strictly
positive on every nonzero vector `u : Q → ℝ`. -/
theorem dotProduct_vecMul_coarseObstructionMatrix_pos_of_card_le_eight
    {Q : Type u} [Quiver.{v} Q] [Fintype Q] [DecidableEq Q] [∀ i j : Q, Fintype (i ⟶ j)]
    (hsl : Quiver.IsSimplyLaced Q) (h2a : Quiver.IsTwoAcyclic Q) (hcard : Fintype.card Q ≤ 8)
    {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) {u : Q → ℝ} (hne : u ≠ 0) :
    0 < dotProduct (Matrix.vecMul u (coarseObstructionMatrix Q ρ)) u := by
  rw [dotProduct_vecMul_coarseObstructionMatrix]
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hne
  have hne_Q : Nonempty Q := ⟨i₀⟩
  have hcard_pos : 1 ≤ Fintype.card Q := Fintype.card_pos
  have hsq_pos : 0 < ∑ i : Q, u i ^ 2 := by
    refine lt_of_lt_of_le (sq_pos_of_ne_zero hi₀) ?_
    exact Finset.single_le_sum (fun i _ ↦ sq_nonneg (u i)) (Finset.mem_univ i₀)
  have hsym := dotProduct_vecMul_symAdj_le hsl h2a u
  have hcoeff_pos : 0 < ρ * (1 - ρ) / 2 := by nlinarith
  have hcoeff_le : ρ * (1 - ρ) / 2 ≤ 1 / 8 := by nlinarith [sq_nonneg (ρ - 1 / 2)]
  have hcard_nonneg : 0 ≤ (Fintype.card Q : ℝ) - 1 := by
    have h1 : (1 : ℝ) ≤ (Fintype.card Q : ℝ) := by exact_mod_cast hcard_pos
    linarith
  have hcard_le : (Fintype.card Q : ℝ) - 1 ≤ 7 := by
    have h8 : (Fintype.card Q : ℝ) ≤ 8 := by exact_mod_cast hcard
    linarith
  have hbound :
      (ρ * (1 - ρ) / 2) *
          dotProduct
            (Matrix.vecMul u (Quiver.arrowAdjMatrix Q ℝ + (Quiver.arrowAdjMatrix Q ℝ)ᵀ)) u ≤
        (7 / 8 : ℝ) * ∑ i : Q, u i ^ 2 := by
    calc (ρ * (1 - ρ) / 2) *
            dotProduct
              (Matrix.vecMul u (Quiver.arrowAdjMatrix Q ℝ + (Quiver.arrowAdjMatrix Q ℝ)ᵀ)) u
        ≤ (ρ * (1 - ρ) / 2) * (((Fintype.card Q : ℝ) - 1) * ∑ i : Q, u i ^ 2) :=
          mul_le_mul_of_nonneg_left hsym hcoeff_pos.le
      _ ≤ (1 / 8 : ℝ) * (((Fintype.card Q : ℝ) - 1) * ∑ i : Q, u i ^ 2) :=
          mul_le_mul_of_nonneg_right hcoeff_le (mul_nonneg hcard_nonneg hsq_pos.le)
      _ ≤ (1 / 8 : ℝ) * (7 * ∑ i : Q, u i ^ 2) := by
          gcongr
      _ = (7 / 8 : ℝ) * ∑ i : Q, u i ^ 2 := by ring
  linarith

/-- **Coarse minimality**: if `Q` is a nonempty finite simply laced `2`-acyclic quiver and there
exist `0 < ρ < 1` and a strictly positive vector `u : Q → ℝ` with
`vecMul u (coarseObstructionMatrix Q ρ) ≤ 0`, then `9 ≤ Fintype.card Q`. -/
theorem nine_le_card_of_vecMul_coarseObstructionMatrix_le_zero
    {Q : Type u} [Quiver.{v} Q] [Fintype Q] [Nonempty Q] [DecidableEq Q]
    [∀ i j : Q, Fintype (i ⟶ j)] (hsl : Quiver.IsSimplyLaced Q) (h2a : Quiver.IsTwoAcyclic Q)
    {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) {u : Q → ℝ} (hu : ∀ i, 0 < u i)
    (hle : Matrix.vecMul u (coarseObstructionMatrix Q ρ) ≤ 0) :
    9 ≤ Fintype.card Q := by
  by_contra hlt
  have hcard : Fintype.card Q ≤ 8 := by omega
  obtain ⟨i₀⟩ := ‹Nonempty Q›
  have hne : u ≠ 0 := fun h ↦ by
    have h0 := congrFun h i₀
    exact (hu i₀).ne' h0
  have hpos :=
    dotProduct_vecMul_coarseObstructionMatrix_pos_of_card_le_eight hsl h2a hcard hρ₀ hρ₁ hne
  have hnonpos : dotProduct (Matrix.vecMul u (coarseObstructionMatrix Q ρ)) u ≤ 0 := by
    rw [dotProduct]
    exact Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonpos_of_nonneg (hle i) (hu i).le
  linarith

end CoarseMinimality

/-! ### Circulant step quiver evaluations -/

section Circulant

open Quiver (CirculantStepQuiver isRegular_circulantStepQuiver returnDist_circulantStepQuiver)

/-- Bijection between incoming arrows into `j` in `CirculantStepQuiver n k` and `Fin k`. -/
private def circulantCostarEquiv {n k : ℕ} (hn : 0 < n) (j : CirculantStepQuiver n k) :
    (Σ i : CirculantStepQuiver n k, i ⟶ j) ≃ Fin k where
  toFun x := x.2.1
  invFun s :=
    ⟨⟨⟨((j.val : ℕ) + n - (s.1 + 1) % n) % n, Nat.mod_lt _ hn⟩⟩,
      ⟨s, by
        have hr : (s.1 + 1) % n < n := Nat.mod_lt _ hn
        have hj : (j.val : ℕ) < n := j.val.isLt
        rw [Nat.add_mod (((j.val : ℕ) + n - (s.1 + 1) % n) % n) (s.1 + 1) n, Nat.mod_mod,
          Nat.mod_add_mod, Nat.sub_add_cancel (by omega), Nat.add_mod_right,
          Nat.mod_eq_of_lt hj]⟩⟩
  left_inv := by
    rintro ⟨⟨⟨i, hi⟩⟩, ⟨s, hs⟩⟩
    dsimp only at hs
    ext
    · dsimp only
      have hr : (s.1 + 1) % n < n := Nat.mod_lt _ hn
      rw [← hs, Nat.add_mod i (s.1 + 1) n, Nat.mod_eq_of_lt hi]
      set r := (s.1 + 1) % n
      by_cases hlt : i + r < n
      · have hir : (i + r) % n = i + r := Nat.mod_eq_of_lt hlt
        rw [hir, show i + r + n - r = i + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
      · have hlt2 : i + r < n + n := by omega
        have hir : (i + r) % n = i + r - n := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hir, show i + r - n + n - r = i by omega, Nat.mod_eq_of_lt hi]
    · rfl
  right_inv _ := rfl

/-- For `0 < k < n`, the `j`-th column sum of the return-distance matrix of
`CirculantStepQuiver n k` equals `∑ s : Fin k, ρ ^ ((n - (s.1 + 1) + k - 1) / k)`. -/
theorem sum_col_returnMatrix_circulantStepQuiver {n k : ℕ} (hk : 0 < k) (hn : k < n)
    (ρ : ℝ) (j : CirculantStepQuiver n k) :
    ∑ i : CirculantStepQuiver n k, Quiver.returnMatrix (CirculantStepQuiver n k) ρ i j =
      ∑ s : Fin k, ρ ^ ((n - (s.1 + 1) + k - 1) / k) := by
  have hn0 : 0 < n := hk.trans hn
  simp only [Quiver.returnMatrix_apply]
  rw [← Fintype.sum_sigma (α := fun i : CirculantStepQuiver n k ↦ i ⟶ j)
    (f := fun x ↦ Quiver.rhoPow ρ (Quiver.returnDist x.2))]
  refine Fintype.sum_equiv (circulantCostarEquiv hn0 j) _ _ fun x ↦ ?_
  change Quiver.rhoPow ρ (Quiver.returnDist x.2) = ρ ^ ((n - (x.2.1.1 + 1) + k - 1) / k)
  rw [returnDist_circulantStepQuiver hk hn x.2, Quiver.rhoPow_coe]

/-- For `0 < k < n`, each coordinate of
`vecMul (fun _ ↦ 1) (returnObstructionMatrix (CirculantStepQuiver n k) ρ)` equals
`1 - ρ * k + ∑ s : Fin k, ρ ^ ((n - (s.1 + 1) + k - 1) / k)`. -/
theorem vecMul_one_returnObstructionMatrix_circulantStepQuiver {n k : ℕ} (hk : 0 < k)
    (hn : k < n) (ρ : ℝ) (j : CirculantStepQuiver n k) :
    Matrix.vecMul (fun _ ↦ (1 : ℝ)) (returnObstructionMatrix (CirculantStepQuiver n k) ρ) j =
      1 - ρ * (k : ℝ) + ∑ s : Fin k, ρ ^ ((n - (s.1 + 1) + k - 1) / k) := by
  have hn0 : 0 < n := hk.trans hn
  have hreg := (Quiver.isRegular_iff (CirculantStepQuiver n k) k).mp
    (isRegular_circulantStepQuiver hn0) j
  rw [vecMul_one_returnObstructionMatrix_apply, hreg.2,
    sum_col_returnMatrix_circulantStepQuiver hk hn ρ j]

/-- On the sparse nine-vertex quiver `CirculantStepQuiver 9 3`, the return obstruction matrix
at `ρ = 1 / 2` annihilates the all-ones vector on the left. -/
theorem vecMul_one_returnObstructionMatrix_circulantStepQuiver_nine_three :
    Matrix.vecMul (fun _ ↦ (1 : ℝ))
      (returnObstructionMatrix (CirculantStepQuiver 9 3) (1 / 2)) = 0 := by
  ext j
  rw [vecMul_one_returnObstructionMatrix_circulantStepQuiver (by omega) (by omega) (1 / 2) j,
    Fin.sum_univ_three]
  norm_num

/-- On `CirculantStepQuiver 10 2`, left multiplication of `returnObstructionMatrix` at `ρ = 2 / 3`
by the all-ones vector evaluates constantly to `-(1 / 243)`. -/
theorem vecMul_one_returnObstructionMatrix_circulantStepQuiver_ten_two :
    Matrix.vecMul (fun _ ↦ (1 : ℝ))
      (returnObstructionMatrix (CirculantStepQuiver 10 2) (2 / 3)) =
      fun _ ↦ -(1 / 243) := by
  ext j
  rw [vecMul_one_returnObstructionMatrix_circulantStepQuiver (by omega) (by omega) (2 / 3) j,
    Fin.sum_univ_two]
  norm_num

/-- For every `n ≥ 10`, every coordinate of
`vecMul (fun _ ↦ 1) (returnObstructionMatrix (CirculantStepQuiver n 2) (2 / 3))` is at most
`-(1 / 243)`. -/
theorem vecMul_one_returnObstructionMatrix_circulantStepQuiver_ge_ten_le
    {n : ℕ} (hn : 10 ≤ n) (i : CirculantStepQuiver n 2) :
    Matrix.vecMul (fun _ ↦ (1 : ℝ))
        (returnObstructionMatrix (CirculantStepQuiver n 2) (2 / 3)) i ≤ -(1 / 243) := by
  rw [vecMul_one_returnObstructionMatrix_circulantStepQuiver (by omega) (by omega) (2 / 3) i,
    Fin.sum_univ_two]
  have h1 : 5 ≤ (n - (0 + 1) + 2 - 1) / 2 := by omega
  have h2 : 4 ≤ (n - (1 + 1) + 2 - 1) / 2 := by omega
  have hp1 : (2 / 3 : ℝ) ^ ((n - (0 + 1) + 2 - 1) / 2) ≤ (2 / 3 : ℝ) ^ 5 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) h1
  have hp2 : (2 / 3 : ℝ) ^ ((n - (1 + 1) + 2 - 1) / 2) ≤ (2 / 3 : ℝ) ^ 4 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) h2
  dsimp only [Fin.val_zero, Fin.val_one]
  linarith [show (1 : ℝ) - 2 / 3 * 2 + (2 / 3 : ℝ) ^ 5 + (2 / 3 : ℝ) ^ 4 = -(1 / 243) by norm_num]

/-- For every `n ≥ 10`, every coordinate of
`vecMul (fun _ ↦ 1) (returnObstructionMatrix (CirculantStepQuiver n 2) (2 / 3))` is strictly
negative. -/
theorem vecMul_one_returnObstructionMatrix_circulantStepQuiver_ge_ten_lt
    {n : ℕ} (hn : 10 ≤ n) (i : CirculantStepQuiver n 2) :
    Matrix.vecMul (fun _ ↦ (1 : ℝ))
      (returnObstructionMatrix (CirculantStepQuiver n 2) (2 / 3)) i < 0 :=
  (vecMul_one_returnObstructionMatrix_circulantStepQuiver_ge_ten_le hn i).trans_lt (by norm_num)

/-- For every `n ≥ 10`, the all-ones vector satisfies the return-obstruction inequality on
`CirculantStepQuiver n 2` at `ρ = 2 / 3`. -/
theorem vecMul_one_returnObstructionMatrix_circulantStepQuiver_ge_ten
    {n : ℕ} (hn : 10 ≤ n) :
    Matrix.vecMul (fun _ ↦ (1 : ℝ))
      (returnObstructionMatrix (CirculantStepQuiver n 2) (2 / 3)) ≤ 0 :=
  fun i ↦ (vecMul_one_returnObstructionMatrix_circulantStepQuiver_ge_ten_lt hn i).le

end Circulant

/-! ### Sharpness and separation witnesses -/

section Witnesses

open Quiver (CirculantStepQuiver isRegular_circulantStepQuiver isTwoAcyclic_circulantStepQuiver
  isSimplyLaced_circulantStepQuiver)

/-- The oriented `3`-cycle with `4` parallel arrows on each edge. -/
@[ext]
structure FourRegularTriangle : Type where
  /-- The vertex residue in `Fin 3`. -/
  val : Fin 3
  deriving DecidableEq

namespace FourRegularTriangle

/-- Equivalence between vertices of `FourRegularTriangle` and `Fin 3`. -/
def equivFin : FourRegularTriangle ≃ Fin 3 :=
  ⟨val, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

instance instFintype : Fintype FourRegularTriangle :=
  Fintype.ofEquiv (Fin 3) equivFin.symm

@[simp, grind =]
theorem card_fourRegularTriangle : Fintype.card FourRegularTriangle = 3 := by
  rw [Fintype.card_congr equivFin, Fintype.card_fin]

instance instQuiver : Quiver.{0} FourRegularTriangle where
  Hom i j := Subtype fun _ : Fin 4 ↦ (i.val.1 + 1) % 3 = j.val.1

instance instDecidableEqHom (i j : FourRegularTriangle) : DecidableEq (i ⟶ j) :=
  inferInstanceAs (DecidableEq (Subtype fun _ : Fin 4 ↦ (i.val.1 + 1) % 3 = j.val.1))

instance instFintypeHom (i j : FourRegularTriangle) : Fintype (i ⟶ j) :=
  inferInstanceAs (Fintype (Subtype fun _ : Fin 4 ↦ (i.val.1 + 1) % 3 = j.val.1))

private def starEquiv (i : FourRegularTriangle) : Quiver.Star i ≃ Fin 4 where
  toFun x := x.2.1
  invFun a := ⟨⟨⟨(i.val.1 + 1) % 3, Nat.mod_lt _ (by omega)⟩⟩, ⟨a, rfl⟩⟩
  left_inv := by
    rintro ⟨⟨⟨j, hj⟩⟩, ⟨a, ha⟩⟩
    dsimp only at ha
    subst ha
    rfl
  right_inv _ := rfl

private def costarEquiv (j : FourRegularTriangle) : Quiver.Costar j ≃ Fin 4 where
  toFun x := x.2.1
  invFun a :=
    ⟨⟨⟨(j.val.1 + 2) % 3, Nat.mod_lt _ (by omega)⟩⟩,
      ⟨a, by
        dsimp only
        have hj : j.val.1 < 3 := j.val.isLt
        omega⟩⟩
  left_inv := by
    rintro ⟨⟨⟨i, hi⟩⟩, ⟨a, ha⟩⟩
    dsimp only at ha
    ext
    · dsimp only
      omega
    · rfl
  right_inv _ := rfl

end FourRegularTriangle

/-- `FourRegularTriangle` is `4`-regular. -/
theorem isRegular_fourRegularTriangle : Quiver.IsRegular FourRegularTriangle 4 := by
  rw [Quiver.isRegular_iff]
  intro x
  refine ⟨?_, ?_⟩
  · rw [Quiver.inDegree_def, Nat.card_congr (FourRegularTriangle.costarEquiv x),
      Nat.card_eq_fintype_card, Fintype.card_fin]
  · rw [Quiver.outDegree_def, Nat.card_congr (FourRegularTriangle.starEquiv x),
      Nat.card_eq_fintype_card, Fintype.card_fin]

/-- `FourRegularTriangle` is `2`-acyclic. -/
theorem isTwoAcyclic_fourRegularTriangle : Quiver.IsTwoAcyclic FourRegularTriangle := by
  intro i j a b
  have ha := a.2
  have hb := b.2
  have hi : i.val.1 < 3 := i.val.isLt
  have hj : j.val.1 < 3 := j.val.isLt
  omega

/-- `FourRegularTriangle` is not simply laced. -/
theorem not_isSimplyLaced_fourRegularTriangle : ¬ Quiver.IsSimplyLaced FourRegularTriangle := by
  intro h
  have hsub := h (⟨0⟩ : FourRegularTriangle) ⟨1⟩
  have heq : (⟨0, by decide⟩ : (⟨0⟩ : FourRegularTriangle) ⟶ ⟨1⟩) = ⟨1, by decide⟩ :=
    Subsingleton.elim _ _
  exact absurd (congrArg (fun x ↦ x.1) heq) (by decide)

/-- Exact sharpness of coarse minimality: `CirculantStepQuiver 9 4` is a nontrivial `9`-vertex
simply laced `2`-acyclic `4`-regular quiver whose coarse obstruction matrix at `ρ = 1 / 2`
annihilates the all-ones vector. -/
theorem coarseObstructionMatrix_sharpness_circulantStepQuiver_nine_four :
    Nontrivial (CirculantStepQuiver 9 4) ∧
      Fintype.card (CirculantStepQuiver 9 4) = 9 ∧
      Quiver.IsSimplyLaced (CirculantStepQuiver 9 4) ∧
      Quiver.IsTwoAcyclic (CirculantStepQuiver 9 4) ∧
      Quiver.IsRegular (CirculantStepQuiver 9 4) 4 ∧
      Matrix.vecMul (fun _ ↦ (1 : ℝ))
        (coarseObstructionMatrix (CirculantStepQuiver 9 4) (1 / 2)) = 0 := by
  have hreg : Quiver.IsRegular (CirculantStepQuiver 9 4) 4 :=
    isRegular_circulantStepQuiver (by omega)
  refine ⟨⟨⟨⟨0⟩, ⟨1⟩, by decide⟩⟩, CirculantStepQuiver.card_circulantStepQuiver 9 4,
    isSimplyLaced_circulantStepQuiver (by omega),
    isTwoAcyclic_circulantStepQuiver (by omega), hreg, ?_⟩
  rw [vecMul_one_coarseObstructionMatrix_of_isRegular hreg]
  ext _
  norm_num

/-- Separation witness at `9` vertices: while `returnObstructionMatrix` annihilates `1` on
`CirculantStepQuiver 9 3` at `ρ = 1 / 2`, `coarseObstructionMatrix` evaluates to `1 / 4 > 0`. -/
theorem coarseObstructionMatrix_circulantStepQuiver_nine_three_pos :
    Nontrivial (CirculantStepQuiver 9 3) ∧
      Quiver.IsSimplyLaced (CirculantStepQuiver 9 3) ∧
      Quiver.IsTwoAcyclic (CirculantStepQuiver 9 3) ∧
      Matrix.vecMul (fun _ ↦ (1 : ℝ))
        (coarseObstructionMatrix (CirculantStepQuiver 9 3) (1 / 2)) = fun _ ↦ 1 / 4 := by
  have hreg : Quiver.IsRegular (CirculantStepQuiver 9 3) 3 :=
    isRegular_circulantStepQuiver (by omega)
  refine ⟨⟨⟨⟨0⟩, ⟨1⟩, by decide⟩⟩, isSimplyLaced_circulantStepQuiver (by omega),
    isTwoAcyclic_circulantStepQuiver (by omega), ?_⟩
  rw [vecMul_one_coarseObstructionMatrix_of_isRegular hreg]
  ext _
  norm_num

/-- Separation witness on the infinite family `CirculantStepQuiver n 2` (`2 < n`): for every
`ρ : ℝ`, `coarseObstructionMatrix` evaluated on `1` stays bounded below by `1 / 2 > 0`. -/
theorem coarseObstructionMatrix_circulantStepQuiver_two_n_pos {n : ℕ} (hn : 2 < n)
    (ρ : ℝ) (i : CirculantStepQuiver n 2) :
    1 / 2 ≤ Matrix.vecMul (fun _ ↦ (1 : ℝ))
      (coarseObstructionMatrix (CirculantStepQuiver n 2) ρ) i := by
  have hreg : Quiver.IsRegular (CirculantStepQuiver n 2) 2 :=
    isRegular_circulantStepQuiver (by omega)
  rw [vecMul_one_coarseObstructionMatrix_of_isRegular_param hreg ρ]
  nlinarith [sq_nonneg (ρ - 1 / 2)]

/-- Hypothesis-sharpness witnesses for coarse minimality on fewer than `9` vertices:
- `FourRegularTriangle` has `3` vertices, is `2`-acyclic, and satisfies the coarse obstruction
  equality at `ρ = 1 / 2`, showing `Quiver.IsSimplyLaced` cannot be dropped;
- `CirculantStepQuiver 5 4` has `5` vertices, is simply laced and loopless, and satisfies the
  coarse obstruction equality at `ρ = 1 / 2`, showing `Quiver.IsTwoAcyclic` cannot be dropped. -/
theorem coarseMinimality_sharpness_witnesses :
    (Nontrivial FourRegularTriangle ∧ Fintype.card FourRegularTriangle = 3 ∧
      Quiver.IsTwoAcyclic FourRegularTriangle ∧ ¬ Quiver.IsSimplyLaced FourRegularTriangle ∧
      Matrix.vecMul (fun _ ↦ (1 : ℝ))
        (coarseObstructionMatrix FourRegularTriangle (1 / 2)) = 0) ∧
    (Nontrivial (CirculantStepQuiver 5 4) ∧ Fintype.card (CirculantStepQuiver 5 4) = 5 ∧
      Quiver.IsSimplyLaced (CirculantStepQuiver 5 4) ∧
      Quiver.IsLoopless (CirculantStepQuiver 5 4) ∧
      ¬ Quiver.IsTwoAcyclic (CirculantStepQuiver 5 4) ∧
      Matrix.vecMul (fun _ ↦ (1 : ℝ))
        (coarseObstructionMatrix (CirculantStepQuiver 5 4) (1 / 2)) = 0) := by
  refine ⟨?_, ?_⟩
  · refine ⟨⟨⟨⟨0⟩, ⟨1⟩, by decide⟩⟩, FourRegularTriangle.card_fourRegularTriangle,
      isTwoAcyclic_fourRegularTriangle, not_isSimplyLaced_fourRegularTriangle, ?_⟩
    rw [vecMul_one_coarseObstructionMatrix_of_isRegular isRegular_fourRegularTriangle]
    ext _
    norm_num
  · have hloop : Quiver.IsLoopless (CirculantStepQuiver 5 4) := by
      intro i
      refine ⟨fun a ↦ ?_⟩
      have ha := a.2
      have hi : i.val.1 < 5 := i.val.isLt
      have hs : a.1.1 < 4 := a.1.isLt
      omega
    have hn2a : ¬ Quiver.IsTwoAcyclic (CirculantStepQuiver 5 4) := fun h ↦
      h (⟨0, by decide⟩ : (⟨0⟩ : CirculantStepQuiver 5 4) ⟶ ⟨1⟩)
        (⟨3, by decide⟩ : (⟨1⟩ : CirculantStepQuiver 5 4) ⟶ ⟨0⟩)
    have hreg : Quiver.IsRegular (CirculantStepQuiver 5 4) 4 :=
      isRegular_circulantStepQuiver (by omega)
    refine ⟨⟨⟨⟨0⟩, ⟨1⟩, by decide⟩⟩, CirculantStepQuiver.card_circulantStepQuiver 5 4,
      isSimplyLaced_circulantStepQuiver (by omega), hloop, hn2a, ?_⟩
    rw [vecMul_one_coarseObstructionMatrix_of_isRegular hreg]
    ext _
    norm_num

end Witnesses

end Papers.arxiv_2609_11200
