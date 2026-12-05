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

public import PaperLib.RepresentationTheory.Quiver.CompletedPath.Potential
public import Papers.arxiv_2609_11200.CoarseMinimality
public import Papers.arxiv_2609_11200.JacobianObstruction

/-!
# Counterexamples to Jacobi-Finiteness of Quivers with Potentials

This module formalizes Section 5 and Theorem `theorem:main-counterexamples` of Wen Chang and
QuanYu Tang, *"Obstructions to Jacobi-Finiteness of Quivers with Potentials"*
(`arXiv:2609.11200v1`), proving under standard Lean axioms that several explicit families of
finite `2`-acyclic quivers admit no Jacobi-finite potential over any field `K`:

1. **Regular quivers (`proposition:regular-quivers`)**:
   `Papers.arxiv_2609_11200.proposition_regular_quivers` and
   `Papers.arxiv_2609_11200.infinite_of_regular_quiver` prove that every nonempty finite
   `2`-acyclic `d`-regular quiver with `d ≥ 4` has an infinite-dimensional completed Jacobian
   algebra for every field `K` and every potential `W`.
2. **Smallest 3-vertex example (`fig:four-regular-triangle`)**:
   `Papers.arxiv_2609_11200.fourRegularTriangle_jacobiInfinite`,
   `Papers.arxiv_2609_11200.fourRegularTriangle_infinite`, and
   `Papers.arxiv_2609_11200.fourRegularTriangle_summary` specialize to the `4`-regular oriented
   `3`-cycle with four parallel arrows on each edge.
3. **Coarse minimality (`proposition:coarse-minimality`)**:
   `Papers.arxiv_2609_11200.proposition_coarse_minimality` records that the coarse quadratic
   criterion cannot detect any simply-laced `2`-acyclic quiver on fewer than `9` vertices, while
   `Papers.arxiv_2609_11200.not_coarse_obstruction_of_isRegular` shows that for `d`-regular
   quivers with `d ≤ 3`, the coarse quadratic form is positive definite for all `0 < ρ < 1`.
4. **Sparse nine-vertex example (`fig:q-nine`)**:
   `Papers.arxiv_2609_11200.circulantStepQuiver_nine_three_jacobiInfinite`,
   `Papers.arxiv_2609_11200.circulantStepQuiver_nine_three_infinite`, and
   `Papers.arxiv_2609_11200.circulantStepQuiver_nine_three_summary` treat the simply-laced
   `3`-regular quiver `Q_{3,9} = Quiver.CirculantStepQuiver 9 3`.
5. **Infinite `2`-in/`2`-out simply-laced family (`proposition:q-n`, `fig:q-n`)**:
   `Papers.arxiv_2609_11200.proposition_q_n`, `Papers.arxiv_2609_11200.infinite_q_n`, and
   `Papers.arxiv_2609_11200.q_n_summary` establish Jacobi-infiniteness for
   `Q_{2,n} = Quiver.CirculantStepQuiver n 2` whenever `n ≥ 10`.
6. **Main theorem (`theorem:main-counterexamples`)**:
   `Papers.arxiv_2609_11200.main_counterexamples`,
   `Papers.arxiv_2609_11200.main_counterexamples_infinite`, and the concrete non-vacuity witness
   `Papers.arxiv_2609_11200.schroer_question_counterexample_witnesses`.
-/

public section

namespace Papers.arxiv_2609_11200

open Quiver Quiver.CompletedPathAlgebra
open scoped Matrix

universe u v w

/-! ### Regular quivers and the 4-regular triangle -/

section RegularQuivers

/-- **Proposition (`proposition:regular-quivers`)**: if `Q` is a nonempty finite `2`-acyclic
`d`-regular quiver with `d ≥ 4`, then `CompletedJacobianAlgebra K Q W` is not finite-dimensional
over `K` for every field `K` and every potential `W` on `Q`. -/
theorem proposition_regular_quivers {Q : Type u} [Quiver.{v} Q] [Finite Q] [Nonempty Q]
    [∀ i j : Q, Finite (i ⟶ j)] (hQ : Quiver.IsTwoAcyclic Q) {d : ℕ}
    (hreg : Quiver.IsRegular Q d) (hd : 4 ≤ d) (K : Type w) [Field K]
    (W : CompletedPathAlgebra K Q) :
    ¬ FiniteDimensional K (CompletedJacobianAlgebra K Q W) := by
  classical
  let _ : Fintype Q := Fintype.ofFinite Q
  let _ : ∀ i j : Q, Fintype (i ⟶ j) := fun _ _ ↦ Fintype.ofFinite _
  exact coarse_obstruction hQ (by norm_num) (by norm_num) (fun _ ↦ one_pos)
    (vecMul_one_coarseObstructionMatrix_le_zero_of_isRegular hreg hd) K W

/-- Infinitude form of `Papers.arxiv_2609_11200.proposition_regular_quivers`: every nonempty
finite `2`-acyclic `d`-regular quiver with `d ≥ 4` has an infinite completed Jacobian algebra for
every field `K` and every potential `W` on `Q`. -/
theorem infinite_of_regular_quiver {Q : Type u} [Quiver.{v} Q] [Finite Q] [Nonempty Q]
    [∀ i j : Q, Finite (i ⟶ j)] (hQ : Quiver.IsTwoAcyclic Q) {d : ℕ}
    (hreg : Quiver.IsRegular Q d) (hd : 4 ≤ d) (K : Type w) [Field K]
    (W : CompletedPathAlgebra K Q) :
    Infinite (CompletedJacobianAlgebra K Q W) := by
  classical
  let _ : Fintype Q := Fintype.ofFinite Q
  let _ : ∀ i j : Q, Fintype (i ⟶ j) := fun _ _ ↦ Fintype.ofFinite _
  exact infinite_of_coarse_obstruction hQ (by norm_num) (by norm_num) (fun _ ↦ one_pos)
    (vecMul_one_coarseObstructionMatrix_le_zero_of_isRegular hreg hd) K W

/-- On `FourRegularTriangle` (the oriented `3`-cycle with `4` parallel arrows on each edge,
`fig:four-regular-triangle`), the completed Jacobian algebra is not finite-dimensional for any
field `K` and any potential `W`. -/
theorem fourRegularTriangle_jacobiInfinite (K : Type w) [Field K]
    (W : CompletedPathAlgebra K FourRegularTriangle) :
    ¬ FiniteDimensional K (CompletedJacobianAlgebra K FourRegularTriangle W) := by
  have : Nonempty FourRegularTriangle := ⟨⟨0⟩⟩
  exact proposition_regular_quivers isTwoAcyclic_fourRegularTriangle
    isRegular_fourRegularTriangle le_rfl K W

/-- Infinitude form of `Papers.arxiv_2609_11200.fourRegularTriangle_jacobiInfinite`. -/
theorem fourRegularTriangle_infinite (K : Type w) [Field K]
    (W : CompletedPathAlgebra K FourRegularTriangle) :
    Infinite (CompletedJacobianAlgebra K FourRegularTriangle W) := by
  have : Nonempty FourRegularTriangle := ⟨⟨0⟩⟩
  exact infinite_of_regular_quiver isTwoAcyclic_fourRegularTriangle
    isRegular_fourRegularTriangle le_rfl K W

/-- Combined structural and obstruction summary for the `4`-regular triangle
(`fig:four-regular-triangle`): it has `3` vertices, is `2`-acyclic and `4`-regular, is not
simply-laced, attains the critical coarse-obstruction equality at `ρ = 1 / 2`, and admits no
Jacobi-finite potential over any field `K`. -/
theorem fourRegularTriangle_summary :
    Fintype.card FourRegularTriangle = 3 ∧
      Quiver.IsTwoAcyclic FourRegularTriangle ∧
      Quiver.IsRegular FourRegularTriangle 4 ∧
      ¬ Quiver.IsSimplyLaced FourRegularTriangle ∧
      Matrix.vecMul (1 : FourRegularTriangle → ℝ)
        (coarseObstructionMatrix FourRegularTriangle (1 / 2)) = 0 ∧
      ∀ (K : Type w) [Field K] (W : CompletedPathAlgebra K FourRegularTriangle),
        ¬ FiniteDimensional K (CompletedJacobianAlgebra K FourRegularTriangle W) := by
  refine ⟨FourRegularTriangle.card_fourRegularTriangle, isTwoAcyclic_fourRegularTriangle,
    isRegular_fourRegularTriangle, not_isSimplyLaced_fourRegularTriangle, ?_,
    fun K _ W ↦ fourRegularTriangle_jacobiInfinite K W⟩
  change Matrix.vecMul (fun _ : FourRegularTriangle ↦ (1 : ℝ))
    (coarseObstructionMatrix FourRegularTriangle (1 / 2)) = 0
  rw [vecMul_one_coarseObstructionMatrix_of_isRegular isRegular_fourRegularTriangle]
  ext _
  norm_num

end RegularQuivers

/-! ### Coarse minimality and failure of the coarse criterion for low-degree regular quivers -/

section CoarseMinimalitySummary

/-- **Proposition (`proposition:coarse-minimality`)**: if `Q` is a nonempty finite simply-laced
`2`-acyclic quiver admitting `0 < ρ < 1` and a strictly positive vector `u : Q → ℝ` with
`u ᵥ* coarseObstructionMatrix Q ρ ≤ 0`, then `9 ≤ Fintype.card Q`. -/
theorem proposition_coarse_minimality {Q : Type u} [Quiver.{v} Q] [Fintype Q] [Nonempty Q]
    [DecidableEq Q] [∀ i j : Q, Fintype (i ⟶ j)] (hsl : Quiver.IsSimplyLaced Q)
    (h2a : Quiver.IsTwoAcyclic Q)
    (h : ∃ (ρ : ℝ) (u : Q → ℝ), 0 < ρ ∧ ρ < 1 ∧ (∀ i, 0 < u i) ∧
      Matrix.vecMul u (coarseObstructionMatrix Q ρ) ≤ 0) :
    9 ≤ Fintype.card Q := by
  rcases h with ⟨ρ, u, hρ0, hρ1, hu, hle⟩
  exact nine_le_card_of_vecMul_coarseObstructionMatrix_le_zero hsl h2a hρ0 hρ1 hu hle

private lemma dotProduct_vecMul_symAdj_le_of_isRegular {Q : Type u} [Quiver.{v} Q] [Fintype Q]
    [∀ i j : Q, Fintype (i ⟶ j)] {d : ℕ} (hreg : Quiver.IsRegular Q d) (u : Q → ℝ) :
    dotProduct (Matrix.vecMul u (Quiver.arrowAdjMatrix Q ℝ + (Quiver.arrowAdjMatrix Q ℝ)ᵀ)) u ≤
      (2 * (d : ℝ)) * ∑ i : Q, u i ^ 2 := by
  set A := Quiver.arrowAdjMatrix Q ℝ + (Quiver.arrowAdjMatrix Q ℝ)ᵀ
  have hnonneg : ∀ i j : Q, 0 ≤ A i j := fun i j ↦ by
    simp only [A, Matrix.add_apply, Matrix.transpose_apply, Quiver.arrowAdjMatrix_apply]
    positivity
  have hrow : ∀ i : Q, ∑ j : Q, A i j = 2 * (d : ℝ) := fun i ↦ by
    have hi := (Quiver.isRegular_iff Q d).mp hreg i
    simp only [A, Matrix.add_apply, Finset.sum_add_distrib]
    rw [Quiver.sum_arrowAdjMatrix_eq_outDegree ℝ i,
      Quiver.sum_arrowAdjMatrix_transpose_eq_inDegree ℝ i, hi.1, hi.2]
    ring
  have hcol : ∀ j : Q, ∑ i : Q, A i j = 2 * (d : ℝ) := fun j ↦ by
    have hj := (Quiver.isRegular_iff Q d).mp hreg j
    simp only [A, Matrix.add_apply, Finset.sum_add_distrib]
    have h1 : ∑ i : Q, Quiver.arrowAdjMatrix Q ℝ i j = (Quiver.inDegree Q j : ℝ) := by
      simpa [Matrix.transpose_apply] using Quiver.sum_arrowAdjMatrix_transpose_eq_inDegree ℝ j
    have h2 : ∑ i : Q, (Quiver.arrowAdjMatrix Q ℝ)ᵀ i j = (Quiver.outDegree Q j : ℝ) := by
      simpa [Matrix.transpose_apply] using Quiver.sum_arrowAdjMatrix_eq_outDegree ℝ j
    rw [h1, h2, hj.1, hj.2]
    ring
  have hterm : ∀ j i : Q, u i * A i j * u j ≤ A i j * ((u i ^ 2 + u j ^ 2) / 2) := fun j i ↦ by
    have hamgm : u i * u j ≤ (u i ^ 2 + u j ^ 2) / 2 := by nlinarith [sq_nonneg (u i - u j)]
    calc u i * A i j * u j = A i j * (u i * u j) := by ring
      _ ≤ A i j * ((u i ^ 2 + u j ^ 2) / 2) := mul_le_mul_of_nonneg_left hamgm (hnonneg i j)
  calc dotProduct (Matrix.vecMul u A) u
      = ∑ j : Q, ∑ i : Q, u i * A i j * u j := by
        simp [dotProduct, Matrix.vecMul_apply_eq_sum, Finset.sum_mul]
    _ ≤ ∑ j : Q, ∑ i : Q, A i j * ((u i ^ 2 + u j ^ 2) / 2) :=
        Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i _ ↦ hterm j i
    _ = ((∑ j : Q, ∑ i : Q, A i j * u i ^ 2) + (∑ j : Q, ∑ i : Q, A i j * u j ^ 2)) / 2 := by
        simp only [div_eq_mul_inv, ← mul_assoc, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    _ = ((∑ i : Q, u i ^ 2 * ∑ j : Q, A i j) + (∑ j : Q, u j ^ 2 * ∑ i : Q, A i j)) / 2 := by
        congr 1
        congr 1
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
    _ = (2 * (d : ℝ)) * ∑ i : Q, u i ^ 2 := by
        simp only [hrow, hcol, ← Finset.sum_mul]
        ring

/-- For any finite `d`-regular quiver `Q` with `d ≤ 3`, the quadratic form of
`Papers.arxiv_2609_11200.coarseObstructionMatrix Q ρ` is strictly positive on every nonzero
vector `u` whenever `0 < ρ < 1`. In particular, the coarse quadratic criterion never detects a
`d`-regular quiver of degree `d ≤ 3`. -/
theorem dotProduct_vecMul_coarseObstructionMatrix_pos_of_isRegular
    {Q : Type u} [Quiver.{v} Q] [Fintype Q] [DecidableEq Q] [∀ i j : Q, Fintype (i ⟶ j)]
    {d : ℕ} (hreg : Quiver.IsRegular Q d) (hd : d ≤ 3) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {u : Q → ℝ} (hne : u ≠ 0) :
    0 < dotProduct (Matrix.vecMul u (coarseObstructionMatrix Q ρ)) u := by
  rw [dotProduct_vecMul_coarseObstructionMatrix]
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hne
  have hsq_pos : 0 < ∑ i : Q, u i ^ 2 :=
    lt_of_lt_of_le (sq_pos_of_ne_zero hi₀)
      (Finset.single_le_sum (fun i _ ↦ sq_nonneg (u i)) (Finset.mem_univ i₀))
  have hsym := dotProduct_vecMul_symAdj_le_of_isRegular hreg u
  have hcoeff_pos : 0 < ρ * (1 - ρ) / 2 := by nlinarith
  have hcoeff_le : ρ * (1 - ρ) / 2 ≤ 1 / 8 := by nlinarith [sq_nonneg (ρ - 1 / 2)]
  have hd' : (d : ℝ) ≤ 3 := by exact_mod_cast hd
  have hbound :
      (ρ * (1 - ρ) / 2) *
          dotProduct
            (Matrix.vecMul u (Quiver.arrowAdjMatrix Q ℝ + (Quiver.arrowAdjMatrix Q ℝ)ᵀ)) u ≤
        (3 / 4 : ℝ) * ∑ i : Q, u i ^ 2 := by
    calc (ρ * (1 - ρ) / 2) *
            dotProduct
              (Matrix.vecMul u (Quiver.arrowAdjMatrix Q ℝ + (Quiver.arrowAdjMatrix Q ℝ)ᵀ)) u
        ≤ (ρ * (1 - ρ) / 2) * ((2 * (d : ℝ)) * ∑ i : Q, u i ^ 2) :=
          mul_le_mul_of_nonneg_left hsym hcoeff_pos.le
      _ ≤ (1 / 8 : ℝ) * ((2 * (d : ℝ)) * ∑ i : Q, u i ^ 2) :=
          mul_le_mul_of_nonneg_right hcoeff_le (by positivity)
      _ ≤ (1 / 8 : ℝ) * ((2 * 3 : ℝ) * ∑ i : Q, u i ^ 2) := by gcongr
      _ = (3 / 4 : ℝ) * ∑ i : Q, u i ^ 2 := by ring
  linarith

/-- For any nonempty finite `d`-regular quiver `Q` with `d ≤ 3`, no `0 < ρ < 1` and strictly
positive vector `u : Q → ℝ` satisfy the coarse obstruction inequality
`u ᵥ* coarseObstructionMatrix Q ρ ≤ 0`. -/
theorem not_coarse_obstruction_of_isRegular
    {Q : Type u} [Quiver.{v} Q] [Fintype Q] [Nonempty Q] [DecidableEq Q]
    [∀ i j : Q, Fintype (i ⟶ j)] {d : ℕ} (hreg : Quiver.IsRegular Q d) (hd : d ≤ 3) :
    ¬ ∃ (ρ : ℝ) (u : Q → ℝ), 0 < ρ ∧ ρ < 1 ∧ (∀ i, 0 < u i) ∧
      Matrix.vecMul u (coarseObstructionMatrix Q ρ) ≤ 0 := by
  rintro ⟨ρ, u, hρ0, hρ1, hu, hle⟩
  obtain ⟨i₀⟩ := ‹Nonempty Q›
  have hne : u ≠ 0 := fun h ↦ (hu i₀).ne' (congrFun h i₀)
  have hpos := dotProduct_vecMul_coarseObstructionMatrix_pos_of_isRegular hreg hd hρ0 hρ1 hne
  have hnonpos : dotProduct (Matrix.vecMul u (coarseObstructionMatrix Q ρ)) u ≤ 0 := by
    refine Finset.sum_nonpos fun i _ ↦ ?_
    exact mul_nonpos_of_nonpos_of_nonneg (hle i) (hu i).le
  linarith

end CoarseMinimalitySummary

/-! ### Sparse nine-vertex example `Q_{3,9}` and infinite family `Q_{2,n}` -/

section SparseAndInfiniteFamily

/-- **Example `Q_{3,9}` (`fig:q-nine`)**: on the `9`-vertex `3`-regular simply-laced quiver
`Quiver.CirculantStepQuiver 9 3`, the completed Jacobian algebra is not finite-dimensional for
every field `K` and every potential `W`. -/
theorem circulantStepQuiver_nine_three_jacobiInfinite (K : Type w) [Field K]
    (W : CompletedPathAlgebra K (CirculantStepQuiver 9 3)) :
    ¬ FiniteDimensional K (CompletedJacobianAlgebra K (CirculantStepQuiver 9 3) W) :=
  (return_obstruction_witness_nine_three K W).2.2.1

/-- Infinitude form of `Papers.arxiv_2609_11200.circulantStepQuiver_nine_three_jacobiInfinite`. -/
theorem circulantStepQuiver_nine_three_infinite (K : Type w) [Field K]
    (W : CompletedPathAlgebra K (CirculantStepQuiver 9 3)) :
    Infinite (CompletedJacobianAlgebra K (CirculantStepQuiver 9 3) W) :=
  (return_obstruction_witness_nine_three K W).2.2.2

/-- Combined summary for `Q_{3,9} = Quiver.CirculantStepQuiver 9 3` (`fig:q-nine`): it has `9`
vertices, is `2`-acyclic, simply-laced, and `3`-regular, satisfies the sharp return-distance
obstruction equality at `ρ = 1 / 2`, escapes the coarse quadratic obstruction for every
`0 < ρ < 1` and `u > 0`, and admits no Jacobi-finite potential over any field `K`. -/
theorem circulantStepQuiver_nine_three_summary :
    Fintype.card (CirculantStepQuiver 9 3) = 9 ∧
      Quiver.IsTwoAcyclic (CirculantStepQuiver 9 3) ∧
      Quiver.IsSimplyLaced (CirculantStepQuiver 9 3) ∧
      Quiver.IsRegular (CirculantStepQuiver 9 3) 3 ∧
      Matrix.vecMul (fun _ ↦ (1 : ℝ))
        (returnObstructionMatrix (CirculantStepQuiver 9 3) (1 / 2)) = 0 ∧
      (¬ ∃ (ρ : ℝ) (u : CirculantStepQuiver 9 3 → ℝ), 0 < ρ ∧ ρ < 1 ∧ (∀ i, 0 < u i) ∧
        Matrix.vecMul u (coarseObstructionMatrix (CirculantStepQuiver 9 3) ρ) ≤ 0) ∧
      ∀ (K : Type w) [Field K] (W : CompletedPathAlgebra K (CirculantStepQuiver 9 3)),
        ¬ FiniteDimensional K (CompletedJacobianAlgebra K (CirculantStepQuiver 9 3) W) := by
  have : Nonempty (CirculantStepQuiver 9 3) := ⟨⟨0⟩⟩
  have hreg : Quiver.IsRegular (CirculantStepQuiver 9 3) 3 :=
    isRegular_circulantStepQuiver (by omega)
  exact ⟨CirculantStepQuiver.card_circulantStepQuiver 9 3,
    isTwoAcyclic_circulantStepQuiver (by omega),
    isSimplyLaced_circulantStepQuiver (by omega), hreg,
    vecMul_one_returnObstructionMatrix_circulantStepQuiver_nine_three,
    not_coarse_obstruction_of_isRegular hreg (by omega),
    fun K _ W ↦ circulantStepQuiver_nine_three_jacobiInfinite K W⟩

/-- **Proposition (`proposition:q-n`)**: for every `n ≥ 10`, the simply-laced `2`-in/`2`-out
quiver `Q_{2,n} = Quiver.CirculantStepQuiver n 2` (`fig:q-n`) has a non-finite-dimensional
completed Jacobian algebra for every field `K` and every potential `W`. -/
theorem proposition_q_n {n : ℕ} (hn : 10 ≤ n) (K : Type w) [Field K]
    (W : CompletedPathAlgebra K (CirculantStepQuiver n 2)) :
    ¬ FiniteDimensional K (CompletedJacobianAlgebra K (CirculantStepQuiver n 2) W) := by
  have : Nonempty (CirculantStepQuiver n 2) := ⟨⟨⟨0, by omega⟩⟩⟩
  exact return_obstruction (isTwoAcyclic_circulantStepQuiver (by omega))
    (by norm_num) (by norm_num) (fun _ ↦ one_pos)
    (vecMul_one_returnObstructionMatrix_circulantStepQuiver_ge_ten hn) K W

/-- Infinitude form of `Papers.arxiv_2609_11200.proposition_q_n`. -/
theorem infinite_q_n {n : ℕ} (hn : 10 ≤ n) (K : Type w) [Field K]
    (W : CompletedPathAlgebra K (CirculantStepQuiver n 2)) :
    Infinite (CompletedJacobianAlgebra K (CirculantStepQuiver n 2) W) := by
  have : Nonempty (CirculantStepQuiver n 2) := ⟨⟨⟨0, by omega⟩⟩⟩
  exact infinite_of_return_obstruction (isTwoAcyclic_circulantStepQuiver (by omega))
    (by norm_num) (by norm_num) (fun _ ↦ one_pos)
    (vecMul_one_returnObstructionMatrix_circulantStepQuiver_ge_ten hn) K W

/-- Combined structural and obstruction summary for `Q_{2,n} = Quiver.CirculantStepQuiver n 2`
(`proposition:q-n`, `fig:q-n`) when `n ≥ 10`: it has `n` vertices, is `2`-acyclic, simply-laced,
and `2`-regular, satisfies the strict return-distance obstruction bound `≤ -(1 / 243)` at
`ρ = 2 / 3`, escapes the coarse quadratic obstruction for every `0 < ρ < 1` and `u > 0`, and
admits no Jacobi-finite potential over any field `K`. -/
theorem q_n_summary {n : ℕ} (hn : 10 ≤ n) :
    Fintype.card (CirculantStepQuiver n 2) = n ∧
      Quiver.IsTwoAcyclic (CirculantStepQuiver n 2) ∧
      Quiver.IsSimplyLaced (CirculantStepQuiver n 2) ∧
      Quiver.IsRegular (CirculantStepQuiver n 2) 2 ∧
      (∀ i : CirculantStepQuiver n 2,
        Matrix.vecMul (fun _ ↦ (1 : ℝ))
          (returnObstructionMatrix (CirculantStepQuiver n 2) (2 / 3)) i ≤ -(1 / 243)) ∧
      (¬ ∃ (ρ : ℝ) (u : CirculantStepQuiver n 2 → ℝ), 0 < ρ ∧ ρ < 1 ∧ (∀ i, 0 < u i) ∧
        Matrix.vecMul u (coarseObstructionMatrix (CirculantStepQuiver n 2) ρ) ≤ 0) ∧
      ∀ (K : Type w) [Field K] (W : CompletedPathAlgebra K (CirculantStepQuiver n 2)),
        ¬ FiniteDimensional K (CompletedJacobianAlgebra K (CirculantStepQuiver n 2) W) := by
  have : Nonempty (CirculantStepQuiver n 2) := ⟨⟨⟨0, by omega⟩⟩⟩
  have hreg : Quiver.IsRegular (CirculantStepQuiver n 2) 2 :=
    isRegular_circulantStepQuiver (by omega)
  exact ⟨CirculantStepQuiver.card_circulantStepQuiver n 2,
    isTwoAcyclic_circulantStepQuiver (by omega),
    isSimplyLaced_circulantStepQuiver (by omega), hreg,
    vecMul_one_returnObstructionMatrix_circulantStepQuiver_ge_ten_le hn,
    not_coarse_obstruction_of_isRegular hreg (by omega),
    fun K _ W ↦ proposition_q_n hn K W⟩

end SparseAndInfiniteFamily

/-! ### Main theorem and concrete counterexample witnesses -/

section MainTheorem

/-- **Theorem (`theorem:main-counterexamples`)**: for every field `K`, none of the following
quivers admits a Jacobi-finite potential:
1. any nonempty finite `2`-acyclic `d`-regular quiver `Q` with `d ≥ 4`;
2. any circulant step quiver `Q_{2,n} = Quiver.CirculantStepQuiver n 2` with `n ≥ 10`. -/
theorem main_counterexamples (K : Type w) [Field K] :
    (∀ (Q : Type u) [Quiver.{v} Q] [Finite Q] [Nonempty Q] [∀ i j : Q, Finite (i ⟶ j)],
      Quiver.IsTwoAcyclic Q → ∀ {d : ℕ}, Quiver.IsRegular Q d → 4 ≤ d →
        ∀ W : CompletedPathAlgebra K Q,
          ¬ FiniteDimensional K (CompletedJacobianAlgebra K Q W)) ∧
    (∀ {n : ℕ}, 10 ≤ n → ∀ W : CompletedPathAlgebra K (CirculantStepQuiver n 2),
      ¬ FiniteDimensional K (CompletedJacobianAlgebra K (CirculantStepQuiver n 2) W)) :=
  ⟨fun _ _ _ _ _ hQ _ hreg hd W ↦ proposition_regular_quivers hQ hreg hd K W,
    fun hn W ↦ proposition_q_n hn K W⟩

/-- Infinitude form of `Papers.arxiv_2609_11200.main_counterexamples`. -/
theorem main_counterexamples_infinite (K : Type w) [Field K] :
    (∀ (Q : Type u) [Quiver.{v} Q] [Finite Q] [Nonempty Q] [∀ i j : Q, Finite (i ⟶ j)],
      Quiver.IsTwoAcyclic Q → ∀ {d : ℕ}, Quiver.IsRegular Q d → 4 ≤ d →
        ∀ W : CompletedPathAlgebra K Q, Infinite (CompletedJacobianAlgebra K Q W)) ∧
    (∀ {n : ℕ}, 10 ≤ n → ∀ W : CompletedPathAlgebra K (CirculantStepQuiver n 2),
      Infinite (CompletedJacobianAlgebra K (CirculantStepQuiver n 2) W)) :=
  ⟨fun _ _ _ _ _ hQ _ hreg hd W ↦ infinite_of_regular_quiver hQ hreg hd K W,
    fun hn W ↦ infinite_q_n hn K W⟩

/-- Concrete non-vacuity witnesses for `Papers.arxiv_2609_11200.main_counterexamples` and the
sparse nine-vertex example over any field `K`: `FourRegularTriangle` (`3` vertices, `4`-regular,
`2`-acyclic), `CirculantStepQuiver 9 3` (`9` vertices, simply-laced `3`-regular, `2`-acyclic), and
`CirculantStepQuiver 10 2` (`10` vertices, simply-laced `2`-regular, `2`-acyclic) are all
nontrivial finite `2`-acyclic quivers admitting no Jacobi-finite potential over `K`. -/
theorem schroer_question_counterexample_witnesses (K : Type w) [Field K] :
    (Nontrivial FourRegularTriangle ∧
      Quiver.IsTwoAcyclic FourRegularTriangle ∧
      Quiver.IsRegular FourRegularTriangle 4 ∧
      ∀ W : CompletedPathAlgebra K FourRegularTriangle,
        ¬ FiniteDimensional K (CompletedJacobianAlgebra K FourRegularTriangle W)) ∧
    (Nontrivial (CirculantStepQuiver 9 3) ∧
      Quiver.IsTwoAcyclic (CirculantStepQuiver 9 3) ∧
      Quiver.IsSimplyLaced (CirculantStepQuiver 9 3) ∧
      Quiver.IsRegular (CirculantStepQuiver 9 3) 3 ∧
      ∀ W : CompletedPathAlgebra K (CirculantStepQuiver 9 3),
        ¬ FiniteDimensional K (CompletedJacobianAlgebra K (CirculantStepQuiver 9 3) W)) ∧
    (Nontrivial (CirculantStepQuiver 10 2) ∧
      Quiver.IsTwoAcyclic (CirculantStepQuiver 10 2) ∧
      Quiver.IsSimplyLaced (CirculantStepQuiver 10 2) ∧
      Quiver.IsRegular (CirculantStepQuiver 10 2) 2 ∧
      ∀ W : CompletedPathAlgebra K (CirculantStepQuiver 10 2),
        ¬ FiniteDimensional K (CompletedJacobianAlgebra K (CirculantStepQuiver 10 2) W)) :=
  ⟨⟨coarseMinimality_sharpness_witnesses.1.1, isTwoAcyclic_fourRegularTriangle,
      isRegular_fourRegularTriangle, fourRegularTriangle_jacobiInfinite K⟩,
    ⟨⟨⟨⟨0⟩, ⟨1⟩, by decide⟩⟩, isTwoAcyclic_circulantStepQuiver (by omega),
      isSimplyLaced_circulantStepQuiver (by omega), isRegular_circulantStepQuiver (by omega),
      circulantStepQuiver_nine_three_jacobiInfinite K⟩,
    ⟨⟨⟨⟨0⟩, ⟨1⟩, by decide⟩⟩, isTwoAcyclic_circulantStepQuiver (by omega),
      isSimplyLaced_circulantStepQuiver (by omega), isRegular_circulantStepQuiver (by omega),
      proposition_q_n le_rfl K⟩⟩

end MainTheorem

end Papers.arxiv_2609_11200
