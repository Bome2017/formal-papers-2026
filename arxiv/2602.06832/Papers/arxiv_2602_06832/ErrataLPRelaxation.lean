module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Fraiman, Michael Nisenzon, "Exact
   recovery for seeded graph matching", arXiv:2602.06832, https://arxiv.org/abs/2602.06832.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_06832.AlgorithmsRelaxed
public import Papers.arxiv_2602_06832.Model

/-!
# Source Counterexamples: LP Objective Factor and Row Replacement

Compiling counterexamples on genuine Seeded Correlated Stochastic Block Model (`SCSBM`) carriers
for the third compiled source discrepancy in `graph_matching.tex` (`arXiv:2602.06832`):

3. **LP objective equivalence and row replacement (`lem:lp_assignment_equivalence`, `th:lp_SBM`)**:
   both `(U × R)` and `(R × U)` blocks contribute `-2 ∑ D_{uv} S(u,v)` (total factor `4`, not `2`),
   and row replacement `D^x` generally breaks column-stochasticity, leaving an uncancelled
   `∑_v (D^x_{xv} - D_{xv}) deg_{B,R}(v)` term in `(U × R)` and nonlinear distortion in `(R × U)`.

## Main declarations

- `erratum3_factor_four_vs_two`, `erratum3_row_replacement_not_col_stochastic`,
  `erratum3_ur_block_row_stochastic`, `erratum3_row_replacement_uncancelled_blocks`.

## Source correspondence

- `graph_matching.tex`, Section 4.2 (`lem:lp_assignment_equivalence`, `th:lp_SBM`).
-/

@[expose] public section

namespace Papers.arxiv_2602_06832

section Erratum3LPObjAndRowReplacement

private lemma fin3_adjMatrix_sub_mul_eq (A B : SimpleGraph (Fin 3))
    [DecidableRel A.Adj] [DecidableRel B.Adj] (D : Matrix (Fin 3) (Fin 3) ℝ)
    (f : Fin 3 → Fin 3 → ℝ)
    (h : ∀ i j : Fin 3, (∑ k : Fin 3, (if A.Adj i k then (1 : ℝ) else 0) * D k j) -
      (∑ k : Fin 3, D i k * (if B.Adj k j then (1 : ℝ) else 0)) = f i j)
    (i j : Fin 3) :
    (A.adjMatrix ℝ * D - D * B.adjMatrix ℝ) i j = f i j := by
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
  simp only [SimpleGraph.adjMatrix_apply]
  convert h i j

private lemma fin3_lpMatchingObj_eq (A B : SimpleGraph (Fin 3)) (D : Matrix (Fin 3) (Fin 3) ℝ)
    (f : Fin 3 → Fin 3 → ℝ) [DecidableRel A.Adj] [DecidableRel B.Adj]
    (h : ∀ i j : Fin 3, (∑ k : Fin 3, (if A.Adj i k then (1 : ℝ) else 0) * D k j) -
      (∑ k : Fin 3, D i k * (if B.Adj k j then (1 : ℝ) else 0)) = f i j) :
    lpMatchingObj A B D = ∑ i : Fin 3, ∑ j : Fin 3, |f i j| := by
  rw [lpMatchingObj_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  convert congrArg abs (fin3_adjMatrix_sub_mul_eq A B D f h i j)

private lemma fin3_ne_01 : (0 : Fin 3) ≠ 1 := by decide
private lemma fin3_ne_02 : (0 : Fin 3) ≠ 2 := by decide
private lemma fin3_ne_10 : (1 : Fin 3) ≠ 0 := by decide
private lemma fin3_ne_12 : (1 : Fin 3) ≠ 2 := by decide
private lemma fin3_ne_20 : (2 : Fin 3) ≠ 0 := by decide
private lemma fin3_ne_21 : (2 : Fin 3) ≠ 1 := by decide

private lemma fin3_swap12_eq (i j : Fin 3) :
    Equiv.swap (1 : Fin 3) 2 i = j ↔
      (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) := by
  fin_cases i <;> fin_cases j <;> decide

private lemma fin3_sum_abs_eq (f : Fin 3 → Fin 3 → ℝ) :
    (∑ i : Fin 3, ∑ j : Fin 3, |f i j|) =
      (|f 0 0| + |f 0 1| + |f 0 2|) + (|f 1 0| + |f 1 1| + |f 1 2|) +
        (|f 2 0| + |f 2 1| + |f 2 2|) := by
  simp only [Fin.sum_univ_three, add_assoc]

private lemma fin3_sum3_eval (g : Fin 3 → ℝ) :
    (∑ k : Fin 3, g k) = g 0 + g 1 + g 2 := by
  rw [Fin.sum_univ_three]

private lemma fin3_if_eq {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) (a b : ℝ) :
    (if P then a else b) = (if Q then a else b) := by
  by_cases hq : Q
  · simp [h.mpr hq, hq]
  · simp [mt h.mp hq, hq]

private lemma fin3_one_apply (i j : Fin 3) :
    (1 : Matrix (Fin 3) (Fin 3) ℝ) i j = if i = j then (1 : ℝ) else 0 := by
  simp [Matrix.one_apply]

private lemma fin3_swap12_permMatrix_apply (i j : Fin 3) :
    (Equiv.Perm.permMatrix ℝ (Equiv.swap (1 : Fin 3) 2)) i j =
      if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then (1 : ℝ) else 0 := by
  simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
    Option.mem_def, Option.some.injEq, fin3_swap12_eq]

private lemma fin3_rowSwap_apply (i j : Fin 3) :
    (Matrix.of fun a b : Fin 3 ↦
      if a = 1 then (1 : Matrix (Fin 3) (Fin 3) ℝ) 1 b
      else (Equiv.Perm.permMatrix ℝ (Equiv.swap (1 : Fin 3) 2)) a b) i j =
      if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) ∨ (i = 2 ∧ j = 1) then (1 : ℝ) else 0 := by
  simp only [Matrix.of_apply, fin3_one_apply, fin3_swap12_permMatrix_apply]
  fin_cases i <;> fin_cases j <;>
    norm_num [fin3_ne_01, fin3_ne_02, fin3_ne_10, fin3_ne_12, fin3_ne_20, fin3_ne_21]

private lemma fin3_edge01_adj (x y : Fin 3) :
    (SimpleGraph.fromEdgeSet {s((0 : Fin 3), 1)}).Adj x y ↔
      (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) := by
  rw [SimpleGraph.fromEdgeSet_adj]; fin_cases x <;> fin_cases y <;> simp

private lemma fin3_edge01_02_adj (x y : Fin 3) :
    (SimpleGraph.fromEdgeSet {s((0 : Fin 3), 1), s(0, 2)}).Adj x y ↔
      (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) ∨ (x = 0 ∧ y = 2) ∨ (x = 2 ∧ y = 0) := by
  rw [SimpleGraph.fromEdgeSet_adj]; fin_cases x <;> fin_cases y <;> simp

/-- The `ℓ₁` LP objective differs by `4` (not `2`) between `D₁ = I` and `D₂ = P_{(1 2)}` on
`Fin 3` with `R = {0}` and `A = B = {s(0, 1)}`, while both have identical unrevealed `Φ = 0`. -/
theorem erratum3_factor_four_vs_two :
    let R : Finset (Fin 3) := {0}
    let A : SimpleGraph (Fin 3) := SimpleGraph.fromEdgeSet {s(0, 1)}
    let B : SimpleGraph (Fin 3) := SimpleGraph.fromEdgeSet {s(0, 1)}
    let π : Equiv.Perm (Fin 3) := Equiv.refl (Fin 3)
    let D₁ : Matrix (Fin 3) (Fin 3) ℝ := 1
    let D₂ : Matrix (Fin 3) (Fin 3) ℝ := Equiv.Perm.permMatrix ℝ (Equiv.swap (1 : Fin 3) 2)
    IsSeedFixedDoublyStochastic R π D₁ ∧ IsSeedFixedDoublyStochastic R π D₂ ∧
      (∑ u ∈ unrevealedSet R, ∑ v ∈ unrevealedSet R,
        |((A.adjMatrix ℝ * D₁ - D₁ * B.adjMatrix ℝ) u v)|) = 0 ∧
      (∑ u ∈ unrevealedSet R, ∑ v ∈ unrevealedSet R,
        |((A.adjMatrix ℝ * D₂ - D₂ * B.adjMatrix ℝ) u v)|) = 0 ∧
      overlapScore A B R id 1 1 = 1 ∧ overlapScore A B R id 1 2 = 0 ∧
      overlapScore A B R id 2 1 = 0 ∧ overlapScore A B R id 2 2 = 0 ∧
      lpMatchingObj A B D₁ = 0 ∧ lpMatchingObj A B D₂ = 4 ∧
      lpMatchingObj A B D₂ - lpMatchingObj A B D₁ = 4 ∧
      (4 : ℝ) ≠ 2 * (∑ u ∈ unrevealedSet R, ∑ v ∈ unrevealedSet R,
        D₁ u v * (overlapScore A B R id u v : ℝ) -
        ∑ u ∈ unrevealedSet R, ∑ v ∈ unrevealedSet R,
          D₂ u v * (overlapScore A B R id u v : ℝ)) := by
  intro R A B π D₁ D₂
  have hD₁ : IsSeedFixedDoublyStochastic R π D₁ := by
    rw [show D₁ = Equiv.Perm.permMatrix ℝ (Equiv.refl (Fin 3)) from by simp [D₁]]
    exact permMatrix_isSeedFixedDoublyStochastic (fun r _ ↦ rfl)
  have hD₂ : IsSeedFixedDoublyStochastic R π D₂ := by
    refine permMatrix_isSeedFixedDoublyStochastic (fun r hr ↦ ?_)
    have hr0 : r = 0 := Finset.mem_singleton.mp hr
    subst hr0; decide
  have hU_eq : unrevealedSet R = {1, 2} := by decide
  classical
  have hmat1_fn : ∀ i j : Fin 3, (∑ k : Fin 3, (if A.Adj i k then (1 : ℝ) else 0) * D₁ k j) -
      (∑ k : Fin 3, D₁ i k * (if B.Adj k j then (1 : ℝ) else 0)) = 0 := by
    intro i j; rw [fin3_sum3_eval, fin3_sum3_eval]
    dsimp only [A, B, D₁]
    simp_rw [fin3_if_eq (fin3_edge01_adj _ _) 1 0, fin3_one_apply]
    fin_cases i <;> fin_cases j <;>
      norm_num [fin3_ne_01, fin3_ne_02, fin3_ne_10, fin3_ne_12, fin3_ne_20, fin3_ne_21]
  have hΦ₁ : (∑ u ∈ unrevealedSet R, ∑ v ∈ unrevealedSet R,
      |((A.adjMatrix ℝ * D₁ - D₁ * B.adjMatrix ℝ) u v)|) = 0 := by
    simp_rw [fin3_adjMatrix_sub_mul_eq A B D₁ _ hmat1_fn]; simp
  have hlp₁ : lpMatchingObj A B D₁ = 0 := by
    rw [fin3_lpMatchingObj_eq A B D₁ _ hmat1_fn]; simp
  let f₂ : Fin 3 → Fin 3 → ℝ := fun i j ↦
    (if (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 0) then (1 : ℝ) else 0) -
      (if (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 0) then (1 : ℝ) else 0)
  have hmat2_fn : ∀ i j : Fin 3, (∑ k : Fin 3, (if A.Adj i k then (1 : ℝ) else 0) * D₂ k j) -
      (∑ k : Fin 3, D₂ i k * (if B.Adj k j then (1 : ℝ) else 0)) = f₂ i j := by
    intro i j; rw [fin3_sum3_eval, fin3_sum3_eval]
    dsimp only [A, B, D₂]
    simp_rw [fin3_if_eq (fin3_edge01_adj _ _) 1 0, fin3_swap12_permMatrix_apply]
    dsimp [f₂]; fin_cases i <;> fin_cases j <;>
      norm_num [fin3_ne_01, fin3_ne_02, fin3_ne_10, fin3_ne_12, fin3_ne_20, fin3_ne_21]
  have hΦ₂ : (∑ u ∈ unrevealedSet R, ∑ v ∈ unrevealedSet R,
      |((A.adjMatrix ℝ * D₂ - D₂ * B.adjMatrix ℝ) u v)|) = 0 := by
    simp_rw [fin3_adjMatrix_sub_mul_eq A B D₂ _ hmat2_fn]
    rw [hU_eq]; simp_rw [Finset.sum_pair fin3_ne_12]
    dsimp [f₂]; norm_num [fin3_ne_01, fin3_ne_02, fin3_ne_10, fin3_ne_12, fin3_ne_20, fin3_ne_21]
  have hlp₂ : lpMatchingObj A B D₂ = 4 := by
    rw [fin3_lpMatchingObj_eq A B D₂ _ hmat2_fn, fin3_sum_abs_eq]
    dsimp [f₂]; norm_num [fin3_ne_01, fin3_ne_02, fin3_ne_10, fin3_ne_12, fin3_ne_20, fin3_ne_21]
  have hs11 : overlapScore A B R id 1 1 = 1 := by
    classical
    rw [overlapScore_eq_card_filter, show R.filter (fun r ↦ A.Adj 1 r ∧ B.Adj 1 (id r)) = {0} by
      ext r; simp only [Finset.mem_filter, Finset.mem_singleton, R, id_eq, A, B]
      fin_cases r <;> simp, Finset.card_singleton]
  have hs12 : overlapScore A B R id 1 2 = 0 := by
    classical
    rw [overlapScore_eq_card_filter, show R.filter (fun r ↦ A.Adj 1 r ∧ B.Adj 2 (id r)) = ∅ by
      ext r
      simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, R, id_eq, A, B]
      fin_cases r <;> simp, Finset.card_empty]
  have hs21 : overlapScore A B R id 2 1 = 0 := by
    classical
    rw [overlapScore_eq_card_filter, show R.filter (fun r ↦ A.Adj 2 r ∧ B.Adj 1 (id r)) = ∅ by
      ext r
      simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, R, id_eq, A, B]
      fin_cases r <;> simp, Finset.card_empty]
  have hs22 : overlapScore A B R id 2 2 = 0 := by
    classical
    rw [overlapScore_eq_card_filter, show R.filter (fun r ↦ A.Adj 2 r ∧ B.Adj 2 (id r)) = ∅ by
      ext r
      simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, R, id_eq, A, B]
      fin_cases r <;> simp, Finset.card_empty]
  have hdiff_ne : (4 : ℝ) ≠ 2 * (∑ u ∈ unrevealedSet R, ∑ v ∈ unrevealedSet R,
      D₁ u v * (overlapScore A B R id u v : ℝ) -
      ∑ u ∈ unrevealedSet R, ∑ v ∈ unrevealedSet R,
        D₂ u v * (overlapScore A B R id u v : ℝ)) := by
    rw [hU_eq]; simp_rw [Finset.sum_pair fin3_ne_12]
    dsimp only [D₁, D₂]
    simp only [fin3_one_apply, fin3_swap12_permMatrix_apply, hs11, hs12, hs21, hs22]
    norm_num [fin3_ne_01, fin3_ne_02, fin3_ne_10, fin3_ne_12, fin3_ne_20, fin3_ne_21]
  refine ⟨hD₁, hD₂, hΦ₁, hΦ₂, hs11, hs12, hs21, hs22, hlp₁, hlp₂, ?_, hdiff_ne⟩
  linarith

/-- Replacing row `x = 1` of the permutation matrix `D₂` on `Fin 3` (`R = {0}`) with row `1` of
the identity matrix `D₁` yields a row-stochastic seed-fixed matrix `D_row` that is not
column-stochastic (`∑ u, D_row u 1 = 2` and `∑ u, D_row u 2 = 0`). -/
theorem erratum3_row_replacement_not_col_stochastic :
    let R : Finset (Fin 3) := {0}
    let π : Equiv.Perm (Fin 3) := Equiv.refl (Fin 3)
    let D₁ : Matrix (Fin 3) (Fin 3) ℝ := 1
    let D₂ : Matrix (Fin 3) (Fin 3) ℝ := Equiv.Perm.permMatrix ℝ (Equiv.swap (1 : Fin 3) 2)
    let D_row : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ if i = 1 then D₁ 1 j else D₂ i j
    (∀ u v, 0 ≤ D_row u v) ∧ (∀ u, ∑ v, D_row u v = 1) ∧ (∀ r ∈ R, D_row r (π r) = 1) ∧
      ∑ u, D_row u 1 = 2 ∧ ∑ u, D_row u 2 = 0 ∧ ¬ IsSeedFixedDoublyStochastic R π D_row := by
  intro R π D₁ D₂ D_row
  have hnn : ∀ u v, 0 ≤ D_row u v := fun u v ↦ by
    dsimp only [D_row, D₁, D₂]; rw [fin3_rowSwap_apply]; split_ifs <;> norm_num
  have hrow : ∀ u, ∑ v, D_row u v = 1 := fun u ↦ by
    rw [fin3_sum3_eval]; dsimp only [D_row, D₁, D₂]; simp_rw [fin3_rowSwap_apply]
    fin_cases u <;>
      norm_num [fin3_ne_01, fin3_ne_02, fin3_ne_10, fin3_ne_12, fin3_ne_20, fin3_ne_21]
  have hseed : ∀ r ∈ R, D_row r (π r) = 1 := fun r hr ↦ by
    have hr0 : r = 0 := Finset.mem_singleton.mp hr
    subst hr0; dsimp only [D_row, D₁, D₂, π]; rw [fin3_rowSwap_apply]; simp
  have hcol1 : ∑ u, D_row u 1 = 2 := by
    rw [fin3_sum3_eval]; dsimp only [D_row, D₁, D₂]; simp_rw [fin3_rowSwap_apply]
    norm_num [fin3_ne_01, fin3_ne_02, fin3_ne_10, fin3_ne_12, fin3_ne_20, fin3_ne_21]
  have hcol2 : ∑ u, D_row u 2 = 0 := by
    rw [fin3_sum3_eval]; dsimp only [D_row, D₁, D₂]; simp_rw [fin3_rowSwap_apply]
    norm_num [fin3_ne_01, fin3_ne_02, fin3_ne_10, fin3_ne_12, fin3_ne_20, fin3_ne_21]
  refine ⟨hnn, hrow, hseed, hcol1, hcol2, fun h ↦ ?_⟩
  have hsum1 := sum_col_of_mem_doublyStochastic h.1 1
  linarith

/-- Exact algebraic decomposition of the `(U × R)` block for any nonnegative row-stochastic
matrix `D` agreeing with `id` on `R` and vanishing on `U × R`: replacing a single row `x ∈ U`
leaves an uncancelled `∑ v ∈ U, (D' x v - D x v) * deg_{B, R}(v)` difference when `D'` is not
column-stochastic. -/
theorem erratum3_ur_block_row_stochastic {V : Type*} [Fintype V] [DecidableEq V]
    (A B : SimpleGraph V) [DecidableRel A.Adj] [DecidableRel B.Adj]
    (R : Finset V) (D : Matrix V V ℝ)
    (hnn : ∀ u v, 0 ≤ D u v) (hrow : ∀ u, ∑ v, D u v = 1)
    (hR : ∀ r ∈ R, ∀ v, D r v = if v = r then 1 else 0)
    (hUR : ∀ u ∈ unrevealedSet R, ∀ r ∈ R, D u r = 0) :
    (∑ u ∈ unrevealedSet R, ∑ r ∈ R,
        |((A.adjMatrix ℝ * D - D * B.adjMatrix ℝ) u r)|) =
      (∑ u ∈ unrevealedSet R, ((seedNeighborsA A R u).card : ℝ)) +
        (∑ u ∈ unrevealedSet R, ∑ v ∈ unrevealedSet R,
          D u v * ((seedNeighborsB B R id v).card : ℝ)) -
        2 * ∑ u ∈ unrevealedSet R, ∑ v ∈ unrevealedSet R,
          D u v * (overlapScore A B R id u v : ℝ) := by
  classical
  have hterm : ∀ u ∈ unrevealedSet R, ∀ r ∈ R,
      |((A.adjMatrix ℝ * D - D * B.adjMatrix ℝ) u r)| =
        (if A.Adj u r then (1 : ℝ) else 0) +
          (∑ v ∈ unrevealedSet R, D u v * (if B.Adj v r then (1 : ℝ) else 0)) -
          2 * (∑ v ∈ unrevealedSet R, D u v *
            (if A.Adj u r ∧ B.Adj v r then (1 : ℝ) else 0)) := by
    intro u hu r hr
    have hAD : (A.adjMatrix ℝ * D) u r = if A.Adj u r then (1 : ℝ) else 0 := by
      rw [Matrix.mul_apply, ← Finset.sum_add_sum_compl R]
      have hU0 : ∑ w ∈ Rᶜ, A.adjMatrix ℝ u w * D w r = 0 := by
        refine Finset.sum_eq_zero fun w hw ↦ ?_
        have hwU : w ∈ unrevealedSet R := by simpa [unrevealedSet_def] using hw
        rw [hUR w hwU r hr, mul_zero]
      have hR1 : ∑ w ∈ R, A.adjMatrix ℝ u w * D w r = if A.Adj u r then 1 else 0 := by
        rw [Finset.sum_eq_single r
          (fun w hw hne ↦ by simp [hR w hw r, Ne.symm hne])
          (fun h ↦ absurd hr h)]
        simp [hR r hr r, SimpleGraph.adjMatrix_apply]
      rw [hR1, hU0, add_zero]
    have hDB : (D * B.adjMatrix ℝ) u r =
        ∑ v ∈ unrevealedSet R, D u v * (if B.Adj v r then (1 : ℝ) else 0) := by
      rw [Matrix.mul_apply, ← Finset.sum_add_sum_compl R]
      have hR0 : ∑ v ∈ R, D u v * B.adjMatrix ℝ v r = 0 := by
        refine Finset.sum_eq_zero fun v hv ↦ ?_
        rw [hUR u hu v hv, zero_mul]
      rw [hR0, zero_add, unrevealedSet_def]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      simp [SimpleGraph.adjMatrix_apply]
    have hsumU : ∑ v ∈ unrevealedSet R, D u v = 1 := by
      have hsplit := Finset.sum_add_sum_compl R (fun v ↦ D u v)
      have hR0 : ∑ v ∈ R, D u v = 0 := Finset.sum_eq_zero fun v hv ↦ hUR u hu v hv
      rw [hR0, zero_add, ← unrevealedSet_def] at hsplit
      exact hsplit.trans (hrow u)
    have hDB_nonneg : 0 ≤ (D * B.adjMatrix ℝ) u r := by
      rw [hDB]
      refine Finset.sum_nonneg fun v _ ↦ mul_nonneg (hnn u v) (by split_ifs <;> norm_num)
    have hDB_le_one : (D * B.adjMatrix ℝ) u r ≤ 1 := by
      calc (D * B.adjMatrix ℝ) u r
          = ∑ v ∈ unrevealedSet R, D u v * (if B.Adj v r then (1 : ℝ) else 0) := hDB
        _ ≤ ∑ v ∈ unrevealedSet R, D u v := by
            refine Finset.sum_le_sum fun v _ ↦ ?_
            split_ifs
            · rw [mul_one]
            · rw [mul_zero]; exact hnn u v
        _ = 1 := hsumU
    rw [Matrix.sub_apply, hAD]
    by_cases hA : A.Adj u r
    · have hdb_eq : ∑ v ∈ unrevealedSet R, D u v * (if A.Adj u r ∧ B.Adj v r then (1 : ℝ) else 0) =
          ∑ v ∈ unrevealedSet R, D u v * (if B.Adj v r then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        simp [hA]
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hA hn),
        abs_of_nonneg (sub_nonneg.mpr hDB_le_one), hdb_eq]
      set X : ℝ := ∑ v ∈ unrevealedSet R, D u v * (if B.Adj v r then (1 : ℝ) else 0)
      change 1 - (D * B.adjMatrix ℝ) u r = 1 + X - 2 * X
      rw [show (D * B.adjMatrix ℝ) u r = X from hDB]
      ring
    · have hzero : ∑ v ∈ unrevealedSet R, D u v *
          (if A.Adj u r ∧ B.Adj v r then (1 : ℝ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun v _ ↦ ?_
        simp [hA]
      rw [ite_eq_right_iff.mpr (fun hy ↦ absurd hy hA), zero_sub, abs_neg,
        abs_of_nonneg hDB_nonneg, hzero]
      set X : ℝ := ∑ v ∈ unrevealedSet R, D u v * (if B.Adj v r then (1 : ℝ) else 0)
      change (D * B.adjMatrix ℝ) u r = 0 + X - 2 * 0
      rw [show (D * B.adjMatrix ℝ) u r = X from hDB]
      ring
  have hsum : (∑ u ∈ unrevealedSet R, ∑ r ∈ R,
        |((A.adjMatrix ℝ * D - D * B.adjMatrix ℝ) u r)|) =
      (∑ u ∈ unrevealedSet R, ∑ r ∈ R, if A.Adj u r then (1 : ℝ) else 0) +
        (∑ u ∈ unrevealedSet R, ∑ r ∈ R,
          ∑ v ∈ unrevealedSet R, D u v * (if B.Adj v r then (1 : ℝ) else 0)) -
        2 * (∑ u ∈ unrevealedSet R, ∑ r ∈ R,
          ∑ v ∈ unrevealedSet R, D u v * (if A.Adj u r ∧ B.Adj v r then (1 : ℝ) else 0)) := by
    calc (∑ u ∈ unrevealedSet R, ∑ r ∈ R,
            |((A.adjMatrix ℝ * D - D * B.adjMatrix ℝ) u r)|)
        = ∑ u ∈ unrevealedSet R, ∑ r ∈ R,
            ((if A.Adj u r then (1 : ℝ) else 0) +
              (∑ v ∈ unrevealedSet R, D u v * (if B.Adj v r then (1 : ℝ) else 0)) -
              2 * (∑ v ∈ unrevealedSet R, D u v *
                (if A.Adj u r ∧ B.Adj v r then (1 : ℝ) else 0))) := by
          refine Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun r hr ↦ hterm u hu r hr
      _ = _ := by
          simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsum]
  have h1 : (∑ u ∈ unrevealedSet R, ∑ r ∈ R, if A.Adj u r then (1 : ℝ) else 0) =
      ∑ u ∈ unrevealedSet R, ((seedNeighborsA A R u).card : ℝ) := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [show seedNeighborsA A R u = R.filter (fun r ↦ A.Adj u r) from by
      ext r; simp [mem_seedNeighborsA], Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    split_ifs <;> simp
  have h2 : (∑ u ∈ unrevealedSet R, ∑ r ∈ R,
        ∑ v ∈ unrevealedSet R, D u v * (if B.Adj v r then (1 : ℝ) else 0)) =
      ∑ u ∈ unrevealedSet R, ∑ v ∈ unrevealedSet R,
        D u v * ((seedNeighborsB B R id v).card : ℝ) := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hcard : ((seedNeighborsB B R id v).card : ℝ) =
        ∑ r ∈ R, if B.Adj v r then (1 : ℝ) else 0 := by
      rw [show seedNeighborsB B R id v = R.filter (fun r ↦ B.Adj v r) from by
        ext r; simp [mem_seedNeighborsB], Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      change (((if B.Adj v r then (1 : ℕ) else 0) : ℕ) : ℝ) =
        if B.Adj v r then (1 : ℝ) else 0
      split_ifs <;> simp
    rw [hcard, Finset.mul_sum]
  have h3 : (∑ u ∈ unrevealedSet R, ∑ r ∈ R,
        ∑ v ∈ unrevealedSet R, D u v * (if A.Adj u r ∧ B.Adj v r then (1 : ℝ) else 0)) =
      ∑ u ∈ unrevealedSet R, ∑ v ∈ unrevealedSet R,
        D u v * (overlapScore A B R id u v : ℝ) := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hsc : (overlapScore A B R id u v : ℝ) =
        ∑ r ∈ R, if A.Adj u r ∧ B.Adj v r then (1 : ℝ) else 0 := by
      rw [overlapScore_eq_sum]
      rfl
    rw [hsc, Finset.mul_sum]
  rw [h1, h2, h3]

/-- On `Fin 3` with `R = {0}`, row replacement `D_row` produces both (a) an uncancelled degree
difference in `(U × R)` on `A = B = {s(0, 1)}` (`lpMatchingObj A B D_row = 1`), and (b) an `(R × U)`
block blowup on `A' = B' = {s(0, 1), s(0, 2)}` where `lpMatchingObj A' B' D_row = 2 > 0 =
lpMatchingObj A' B' D₂` despite equal `Φ = 0` and equal overlap-score weight. -/
theorem erratum3_row_replacement_uncancelled_blocks :
    let R : Finset (Fin 3) := {0}
    let D₁ : Matrix (Fin 3) (Fin 3) ℝ := 1
    let D₂ : Matrix (Fin 3) (Fin 3) ℝ := Equiv.Perm.permMatrix ℝ (Equiv.swap (1 : Fin 3) 2)
    let D_row : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ if i = 1 then D₁ 1 j else D₂ i j
    let A : SimpleGraph (Fin 3) := SimpleGraph.fromEdgeSet {s(0, 1)}
    let B : SimpleGraph (Fin 3) := SimpleGraph.fromEdgeSet {s(0, 1)}
    let A' : SimpleGraph (Fin 3) := SimpleGraph.fromEdgeSet {s(0, 1), s(0, 2)}
    let B' : SimpleGraph (Fin 3) := SimpleGraph.fromEdgeSet {s(0, 1), s(0, 2)}
    (∑ u ∈ unrevealedSet R, ∑ r ∈ R, |((A.adjMatrix ℝ * D₂ - D₂ * B.adjMatrix ℝ) u r)|) = 2 ∧
      (∑ u ∈ unrevealedSet R, ∑ r ∈ R,
        |((A.adjMatrix ℝ * D_row - D_row * B.adjMatrix ℝ) u r)|) = 1 ∧
      (∑ r ∈ R, ∑ v ∈ unrevealedSet R,
        |((A.adjMatrix ℝ * D₂ - D₂ * B.adjMatrix ℝ) r v)|) = 2 ∧
      (∑ r ∈ R, ∑ v ∈ unrevealedSet R,
        |((A.adjMatrix ℝ * D_row - D_row * B.adjMatrix ℝ) r v)|) = 0 ∧
      lpMatchingObj A B D₂ = 4 ∧ lpMatchingObj A B D_row = 1 ∧
      (∑ v ∈ unrevealedSet R, (D_row 1 v - D₂ 1 v) * ((seedNeighborsB B R id v).card : ℝ)) = 1 ∧
      lpMatchingObj A' B' D₁ = 0 ∧ lpMatchingObj A' B' D₂ = 0 ∧ lpMatchingObj A' B' D_row = 2 ∧
      (∑ u ∈ unrevealedSet R, ∑ v ∈ unrevealedSet R,
        |((A'.adjMatrix ℝ * D_row - D_row * B'.adjMatrix ℝ) u v)|) = 0 ∧
      (∑ u ∈ unrevealedSet R, ∑ r ∈ R,
        |((A'.adjMatrix ℝ * D_row - D_row * B'.adjMatrix ℝ) u r)|) = 0 ∧
      (∑ r ∈ R, ∑ v ∈ unrevealedSet R,
        |((A'.adjMatrix ℝ * D_row - D_row * B'.adjMatrix ℝ) r v)|) = 2 ∧
      lpMatchingObj A' B' D₂ < lpMatchingObj A' B' D_row := by
  intro R D₁ D₂ D_row A B A' B'
  have hU_eq : unrevealedSet R = {1, 2} := by decide
  let f₂ : Fin 3 → Fin 3 → ℝ := fun i j ↦
    (if (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 0) then (1 : ℝ) else 0) -
      (if (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 0) then (1 : ℝ) else 0)
  let fRow : Fin 3 → Fin 3 → ℝ := fun i j ↦ if i = 2 ∧ j = 0 then (-1 : ℝ) else 0
  let fRow' : Fin 3 → Fin 3 → ℝ := fun i j ↦
    (if i = 0 ∧ j = 1 then (1 : ℝ) else 0) - (if i = 0 ∧ j = 2 then (1 : ℝ) else 0)
  classical
  have hmat2 : ∀ i j : Fin 3, (∑ k : Fin 3, (if A.Adj i k then (1 : ℝ) else 0) * D₂ k j) -
      (∑ k : Fin 3, D₂ i k * (if B.Adj k j then (1 : ℝ) else 0)) = f₂ i j := by
    intro i j; rw [fin3_sum3_eval, fin3_sum3_eval]
    dsimp only [A, B, D₂]
    simp_rw [fin3_if_eq (fin3_edge01_adj _ _) 1 0, fin3_swap12_permMatrix_apply]
    dsimp [f₂]; fin_cases i <;> fin_cases j <;>
      norm_num [fin3_ne_01, fin3_ne_02, fin3_ne_10, fin3_ne_12, fin3_ne_20, fin3_ne_21]
  have hmatRow : ∀ i j : Fin 3, (∑ k : Fin 3, (if A.Adj i k then (1 : ℝ) else 0) * D_row k j) -
      (∑ k : Fin 3, D_row i k * (if B.Adj k j then (1 : ℝ) else 0)) = fRow i j := by
    intro i j; rw [fin3_sum3_eval, fin3_sum3_eval]
    dsimp only [A, B, D_row, D₁, D₂]
    simp_rw [fin3_if_eq (fin3_edge01_adj _ _) 1 0, fin3_rowSwap_apply]
    dsimp [fRow]; fin_cases i <;> fin_cases j <;>
      norm_num [fin3_ne_01, fin3_ne_02, fin3_ne_10, fin3_ne_12, fin3_ne_20, fin3_ne_21]
  have hmat1' : ∀ i j : Fin 3, (∑ k : Fin 3, (if A'.Adj i k then (1 : ℝ) else 0) * D₁ k j) -
      (∑ k : Fin 3, D₁ i k * (if B'.Adj k j then (1 : ℝ) else 0)) = 0 := by
    intro i j; rw [fin3_sum3_eval, fin3_sum3_eval]
    dsimp only [A', B', D₁]
    simp_rw [fin3_if_eq (fin3_edge01_02_adj _ _) 1 0, fin3_one_apply]
    fin_cases i <;> fin_cases j <;>
      norm_num [fin3_ne_01, fin3_ne_02, fin3_ne_10, fin3_ne_12, fin3_ne_20, fin3_ne_21]
  have hmat2' : ∀ i j : Fin 3, (∑ k : Fin 3, (if A'.Adj i k then (1 : ℝ) else 0) * D₂ k j) -
      (∑ k : Fin 3, D₂ i k * (if B'.Adj k j then (1 : ℝ) else 0)) = 0 := by
    intro i j; rw [fin3_sum3_eval, fin3_sum3_eval]
    dsimp only [A', B', D₂]
    simp_rw [fin3_if_eq (fin3_edge01_02_adj _ _) 1 0, fin3_swap12_permMatrix_apply]
    fin_cases i <;> fin_cases j <;>
      norm_num [fin3_ne_01, fin3_ne_02, fin3_ne_10, fin3_ne_12, fin3_ne_20, fin3_ne_21]
  have hmatRow' : ∀ i j : Fin 3,
      (∑ k : Fin 3, (if A'.Adj i k then (1 : ℝ) else 0) * D_row k j) -
      (∑ k : Fin 3, D_row i k * (if B'.Adj k j then (1 : ℝ) else 0)) = fRow' i j := by
    intro i j; rw [fin3_sum3_eval, fin3_sum3_eval]
    dsimp only [A', B', D_row, D₁, D₂]
    simp_rw [fin3_if_eq (fin3_edge01_02_adj _ _) 1 0, fin3_rowSwap_apply]
    dsimp [fRow']; fin_cases i <;> fin_cases j <;>
      norm_num [fin3_ne_01, fin3_ne_02, fin3_ne_10, fin3_ne_12, fin3_ne_20, fin3_ne_21]
  have hdegB1 : (seedNeighborsB B R id 1).card = 1 := by
    have h : seedNeighborsB B R id 1 = {0} := by
      ext r; simp only [mem_seedNeighborsB, Finset.mem_singleton, R, id_eq, B]
      fin_cases r <;> simp
    rw [h, Finset.card_singleton]
  have hdegB2 : (seedNeighborsB B R id 2).card = 0 := by
    have h : seedNeighborsB B R id 2 = ∅ := by
      ext r; simp only [mem_seedNeighborsB, Finset.notMem_empty, R, id_eq, B]
      fin_cases r <;> simp
    rw [h, Finset.card_empty]
  have hUR_D2 : (∑ u ∈ unrevealedSet R, ∑ r ∈ R,
      |((A.adjMatrix ℝ * D₂ - D₂ * B.adjMatrix ℝ) u r)|) = 2 := by
    simp_rw [fin3_adjMatrix_sub_mul_eq A B D₂ _ hmat2]
    rw [hU_eq, Finset.sum_pair fin3_ne_12]; simp only [R, Finset.sum_singleton, f₂]
    norm_num [fin3_ne_01, fin3_ne_02, fin3_ne_10, fin3_ne_12, fin3_ne_20, fin3_ne_21]
  have hUR_Row : (∑ u ∈ unrevealedSet R, ∑ r ∈ R,
      |((A.adjMatrix ℝ * D_row - D_row * B.adjMatrix ℝ) u r)|) = 1 := by
    simp_rw [fin3_adjMatrix_sub_mul_eq A B D_row _ hmatRow]
    rw [hU_eq, Finset.sum_pair fin3_ne_12]; simp only [R, Finset.sum_singleton, fRow]
    norm_num [fin3_ne_01, fin3_ne_02, fin3_ne_10, fin3_ne_12, fin3_ne_20, fin3_ne_21]
  have hRU_D2 : (∑ r ∈ R, ∑ v ∈ unrevealedSet R,
      |((A.adjMatrix ℝ * D₂ - D₂ * B.adjMatrix ℝ) r v)|) = 2 := by
    simp_rw [fin3_adjMatrix_sub_mul_eq A B D₂ _ hmat2]
    rw [hU_eq]; simp only [R, Finset.sum_singleton]; rw [Finset.sum_pair fin3_ne_12]
    dsimp [f₂]; norm_num [fin3_ne_01, fin3_ne_02, fin3_ne_10, fin3_ne_12, fin3_ne_20, fin3_ne_21]
  have hRU_Row : (∑ r ∈ R, ∑ v ∈ unrevealedSet R,
      |((A.adjMatrix ℝ * D_row - D_row * B.adjMatrix ℝ) r v)|) = 0 := by
    simp_rw [fin3_adjMatrix_sub_mul_eq A B D_row _ hmatRow]
    rw [hU_eq]; simp only [R, Finset.sum_singleton]; rw [Finset.sum_pair fin3_ne_12]
    dsimp [fRow]; norm_num [fin3_ne_01, fin3_ne_02, fin3_ne_10, fin3_ne_12, fin3_ne_20, fin3_ne_21]
  have hlp2 : lpMatchingObj A B D₂ = 4 := by
    rw [fin3_lpMatchingObj_eq A B D₂ _ hmat2, fin3_sum_abs_eq]
    dsimp [f₂]; norm_num [fin3_ne_01, fin3_ne_02, fin3_ne_10, fin3_ne_12, fin3_ne_20, fin3_ne_21]
  have hlpRow : lpMatchingObj A B D_row = 1 := by
    rw [fin3_lpMatchingObj_eq A B D_row _ hmatRow, fin3_sum_abs_eq]
    dsimp [fRow]; norm_num [fin3_ne_01, fin3_ne_02, fin3_ne_10, fin3_ne_12, fin3_ne_20, fin3_ne_21]
  have huncanc : (∑ v ∈ unrevealedSet R,
      (D_row 1 v - D₂ 1 v) * ((seedNeighborsB B R id v).card : ℝ)) = 1 := by
    rw [hU_eq, Finset.sum_pair fin3_ne_12, hdegB1, hdegB2]
    dsimp only [D_row, D₁, D₂]
    simp only [fin3_swap12_permMatrix_apply]
    norm_num [fin3_ne_01, fin3_ne_02, fin3_ne_10, fin3_ne_12, fin3_ne_20, fin3_ne_21]
  have hlp1' : lpMatchingObj A' B' D₁ = 0 := by
    rw [fin3_lpMatchingObj_eq A' B' D₁ _ hmat1']; simp
  have hlp2' : lpMatchingObj A' B' D₂ = 0 := by
    rw [fin3_lpMatchingObj_eq A' B' D₂ _ hmat2']; simp
  have hlpRow' : lpMatchingObj A' B' D_row = 2 := by
    rw [fin3_lpMatchingObj_eq A' B' D_row _ hmatRow', fin3_sum_abs_eq]
    dsimp [fRow']; norm_num [fin3_ne_01, fin3_ne_02, fin3_ne_10, fin3_ne_12, fin3_ne_20, fin3_ne_21]
  have hUU_Row' : (∑ u ∈ unrevealedSet R, ∑ v ∈ unrevealedSet R,
      |((A'.adjMatrix ℝ * D_row - D_row * B'.adjMatrix ℝ) u v)|) = 0 := by
    simp_rw [fin3_adjMatrix_sub_mul_eq A' B' D_row _ hmatRow']
    rw [hU_eq]; simp_rw [Finset.sum_pair fin3_ne_12]
    dsimp [fRow']; norm_num [fin3_ne_01, fin3_ne_02, fin3_ne_10, fin3_ne_12, fin3_ne_20, fin3_ne_21]
  have hUR_Row' : (∑ u ∈ unrevealedSet R, ∑ r ∈ R,
      |((A'.adjMatrix ℝ * D_row - D_row * B'.adjMatrix ℝ) u r)|) = 0 := by
    simp_rw [fin3_adjMatrix_sub_mul_eq A' B' D_row _ hmatRow']
    rw [hU_eq, Finset.sum_pair fin3_ne_12]; simp only [R, Finset.sum_singleton, fRow']
    norm_num [fin3_ne_01, fin3_ne_02, fin3_ne_10, fin3_ne_12, fin3_ne_20, fin3_ne_21]
  have hRU_Row' : (∑ r ∈ R, ∑ v ∈ unrevealedSet R,
      |((A'.adjMatrix ℝ * D_row - D_row * B'.adjMatrix ℝ) r v)|) = 2 := by
    simp_rw [fin3_adjMatrix_sub_mul_eq A' B' D_row _ hmatRow']
    rw [hU_eq]; simp only [R, Finset.sum_singleton]; rw [Finset.sum_pair fin3_ne_12]
    dsimp [fRow']; norm_num [fin3_ne_01, fin3_ne_02, fin3_ne_10, fin3_ne_12, fin3_ne_20, fin3_ne_21]
  refine ⟨hUR_D2, hUR_Row, hRU_D2, hRU_Row, hlp2, hlpRow, huncanc, hlp1', hlp2', hlpRow',
    hUU_Row', hUR_Row', hRU_Row', ?_⟩
  linarith

end Erratum3LPObjAndRowReplacement

end Papers.arxiv_2602_06832
