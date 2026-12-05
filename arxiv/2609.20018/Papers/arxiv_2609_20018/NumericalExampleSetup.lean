module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shida Cao, Bin Zhou, Guang-Ren Duan,
   "Determination of the output injection of invertible linear systems for guaranteeing a
   regular relative degree", arXiv:2609.20018, https://arxiv.org/abs/2609.20018. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.MimoRelativeDegree
public import Papers.arxiv_2609_20018.BlockSlice
public import Papers.arxiv_2609_20018.Operators

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Numerical Example Setup: System, Ranks, Multipliers, and `T_y` (Section 4, Steps 1–5)

This module formalizes the concrete `9 × 9`, `9 × 3`, `3 × 9` rational system `(A, B, C)` and
Steps 1–5 of Section 4 of Cao, Zhou, and Duan (*Determination of the output injection of invertible
linear systems for guaranteeing a regular relative degree*, `arXiv:2609.20018`):

1. Output controllability rank `rank(Q_oc^{[2]}) = 2` and non-existence of any output
   transformation `T_y` giving regular relative degree to `(A, B, T_y C)`.
2. Invertibility matrix ranks `1, 2, 4, 6, 9`, invertibility indices `1, 1, 2, 2, 3`, system
   invertibility (`example_isInvertibleMimoSystem`), and minimal index `n_i^* = 5`.
3. Reduced row-echelon partition `ψ = ![1, 0, 1, 0, 1]`, target matrix `F`, multiplier `R` with
   `R Q_i^{[5]} = F`, and unimodular leading block `R_1` (`det R_1 = 1`, `R_1⁻¹ = exampleR1Inv`).
4. Explicit parametrization `T_y = P U R_1` of admissible output transformations.

All declarations live in `namespace Papers.arxiv_2609_20018` and rely only on standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Papers.arxiv_2609_20018

open scoped Matrix BigOperators

@[expose] public section

/-! ### 1. System Matrices `(A, B, C)` -/

/-- State matrix `A ∈ ℚ^{9 × 9}` in Section 4. -/
def exampleA : Matrix (Fin 9) (Fin 9) ℚ :=
  !![0, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0, 0;
     1, 0, 1, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 1, 1, 1;
     0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1;
     0, 1, 0, 0, 0, 1, 0, 0, 0]

/-- Input matrix `B ∈ ℚ^{9 × 3}` in Section 4. -/
def exampleB : Matrix (Fin 9) (Fin 3) ℚ :=
  !![0, 0, 1;
     0, 0, 0;
     1, 0, 0;
     0, 0, 0;
     0, 0, 1;
     0, 1, 0;
     0, 0, 0;
     0, 0, 0;
     0, 0, 1]

/-- Output matrix `C ∈ ℚ^{3 × 9}` in Section 4. -/
def exampleC : Matrix (Fin 3) (Fin 9) ℚ :=
  !![1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0, 0]

/-- Definitional unfolding of `exampleA`. -/
theorem exampleA_def : exampleA =
    !![0, 1, 0, 0, 0, 0, 0, 0, 0;
       0, 0, 1, 0, 0, 0, 0, 0, 0;
       1, 0, 1, 0, 0, 0, 0, 1, 0;
       0, 0, 0, 0, 1, 0, 0, 0, 0;
       0, 0, 0, 0, 0, 1, 0, 0, 0;
       0, 0, 0, 0, 1, 0, 1, 1, 1;
       0, 0, 0, 0, 0, 0, 0, 1, 0;
       0, 0, 0, 0, 0, 0, 0, 0, 1;
       0, 1, 0, 0, 0, 1, 0, 0, 0] := rfl

/-- Definitional unfolding of `exampleB`. -/
theorem exampleB_def : exampleB =
    !![0, 0, 1;
       0, 0, 0;
       1, 0, 0;
       0, 0, 0;
       0, 0, 1;
       0, 1, 0;
       0, 0, 0;
       0, 0, 0;
       0, 0, 1] := rfl

/-- Definitional unfolding of `exampleC`. -/
theorem exampleC_def : exampleC =
    !![1, 0, 0, 0, 0, 0, 0, 0, 0;
       0, 0, 0, 1, 0, 0, 0, 0, 0;
       0, 0, 0, 0, 0, 0, 1, 0, 0] := rfl

private def exampleAB1 : Matrix (Fin 9) (Fin 3) ℚ :=
  !![0, 0, 0;
     1, 0, 0;
     1, 0, 1;
     0, 0, 1;
     0, 1, 0;
     0, 0, 2;
     0, 0, 0;
     0, 0, 1;
     0, 1, 0]

private def exampleAB2 : Matrix (Fin 9) (Fin 3) ℚ :=
  !![1, 0, 0;
     1, 0, 1;
     1, 0, 2;
     0, 1, 0;
     0, 0, 2;
     0, 2, 1;
     0, 0, 1;
     0, 1, 0;
     1, 0, 2]

private def exampleAB3 : Matrix (Fin 9) (Fin 3) ℚ :=
  !![1, 0, 1;
     1, 0, 2;
     2, 1, 2;
     0, 0, 2;
     0, 2, 1;
     1, 1, 5;
     0, 1, 0;
     1, 0, 2;
     1, 2, 2]

private def exampleAB4 : Matrix (Fin 9) (Fin 3) ℚ :=
  !![1, 0, 2;
     2, 1, 2;
     4, 1, 5;
     0, 2, 1;
     1, 1, 5;
     2, 5, 5;
     1, 0, 2;
     1, 2, 2;
     2, 1, 7]

private lemma exampleA_mul_B : exampleA * exampleB = exampleAB1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [exampleA, exampleB, exampleAB1, Matrix.mul_apply, Fin.sum_univ_succ]

private lemma exampleA_mul_AB1 : exampleA * exampleAB1 = exampleAB2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [exampleA, exampleAB1, exampleAB2, Matrix.mul_apply, Fin.sum_univ_succ]

private lemma exampleA_mul_AB2 : exampleA * exampleAB2 = exampleAB3 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [exampleA, exampleAB2, exampleAB3, Matrix.mul_apply, Fin.sum_univ_succ]

private lemma exampleA_mul_AB3 : exampleA * exampleAB3 = exampleAB4 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [exampleA, exampleAB3, exampleAB4, Matrix.mul_apply, Fin.sum_univ_succ]

private def markov0 : Matrix (Fin 3) (Fin 3) ℚ :=
  !![0, 0, 1; 0, 0, 0; 0, 0, 0]

private def markov1 : Matrix (Fin 3) (Fin 3) ℚ :=
  !![0, 0, 0; 0, 0, 1; 0, 0, 0]

private def markov2 : Matrix (Fin 3) (Fin 3) ℚ :=
  !![1, 0, 0; 0, 1, 0; 0, 0, 1]

private def markov3 : Matrix (Fin 3) (Fin 3) ℚ :=
  !![1, 0, 1; 0, 0, 2; 0, 1, 0]

private def markov4 : Matrix (Fin 3) (Fin 3) ℚ :=
  !![1, 0, 2; 0, 2, 1; 1, 0, 2]

private lemma example_markov0 : exampleC * exampleA ^ 0 * exampleB = markov0 := by
  rw [pow_zero, Matrix.mul_one]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [exampleC, exampleB, markov0, Matrix.mul_apply, Fin.sum_univ_succ]

private lemma example_markov1 : exampleC * exampleA ^ 1 * exampleB = markov1 := by
  rw [pow_one, Matrix.mul_assoc, exampleA_mul_B]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [exampleC, exampleAB1, markov1, Matrix.mul_apply, Fin.sum_univ_succ]

private lemma exampleC_mul_B : exampleC * exampleB = markov0 := by
  simpa [pow_zero, Matrix.mul_one] using example_markov0

private lemma exampleC_mul_A_mul_B : exampleC * exampleA * exampleB = markov1 := by
  simpa [pow_one] using example_markov1

private lemma example_markov2 : exampleC * exampleA ^ 2 * exampleB = markov2 := by
  have hpow : exampleA ^ 2 * exampleB = exampleAB2 := by
    rw [pow_two, Matrix.mul_assoc, exampleA_mul_B, exampleA_mul_AB1]
  rw [Matrix.mul_assoc, hpow]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [exampleC, exampleAB2, markov2, Matrix.mul_apply, Fin.sum_univ_succ]

private lemma example_markov3 : exampleC * exampleA ^ 3 * exampleB = markov3 := by
  have hpow : exampleA ^ 3 * exampleB = exampleAB3 := by
    rw [pow_succ' exampleA 2, Matrix.mul_assoc,
      show exampleA ^ 2 * exampleB = exampleAB2 by
        rw [pow_two, Matrix.mul_assoc, exampleA_mul_B, exampleA_mul_AB1],
      exampleA_mul_AB2]
  rw [Matrix.mul_assoc, hpow]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [exampleC, exampleAB3, markov3, Matrix.mul_apply, Fin.sum_univ_succ]

private lemma example_markov4 : exampleC * exampleA ^ 4 * exampleB = markov4 := by
  have hpow : exampleA ^ 4 * exampleB = exampleAB4 := by
    rw [pow_succ' exampleA 3, Matrix.mul_assoc,
      show exampleA ^ 3 * exampleB = exampleAB3 by
        rw [pow_succ' exampleA 2, Matrix.mul_assoc,
          show exampleA ^ 2 * exampleB = exampleAB2 by
            rw [pow_two, Matrix.mul_assoc, exampleA_mul_B, exampleA_mul_AB1],
          exampleA_mul_AB2],
      exampleA_mul_AB3]
  rw [Matrix.mul_assoc, hpow]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [exampleC, exampleAB4, markov4, Matrix.mul_apply, Fin.sum_univ_succ]

private lemma sum_fin_nine {M : Type*} [AddCommMonoid M] (f : Fin 9 → M) :
    ∑ i : Fin 9, f i =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_eight]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  abel

private lemma rank_eq_of_factor_and_submatrix {α β : Type*} [Fintype α] [Fintype β]
    (r : ℕ) (M : Matrix α β ℚ)
    (U : Matrix α (Fin r) ℚ) (V : Matrix (Fin r) β ℚ)
    (P : Matrix (Fin r) α ℚ) (Q : Matrix β (Fin r) ℚ)
    (hfac : M = U * V) (hsub : P * M * Q = 1) : M.rank = r := by
  classical
  have hle : M.rank ≤ r := by
    rw [hfac]
    exact (Matrix.rank_mul_le_left U V).trans (by simpa using Matrix.rank_le_card_width U)
  have hge : r ≤ M.rank := by
    have h1 : (1 : Matrix (Fin r) (Fin r) ℚ).rank = r := by simp
    rw [← h1, ← hsub]
    exact (Matrix.rank_mul_le_left (P * M) Q).trans (Matrix.rank_mul_le_right P M)
  omega

/-! ### 2. Output Controllability Rank and Failure of Pure Output Transformation -/

/-- The `2`-step output controllability matrix `Q_oc^{[2]} = [C B, C A B]` has rank `2`. -/
theorem example_rank_outputControllabilityMatrix_two :
    (Matrix.outputControllabilityMatrix exampleA exampleB exampleC 2).rank = 2 := by
  let U : Matrix (Fin 3) (Fin 2) ℚ := !![1, 0; 0, 1; 0, 0]
  let V : Matrix (Fin 2) (Fin 2 × Fin 3) ℚ := Matrix.of fun i p =>
    if i = 0 ∧ p = (0, 2) then 1 else if i = 1 ∧ p = (1, 2) then 1 else 0
  let P : Matrix (Fin 2) (Fin 3) ℚ := !![1, 0, 0; 0, 1, 0]
  let Q : Matrix (Fin 2 × Fin 3) (Fin 2) ℚ := Matrix.of fun p j =>
    if p = (0, 2) ∧ j = 0 then 1 else if p = (1, 2) ∧ j = 1 then 1 else 0
  refine rank_eq_of_factor_and_submatrix 2 _ U V P Q ?_ ?_
  · ext a ⟨q₁, q₂⟩
    simp only [Matrix.outputControllabilityMatrix_apply]
    fin_cases q₁
    · dsimp only
      rw [example_markov0]
      fin_cases a <;> fin_cases q₂ <;>
        norm_num [U, V, markov0, Matrix.mul_apply, Fin.sum_univ_two]
    · dsimp only
      rw [example_markov1]
      fin_cases a <;> fin_cases q₂ <;>
        norm_num [U, V, markov1, Matrix.mul_apply, Fin.sum_univ_two]
  · have hDQ :
        ∀ (a : Fin 3) (j : Fin 2),
          (Matrix.outputControllabilityMatrix exampleA exampleB exampleC 2 * Q) a j =
            if j = 0 then markov0 a 2 else markov1 a 2 := by
      intro a j
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      fin_cases j
      · rw [Finset.sum_eq_single (0 : Fin 2), Finset.sum_eq_single (2 : Fin 3)]
        · rw [Matrix.outputControllabilityMatrix_apply,
            show ((0 : Fin 2) : ℕ) = 0 by rfl, pow_zero, Matrix.mul_one, exampleC_mul_B]
          simp [Q]
        · intro c _ hc; simp [Q, hc]
        · intro hm; exact False.elim (hm (Finset.mem_univ _))
        · intro r _ hr
          refine Finset.sum_eq_zero fun c _ => ?_
          simp [Q, hr]
        · intro hm; exact False.elim (hm (Finset.mem_univ _))
      · rw [Finset.sum_eq_single (1 : Fin 2), Finset.sum_eq_single (2 : Fin 3)]
        · rw [Matrix.outputControllabilityMatrix_apply,
            show ((1 : Fin 2) : ℕ) = 1 by rfl, pow_one, exampleC_mul_A_mul_B]
          simp [Q]
        · intro c _ hc; simp [Q, hc]
        · intro hm; exact False.elim (hm (Finset.mem_univ _))
        · intro r _ hr
          refine Finset.sum_eq_zero fun c _ => ?_
          simp [Q, hr]
        · intro hm; exact False.elim (hm (Finset.mem_univ _))
    rw [Matrix.mul_assoc]
    ext i j
    simp only [Matrix.mul_apply, hDQ, P]
    fin_cases i <;> fin_cases j <;> norm_num [markov0, markov1, Fin.sum_univ_three]

/-- No output transformation `T_y ∈ ℚ^{3 × 3}` enables `(A, B, T_y C)` to possess a regular
relative degree (Section 4, lines 1261–1263). -/
theorem example_not_hasRegularRelativeDegree_mul_left :
    ∀ Ty : Matrix (Fin 3) (Fin 3) ℚ,
      ¬ Matrix.HasRegularRelativeDegree exampleA exampleB (Ty * exampleC) := by
  intro Ty hreg
  rw [Matrix.hasRegularRelativeDegree_iff] at hreg
  rcases hreg with ⟨r, hreg⟩
  rw [Matrix.hasRegularRelativeDegreeWith_iff] at hreg
  rcases hreg with ⟨hr, hunit⟩
  rw [Matrix.hasMimoRelativeDegree_iff] at hr
  have hassoc : ∀ (k : ℕ),
      (Ty * exampleC * exampleA ^ k * exampleB) = Ty * (exampleC * exampleA ^ k * exampleB) := by
    intro k
    simp only [Matrix.mul_assoc]
  have hcol0 : ∀ i : Fin 3,
      Matrix.mimoCouplingMatrix exampleA exampleB (Ty * exampleC) r i 0 = 0 := by
    intro i
    have hri := hr i
    rw [Matrix.hasMimoRowRelativeDegree_iff] at hri
    rcases hri with ⟨h1, _, hzero, hnz⟩
    rw [Matrix.mimoCouplingMatrix_apply, hassoc]
    rcases eq_or_lt_of_le h1 with hr1 | hgt1
    · rw [← hr1, Nat.sub_self, example_markov0, Matrix.mul_apply, Fin.sum_univ_three]
      norm_num [markov0]
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt1) with hr2 | hgt2
      · rw [← hr2, show 2 - 1 = 1 by rfl, example_markov1, Matrix.mul_apply, Fin.sum_univ_three]
        norm_num [markov1]
      · have h0_lt : 0 < r i - 1 := by omega
        have h1_lt : 1 < r i - 1 := by omega
        have hTy0 : Ty i 0 = 0 := by
          have hz0 := congr_fun (hzero 0 h0_lt) 2
          rw [hassoc, example_markov0, Matrix.mul_apply, Fin.sum_univ_three, Pi.zero_apply] at hz0
          norm_num [markov0] at hz0
          exact hz0
        have hTy1 : Ty i 1 = 0 := by
          have hz1 := congr_fun (hzero 1 h1_lt) 2
          rw [hassoc, example_markov1, Matrix.mul_apply, Fin.sum_univ_three, Pi.zero_apply] at hz1
          norm_num [markov1] at hz1
          exact hz1
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt2) with hr3 | hgt3
        · rw [← hr3, show 3 - 1 = 2 by rfl, example_markov2, Matrix.mul_apply, Fin.sum_univ_three,
            hTy0, hTy1]
          norm_num [markov2]
        · exfalso
          have h2_lt : 2 < r i - 1 := by omega
          have hTy2 : Ty i 2 = 0 := by
            have hz2 := congr_fun (hzero 2 h2_lt) 2
            rw [hassoc, example_markov2, Matrix.mul_apply, Fin.sum_univ_three,
              Pi.zero_apply] at hz2
            norm_num [markov2] at hz2
            exact hz2
          apply hnz
          rw [hassoc]
          ext k
          rw [Matrix.mul_apply, Fin.sum_univ_three, hTy0, hTy1, hTy2, Pi.zero_apply]
          ring
  exact hunit.ne_zero (Matrix.det_eq_zero_of_column_eq_zero 0 hcol0)

/-! ### 3. Step 1: Ranks of `Q_i^{[k]}`, Invertibility Indices, and `n_i^* = 5` -/

private lemma example_invMat_one_entry (p q : Fin 1 × Fin 3) :
    Matrix.invertibilityMatrix exampleA exampleB exampleC 1 p q = markov0 p.2 q.2 := by
  simp [exampleC_mul_B]

private lemma example_invMat_two_entry (p q : Fin 2 × Fin 3) :
    Matrix.invertibilityMatrix exampleA exampleB exampleC 2 p q =
      if p.1.1 + q.1.1 < 1 then 0
      else if p.1.1 + q.1.1 = 1 then markov0 p.2 q.2
      else markov1 p.2 q.2 := by
  simp only [Matrix.invertibilityMatrix_apply]
  rcases p with ⟨⟨p1, hp1⟩, p2⟩
  rcases q with ⟨⟨q1, hq1⟩, q2⟩
  interval_cases p1 <;> interval_cases q1 <;>
    simp [exampleC_mul_B, exampleC_mul_A_mul_B]

private lemma example_invMat_three_entry (p q : Fin 3 × Fin 3) :
    Matrix.invertibilityMatrix exampleA exampleB exampleC 3 p q =
      if p.1.1 + q.1.1 < 2 then 0
      else if p.1.1 + q.1.1 = 2 then markov0 p.2 q.2
      else if p.1.1 + q.1.1 = 3 then markov1 p.2 q.2
      else markov2 p.2 q.2 := by
  simp only [Matrix.invertibilityMatrix_apply]
  rcases p with ⟨⟨p1, hp1⟩, p2⟩
  rcases q with ⟨⟨q1, hq1⟩, q2⟩
  interval_cases p1 <;> interval_cases q1 <;>
    simp [exampleC_mul_B, exampleC_mul_A_mul_B, example_markov2]

private lemma example_invMat_four_entry (p q : Fin 4 × Fin 3) :
    Matrix.invertibilityMatrix exampleA exampleB exampleC 4 p q =
      if p.1.1 + q.1.1 < 3 then 0
      else if p.1.1 + q.1.1 = 3 then markov0 p.2 q.2
      else if p.1.1 + q.1.1 = 4 then markov1 p.2 q.2
      else if p.1.1 + q.1.1 = 5 then markov2 p.2 q.2
      else markov3 p.2 q.2 := by
  simp only [Matrix.invertibilityMatrix_apply]
  rcases p with ⟨⟨p1, hp1⟩, p2⟩
  rcases q with ⟨⟨q1, hq1⟩, q2⟩
  interval_cases p1 <;> interval_cases q1 <;>
    simp [exampleC_mul_B, exampleC_mul_A_mul_B, example_markov2, example_markov3]

private lemma example_invMat_five_entry (p q : Fin 5 × Fin 3) :
    Matrix.invertibilityMatrix exampleA exampleB exampleC 5 p q =
      if p.1.1 + q.1.1 < 4 then 0
      else if p.1.1 + q.1.1 = 4 then markov0 p.2 q.2
      else if p.1.1 + q.1.1 = 5 then markov1 p.2 q.2
      else if p.1.1 + q.1.1 = 6 then markov2 p.2 q.2
      else if p.1.1 + q.1.1 = 7 then markov3 p.2 q.2
      else markov4 p.2 q.2 := by
  simp only [Matrix.invertibilityMatrix_apply]
  rcases p with ⟨⟨p1, hp1⟩, p2⟩
  rcases q with ⟨⟨q1, hq1⟩, q2⟩
  interval_cases p1 <;> interval_cases q1 <;>
    simp [exampleC_mul_B, exampleC_mul_A_mul_B, example_markov2, example_markov3, example_markov4]

/-- `rank(Q_i^{[1]}) = 1` (Section 4, Step 1). -/
theorem example_rank_invertibilityMatrix_one :
    (Matrix.invertibilityMatrix exampleA exampleB exampleC 1).rank = 1 := by
  let D1 := Matrix.invertibilityMatrix exampleA exampleB exampleC 1
  let U : Matrix (Fin 1 × Fin 3) (Fin 1) ℚ := Matrix.of fun p _ => D1 p (0, 2)
  let V : Matrix (Fin 1) (Fin 1 × Fin 3) ℚ := Matrix.of fun _ q => D1 (0, 0) q
  let P : Matrix (Fin 1) (Fin 1 × Fin 3) ℚ := Matrix.of fun _ p => if p = (0, 0) then 1 else 0
  let Q : Matrix (Fin 1 × Fin 3) (Fin 1) ℚ := Matrix.of fun q _ => if q = (0, 2) then 1 else 0
  refine rank_eq_of_factor_and_submatrix 1 D1 U V P Q ?_ ?_
  · ext ⟨p1, p2⟩ ⟨q1, q2⟩
    fin_cases p1; fin_cases q1
    simp only [D1, U, V, Matrix.mul_apply, Matrix.of_apply, example_invMat_one_entry]
    fin_cases p2 <;> fin_cases q2 <;> norm_num [markov0]
  · ext i j
    fin_cases i; fin_cases j
    simp only [D1, P, Q, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.of_apply,
      example_invMat_one_entry]
    norm_num [markov0, Fin.sum_univ_three]

/-- `rank(Q_i^{[2]}) = 2` (Section 4, Step 1). -/
theorem example_rank_invertibilityMatrix_two :
    (Matrix.invertibilityMatrix exampleA exampleB exampleC 2).rank = 2 := by
  let D2 := Matrix.invertibilityMatrix exampleA exampleB exampleC 2
  let cols : Fin 2 → Fin 2 × Fin 3 := ![(1, 2), (0, 2)]
  let rows : Fin 2 → Fin 2 × Fin 3 := ![(0, 0), (1, 0)]
  let U : Matrix (Fin 2 × Fin 3) (Fin 2) ℚ := Matrix.of fun p j => D2 p (cols j)
  let V : Matrix (Fin 2) (Fin 2 × Fin 3) ℚ := Matrix.of fun i q => D2 (rows i) q
  let P : Matrix (Fin 2) (Fin 2 × Fin 3) ℚ := Matrix.of fun i p => if p = rows i then 1 else 0
  let Q : Matrix (Fin 2 × Fin 3) (Fin 2) ℚ := Matrix.of fun q j => if q = cols j then 1 else 0
  refine rank_eq_of_factor_and_submatrix 2 D2 U V P Q ?_ ?_
  · ext ⟨p1, p2⟩ ⟨q1, q2⟩
    simp only [D2, U, V, cols, rows, Matrix.mul_apply, Matrix.of_apply, example_invMat_two_entry]
    fin_cases p1 <;> fin_cases p2 <;> fin_cases q1 <;> fin_cases q2 <;>
      norm_num [markov0, markov1, Fin.sum_univ_two]
  · ext i j
    simp only [D2, P, Q, cols, rows, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.of_apply,
      example_invMat_two_entry]
    fin_cases i <;> fin_cases j <;>
      norm_num [markov0, markov1, Fin.sum_univ_two, Fin.sum_univ_three]

/-- `rank(Q_i^{[3]}) = 4` (Section 4, Step 1). -/
theorem example_rank_invertibilityMatrix_three :
    (Matrix.invertibilityMatrix exampleA exampleB exampleC 3).rank = 4 := by
  let D3 := Matrix.invertibilityMatrix exampleA exampleB exampleC 3
  let cols : Fin 4 → Fin 3 × Fin 3 := ![(1, 2), (0, 2), (2, 1), (2, 2)]
  let rows : Fin 4 → Fin 3 × Fin 3 := ![(1, 0), (2, 0), (2, 1), (2, 2)]
  let Minv : Matrix (Fin 4) (Fin 4) ℚ :=
    !![1, 0, 0, 0;
       0, 1, 0, 0;
       -1, 0, 1, 0;
       0, 0, 0, 1]
  let U : Matrix (Fin 3 × Fin 3) (Fin 4) ℚ := Matrix.of fun p j => D3 p (cols j)
  let V : Matrix (Fin 4) (Fin 3 × Fin 3) ℚ := Minv * Matrix.of fun i q => D3 (rows i) q
  let P : Matrix (Fin 3 × Fin 3) (Fin 4) ℚ := Matrix.of fun q j => if q = cols j then (1 : ℚ) else 0
  · refine rank_eq_of_factor_and_submatrix 4 D3 U V
      (Minv * Matrix.of fun i p => if p = rows i then (1 : ℚ) else 0) P ?_ ?_
    · ext ⟨p1, p2⟩ ⟨q1, q2⟩
      simp only [D3, U, V, cols, rows, Minv, Matrix.mul_apply, Matrix.of_apply,
        example_invMat_three_entry]
      fin_cases p1 <;> fin_cases p2 <;> fin_cases q1 <;> fin_cases q2 <;>
        norm_num [markov0, markov1, markov2, Fin.sum_univ_four]
    · have hDQ :
          ∀ (p : Fin 3 × Fin 3) (j : Fin 4),
            (D3 * P) p j = D3 p (cols j) := by
        intro p j
        rw [Matrix.mul_apply, Finset.sum_eq_single (cols j)]
        · simp [P]
        · intro q _ hq; simp [P, hq]
        · intro hm; exact False.elim (hm (Finset.mem_univ _))
      have hEDQ :
          ∀ (i j : Fin 4),
            ((Matrix.of fun i p => if p = rows i then (1 : ℚ) else 0) * (D3 * P)) i j =
              D3 (rows i) (cols j) := by
        intro i j
        rw [Matrix.mul_apply, Finset.sum_eq_single (rows i)]
        · simp [hDQ]
        · intro p _ hp; simp [hp]
        · intro hm; exact False.elim (hm (Finset.mem_univ _))
      rw [Matrix.mul_assoc, Matrix.mul_assoc]
      ext i j
      rw [Matrix.mul_apply]
      simp_rw [hEDQ]
      simp only [D3, cols, rows, Minv, example_invMat_three_entry]
      fin_cases i <;> fin_cases j <;>
        norm_num [markov0, markov1, markov2, Fin.sum_univ_four]

private lemma selectorMul_apply {α β : Type*} {r : ℕ} (sel : α → Option (Fin r))
    (V : Matrix (Fin r) β ℚ) (p : α) (q : β) :
    (Matrix.of (fun p' (j : Fin r) => if sel p' = some j then (1 : ℚ) else 0) * V) p q =
      match sel p with
      | none => 0
      | some j => V j q := by
  rw [Matrix.mul_apply]
  cases h : sel p with
  | none =>
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [h]
  | some j =>
    rw [Finset.sum_eq_single j]
    · simp [h]
    · intro k _ hk; simp [h, Ne.symm hk]
    · intro hm; exact False.elim (hm (Finset.mem_univ j))

private def exampleD4Rows : Fin 6 → Fin 4 × Fin 3 :=
  ![(3, 0), (2, 0), (1, 0), (3, 1), (2, 1), (0, 0)]

private def exampleD4Cols : Fin 6 → Fin 4 × Fin 3 :=
  ![(0, 2), (1, 2), (2, 2), (2, 1), (3, 1), (3, 2)]

private def exampleD4Minv : Matrix (Fin 6) (Fin 6) ℚ :=
  !![1, 0, 0, 0, 0, -1;
     0, 1, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0;
     0, -1, 0, 1, 0, -2;
     0, 0, -1, 0, 1, 0;
     0, 0, 0, 0, 0, 1]

private def exampleD4Sel : Fin 4 × Fin 3 → Option (Fin 6)
  | (3, 0) => some 0
  | (2, 0) => some 1
  | (1, 0) => some 2
  | (3, 1) => some 3
  | (2, 1) => some 4
  | (3, 2) => some 4
  | (0, 0) => some 5
  | (1, 1) => some 5
  | (2, 2) => some 5
  | _ => none

private lemma example_D4_submatrix :
    let D4 := Matrix.invertibilityMatrix exampleA exampleB exampleC 4
    let P : Matrix (Fin 6) (Fin 4 × Fin 3) ℚ :=
      exampleD4Minv * Matrix.of fun i p => if p = exampleD4Rows i then (1 : ℚ) else 0
    let Q : Matrix (Fin 4 × Fin 3) (Fin 6) ℚ :=
      Matrix.of fun q j => if q = exampleD4Cols j then (1 : ℚ) else 0
    P * D4 * Q = 1 := by
  intro D4 P Q
  have hDQ : ∀ (p : Fin 4 × Fin 3) (j : Fin 6), (D4 * Q) p j = D4 p (exampleD4Cols j) := by
    intro p j
    rw [Matrix.mul_apply, Finset.sum_eq_single (exampleD4Cols j)]
    · simp [Q]
    · intro q _ hq; simp [Q, hq]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  have hEDQ :
      ∀ (i j : Fin 6),
        ((Matrix.of fun i p => if p = exampleD4Rows i then (1 : ℚ) else 0) * (D4 * Q)) i j =
          D4 (exampleD4Rows i) (exampleD4Cols j) := by
    intro i j
    rw [Matrix.mul_apply, Finset.sum_eq_single (exampleD4Rows i)]
    · simp [hDQ]
    · intro p _ hp; simp [hp]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  rw [Matrix.mul_assoc, Matrix.mul_assoc]
  ext i j
  rw [Matrix.mul_apply]
  simp_rw [hEDQ]
  simp only [D4, exampleD4Cols, exampleD4Rows, exampleD4Minv, example_invMat_four_entry]
  fin_cases i <;> fin_cases j <;>
    norm_num [markov0, markov1, markov2, markov3, Fin.sum_univ_six]

/-- `rank(Q_i^{[4]}) = 6` (Section 4, Step 1). -/
theorem example_rank_invertibilityMatrix_four :
    (Matrix.invertibilityMatrix exampleA exampleB exampleC 4).rank = 6 := by
  let D4 := Matrix.invertibilityMatrix exampleA exampleB exampleC 4
  let U : Matrix (Fin 4 × Fin 3) (Fin 6) ℚ :=
    Matrix.of fun p j => if exampleD4Sel p = some j then (1 : ℚ) else 0
  let V : Matrix (Fin 6) (Fin 4 × Fin 3) ℚ := Matrix.of fun i q => D4 (exampleD4Rows i) q
  let P : Matrix (Fin 6) (Fin 4 × Fin 3) ℚ :=
    exampleD4Minv * Matrix.of fun i p => if p = exampleD4Rows i then (1 : ℚ) else 0
  let Q : Matrix (Fin 4 × Fin 3) (Fin 6) ℚ :=
    Matrix.of fun q j => if q = exampleD4Cols j then (1 : ℚ) else 0
  refine rank_eq_of_factor_and_submatrix 6 D4 U V P Q ?_ example_D4_submatrix
  ext ⟨p1, p2⟩ ⟨q1, q2⟩
  dsimp only [U]
  rw [selectorMul_apply exampleD4Sel V (p1, p2) (q1, q2)]
  fin_cases p1 <;> fin_cases p2 <;>
    simp only [D4, V, exampleD4Rows, exampleD4Sel, Matrix.of_apply, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
    (fin_cases q1 <;> fin_cases q2 <;>
      simp only [example_invMat_four_entry] <;>
      norm_num [markov0, markov1, markov2, markov3])

private def exampleD5Minv : Matrix (Fin 9) (Fin 9) ℚ :=
  !![1, 0, 0, 0, 1, 0, -1, -1, -2;
     0, 1, 0, 0, 1, 0, -1, 0, -1;
     0, 0, 1, 0, 1, 0, -1, 0, 0;
     0, -1, 0, 1, -1, -2, 1, 0, 0;
     0, 0, -1, 0, 0, 0, 1, 0, -2;
     0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, -1, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 1, 0, -1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1]

private def exampleD5Cols : Fin 9 → Fin 5 × Fin 3 :=
  ![(0, 2), (1, 2), (2, 2), (2, 1), (3, 1), (3, 2), (4, 0), (4, 1), (4, 2)]

private def exampleD5Rows : Fin 9 → Fin 5 × Fin 3 :=
  ![(4, 0), (3, 0), (2, 0), (4, 1), (3, 1), (2, 1), (4, 2), (1, 0), (0, 0)]

private def exampleD5Sel : Fin 5 × Fin 3 → Option (Fin 9)
  | (4, 0) => some 0
  | (3, 0) => some 1
  | (2, 0) => some 2
  | (4, 1) => some 3
  | (3, 1) => some 4
  | (2, 1) => some 5
  | (3, 2) => some 5
  | (4, 2) => some 6
  | (1, 0) => some 7
  | (0, 0) => some 8
  | (1, 1) => some 8
  | (2, 2) => some 8
  | _ => none

private lemma example_D5_submatrix :
    let D5 := Matrix.invertibilityMatrix exampleA exampleB exampleC 5
    let P : Matrix (Fin 9) (Fin 5 × Fin 3) ℚ :=
      exampleD5Minv * Matrix.of fun i p => if p = exampleD5Rows i then (1 : ℚ) else 0
    let Q : Matrix (Fin 5 × Fin 3) (Fin 9) ℚ :=
      Matrix.of fun q j => if q = exampleD5Cols j then (1 : ℚ) else 0
    P * D5 * Q = 1 := by
  intro D5 P Q
  have hDQ : ∀ (p : Fin 5 × Fin 3) (j : Fin 9), (D5 * Q) p j = D5 p (exampleD5Cols j) := by
    intro p j
    rw [Matrix.mul_apply, Finset.sum_eq_single (exampleD5Cols j)]
    · simp [Q]
    · intro q _ hq; simp [Q, hq]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  have hEDQ :
      ∀ (i j : Fin 9),
        ((Matrix.of fun i p => if p = exampleD5Rows i then (1 : ℚ) else 0) * (D5 * Q)) i j =
          D5 (exampleD5Rows i) (exampleD5Cols j) := by
    intro i j
    rw [Matrix.mul_apply, Finset.sum_eq_single (exampleD5Rows i)]
    · simp [hDQ]
    · intro p _ hp; simp [hp]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  rw [Matrix.mul_assoc, Matrix.mul_assoc]
  ext i j
  rw [Matrix.mul_apply]
  simp_rw [hEDQ]
  simp only [D5, exampleD5Cols, exampleD5Rows, exampleD5Minv, example_invMat_five_entry]
  fin_cases i <;> fin_cases j <;>
    norm_num [markov0, markov1, markov2, markov3, markov4, sum_fin_nine]

/-- `rank(Q_i^{[5]}) = 9` (Section 4, Step 1). -/
theorem example_rank_invertibilityMatrix_five :
    (Matrix.invertibilityMatrix exampleA exampleB exampleC 5).rank = 9 := by
  let D5 := Matrix.invertibilityMatrix exampleA exampleB exampleC 5
  let U : Matrix (Fin 5 × Fin 3) (Fin 9) ℚ :=
    Matrix.of fun p j => if exampleD5Sel p = some j then (1 : ℚ) else 0
  let V : Matrix (Fin 9) (Fin 5 × Fin 3) ℚ := Matrix.of fun i q => D5 (exampleD5Rows i) q
  let P : Matrix (Fin 9) (Fin 5 × Fin 3) ℚ :=
    exampleD5Minv * Matrix.of fun i p => if p = exampleD5Rows i then (1 : ℚ) else 0
  let Q : Matrix (Fin 5 × Fin 3) (Fin 9) ℚ :=
    Matrix.of fun q j => if q = exampleD5Cols j then (1 : ℚ) else 0
  refine rank_eq_of_factor_and_submatrix 9 D5 U V P Q ?_ example_D5_submatrix
  ext ⟨p1, p2⟩ ⟨q1, q2⟩
  dsimp only [U]
  rw [selectorMul_apply exampleD5Sel V (p1, p2) (q1, q2)]
  fin_cases p1 <;> fin_cases p2 <;>
    simp only [D5, V, exampleD5Rows, exampleD5Sel, Matrix.of_apply, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
    (fin_cases q1 <;> fin_cases q2 <;>
      simp only [example_invMat_five_entry] <;>
      norm_num [markov0, markov1, markov2, markov3, markov4])

/-- Invertibility index `d'_1 = 1`. -/
theorem example_invertibilityIndex_one :
    Matrix.invertibilityIndex exampleA exampleB exampleC 1 = 1 := by
  simp [example_rank_invertibilityMatrix_one]

/-- Invertibility index `d'_2 = 1`. -/
theorem example_invertibilityIndex_two :
    Matrix.invertibilityIndex exampleA exampleB exampleC 2 = 1 := by
  simp [example_rank_invertibilityMatrix_two, example_rank_invertibilityMatrix_one]

/-- Invertibility index `d'_3 = 2`. -/
theorem example_invertibilityIndex_three :
    Matrix.invertibilityIndex exampleA exampleB exampleC 3 = 2 := by
  simp [example_rank_invertibilityMatrix_three, example_rank_invertibilityMatrix_two]

/-- Invertibility index `d'_4 = 2`. -/
theorem example_invertibilityIndex_four :
    Matrix.invertibilityIndex exampleA exampleB exampleC 4 = 2 := by
  simp [example_rank_invertibilityMatrix_four, example_rank_invertibilityMatrix_three]

/-- Invertibility index `d'_5 = 3 = m`. -/
theorem example_invertibilityIndex_five :
    Matrix.invertibilityIndex exampleA exampleB exampleC 5 = 3 := by
  simp [example_rank_invertibilityMatrix_five, example_rank_invertibilityMatrix_four]

/-- `n_i^* = 5` is the minimal positive integer `k` with `d'_k = 3`. -/
theorem example_min_invertibilityIndex_eq_three :
    Matrix.invertibilityIndex exampleA exampleB exampleC 5 = 3 ∧
      ∀ k < 5, Matrix.invertibilityIndex exampleA exampleB exampleC k ≠ 3 := by
  refine ⟨example_invertibilityIndex_five, fun k hk => ?_⟩
  interval_cases k
  · simp
  · rw [example_invertibilityIndex_one]; decide
  · rw [example_invertibilityIndex_two]; decide
  · rw [example_invertibilityIndex_three]; decide
  · rw [example_invertibilityIndex_four]; decide

private def exampleResolventAtTwo : Matrix (Fin 9) (Fin 9) ℚ :=
  !![7 / 9, 5 / 9, 5 / 9, 0, 1 / 9, 2 / 9, 1 / 9, 4 / 9, 1 / 3;
     5 / 9, 10 / 9, 10 / 9, 0, 2 / 9, 4 / 9, 2 / 9, 8 / 9, 2 / 3;
     10 / 9, 11 / 9, 20 / 9, 0, 4 / 9, 8 / 9, 4 / 9, 16 / 9, 4 / 3;
     7 / 36, 7 / 18, 7 / 18, 1 / 2, 19 / 36, 5 / 9, 5 / 18, 11 / 18, 7 / 12;
     7 / 18, 7 / 9, 7 / 9, 0, 19 / 18, 10 / 9, 5 / 9, 11 / 9, 7 / 6;
     7 / 9, 14 / 9, 14 / 9, 0, 10 / 9, 20 / 9, 10 / 9, 22 / 9, 7 / 3;
     1 / 6, 1 / 3, 1 / 3, 0, 1 / 6, 1 / 3, 2 / 3, 2 / 3, 1 / 2;
     1 / 3, 2 / 3, 2 / 3, 0, 1 / 3, 2 / 3, 1 / 3, 4 / 3, 1;
     2 / 3, 4 / 3, 4 / 3, 0, 2 / 3, 4 / 3, 2 / 3, 5 / 3, 2]

private def exampleTransferAtTwoInv : Matrix (Fin 3) (Fin 3) ℚ :=
  !![-1, -8, 14;
     -4, -2, 9;
     2, 4, -8]

private lemma example_resolventAtTwo_mul :
    ((2 : ℚ) • (1 : Matrix (Fin 9) (Fin 9) ℚ) - exampleA) * exampleResolventAtTwo = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [exampleA, exampleResolventAtTwo, Matrix.mul_apply, Matrix.one_apply,
      sum_fin_nine]

/-- The system `(A, B, C)` is invertible, witnessed at `s = 2` where
`det(2 I - A) = 36` and `det(G(2)) = -1 / 36`. -/
theorem example_isInvertibleMimoSystem :
    Matrix.IsInvertibleMimoSystem exampleA exampleB exampleC := by
  rw [Matrix.isInvertibleMimoSystem_iff]
  refine ⟨(2 : ℚ), ?_, ?_⟩
  · exact IsUnit.of_mul_eq_one exampleResolventAtTwo.det
      (by rw [← Matrix.det_mul, example_resolventAtTwo_mul, Matrix.det_one])
  · have hinv : ((2 : ℚ) • (1 : Matrix (Fin 9) (Fin 9) ℚ) - exampleA)⁻¹ =
        exampleResolventAtTwo :=
      Matrix.inv_eq_right_inv example_resolventAtTwo_mul
    have hG : Matrix.mimoTransferFunction exampleA exampleB exampleC (2 : ℚ) *
        exampleTransferAtTwoInv = 1 := by
      rw [Matrix.mimoTransferFunction_def, hinv]
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [exampleC, exampleResolventAtTwo, exampleB, exampleTransferAtTwoInv,
          Matrix.mul_apply, sum_fin_nine, Fin.sum_univ_three]
    exact IsUnit.of_mul_eq_one exampleTransferAtTwoInv.det
      (by rw [← Matrix.det_mul, hG, Matrix.det_one])

/-! ### 4. Steps 2–4: Partition `ψ`, Target Matrix `F`, and Multiplier `R` -/

/-- Partition dimensions `ψ = ![1, 0, 1, 0, 1]` with `∑ ψ = 3` (Section 4, Step 3). -/
def examplePsi : Fin 5 → ℕ :=
  ![1, 0, 1, 0, 1]

/-- Sum of partition dimensions equals `m = 3`. -/
theorem examplePsi_sum : ∑ r : Fin 5, examplePsi r = 3 := by
  simp [examplePsi, Fin.sum_univ_five]

/-- Backward differences `∇ d'_k` match `examplePsi`. -/
theorem example_backwardDiff_invertibilityIndex (r : Fin 5) :
    backwardDiff (Matrix.invertibilityIndex exampleA exampleB exampleC) (r.1 + 1) =
      examplePsi r := by
  fin_cases r
  · simp [examplePsi, example_rank_invertibilityMatrix_one]
  · dsimp only
    rw [backwardDiff_succ, example_invertibilityIndex_two, example_invertibilityIndex_one]
    decide
  · dsimp only
    rw [backwardDiff_succ, example_invertibilityIndex_three, example_invertibilityIndex_two]
    decide
  · dsimp only
    rw [backwardDiff_succ, example_invertibilityIndex_four, example_invertibilityIndex_three]
    decide
  · dsimp only
    rw [backwardDiff_succ, example_invertibilityIndex_five, example_invertibilityIndex_four]
    decide

/-- Block `R_5` of the left multiplier `R` (line 1349). -/
def exampleR5 : Matrix (Fin 3) (Fin 3) ℚ :=
  !![-2 / 3, 0, 0;
     0, 0, 0;
     0, 0, 0]

/-- Block `R_4` of the left multiplier `R` (line 1349). -/
def exampleR4 : Matrix (Fin 3) (Fin 3) ℚ :=
  !![-1, -2 / 3, 0;
     0, 0, 0;
     0, 0, 0]

/-- Block `R_3` of the left multiplier `R` (line 1349). -/
def exampleR3 : Matrix (Fin 3) (Fin 3) ℚ :=
  !![0, 0, -2 / 3;
     0, -1, 0;
     0, 0, 0]

/-- Block `R_2` of the left multiplier `R` (line 1349). -/
def exampleR2 : Matrix (Fin 3) (Fin 3) ℚ :=
  !![0, 1, 0;
     -1, -1, -1;
     0, -1, 0]

/-- Block `R_1` of the left multiplier `R` (line 1349). -/
def exampleR1 : Matrix (Fin 3) (Fin 3) ℚ :=
  !![1, 0, -1;
     0, 1, 1;
     0, 0, 1]

/-- Explicit inverse `R_1⁻¹`. -/
def exampleR1Inv : Matrix (Fin 3) (Fin 3) ℚ :=
  !![1, 0, 1;
     0, 1, -1;
     0, 0, 1]

/-- Indexed block sequence `j ↦ R_j` for `j = 1, ..., 5`. -/
def exampleRBlocks : ℕ → Matrix (Fin 3) (Fin 3) ℚ
  | 1 => exampleR1
  | 2 => exampleR2
  | 3 => exampleR3
  | 4 => exampleR4
  | 5 => exampleR5
  | _ => 0

/-- Definitional unfolding of `exampleR4`. -/
theorem exampleR4_def : exampleR4 =
    !![-1, -2 / 3, 0;
       0, 0, 0;
       0, 0, 0] := rfl

/-- Definitional unfolding of `exampleR3`. -/
theorem exampleR3_def : exampleR3 =
    !![0, 0, -2 / 3;
       0, -1, 0;
       0, 0, 0] := rfl

/-- Definitional unfolding of `exampleR2`. -/
theorem exampleR2_def : exampleR2 =
    !![0, 1, 0;
       -1, -1, -1;
       0, -1, 0] := rfl

/-- Definitional unfolding of `exampleR1`. -/
theorem exampleR1_def : exampleR1 =
    !![1, 0, -1;
       0, 1, 1;
       0, 0, 1] := rfl

/-- Definitional unfolding of `exampleR1Inv`. -/
theorem exampleR1Inv_def : exampleR1Inv =
    !![1, 0, 1;
       0, 1, -1;
       0, 0, 1] := rfl

@[simp] theorem exampleRBlocks_one : exampleRBlocks 1 = exampleR1 := rfl
@[simp] theorem exampleRBlocks_two : exampleRBlocks 2 = exampleR2 := rfl
@[simp] theorem exampleRBlocks_three : exampleRBlocks 3 = exampleR3 := rfl
@[simp] theorem exampleRBlocks_four : exampleRBlocks 4 = exampleR4 := rfl
@[simp] theorem exampleRBlocks_five : exampleRBlocks 5 = exampleR5 := rfl

/-- Full left multiplier `R = [R_5 | R_4 | R_3 | R_2 | R_1] ∈ ℚ^{3 × 15}` (lines 1348–1352). -/
def exampleR : Matrix (Fin 3) (Fin 5 × Fin 3) ℚ :=
  rFull exampleRBlocks 5

/-- Target matrix `F ∈ ℚ^{3 × 15}` formed by rows `1, 3, 7` of `rref(Q_i^{[5]})`
(lines 1333–1336). -/
def exampleF : Matrix (Fin 3) (Fin 5 × Fin 3) ℚ :=
  Matrix.of fun r p =>
    match p.1 with
    | 0 => (!![0, 0, 1; 0, 0, 0; 0, 0, 0] : Matrix (Fin 3) (Fin 3) ℚ) r p.2
    | 1 => 0
    | 2 => (!![1, 0, 0; 0, 1, 0; 0, 0, 0] : Matrix (Fin 3) (Fin 3) ℚ) r p.2
    | 3 => (!![1, 0, 0; -1, 0, 0; 0, 0, 0] : Matrix (Fin 3) (Fin 3) ℚ) r p.2
    | 4 => (!![0, 0, 0; 0, 0, 0; 1, 0, 0] : Matrix (Fin 3) (Fin 3) ℚ) r p.2

/-- Non-empty diagonal block `F_1 = [0, 0, 1]` (line 1338). -/
def exampleF1 : Matrix (Fin 1) (Fin 3) ℚ :=
  !![0, 0, 1]

/-- Non-empty diagonal block `F_3 = [0, 1, 0]` (line 1339). -/
def exampleF3 : Matrix (Fin 1) (Fin 3) ℚ :=
  !![0, 1, 0]

/-- Non-empty diagonal block `F_5 = [1, 0, 0]` (line 1340). -/
def exampleF5 : Matrix (Fin 1) (Fin 3) ℚ :=
  !![1, 0, 0]

/-- Verification of `R Q_i^{[5]} = F` (Section 4, Step 4). -/
theorem exampleR_mul_invertibilityMatrix_five :
    exampleR * Matrix.invertibilityMatrix exampleA exampleB exampleC 5 = exampleF := by
  ext r ⟨q1, q2⟩
  simp only [exampleR, rFull_apply, exampleRBlocks, Matrix.mul_apply, Fintype.sum_prod_type,
    example_invMat_five_entry, exampleF, Matrix.of_apply]
  fin_cases r <;> fin_cases q1 <;> fin_cases q2 <;>
    norm_num [exampleR1, exampleR2, exampleR3, exampleR4, exampleR5,
      markov0, markov1, markov2, markov3, markov4, Fin.sum_univ_five, Fin.sum_univ_three]

/-- Verification that the diagonal blocks of `exampleF` equal `F_1`, `F_3`, and `F_5`. -/
theorem exampleF_diag_blocks :
    (∀ c : Fin 3, exampleF 0 (0, c) = exampleF1 0 c) ∧
      (∀ c : Fin 3, exampleF 1 (2, c) = exampleF3 0 c) ∧
      (∀ c : Fin 3, exampleF 2 (4, c) = exampleF5 0 c) := by
  refine ⟨fun c => ?_, fun c => ?_, fun c => ?_⟩ <;>
    fin_cases c <;> simp [exampleF, exampleF1, exampleF3, exampleF5]

/-- `det(R_1) = 1`. -/
theorem exampleR1_det : exampleR1.det = 1 := by
  rw [Matrix.det_fin_three]
  norm_num [exampleR1]

/-- `R_1` is nonsingular (`IsUnit R_1.det`, line 1357). -/
theorem isUnit_exampleR1_det : IsUnit exampleR1.det := by
  rw [exampleR1_det]
  exact isUnit_one

/-- Verification that `exampleR1⁻¹ = exampleR1Inv`. -/
theorem exampleR1_inv : exampleR1⁻¹ = exampleR1Inv := by
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [exampleR1, exampleR1Inv, Matrix.mul_apply, Fin.sum_univ_three]

/-! ### 5. Step 5: Output Transformation Formula `T_y = P U R_1` -/

/-- Block upper-triangular matrix `U` in Step 5 (lines 1365–1366). -/
def exampleU (u₁ u₃ u₅ v₁ v₂ v₃ : ℚ) : Matrix (Fin 3) (Fin 3) ℚ :=
  !![u₁, v₁, v₂;
     0, u₃, v₃;
     0, 0, u₅]

/-- Product `U R_1` in Step 5 (lines 1367–1371). -/
theorem exampleU_mul_exampleR1 (u₁ u₃ u₅ v₁ v₂ v₃ : ℚ) :
    exampleU u₁ u₃ u₅ v₁ v₂ v₃ * exampleR1 =
      !![u₁, v₁, -u₁ + v₁ + v₂;
         0, u₃, u₃ + v₃;
         0, 0, u₅] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [exampleU, exampleR1, Matrix.mul_apply, Fin.sum_univ_three]

/-- Explicit formula `T_y = P U R_1` for admissible output transformations (lines 1364–1372). -/
theorem example_outputTransform_formula (P : Matrix (Fin 3) (Fin 3) ℚ)
    (u₁ u₃ u₅ v₁ v₂ v₃ : ℚ) :
    P * exampleU u₁ u₃ u₅ v₁ v₂ v₃ * exampleR1 =
      P * !![u₁, v₁, -u₁ + v₁ + v₂;
             0, u₃, u₃ + v₃;
             0, 0, u₅] := by
  rw [Matrix.mul_assoc, exampleU_mul_exampleR1]

/-- For any nonsingular permutation matrix `P` and nonzero `u₁, u₃, u₅`, `T_y = P U R_1` is
nonsingular. -/
theorem isUnit_det_example_outputTransform {P : Matrix (Fin 3) (Fin 3) ℚ} (hP : IsUnit P.det)
    {u₁ u₃ u₅ : ℚ} (hu₁ : u₁ ≠ 0) (hu₃ : u₃ ≠ 0) (hu₅ : u₅ ≠ 0) (v₁ v₂ v₃ : ℚ) :
    IsUnit (P * exampleU u₁ u₃ u₅ v₁ v₂ v₃ * exampleR1).det := by
  rw [Matrix.det_mul, Matrix.det_mul, exampleR1_det, mul_one]
  have hUdet : (exampleU u₁ u₃ u₅ v₁ v₂ v₃).det = u₁ * u₃ * u₅ := by
    rw [Matrix.det_fin_three]
    simp [exampleU]
  rw [hUdet]
  exact hP.mul (Ne.isUnit (mul_ne_zero (mul_ne_zero hu₁ hu₃) hu₅))

end

end Papers.arxiv_2609_20018
