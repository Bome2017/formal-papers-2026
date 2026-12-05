module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Draisma, Linda Hoyer, Irem Portakal,
   "On the dimensions of correlated equilibrium polytopes of generic games", arXiv:2608.04924,
   https://arxiv.org/abs/2608.04924. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_04924.Basic
public import Papers.arxiv_2608_04924.Genericity
public import Papers.arxiv_2608_04924.SliceRank
public import Papers.arxiv_2608_04924.SubgameAdd
public import Papers.arxiv_2608_04924.TwoByTwoClassification
public import Papers.arxiv_2608_04924.ThreeByThreeExamples
public import PaperLib.Optimization.GameTheory.NashEquilibrium

import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Verified Counterexamples for Source Discrepancies

Formalizes machine-checked counterexamples for every compiled mathematical erratum recorded in
`README.md#formalization-notes` for Jan Draisma, Linda Hoyer, and Irem Portakal,
*"On the dimensions of correlated equilibrium polytopes of generic games"* (`arXiv:2608.04924`,
CC BY 4.0).

## Main declarations

- `Papers.arxiv_2608_04924.ex314FlipMinorI`,
  `Papers.arxiv_2608_04924.minor_ex314_flip_ex33`,
  `Papers.arxiv_2608_04924.minor_ex314_flip_perturbed`,
  `Papers.arxiv_2608_04924.not_sameSignPattern_ex33Game_ex314PerturbedGame`:
  witnesses that the perturbed game `ex314PerturbedGame` (`ε = 1/100`) in `Example 3.14` does
  not preserve `SameSignPattern` from `ex33Game` (`9 × 9` minor flips from `320` to
  `-7312437/62500`).
- `Papers.arxiv_2608_04924.remarkR_two_counterexample`:
  witnesses that `RemarkR`(2) requires `p ∈ correlatedPolytope X` (point mass on Matching Pennies
  has `sliceRank = 2` without being a Nash equilibrium).
- `Papers.arxiv_2608_04924.remarkR_four_counterexample`:
  witnesses that in `RemarkR`(4) a sub-block whose slices are all nonzero can still vanish
  identically (`ex33BalancedPoint` vanishes on `{0, 1} × {0}`).
- `Papers.arxiv_2608_04924.example25_sameSignPattern_isConnected`:
  witnesses that for every `2 × 2` game `X`, `{Y | SameSignPattern X Y}` is connected (in fact
  convex and path-connected).

## Source correspondence

In `arXiv_version.tex`:
- Section 2 (`Example 2.5`: Generic `2 × 2` games, line 225):
  `example25_sameSignPattern_isConnected`.
- Section 3 (`\label{RemarkR}` item 2, lines 466–468): `remarkR_two_counterexample`.
- Section 3 (`\label{RemarkR}` item 4, lines 483–490): `remarkR_four_counterexample`.
- Section 3 (`Example 3.14`, line 859): `ex314FlipMinorI`, `minor_ex314_flip_ex33`,
  `minor_ex314_flip_perturbed`, `not_sameSignPattern_ex33Game_ex314PerturbedGame`.

## Formalization Notes

- Every result in this module directly witnesses one of the four compiled errata documented in
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2608_04924

open scoped BigOperators Matrix

section ErrataCounterexamples

private def col₃ : Fin 9 → (Fin 2 → Fin 3)
  | 0 => ![0, 0]
  | 1 => ![0, 1]
  | 2 => ![0, 2]
  | 3 => ![1, 0]
  | 4 => ![1, 1]
  | 5 => ![1, 2]
  | 6 => ![2, 0]
  | 7 => ![2, 1]
  | 8 => ![2, 2]

private def colEquiv₃ : (Fin 2 → Fin 3) ≃ Fin 9 where
  toFun a := ⟨3 * (a 0).1 + (a 1).1, by omega⟩
  invFun := col₃
  left_inv a := by
    have ha : a = ![a 0, a 1] := by ext j; fin_cases j <;> rfl
    rw [ha]; generalize a 0 = x₀; generalize a 1 = x₁
    fin_cases x₀ <;> fin_cases x₁ <;> rfl
  right_inv c := by fin_cases c <;> rfl

private lemma colEquiv₃_symm (c : Fin 9) : colEquiv₃.symm c = col₃ c := rfl

private lemma colEquiv₃_col₃ (c : Fin 9) : colEquiv₃ (col₃ c) = c :=
  colEquiv₃.apply_symm_apply c

private lemma col₃_inj : Function.Injective col₃ := colEquiv₃.symm.injective

private def ex314FlipRow : Fin 9 → ConstraintRow (fun _ : Fin 2 ↦ Fin 3)
  | 0 => Sum.inl ⟨0, ⟨(0, 1), by decide⟩⟩
  | 1 => Sum.inl ⟨0, ⟨(1, 0), by decide⟩⟩
  | 2 => Sum.inl ⟨0, ⟨(1, 2), by decide⟩⟩
  | 3 => Sum.inl ⟨0, ⟨(2, 0), by decide⟩⟩
  | 4 => Sum.inl ⟨1, ⟨(0, 2), by decide⟩⟩
  | 5 => Sum.inl ⟨1, ⟨(1, 0), by decide⟩⟩
  | 6 => Sum.inl ⟨1, ⟨(2, 1), by decide⟩⟩
  | 7 => Sum.inr (col₃ 0)
  | 8 => Sum.inr (col₃ 7)

/-- Row selection `I` indexing the `9 × 9` minor whose sign flips between `ex33Game` and
`ex314PerturbedGame`: `[H1(0,1), H1(1,0), H1(1,2), H1(2,0), H2(0,2), H2(1,0), H2(2,1), e(0,0),
e(2,1)]`. -/
def ex314FlipMinorI : (Fin 2 → Fin 3) → ConstraintRow (fun _ : Fin 2 ↦ Fin 3) :=
  fun a ↦ ex314FlipRow (colEquiv₃ a)

private def σ_col : Equiv.Perm (Fin 9) :=
  Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4 *
    Equiv.swap 4 5 * Equiv.swap 5 6 * Equiv.swap 6 8 * Equiv.swap 8 7

private lemma sign_σ_col : Equiv.Perm.sign σ_col = 1 := by
  simp only [σ_col, Equiv.Perm.sign_mul,
    Equiv.Perm.sign_swap (by decide : (0 : Fin 9) ≠ 1),
    Equiv.Perm.sign_swap (by decide : (1 : Fin 9) ≠ 2),
    Equiv.Perm.sign_swap (by decide : (2 : Fin 9) ≠ 3),
    Equiv.Perm.sign_swap (by decide : (3 : Fin 9) ≠ 4),
    Equiv.Perm.sign_swap (by decide : (4 : Fin 9) ≠ 5),
    Equiv.Perm.sign_swap (by decide : (5 : Fin 9) ≠ 6),
    Equiv.Perm.sign_swap (by decide : (6 : Fin 9) ≠ 8),
    Equiv.Perm.sign_swap (by decide : (8 : Fin 9) ≠ 7)]
  decide

private lemma σ_col_val : (fun j : Fin 9 ↦ σ_col j) = ![1, 2, 3, 4, 5, 6, 8, 0, 7] := by
  ext j; fin_cases j <;> rfl

private def perm₇ : Equiv.Perm (Fin 7) :=
  Equiv.swap 1 5 * Equiv.swap 5 3 * Equiv.swap 3 4

private lemma sign_perm₇ : Equiv.Perm.sign perm₇ = -1 := by
  simp only [perm₇, Equiv.Perm.sign_mul,
    Equiv.Perm.sign_swap (by decide : (1 : Fin 7) ≠ 5),
    Equiv.Perm.sign_swap (by decide : (5 : Fin 7) ≠ 3),
    Equiv.Perm.sign_swap (by decide : (3 : Fin 7) ≠ 4)]
  decide

private lemma perm₇_val : (fun i : Fin 7 ↦ perm₇ i) = ![0, 5, 2, 4, 1, 3, 6] := by
  ext i; fin_cases i <;> rfl

private lemma det_eq_of_unitLower_mul_upper (L M : Matrix (Fin 7) (Fin 7) ℚ)
    (hL : L.IsLowerTriangular) (hL1 : ∀ i, L i i = 1)
    (hU : (L * (M.submatrix perm₇ id)).IsUpperTriangular) :
    M.det = -(∏ i : Fin 7, (L * (M.submatrix perm₇ id)) i i) := by
  have hLdet : L.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular L hL]
    exact Finset.prod_eq_one fun i _ ↦ hL1 i
  have hUdet := Matrix.det_of_isUpperTriangular hU
  rw [Matrix.det_mul, hLdet, one_mul, Matrix.det_permute, sign_perm₇] at hUdet
  simpa using congrArg Neg.neg hUdet

private lemma det_ex314FlipMinor_eq (Z : Fin 2 → (Fin 2 → Fin 3) → ℝ)
    (M7_Q : Matrix (Fin 7) (Fin 7) ℚ)
    (hmatch : ∀ i j : Fin 7,
      constraintMatrix Z (ex314FlipRow ⟨i.1, by omega⟩) (col₃ (σ_col ⟨j.1, by omega⟩)) =
        (M7_Q i j : ℝ)) :
    ((constraintMatrix Z).submatrix ex314FlipMinorI id).det = (M7_Q.det : ℝ) := by
  rw [← Matrix.det_submatrix_equiv_self colEquiv₃.symm]
  let A : Matrix (Fin 9) (Fin 9) ℝ := (constraintMatrix Z).submatrix ex314FlipRow col₃
  have hA : ((constraintMatrix Z).submatrix ex314FlipMinorI id).submatrix
      colEquiv₃.symm colEquiv₃.symm = A := by
    ext i j; simp [A, ex314FlipMinorI, colEquiv₃_symm, colEquiv₃_col₃]
  rw [hA]
  let B : Matrix (Fin 9) (Fin 9) ℝ := A.submatrix id σ_col
  have hB_det : B.det = A.det := by
    rw [Matrix.det_permute', sign_σ_col]
    simp
  rw [← hB_det]
  let p : Fin 9 → Prop := fun i ↦ i.1 < 7
  have htri : ∀ i : Fin 9, ¬ p i → ∀ j : Fin 9, p j → B i j = 0 := by
    intro i hi j hj
    have hσ_ne : σ_col j ≠ 0 ∧ σ_col j ≠ 7 := by
      have hlt : j.1 < 7 := hj
      fin_cases j <;> simp_all [σ_col_val]
    have hi78 : i = 7 ∨ i = 8 := by
      rcases i with ⟨n, hn⟩
      simp only [p] at hi
      interval_cases n
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hi78 with rfl | rfl
    · simp [B, A, ex314FlipRow, constraintMatrix_apply_inr, col₃_inj.eq_iff, hσ_ne.1.symm]
    · simp [B, A, ex314FlipRow, constraintMatrix_apply_inr, col₃_inj.eq_iff, hσ_ne.2.symm]
  rw [B.twoBlockTriangular_det p htri]
  let e2 : Fin 2 ≃ {i : Fin 9 // ¬ p i} :=
    { toFun := ![⟨7, by decide⟩, ⟨8, by decide⟩]
      invFun := fun i ↦ if i.1.1 = 7 then 0 else 1
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun ⟨i, hi⟩ ↦ by
        apply Subtype.ext
        rcases i with ⟨n, hn⟩
        simp only [p] at hi
        interval_cases n <;> simp_all }
  have hbot : (B.toSquareBlockProp fun i ↦ ¬ p i).det = 1 := by
    rw [← Matrix.det_submatrix_equiv_self e2]
    have heq : (B.toSquareBlockProp fun i ↦ ¬ p i).submatrix e2 e2 = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.toSquareBlockProp_def, Matrix.of_apply, B, A, e2, ex314FlipRow,
          σ_col_val, col₃, constraintMatrix_apply_inr]
    rw [heq, Matrix.det_one]
  let e7 : Fin 7 ≃ {i : Fin 9 // p i} :=
    { toFun := fun i ↦ ⟨⟨i.1, by omega⟩, i.2⟩
      invFun := fun i ↦ ⟨i.1.1, i.2⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  have htop : (B.toSquareBlockProp p).det = (M7_Q.det : ℝ) := by
    rw [← Matrix.det_submatrix_equiv_self e7]
    have heq : (B.toSquareBlockProp p).submatrix e7 e7 = (Rat.castHom ℝ).mapMatrix M7_Q := by
      ext i j
      exact hmatch i j
    rw [heq, ← RingHom.map_det (Rat.castHom ℝ) M7_Q]
    rfl
  rw [hbot, mul_one, htop]

private def MX7_Q : Matrix (Fin 7) (Fin 7) ℚ :=
  Matrix.of
    ![ ![11, -8,   0,   0,  0, 0,  0],
       ![ 0,  0,  -5, -11,  8, 0,  0],
       ![ 0,  0, -13,  -5,  6, 0,  0],
       ![ 0,  0,   0,   0,  0, 8,  2],
       ![ 0,  0,   1,   0,  0, 8,  0],
       ![-2,  0,   0,   6,  0, 0,  0],
       ![ 0,  3,   0,   0, -7, 0, -7] ]

private def LX_inv_Q : Matrix (Fin 7) (Fin 7) ℚ :=
  Matrix.of
    ![ ![     1,       0,       0,        0,        0,        0, 0],
       ![2 / 11,       1,       0,        0,        0,        0, 0],
       ![     0,       0,       1,        0,        0,        0, 0],
       ![     0,       0,  1 / 13,        1,        0,        0, 0],
       ![     0,       0, -11 / 5, -118 / 5,        1,        0, 0],
       ![     0,       0,       0,        0,        0,        1, 0],
       ![ 3 / 8, 33 / 16, -11 / 13, -359 / 104, 157 / 104, 359 / 104, 1] ]

private def MY7_Q : Matrix (Fin 7) (Fin 7) ℚ :=
  Matrix.of
    ![ ![1099 / 100, -801 / 100,          0,           0,          0,       0,        0],
       ![         0,          0,  -103 / 20, -1099 / 100,  801 / 100,       0,        0],
       ![         0,          0,  -263 / 20,  -499 / 100,  601 / 100,       0,        0],
       ![         0,          0,          0,           0,          0,       8,        2],
       ![         0,          0,   99 / 100,           0,          0, 81 / 10,        0],
       ![        -2,          0,          0,           6,          0,       0,        0],
       ![         0,  301 / 100,          0,           0, -699 / 100,       0, -71 / 10] ]

private def LY_inv_Q : Matrix (Fin 7) (Fin 7) ℚ :=
  Matrix.of
    ![ ![         1,               0,             0,               0,                 0,
          0, 0],
       ![200 / 1099,               1,             0,               0,                 0,
          0, 0],
       ![         0,               0,             1,               0,                 0,
          0, 0],
       ![         0,               0,     99 / 1315,               1,                 0,
          0, 0],
       ![         0,               0,  -1099 / 499, -1188200 / 49401,                 1,
          0, 0],
       ![         0,               0,             0,               0,                 0,
          1, 0],
       ![ 301 / 801, 330799 / 160200, -56049 / 65200, -2760337 / 783378,
          26420083 / 17408400, 8281011 / 2321120, 1] ]

/-- The `9 × 9` minor `ex314FlipMinorI` of `ex33Game` equals `320`. -/
theorem minor_ex314_flip_ex33 :
    ((constraintMatrix ex33Game).submatrix ex314FlipMinorI id).det = 320 := by
  have hL : LX_inv_Q.IsLowerTriangular := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | simp [LX_inv_Q]
  have hL1 : ∀ i : Fin 7, LX_inv_Q i i = 1 := fun i ↦ by fin_cases i <;> simp [LX_inv_Q]
  have hU : (LX_inv_Q * (MX7_Q.submatrix perm₇ id)).IsUpperTriangular := fun i j hij ↦ by
    rw [Matrix.mul_apply]
    fin_cases i <;> fin_cases j <;> first
      | exact absurd hij (by decide)
      | simp [Fin.sum_univ_seven, LX_inv_Q, MX7_Q, perm₇_val, Matrix.of_apply]
    all_goals norm_num
  have hdet_Q : MX7_Q.det = 320 := by
    rw [det_eq_of_unitLower_mul_upper LX_inv_Q MX7_Q hL hL1 hU]
    simp_rw [Matrix.mul_apply]
    simp [Fin.prod_univ_seven, Fin.sum_univ_seven, LX_inv_Q, MX7_Q, perm₇_val, Matrix.of_apply]
    norm_num
  rw [det_ex314FlipMinor_eq ex33Game MX7_Q ?_, hdet_Q]
  · norm_num
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp [ex314FlipRow, σ_col_val, col₃, constraintMatrix_apply_inl, ex33Game_zero, ex33Game_one,
        MX7_Q] <;>
      norm_num

/-- The `9 × 9` minor `ex314FlipMinorI` of `ex314PerturbedGame` equals `-7312437 / 62500`. -/
theorem minor_ex314_flip_perturbed :
    ((constraintMatrix ex314PerturbedGame).submatrix ex314FlipMinorI id).det =
      -7312437 / 62500 := by
  have hL : LY_inv_Q.IsLowerTriangular := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | simp [LY_inv_Q]
  have hL1 : ∀ i : Fin 7, LY_inv_Q i i = 1 := fun i ↦ by fin_cases i <;> simp [LY_inv_Q]
  have hU : (LY_inv_Q * (MY7_Q.submatrix perm₇ id)).IsUpperTriangular := fun i j hij ↦ by
    rw [Matrix.mul_apply]
    fin_cases i <;> fin_cases j <;> first
      | exact absurd hij (by decide)
      | simp [Fin.sum_univ_seven, LY_inv_Q, MY7_Q, perm₇_val, Matrix.of_apply]
    all_goals norm_num
  have hdet_Q : MY7_Q.det = -7312437 / 62500 := by
    rw [det_eq_of_unitLower_mul_upper LY_inv_Q MY7_Q hL hL1 hU]
    simp_rw [Matrix.mul_apply]
    simp [Fin.prod_univ_seven, Fin.sum_univ_seven, LY_inv_Q, MY7_Q, perm₇_val, Matrix.of_apply]
    norm_num
  rw [det_ex314FlipMinor_eq ex314PerturbedGame MY7_Q ?_, hdet_Q]
  · norm_num
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp [ex314FlipRow, σ_col_val, col₃, constraintMatrix_apply_inl, ex314PerturbedGame_zero,
        ex314PerturbedGame_one, MY7_Q] <;>
      norm_num

/-- `ex314PerturbedGame` does not have the same oriented-matroid sign pattern as `ex33Game`. -/
theorem not_sameSignPattern_ex33Game_ex314PerturbedGame :
    ¬ SameSignPattern ex33Game ex314PerturbedGame := by
  rw [sameSignPattern_def]
  intro h
  have hI := h ex314FlipMinorI
  rw [minor_ex314_flip_ex33, minor_ex314_flip_perturbed, sign_pos (by norm_num),
    sign_neg (by norm_num)] at hI
  exact absurd hI (by decide)

/-- Counterexample witnessing that `RemarkR`(2) requires `p ∈ correlatedPolytope X`: the point
mass at `![0, 0]` lies in `simplexWeights (Fin 2 → Fin 2)` and satisfies `sliceRank = 2`, yet
does not belong to `correlatedPolytope GameTheory.matchingPenniesPayoff` and is not a Nash
equilibrium. -/
theorem remarkR_two_counterexample :
    let p : (Fin 2 → Fin 2) → ℝ :=
      productTensor fun _ : Fin 2 ↦ (⇑(Convexity.StdSimplex.single (0 : Fin 2)).weights : Fin 2 → ℝ)
    p ∈ simplexWeights (Fin 2 → Fin 2) ∧
      sliceRank p = Fintype.card (Fin 2) ∧
      p ∉ correlatedPolytope GameTheory.matchingPenniesPayoff ∧
      ¬ ∃ σ : Fin 2 → Convexity.StdSimplex ℝ (Fin 2),
        GameTheory.IsMixedNashEquilibrium GameTheory.matchingPenniesPayoff σ ∧
          p = productTensor fun i ↦ (⇑(σ i).weights : Fin 2 → ℝ) := by
  intro p
  have hp_mem : p ∈ simplexWeights (Fin 2 → Fin 2) :=
    productTensor_mem_simplexWeights fun _ ↦
      simplexWeights_def (Fin 2) ▸ ⟨Convexity.StdSimplex.single (0 : Fin 2), rfl⟩
  have hrk : sliceRank p = Fintype.card (Fin 2) :=
    (remarkR_two_rank_one_iff hp_mem).mpr
      ⟨fun _ ↦ ⇑(Convexity.StdSimplex.single (0 : Fin 2)).weights,
       fun _ ↦ simplexWeights_def (Fin 2) ▸ ⟨Convexity.StdSimplex.single (0 : Fin 2), rfl⟩, rfl⟩
  have hnot_nash :
      ¬ GameTheory.IsMixedNashEquilibrium GameTheory.matchingPenniesPayoff
        (fun _ ↦ Convexity.StdSimplex.single (0 : Fin 2)) :=
    GameTheory.not_isMixedNashEquilibrium_single_matchingPennies (fun _ ↦ 0)
  have hp_not_mem : p ∉ correlatedPolytope GameTheory.matchingPenniesPayoff := fun hmem ↦
    hnot_nash (isMixedNashEquilibrium_iff_productTensor_mem_correlatedPolytope.mpr hmem)
  refine ⟨hp_mem, hrk, hp_not_mem, ?_⟩
  rintro ⟨σ, hσ, hpeq⟩
  exact hp_not_mem (hpeq ▸ isMixedNashEquilibrium_iff_productTensor_mem_correlatedPolytope.mp hσ)

/-- Counterexample witnessing that in `RemarkR`(4) a sub-block with every slice nonzero can still
vanish identically: `ex33BalancedPoint` has all slices nonzero, yet vanishes on the block
`sliceFiber ex33BalancedPoint 0 (sliceCond ex33BalancedPoint 0 0) × sliceFiber ex33BalancedPoint 1
(sliceCond ex33BalancedPoint 1 0)`. -/
theorem remarkR_four_counterexample :
    let p := ex33BalancedPoint
    (∀ i (k : Fin 3), tensorSlice p i k ≠ 0) ∧
      subtensor (fun i ↦ sliceFiber p i (sliceCond p i 0)) p = 0 := by
  refine ⟨ex33BalancedPoint_all_slices_ne_zero,
    subtensor_eq_zero_of_exists_zero ex33BalancedPoint_nonneg _
      (fun i k _ ↦ ex33BalancedPoint_all_slices_ne_zero i k)
      ⟨fun i ↦ ⟨0, mem_sliceFiber_self _ i 0⟩, ?_⟩⟩
  rw [subtensor_apply]
  have hz : (fun _ : Fin 2 ↦ (0 : Fin 3)) = ![0, 0] := by ext j; fin_cases j <;> rfl
  rw [hz]
  simp [ex33BalancedPoint_apply]

/-- Witnessing the `Example 2.5` connectedness remark (`arXiv_version.tex:225`): for every `2 × 2`
game `X`, the sign-pattern fiber `{Y | SameSignPattern X Y}` is connected. -/
theorem example25_sameSignPattern_isConnected (X : Fin 2 → (Fin 2 → Fin 2) → ℝ) :
    IsConnected {Y : Fin 2 → (Fin 2 → Fin 2) → ℝ | SameSignPattern X Y} :=
  (isPathConnected_setOf_sameSignPattern_fin_two X).isConnected

end ErrataCounterexamples

end Papers.arxiv_2608_04924

end
