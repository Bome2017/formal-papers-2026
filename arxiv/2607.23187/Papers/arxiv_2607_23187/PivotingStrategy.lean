module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nian Shao, Yuji Nakatsukasa, "Accelerating
   preconditioned Jacobi methods via perturbation-inspired pivoting", arXiv:2607.23187,
   https://arxiv.org/abs/2607.23187. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.BlockPerturbation
public import Papers.arxiv_2607_23187.JacobiMethod

import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Perturbation-Inspired Pivoting Strategy for Jacobi Eigenvalue Methods

Formalization of the perturbation-inspired pivoting strategy `L_{ij}(A)` from Section 1, Section 3,
and Subsection 3.2 of Nian Shao and Yuji Nakatsukasa, *Accelerating preconditioned Jacobi methods
via perturbation-inspired pivoting* (`arXiv:2607.23187`), inside `namespace
Papers.arxiv_2607_23187`.

## Main declarations

- **Perturbation-inspired weight `L_{ij}(A)`**: `Matrix.liLiPivotWeight`,
  `Matrix.liLiPivotWeight_def`, `Matrix.liLiPivotWeight_eq_liLiBound`,
  `Matrix.liLiPivotWeight_nonneg`, `Matrix.liLiPivotWeight_comm`, `Matrix.liLiPivotWeight_diag`,
  `Matrix.liLiPivotWeight_eq_zero_iff`, `Matrix.liLiPivotWeight_of_eq_zero`,
  `Matrix.liLiPivotWeight_eq_sqrt_sub_div`, `Matrix.liLiPivotWeight_le_abs`,
  `Matrix.abs_sq_le_of_liLiPivotWeight_le`, `Matrix.liLiPivotWeight_eq_finTwo_eig_diff`,
  `Matrix.liLiPivotWeight_eq_finTwo_eig_diff_of_le`.
- **Off-diagonal pair sets & pivot selectors**: `Matrix.offDiagPairs`, `Matrix.offDiagPairs_def`,
  `Matrix.mem_offDiagPairs`, `Matrix.card_offDiagPairs`, `Matrix.offDiagPairs_nonempty`,
  `Matrix.liLiPivot`, `Matrix.liLiPivot_mem`, `Matrix.liLiPivot_ne`,
  `Matrix.le_liLiPivotWeight_liLiPivot`, `Matrix.liLiPivotWeight_le_of_liLiPivot_le`,
  `Matrix.classicalGreedyPivot`, `Matrix.classicalGreedyPivot_mem`,
  `Matrix.classicalGreedyPivot_ne`, `Matrix.abs_le_classicalGreedyPivot`.
- **Motivating `4 × 4` block-diagonal example**: `Matrix.introMotivatingMatrix`,
  `Matrix.introMotivatingMatrix_def`, `Matrix.isSymm_introMotivatingMatrix`,
  `Matrix.introMotivatingMatrix_classical_vs_perturbation`.
- **Relative complexity after a Jacobi rotation**: `Matrix.affectedPivotPairs`,
  `Matrix.affectedPivotPairs_def`, `Matrix.mem_affectedPivotPairs`,
  `Matrix.affectedPivotPairs_subset`, `Matrix.liLiPivotWeight_jacobiGivens_conj_eq_of_notMem`,
  `Matrix.liLiPivotWeight_jacobiEvpStep_eq_of_notMem`, `Matrix.card_affectedPivotPairs_le`,
  `Matrix.card_affectedPivotPairs_eq`.

## Source correspondence

- `main.tex`:
  - Section 1, motivating `4 × 4` example (lines 136–148): `Matrix.introMotivatingMatrix`,
    `Matrix.isSymm_introMotivatingMatrix`, `Matrix.introMotivatingMatrix_classical_vs_perturbation`.
  - Section 1, Eq. `\eqref{eq:pivot}` (lines 150–155): `Matrix.liLiPivotWeight`,
    `Matrix.offDiagPairs`, `Matrix.liLiPivot`, `Matrix.classicalGreedyPivot`.
  - Section 3, exact `2 × 2` Li–Li perturbation interpretation (lines 255–262):
    `Matrix.liLiPivotWeight_eq_liLiBound`, `Matrix.liLiPivotWeight_eq_finTwo_eig_diff`.
  - Subsection 3.2, relative complexity (lines 365–366): `Matrix.affectedPivotPairs`,
    `Matrix.liLiPivotWeight_jacobiGivens_conj_eq_of_notMem`,
    `Matrix.liLiPivotWeight_jacobiEvpStep_eq_of_notMem`, `Matrix.card_affectedPivotPairs_le`,
    `Matrix.card_affectedPivotPairs_eq`, `Matrix.card_offDiagPairs`.

-/

@[expose] public section

namespace Papers.arxiv_2607_23187

open Matrix

/-! ### 1. Perturbation-Inspired Weight `L_{ij}(A)` -/

section PivotWeight

/-- Perturbation-inspired pivot weight `L_{ij}(A)` measuring the Li–Li eigenvalue perturbation
bound contributed by entry `(i, j)` relative to diagonal gap `|A i i - A j j|`. -/
noncomputable def liLiPivotWeight {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) : ℝ :=
  2 * |A i j| ^ 2 / (|A i i - A j j| + Real.sqrt (|A i i - A j j| ^ 2 + 4 * |A i j| ^ 2))

/-- Definitional expansion of `Matrix.liLiPivotWeight`. -/
theorem liLiPivotWeight_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    liLiPivotWeight A i j =
      2 * |A i j| ^ 2 /
        (|A i i - A j j| + Real.sqrt (|A i i - A j j| ^ 2 + 4 * |A i j| ^ 2)) := rfl

/-- Identification of `Matrix.liLiPivotWeight` with `Matrix.liLiBound` at gap `|A i i - A j j|`
and perturbation `A i j`. -/
theorem liLiPivotWeight_eq_liLiBound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    liLiPivotWeight A i j = liLiBound |A i i - A j j| (A i j) := by
  rw [liLiPivotWeight_def, liLiBound_def, sq_abs]

/-- `Matrix.liLiPivotWeight` is always nonnegative. -/
theorem liLiPivotWeight_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    0 ≤ liLiPivotWeight A i j := by
  rw [liLiPivotWeight_eq_liLiBound]
  exact liLiBound_nonneg _ _

/-- Symmetry of `Matrix.liLiPivotWeight` in its indices when `A` is symmetric. -/
theorem liLiPivotWeight_comm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (i j : Fin n) : liLiPivotWeight A i j = liLiPivotWeight A j i := by
  rw [liLiPivotWeight_eq_liLiBound, liLiPivotWeight_eq_liLiBound, abs_sub_comm (A i i) (A j j),
    hA.apply i j]

/-- On the diagonal `i = j`, `Matrix.liLiPivotWeight A i i` reduces to `|A i i|`. -/
@[simp, grind =]
theorem liLiPivotWeight_diag {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    liLiPivotWeight A i i = |A i i| := by
  rw [liLiPivotWeight_eq_liLiBound, sub_self, abs_zero, liLiBound_zero_left]

/-- `Matrix.liLiPivotWeight A i j` vanishes if and only if `A i j = 0`. -/
@[simp, grind =]
theorem liLiPivotWeight_eq_zero_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    liLiPivotWeight A i j = 0 ↔ A i j = 0 := by
  rw [liLiPivotWeight_eq_liLiBound]
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have hsq := liLiBound_sq_add_mul (abs_nonneg (A i i - A j j)) (A i j)
  rw [h, zero_pow two_ne_zero, mul_zero, zero_add] at hsq
  exact sq_eq_zero_iff.mp hsq.symm

/-- `Matrix.liLiPivotWeight` vanishes whenever `A i j = 0`. -/
@[simp, grind =]
theorem liLiPivotWeight_of_eq_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {i j : Fin n}
    (h : A i j = 0) : liLiPivotWeight A i j = 0 :=
  (liLiPivotWeight_eq_zero_iff A i j).mpr h

/-- Rationalized difference formula for `Matrix.liLiPivotWeight`. -/
theorem liLiPivotWeight_eq_sqrt_sub_div {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    liLiPivotWeight A i j =
      (Real.sqrt (|A i i - A j j| ^ 2 + 4 * |A i j| ^ 2) - |A i i - A j j|) / 2 := by
  rw [liLiPivotWeight_eq_liLiBound, liLiBound_eq_sqrt_sub_div (abs_nonneg _), sq_abs, sq_abs]

/-- Comparison with the classical entry-magnitude weight: `liLiPivotWeight A i j ≤ |A i j|`. -/
theorem liLiPivotWeight_le_abs {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    liLiPivotWeight A i j ≤ |A i j| := by
  rw [liLiPivotWeight_eq_liLiBound]
  exact liLiBound_le_abs (abs_nonneg _) (A i j)

/-- Quadratic bound on `|A i j| ^ 2` implied by `liLiPivotWeight A i j ≤ ε`. -/
theorem abs_sq_le_of_liLiPivotWeight_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {i j : Fin n} {ε : ℝ} (h : liLiPivotWeight A i j ≤ ε) :
    |A i j| ^ 2 ≤ ε * |A i i - A j j| + ε ^ 2 := by
  have hε : 0 ≤ ε := (liLiPivotWeight_nonneg A i j).trans h
  rw [liLiPivotWeight_eq_liLiBound, liLiBound_le_iff (abs_nonneg _) hε, ← sq_abs] at h
  exact h

section FinTwoExact

open scoped Matrix.Norms.L2Operator

private lemma eigenvalues₀_finOne_diagonal (c : ℝ) :
    let T : Matrix (Fin 1) (Fin 1) ℝ := diagonal fun _ ↦ c
    let hT : T.IsHermitian := isHermitian_diagonal_ofReal (𝕜 := ℝ) (fun _ : Fin 1 ↦ c)
    ∀ a : Fin 1, hT.eigenvalues a = c := fun a ↦ by
  set T : Matrix (Fin 1) (Fin 1) ℝ := diagonal fun _ ↦ c
  set hT : T.IsHermitian := isHermitian_diagonal_ofReal (𝕜 := ℝ) (fun _ : Fin 1 ↦ c)
  have ha : a = Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 1)))
      ⟨0, by simp⟩ := Subsingleton.elim _ _
  rw [ha, hT.eigenvalues_apply_equivOfCardEq,
    IsHermitian.eigenvalues₀_diagonal_of_antitone (fun _ _ _ ↦ le_rfl)]

/-- Exact `2 × 2` eigenvalue perturbation interpretation: for a real symmetric `2 × 2` matrix
`A` with `A 1 1 ≤ A 0 0`, both sorted eigenvalues differ from the corresponding diagonal entries
by exactly `liLiPivotWeight A 0 1`. -/
theorem liLiPivotWeight_eq_finTwo_eig_diff {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A.IsSymm) (hdiag : A 1 1 ≤ A 0 0) (hH : A.IsHermitian) :
    |hH.eigenvalues₀ ⟨0, by simp⟩ - A 0 0| = liLiPivotWeight A 0 1 ∧
      |hH.eigenvalues₀ ⟨1, by simp⟩ - A 1 1| = liLiPivotWeight A 0 1 := by
  let a := A 0 0
  let b := A 0 1
  let d := A 1 1
  let T₁ : Matrix (Fin 1) (Fin 1) ℝ := diagonal fun _ ↦ a
  let T₂ : Matrix (Fin 1) (Fin 1) ℝ := diagonal fun _ ↦ d
  let E : Matrix (Fin 1) (Fin 1) ℝ := diagonal fun _ ↦ b
  let hT₁ : T₁.IsHermitian := isHermitian_diagonal_ofReal (𝕜 := ℝ) (fun _ : Fin 1 ↦ a)
  let hT₂ : T₂.IsHermitian := isHermitian_diagonal_ofReal (𝕜 := ℝ) (fun _ : Fin 1 ↦ d)
  let e : Fin 1 ⊕ Fin 1 ≃ Fin 2 := finSumFinEquiv
  have he0 : e.symm 0 = Sum.inl 0 := (Equiv.symm_apply_eq e).mpr rfl
  have he1 : e.symm 1 = Sum.inr 0 := (Equiv.symm_apply_eq e).mpr rfl
  have hA_eq : A = (fromBlocks T₁ Eᴴ E T₂).reindex e e := by
    ext r c
    fin_cases r <;> fin_cases c <;> simp [T₁, T₂, E, he0, he1, a, b, d, hA.apply 1 0]
  have hD_anti : Antitone (![a, d] : Fin 2 → ℝ) := fun r c hrc ↦ by
    fin_cases r <;> fin_cases c
    · exact le_rfl
    · exact hdiag
    · exact absurd hrc (by decide)
    · exact le_rfl
  let hD := isHermitian_diagonal_ofReal (𝕜 := ℝ) (![a, d] : Fin 2 → ℝ)
  have hD_eq : (diagonal fun i : Fin 2 ↦ (![a, d] i : ℝ)) =
      (fromBlocks T₁ (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 T₂).reindex e e := by
    ext r c
    fin_cases r <;> fin_cases c <;> simp [T₁, T₂, he0, he1]
  have hT_eig : ∀ k : Fin (Fintype.card (Fin 1 ⊕ Fin 1)),
      (hT₁.fromBlocks_zero hT₂).eigenvalues₀ k =
        hD.eigenvalues₀ (Fin.cast (Fintype.card_congr e) k) := fun k ↦ by
    have hc := congrFun (IsHermitian.eigenvalues₀_congr hD_eq hD
      ((hT₁.fromBlocks_zero hT₂).reindex e)) (Fin.cast (Fintype.card_congr e) k)
    rw [hc, (hT₁.fromBlocks_zero hT₂).eigenvalues₀_reindex e]
    exact (congrArg _ (Fin.ext rfl)).symm
  have hThat_eig : ∀ k : Fin (Fintype.card (Fin 1 ⊕ Fin 1)),
      (hT₁.fromBlocks_conjTranspose hT₂ E).eigenvalues₀ k =
        hH.eigenvalues₀ (Fin.cast (Fintype.card_congr e) k) := fun k ↦ by
    have hc := congrFun (IsHermitian.eigenvalues₀_congr hA_eq hH
      ((hT₁.fromBlocks_conjTranspose hT₂ E).reindex e)) (Fin.cast (Fintype.card_congr e) k)
    rw [hc, (hT₁.fromBlocks_conjTranspose hT₂ E).eigenvalues₀_reindex e]
    exact (congrArg _ (Fin.ext rfl)).symm
  have hT_0 : (hT₁.fromBlocks_zero hT₂).eigenvalues₀ ⟨0, by simp⟩ = a := by
    rw [hT_eig ⟨0, by simp⟩,
      show Fin.cast (Fintype.card_congr e) ⟨0, by simp⟩ = ⟨0, by simp⟩ from Fin.ext rfl,
      IsHermitian.eigenvalues₀_diagonal_of_antitone hD_anti]
    rfl
  have hT_1 : (hT₁.fromBlocks_zero hT₂).eigenvalues₀ ⟨1, by simp⟩ = d := by
    rw [hT_eig ⟨1, by simp⟩,
      show Fin.cast (Fintype.card_congr e) ⟨1, by simp⟩ = ⟨1, by simp⟩ from Fin.ext rfl,
      IsHermitian.eigenvalues₀_diagonal_of_antitone hD_anti]
    rfl
  have hE : ‖E‖ = |b| := by
    rw [l2_opNorm_diagonal]
    simp [Real.norm_eq_abs]
  have hgap_nn : 0 ≤ a - d := sub_nonneg.mpr hdiag
  have h1_eig : ∀ r : Fin 1, hT₁.eigenvalues r = a := eigenvalues₀_finOne_diagonal a
  have h2_eig : ∀ r : Fin 1, hT₂.eigenvalues r = d := eigenvalues₀_finOne_diagonal d
  have hgap0 : hT₁.blockEigenGap hT₂ ⟨0, by simp⟩ = |a - d| := by
    rw [hT₁.blockEigenGap_eq_inf'_right_of_mem_left hT₂ ⟨0, by rw [hT_0, h1_eig 0]⟩, hT_0]
    simp [h2_eig]
  have hgap1 : hT₁.blockEigenGap hT₂ ⟨1, by simp⟩ = |a - d| := by
    rw [hT₁.blockEigenGap_eq_inf'_left_of_mem_right hT₂ ⟨0, by rw [hT_1, h2_eig 0]⟩, hT_1]
    simp [h1_eig, abs_sub_comm]
  have hex0 := liLiBound_eq_exact_finTwo a b d hdiag ⟨0, by simp⟩
  have hex1 := liLiBound_eq_exact_finTwo a b d hdiag ⟨1, by simp⟩
  rw [hT_0, hThat_eig, hgap0, hE, liLiBound_abs_right, abs_sub_comm] at hex0
  rw [hT_1, hThat_eig, hgap1, hE, liLiBound_abs_right, abs_sub_comm] at hex1
  rw [liLiPivotWeight_eq_liLiBound]
  refine ⟨?_, ?_⟩
  · simpa [a, b, d] using hex0
  · simpa [a, b, d] using hex1

/-- Companion `2 × 2` eigenvalue perturbation identity when `A 0 0 ≤ A 1 1`. -/
theorem liLiPivotWeight_eq_finTwo_eig_diff_of_le {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A.IsSymm) (hdiag : A 0 0 ≤ A 1 1) (hH : A.IsHermitian) :
    |hH.eigenvalues₀ ⟨0, by simp⟩ - A 1 1| = liLiPivotWeight A 0 1 ∧
      |hH.eigenvalues₀ ⟨1, by simp⟩ - A 0 0| = liLiPivotWeight A 0 1 := by
  let B : Matrix (Fin 2) (Fin 2) ℝ := A.reindex Fin.revPerm Fin.revPerm
  have hB00 : B 0 0 = A 1 1 := rfl
  have hB01 : B 0 1 = A 1 0 := rfl
  have hB10 : B 1 0 = A 0 1 := rfl
  have hB11 : B 1 1 = A 0 0 := rfl
  have hB_symm : B.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hB00, hB01, hB10, hB11, hA.apply 1 0]
  have hB_diag : B 1 1 ≤ B 0 0 := by rw [hB11, hB00]; exact hdiag
  have hB_herm : B.IsHermitian := hH.reindex Fin.revPerm
  have heig : hB_herm.eigenvalues₀ = hH.eigenvalues₀ := by
    funext i
    rw [hH.eigenvalues₀_reindex Fin.revPerm i]
    exact congrArg _ (Fin.ext rfl)
  have hwt : liLiPivotWeight B 0 1 = liLiPivotWeight A 0 1 := by
    rw [liLiPivotWeight_def, liLiPivotWeight_def, hB00, hB11, hB01, abs_sub_comm (A 1 1),
      hA.apply 1 0]
  have hmain := liLiPivotWeight_eq_finTwo_eig_diff hB_symm hB_diag hB_herm
  rwa [heig, hB00, hB11, hwt] at hmain

end FinTwoExact

end PivotWeight

/-! ### 2. Off-Diagonal Index Pairs and Pivot Selectors -/

section PivotSelectors

/-- Finite set of all off-diagonal index pairs `(i, j)` with `i ≠ j` in `Fin n × Fin n`. -/
def offDiagPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p ↦ p.1 ≠ p.2

/-- Definitional formula for `Matrix.offDiagPairs`. -/
theorem offDiagPairs_def (n : ℕ) :
    offDiagPairs n = Finset.univ.filter fun p ↦ p.1 ≠ p.2 := rfl

@[simp, grind =]
theorem mem_offDiagPairs {n : ℕ} {p : Fin n × Fin n} :
    p ∈ offDiagPairs n ↔ p.1 ≠ p.2 := by
  simp [offDiagPairs]

/-- The number of off-diagonal index pairs in an `n × n` matrix is `n * (n - 1)`. -/
theorem card_offDiagPairs (n : ℕ) : (offDiagPairs n).card = n * (n - 1) := by
  have hset : offDiagPairs n = (Finset.univ : Finset (Fin n)).offDiag := by
    ext p
    simp [mem_offDiagPairs]
  rw [hset, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]
  cases n with
  | zero => simp
  | succ m =>
    simp only [Nat.add_sub_cancel]
    ring_nf
    omega

/-- Whenever `2 ≤ n`, `offDiagPairs n` is nonempty. -/
theorem offDiagPairs_nonempty {n : ℕ} (hn : 2 ≤ n) : (offDiagPairs n).Nonempty :=
  ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), mem_offDiagPairs.mpr (by simp [Fin.ext_iff])⟩

/-- Perturbation-inspired pivot selector choosing an off-diagonal pair `(i, j)` maximizing
`liLiPivotWeight A i j`. -/
noncomputable def liLiPivot {n : ℕ} (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ) :
    Fin n × Fin n :=
  (Finset.exists_max_image (offDiagPairs n) (fun p ↦ liLiPivotWeight A p.1 p.2)
    (offDiagPairs_nonempty hn)).choose

/-- The pivot chosen by `Matrix.liLiPivot` lies in `offDiagPairs n`. -/
theorem liLiPivot_mem {n : ℕ} (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ) :
    liLiPivot hn A ∈ offDiagPairs n :=
  (Finset.exists_max_image (offDiagPairs n) (fun p ↦ liLiPivotWeight A p.1 p.2)
    (offDiagPairs_nonempty hn)).choose_spec.1

/-- The two indices of `Matrix.liLiPivot hn A` are distinct. -/
theorem liLiPivot_ne {n : ℕ} (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ) :
    (liLiPivot hn A).1 ≠ (liLiPivot hn A).2 :=
  mem_offDiagPairs.mp (liLiPivot_mem hn A)

/-- Maximality of `Matrix.liLiPivot`: every off-diagonal pair has `liLiPivotWeight` at most that
of `liLiPivot hn A`. -/
theorem le_liLiPivotWeight_liLiPivot {n : ℕ} (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    {i j : Fin n} (hij : i ≠ j) :
    liLiPivotWeight A i j ≤ liLiPivotWeight A (liLiPivot hn A).1 (liLiPivot hn A).2 :=
  (Finset.exists_max_image (offDiagPairs n) (fun p ↦ liLiPivotWeight A p.1 p.2)
    (offDiagPairs_nonempty hn)).choose_spec.2 (i, j) (mem_offDiagPairs.mpr hij)

/-- If the `liLiPivot` weight is at most `ε`, then `liLiPivotWeight A i j ≤ ε` for every `i ≠ j`. -/
theorem liLiPivotWeight_le_of_liLiPivot_le {n : ℕ} {hn : 2 ≤ n} {A : Matrix (Fin n) (Fin n) ℝ}
    {ε : ℝ} (h : liLiPivotWeight A (liLiPivot hn A).1 (liLiPivot hn A).2 ≤ ε)
    {i j : Fin n} (hij : i ≠ j) : liLiPivotWeight A i j ≤ ε :=
  (le_liLiPivotWeight_liLiPivot hn A hij).trans h

/-- Classical greedy pivot selector choosing an off-diagonal pair `(i, j)` maximizing
`|A i j|`. -/
noncomputable def classicalGreedyPivot {n : ℕ} (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ) :
    Fin n × Fin n :=
  (Finset.exists_max_image (offDiagPairs n) (fun p ↦ |A p.1 p.2|)
    (offDiagPairs_nonempty hn)).choose

/-- The pivot chosen by `Matrix.classicalGreedyPivot` lies in `offDiagPairs n`. -/
theorem classicalGreedyPivot_mem {n : ℕ} (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ) :
    classicalGreedyPivot hn A ∈ offDiagPairs n :=
  (Finset.exists_max_image (offDiagPairs n) (fun p ↦ |A p.1 p.2|)
    (offDiagPairs_nonempty hn)).choose_spec.1

/-- The two indices of `Matrix.classicalGreedyPivot hn A` are distinct. -/
theorem classicalGreedyPivot_ne {n : ℕ} (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ) :
    (classicalGreedyPivot hn A).1 ≠ (classicalGreedyPivot hn A).2 :=
  mem_offDiagPairs.mp (classicalGreedyPivot_mem hn A)

/-- Maximality of `Matrix.classicalGreedyPivot`: every off-diagonal entry has absolute value at
most that at `classicalGreedyPivot hn A`. -/
theorem abs_le_classicalGreedyPivot {n : ℕ} (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    {i j : Fin n} (hij : i ≠ j) :
    |A i j| ≤ |A (classicalGreedyPivot hn A).1 (classicalGreedyPivot hn A).2| :=
  (Finset.exists_max_image (offDiagPairs n) (fun p ↦ |A p.1 p.2|)
    (offDiagPairs_nonempty hn)).choose_spec.2 (i, j) (mem_offDiagPairs.mpr hij)

end PivotSelectors

/-! ### 3. Motivating `4 × 4` Block-Diagonal Example -/

section MotivatingExample

/-- The motivating `4 × 4` block-diagonal symmetric matrix
`blkdiag { [[1, 10^(-8)], [10^(-8), 2]], [[1, 10^(-9)], [10^(-9), 1 + 10^(-10)]] }`. -/
noncomputable def introMotivatingMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j : Fin 4 ↦
    match i.1, j.1 with
    | 0, 0 => 1
    | 0, 1 => (10 : ℝ) ^ (-8 : ℤ)
    | 1, 0 => (10 : ℝ) ^ (-8 : ℤ)
    | 1, 1 => 2
    | 2, 2 => 1
    | 2, 3 => (10 : ℝ) ^ (-9 : ℤ)
    | 3, 2 => (10 : ℝ) ^ (-9 : ℤ)
    | 3, 3 => 1 + (10 : ℝ) ^ (-10 : ℤ)
    | _, _ => 0

/-- Definitional formula for `Matrix.introMotivatingMatrix`. -/
theorem introMotivatingMatrix_def :
    introMotivatingMatrix =
      Matrix.of fun i j : Fin 4 ↦
        match i.1, j.1 with
        | 0, 0 => 1
        | 0, 1 => (10 : ℝ) ^ (-8 : ℤ)
        | 1, 0 => (10 : ℝ) ^ (-8 : ℤ)
        | 1, 1 => 2
        | 2, 2 => 1
        | 2, 3 => (10 : ℝ) ^ (-9 : ℤ)
        | 3, 2 => (10 : ℝ) ^ (-9 : ℤ)
        | 3, 3 => 1 + (10 : ℝ) ^ (-10 : ℤ)
        | _, _ => 0 :=
  rfl

/-- `Matrix.introMotivatingMatrix` is symmetric. -/
theorem isSymm_introMotivatingMatrix : introMotivatingMatrix.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Separation of classical greedy vs. perturbation-inspired pivoting on `introMotivatingMatrix`:
classical greedy selects `(0, 1)` or `(1, 0)` (entry `10^(-8)` whose `2 × 2` block eigenvalues
differ from `{1, 2}` by `< 10^(-16)`), whereas `liLiPivot` selects `(2, 3)` or `(3, 2)` (entry
`10^(-9)` whose `2 × 2` block eigenvalues differ from `{1, 1 + 10^(-10)}` by `> 9 * 10^(-10)`). -/
theorem introMotivatingMatrix_classical_vs_perturbation :
    let A := introMotivatingMatrix
    let B₁ : Matrix (Fin 2) (Fin 2) ℝ := A.submatrix (Fin.castAdd 2) (Fin.castAdd 2)
    let B₂ : Matrix (Fin 2) (Fin 2) ℝ := A.submatrix (Fin.natAdd 2) (Fin.natAdd 2)
    |A 0 1| = (10 : ℝ) ^ (-8 : ℤ) ∧
    |A 2 3| = (10 : ℝ) ^ (-9 : ℤ) ∧
    |A 2 3| < |A 0 1| ∧
    |A (classicalGreedyPivot (by decide) A).1 (classicalGreedyPivot (by decide) A).2| =
      (10 : ℝ) ^ (-8 : ℤ) ∧
    (classicalGreedyPivot (by decide) A = (0, 1) ∨
      classicalGreedyPivot (by decide) A = (1, 0)) ∧
    liLiPivotWeight A 0 1 < (10 : ℝ) ^ (-16 : ℤ) ∧
    9 * (10 : ℝ) ^ (-10 : ℤ) < liLiPivotWeight A 2 3 ∧
    liLiPivotWeight A 0 1 < liLiPivotWeight A 2 3 ∧
    (liLiPivot (by decide) A = (2, 3) ∨ liLiPivot (by decide) A = (3, 2)) ∧
    (∃ (hB₁ : B₁.IsHermitian) (hB₂ : B₂.IsHermitian),
      |hB₁.eigenvalues₀ ⟨0, by simp⟩ - 2| < (10 : ℝ) ^ (-16 : ℤ) ∧
      |hB₁.eigenvalues₀ ⟨1, by simp⟩ - 1| < (10 : ℝ) ^ (-16 : ℤ) ∧
      9 * (10 : ℝ) ^ (-10 : ℤ) < |hB₂.eigenvalues₀ ⟨0, by simp⟩ - (1 + (10 : ℝ) ^ (-10 : ℤ))| ∧
      9 * (10 : ℝ) ^ (-10 : ℤ) < |hB₂.eigenvalues₀ ⟨1, by simp⟩ - 1|) := by
  intro A B₁ B₂
  have hA00 : A 0 0 = 1 := rfl
  have hA01_eq : A 0 1 = (10 : ℝ) ^ (-8 : ℤ) := rfl
  have hA11 : A 1 1 = 2 := rfl
  have hA22 : A 2 2 = 1 := rfl
  have hA23_eq : A 2 3 = (10 : ℝ) ^ (-9 : ℤ) := rfl
  have hA33 : A 3 3 = 1 + (10 : ℝ) ^ (-10 : ℤ) := rfl
  have hA01 : |A 0 1| = (10 : ℝ) ^ (-8 : ℤ) := by
    rw [hA01_eq, abs_of_pos (by norm_num)]
  have hA23 : |A 2 3| = (10 : ℝ) ^ (-9 : ℤ) := by
    rw [hA23_eq, abs_of_pos (by norm_num)]
  have hA_lt : |A 2 3| < |A 0 1| := by rw [hA23, hA01]; norm_num
  have hgreedy_ge : (10 : ℝ) ^ (-8 : ℤ) ≤
      |A (classicalGreedyPivot (by decide) A).1 (classicalGreedyPivot (by decide) A).2| := by
    rw [← hA01]
    exact abs_le_classicalGreedyPivot (by decide) A (by decide)
  have hgreedy_mem :
      classicalGreedyPivot (by decide) A = (0, 1) ∨
        classicalGreedyPivot (by decide) A = (1, 0) := by
    set p := classicalGreedyPivot (by decide) A
    have hp_ne : p.1 ≠ p.2 := classicalGreedyPivot_ne (by decide) A
    rcases hp : p with ⟨⟨r, hr⟩, ⟨c, hc⟩⟩
    rw [hp] at hgreedy_ge hp_ne
    dsimp only at hgreedy_ge hp_ne
    have hne : r ≠ c := fun h ↦ hp_ne (Fin.ext h)
    have hr' : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
    have hc' : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega
    rcases hr' with rfl | rfl | rfl | rfl <;> rcases hc' with rfl | rfl | rfl | rfl
    all_goals
      try exact absurd rfl hne
    · exact Or.inl rfl
    · exfalso; change (10 : ℝ) ^ (-8 : ℤ) ≤ |(0 : ℝ)| at hgreedy_ge; norm_num at hgreedy_ge
    · exfalso; change (10 : ℝ) ^ (-8 : ℤ) ≤ |(0 : ℝ)| at hgreedy_ge; norm_num at hgreedy_ge
    · exact Or.inr rfl
    · exfalso; change (10 : ℝ) ^ (-8 : ℤ) ≤ |(0 : ℝ)| at hgreedy_ge; norm_num at hgreedy_ge
    · exfalso; change (10 : ℝ) ^ (-8 : ℤ) ≤ |(0 : ℝ)| at hgreedy_ge; norm_num at hgreedy_ge
    · exfalso; change (10 : ℝ) ^ (-8 : ℤ) ≤ |(0 : ℝ)| at hgreedy_ge; norm_num at hgreedy_ge
    · exfalso; change (10 : ℝ) ^ (-8 : ℤ) ≤ |(0 : ℝ)| at hgreedy_ge; norm_num at hgreedy_ge
    · exfalso
      change (10 : ℝ) ^ (-8 : ℤ) ≤ |(10 : ℝ) ^ (-9 : ℤ)| at hgreedy_ge
      rw [abs_of_pos (by norm_num)] at hgreedy_ge
      norm_num at hgreedy_ge
    · exfalso; change (10 : ℝ) ^ (-8 : ℤ) ≤ |(0 : ℝ)| at hgreedy_ge; norm_num at hgreedy_ge
    · exfalso; change (10 : ℝ) ^ (-8 : ℤ) ≤ |(0 : ℝ)| at hgreedy_ge; norm_num at hgreedy_ge
    · exfalso
      change (10 : ℝ) ^ (-8 : ℤ) ≤ |(10 : ℝ) ^ (-9 : ℤ)| at hgreedy_ge
      rw [abs_of_pos (by norm_num)] at hgreedy_ge
      norm_num at hgreedy_ge
  have hgreedy_val :
      |A (classicalGreedyPivot (by decide) A).1 (classicalGreedyPivot (by decide) A).2| =
        (10 : ℝ) ^ (-8 : ℤ) := by
    rcases hgreedy_mem with h | h <;> rw [h] <;> dsimp only
    · exact hA01
    · rw [show A 1 0 = A 0 1 from isSymm_introMotivatingMatrix.apply 0 1, hA01]
  have hW01_lt : liLiPivotWeight A 0 1 < (10 : ℝ) ^ (-16 : ℤ) := by
    have hdiff : |A 0 0 - A 1 1| = 1 := by rw [hA00, hA11]; norm_num
    have hsqrt : 1 < Real.sqrt (1 ^ 2 + 4 * ((10 : ℝ) ^ (-8 : ℤ)) ^ 2) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rw [liLiPivotWeight_def, hdiff, hA01]
    calc
      2 * ((10 : ℝ) ^ (-8 : ℤ)) ^ 2 / (1 + Real.sqrt (1 ^ 2 + 4 * ((10 : ℝ) ^ (-8 : ℤ)) ^ 2))
          < 2 * ((10 : ℝ) ^ (-8 : ℤ)) ^ 2 / (1 + 1) := by
            refine div_lt_div_of_pos_left (by norm_num) (by norm_num) (by linarith)
      _ = (10 : ℝ) ^ (-16 : ℤ) := by norm_num
  have hW23_gt : 9 * (10 : ℝ) ^ (-10 : ℤ) < liLiPivotWeight A 2 3 := by
    have hdiff : |A 2 2 - A 3 3| = (10 : ℝ) ^ (-10 : ℤ) := by
      rw [hA22, hA33]
      rw [show (1 : ℝ) - (1 + (10 : ℝ) ^ (-10 : ℤ)) = -((10 : ℝ) ^ (-10 : ℤ)) by ring,
        abs_neg, abs_of_pos (by norm_num)]
    have hsqrt : 19 * (10 : ℝ) ^ (-10 : ℤ) <
        Real.sqrt (((10 : ℝ) ^ (-10 : ℤ)) ^ 2 + 4 * ((10 : ℝ) ^ (-9 : ℤ)) ^ 2) := by
      refine Real.lt_sqrt_of_sq_lt ?_
      norm_num
    rw [liLiPivotWeight_eq_sqrt_sub_div, hdiff, hA23]
    calc
      9 * (10 : ℝ) ^ (-10 : ℤ) = (19 * (10 : ℝ) ^ (-10 : ℤ) - (10 : ℝ) ^ (-10 : ℤ)) / 2 := by
        ring
      _ < (Real.sqrt (((10 : ℝ) ^ (-10 : ℤ)) ^ 2 + 4 * ((10 : ℝ) ^ (-9 : ℤ)) ^ 2) -
            (10 : ℝ) ^ (-10 : ℤ)) / 2 :=
          div_lt_div_of_pos_right (sub_lt_sub_right hsqrt _) (by norm_num)
  have hW_lt : liLiPivotWeight A 0 1 < liLiPivotWeight A 2 3 :=
    hW01_lt.trans (lt_trans (by norm_num) hW23_gt)
  have hliLi_mem :
      liLiPivot (by decide) A = (2, 3) ∨ liLiPivot (by decide) A = (3, 2) := by
    set q := liLiPivot (by decide) A
    have hq_ne : q.1 ≠ q.2 := liLiPivot_ne (by decide) A
    have hq_ge : liLiPivotWeight A 2 3 ≤ liLiPivotWeight A q.1 q.2 :=
      le_liLiPivotWeight_liLiPivot (by decide) A (by decide)
    have hW10_lt : liLiPivotWeight A 1 0 < liLiPivotWeight A 2 3 := by
      rwa [liLiPivotWeight_comm isSymm_introMotivatingMatrix 1 0]
    have hW23_pos : 0 < liLiPivotWeight A 2 3 := lt_trans (by norm_num) hW23_gt
    rcases hq : q with ⟨⟨r, hr⟩, ⟨c, hc⟩⟩
    rw [hq] at hq_ge hq_ne
    dsimp only at hq_ge hq_ne
    have hne : r ≠ c := fun h ↦ hq_ne (Fin.ext h)
    have hr' : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
    have hc' : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega
    rcases hr' with rfl | rfl | rfl | rfl <;> rcases hc' with rfl | rfl | rfl | rfl
    all_goals
      try exact absurd rfl hne
    · exfalso; exact absurd (hq_ge.trans_lt hW_lt) (lt_irrefl _)
    · exfalso; nth_rw 2 [liLiPivotWeight_of_eq_zero rfl] at hq_ge; linarith
    · exfalso; nth_rw 2 [liLiPivotWeight_of_eq_zero rfl] at hq_ge; linarith
    · exfalso; exact absurd (hq_ge.trans_lt hW10_lt) (lt_irrefl _)
    · exfalso; nth_rw 2 [liLiPivotWeight_of_eq_zero rfl] at hq_ge; linarith
    · exfalso; nth_rw 2 [liLiPivotWeight_of_eq_zero rfl] at hq_ge; linarith
    · exfalso; nth_rw 2 [liLiPivotWeight_of_eq_zero rfl] at hq_ge; linarith
    · exfalso; nth_rw 2 [liLiPivotWeight_of_eq_zero rfl] at hq_ge; linarith
    · exact Or.inl rfl
    · exfalso; nth_rw 2 [liLiPivotWeight_of_eq_zero rfl] at hq_ge; linarith
    · exfalso; nth_rw 2 [liLiPivotWeight_of_eq_zero rfl] at hq_ge; linarith
    · exact Or.inr rfl
  have hB₁_symm : B₁.IsSymm := by
    ext r c
    simpa [B₁] using isSymm_introMotivatingMatrix.apply (Fin.castAdd 2 r) (Fin.castAdd 2 c)
  have hB₂_symm : B₂.IsSymm := by
    ext r c
    simpa [B₂] using isSymm_introMotivatingMatrix.apply (Fin.natAdd 2 r) (Fin.natAdd 2 c)
  have hB₁_herm : B₁.IsHermitian := isHermitian_iff_isSymm.mpr hB₁_symm
  have hB₂_herm : B₂.IsHermitian := isHermitian_iff_isSymm.mpr hB₂_symm
  have hB₁_00 : B₁ 0 0 = 1 := rfl
  have hB₁_11 : B₁ 1 1 = 2 := rfl
  have hB₂_00 : B₂ 0 0 = 1 := rfl
  have hB₂_11 : B₂ 1 1 = 1 + (10 : ℝ) ^ (-10 : ℤ) := rfl
  have hB₁_diag : B₁ 0 0 ≤ B₁ 1 1 := by rw [hB₁_00, hB₁_11]; norm_num
  have hB₂_diag : B₂ 0 0 ≤ B₂ 1 1 := by rw [hB₂_00, hB₂_11]; norm_num
  have hB₁_eig := liLiPivotWeight_eq_finTwo_eig_diff_of_le hB₁_symm hB₁_diag hB₁_herm
  have hB₂_eig := liLiPivotWeight_eq_finTwo_eig_diff_of_le hB₂_symm hB₂_diag hB₂_herm
  have hB₁_wt : liLiPivotWeight B₁ 0 1 = liLiPivotWeight A 0 1 := rfl
  have hB₂_wt : liLiPivotWeight B₂ 0 1 = liLiPivotWeight A 2 3 := rfl
  refine ⟨hA01, hA23, hA_lt, hgreedy_val, hgreedy_mem, hW01_lt, hW23_gt, hW_lt, hliLi_mem,
    hB₁_herm, hB₂_herm, ?_, ?_, ?_, ?_⟩
  · rwa [← hB₁_11, hB₁_eig.1, hB₁_wt]
  · rwa [← hB₁_00, hB₁_eig.2, hB₁_wt]
  · rwa [← hB₂_11, hB₂_eig.1, hB₂_wt]
  · rwa [← hB₂_00, hB₂_eig.2, hB₂_wt]

end MotivatingExample

/-! ### 4. Relative Complexity of Pivot Weight Updates -/

section RelativeComplexity

/-- Off-diagonal index pairs affected by a Jacobi rotation on pivot `(p, q)`: those sharing at
least one row or column index with `{p, q}`. -/
def affectedPivotPairs {n : ℕ} (p q : Fin n) : Finset (Fin n × Fin n) :=
  (offDiagPairs n).filter fun r ↦ r.1 = p ∨ r.1 = q ∨ r.2 = p ∨ r.2 = q

/-- Definitional formula for `Matrix.affectedPivotPairs`. -/
theorem affectedPivotPairs_def {n : ℕ} (p q : Fin n) :
    affectedPivotPairs p q =
      (offDiagPairs n).filter fun r ↦ r.1 = p ∨ r.1 = q ∨ r.2 = p ∨ r.2 = q := rfl

@[simp, grind =]
theorem mem_affectedPivotPairs {n : ℕ} {p q : Fin n} {r : Fin n × Fin n} :
    r ∈ affectedPivotPairs p q ↔ r.1 ≠ r.2 ∧ (r.1 = p ∨ r.1 = q ∨ r.2 = p ∨ r.2 = q) := by
  simp [affectedPivotPairs, mem_offDiagPairs]

/-- Every pair in `Matrix.affectedPivotPairs p q` belongs to `Matrix.offDiagPairs n`. -/
theorem affectedPivotPairs_subset {n : ℕ} (p q : Fin n) :
    affectedPivotPairs p q ⊆ offDiagPairs n :=
  Finset.filter_subset _ _

/-- Outside `affectedPivotPairs p q`, orthogonal congruence by `jacobiGivens c s p q` leaves
`liLiPivotWeight` unchanged. -/
theorem liLiPivotWeight_jacobiGivens_conj_eq_of_notMem {n : ℕ} (c s : ℝ) {p q : Fin n}
    (A : Matrix (Fin n) (Fin n) ℝ) {r : Fin n × Fin n}
    (hdiff : r.1 ≠ r.2) (hr : r ∉ affectedPivotPairs p q) :
    liLiPivotWeight ((jacobiGivens c s p q)ᵀ * A * jacobiGivens c s p q) r.1 r.2 =
      liLiPivotWeight A r.1 r.2 := by
  have hnot : ¬ (r.1 = p ∨ r.1 = q ∨ r.2 = p ∨ r.2 = q) := fun h ↦
    hr (mem_affectedPivotPairs.mpr ⟨hdiff, h⟩)
  push Not at hnot
  rcases hnot with ⟨h1p, h1q, h2p, h2q⟩
  rw [liLiPivotWeight_def, liLiPivotWeight_def,
    jacobiGivens_conj_apply_of_ne c s h1p h1q h2p h2q A,
    jacobiGivens_conj_apply_of_ne c s h1p h1q h1p h1q A,
    jacobiGivens_conj_apply_of_ne c s h2p h2q h2p h2q A]

/-- One step of `jacobiEvpStep` leaves `liLiPivotWeight` unchanged on every off-diagonal pair
outside `affectedPivotPairs (pivot A).1 (pivot A).2`. -/
theorem liLiPivotWeight_jacobiEvpStep_eq_of_notMem {n : ℕ}
    (pivot : Matrix (Fin n) (Fin n) ℝ → Fin n × Fin n) (A : Matrix (Fin n) (Fin n) ℝ)
    {r : Fin n × Fin n} (hdiff : r.1 ≠ r.2)
    (hr : r ∉ affectedPivotPairs (pivot A).1 (pivot A).2) :
    liLiPivotWeight (jacobiEvpStep pivot A) r.1 r.2 = liLiPivotWeight A r.1 r.2 := by
  rw [jacobiEvpStep_def]
  exact liLiPivotWeight_jacobiGivens_conj_eq_of_notMem _ _ A hdiff hr

private lemma card_filter_fst_eq {n : ℕ} (u : Fin n) :
    ((offDiagPairs n).filter fun r ↦ r.1 = u).card = n - 1 := by
  let f : Fin n → Fin n × Fin n := fun x ↦ (u, x)
  have hset : (offDiagPairs n).filter (fun r ↦ r.1 = u) = (Finset.univ.erase u).image f := by
    ext r
    simp only [Finset.mem_filter, mem_offDiagPairs, Finset.mem_image, Finset.mem_erase,
      Finset.mem_univ, and_true, f]
    constructor
    · rintro ⟨h12, rfl⟩
      exact ⟨r.2, h12.symm, Prod.ext rfl rfl⟩
    · rintro ⟨x, hxu, rfl⟩
      exact ⟨hxu.symm, rfl⟩
  rw [hset, Finset.card_image_of_injective _ (fun x y h ↦ congrArg Prod.snd h),
    Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]

private lemma card_filter_snd_eq {n : ℕ} (u : Fin n) :
    ((offDiagPairs n).filter fun r ↦ r.2 = u).card = n - 1 := by
  let f : Fin n → Fin n × Fin n := fun x ↦ (x, u)
  have hset : (offDiagPairs n).filter (fun r ↦ r.2 = u) = (Finset.univ.erase u).image f := by
    ext r
    simp only [Finset.mem_filter, mem_offDiagPairs, Finset.mem_image, Finset.mem_erase,
      Finset.mem_univ, and_true, f]
    constructor
    · rintro ⟨h12, rfl⟩
      exact ⟨r.1, h12, Prod.ext rfl rfl⟩
    · rintro ⟨x, hxu, rfl⟩
      exact ⟨hxu, rfl⟩
  rw [hset, Finset.card_image_of_injective _ (fun x y h ↦ congrArg Prod.fst h),
    Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]

/-- At most `4 * (n - 1)` off-diagonal pivot weights are affected by a single Jacobi rotation. -/
theorem card_affectedPivotPairs_le {n : ℕ} (p q : Fin n) :
    (affectedPivotPairs p q).card ≤ 4 * (n - 1) := by
  let s1 := (offDiagPairs n).filter fun r ↦ r.1 = p
  let s2 := (offDiagPairs n).filter fun r ↦ r.1 = q
  let s3 := (offDiagPairs n).filter fun r ↦ r.2 = p
  let s4 := (offDiagPairs n).filter fun r ↦ r.2 = q
  have hsub : affectedPivotPairs p q ⊆ s1 ∪ s2 ∪ (s3 ∪ s4) := fun r hr ↦ by
    rcases mem_affectedPivotPairs.mp hr with ⟨hdiff, h⟩
    simp only [Finset.mem_union, Finset.mem_filter, mem_offDiagPairs, s1, s2, s3, s4]
    tauto
  calc
    (affectedPivotPairs p q).card ≤ (s1 ∪ s2 ∪ (s3 ∪ s4)).card := Finset.card_le_card hsub
    _ ≤ (s1 ∪ s2).card + (s3 ∪ s4).card := Finset.card_union_le _ _
    _ ≤ (s1.card + s2.card) + (s3.card + s4.card) :=
        add_le_add (Finset.card_union_le s1 s2) (Finset.card_union_le s3 s4)
    _ = 4 * (n - 1) := by
        rw [card_filter_fst_eq p, card_filter_fst_eq q, card_filter_snd_eq p,
          card_filter_snd_eq q]
        ring

/-- When `p ≠ q`, a Jacobi rotation on `(p, q)` affects exactly `4 * n - 6` off-diagonal pivot
weights (out of `n * (n - 1)` total off-diagonal pairs). -/
theorem card_affectedPivotPairs_eq {n : ℕ} {p q : Fin n} (hpq : p ≠ q) :
    (affectedPivotPairs p q).card = 4 * n - 6 := by
  have hn : 2 ≤ n := by
    have h1 : 1 < n := by
      simpa only [Fintype.card_fin] using Fintype.one_lt_card_iff.mpr ⟨p, q, hpq⟩
    omega
  let s1 := (offDiagPairs n).filter fun r ↦ r.1 = p
  let s2 := (offDiagPairs n).filter fun r ↦ r.1 = q
  let s3 := (offDiagPairs n).filter fun r ↦ r.2 = p
  let s4 := (offDiagPairs n).filter fun r ↦ r.2 = q
  let R := s1 ∪ s2
  let C := s3 ∪ s4
  have hRC : affectedPivotPairs p q = R ∪ C := by
    ext r
    simp only [mem_affectedPivotPairs, Finset.mem_union, Finset.mem_filter, mem_offDiagPairs,
      R, C, s1, s2, s3, s4]
    tauto
  have hdisjR : Disjoint s1 s2 := Finset.disjoint_left.mpr fun r h1 h2 ↦ by
    simp only [Finset.mem_filter, s1, s2] at h1 h2
    exact hpq (h1.2.symm.trans h2.2)
  have hdisjC : Disjoint s3 s4 := Finset.disjoint_left.mpr fun r h3 h4 ↦ by
    simp only [Finset.mem_filter, s3, s4] at h3 h4
    exact hpq (h3.2.symm.trans h4.2)
  have hR_card : R.card = 2 * (n - 1) := by
    rw [Finset.card_union_of_disjoint hdisjR, card_filter_fst_eq p, card_filter_fst_eq q]
    ring
  have hC_card : C.card = 2 * (n - 1) := by
    rw [Finset.card_union_of_disjoint hdisjC, card_filter_snd_eq p, card_filter_snd_eq q]
    ring
  have hinter : R ∩ C = {(p, q), (q, p)} := by
    ext r
    simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_filter, mem_offDiagPairs,
      Finset.mem_insert, Finset.mem_singleton, R, C, s1, s2, s3, s4]
    constructor
    · rintro ⟨⟨hdiff, hr1⟩ | ⟨hdiff, hr1⟩, ⟨_, hr2⟩ | ⟨_, hr2⟩⟩
      · exact absurd (hr1.trans hr2.symm) hdiff
      · exact Or.inl (Prod.ext hr1 hr2)
      · exact Or.inr (Prod.ext hr1 hr2)
      · exact absurd (hr1.trans hr2.symm) hdiff
    · rintro (rfl | rfl)
      · exact ⟨Or.inl ⟨hpq, rfl⟩, Or.inr ⟨hpq, rfl⟩⟩
      · exact ⟨Or.inr ⟨hpq.symm, rfl⟩, Or.inl ⟨hpq.symm, rfl⟩⟩
  have hinter_card : (R ∩ C).card = 2 := by
    rw [hinter, Finset.card_pair (fun h ↦ hpq (congrArg Prod.fst h))]
  have hsum := Finset.card_union_add_card_inter R C
  rw [← hRC, hR_card, hC_card, hinter_card] at hsum
  omega

end RelativeComplexity

end Papers.arxiv_2607_23187
