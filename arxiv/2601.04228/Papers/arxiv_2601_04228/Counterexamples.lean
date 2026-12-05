module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna, "Non-Archimedean Brauer
   Oval (of Cassini) Theorem and Applications", arXiv:2601.04228,
   https://arxiv.org/abs/2601.04228. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Papers.arxiv_2601_04228.ClassicalBackground
public import Papers.arxiv_2601_04228.NonArchimedeanGershgorin

/-!
# Three-Row Non-Extension, Dimension-One Boundary Disproofs, and Concrete $p$-Adic Witnesses

This module formalizes:

1. **Three-row and three-column non-extension counterexample**: the explicit $4 \times 4$ matrix
   `threeRowCounterexampleMatrix` over any normed field `K`, its exact off-diagonal row/column
   maxima $(1, 1, 0, 0)$, its exact eigenvalue spectrum `{0, 1, 2}`, proof that the union of
   distinct three-row (and three-column) regions equals `{1}` (and hence is distinct from `{0}`,
   recording the minor right-hand-side typo on line 702 of `BRAUER.tex`), and proof that
   `matrixSpectrum` is not contained in the three-row or three-column union over any normed field
   (and concretely over $\mathbb{Q}_p$).
2. **Dimension-one ($n = 1$) boundary disproofs**: shared-carrier negated universal disproofs
   showing that without $n \ge 2$ (`[Nontrivial ι]`), the Brauer oval inclusion theorems and
   Ostrowski / Li–Li nonsingularity theorems fail at $n = 1$ over arbitrary normed fields, over
   non-Archimedean valued fields, and concretely over $\mathbb{Q}_p$.
3. **Concrete $p$-adic (`ℚ_[p]`) strict-improvement witnesses**:
   - a $2 \times 2$ matrix over $\mathbb{Q}_p$ whose non-Archimedean Brauer oval union is a strict
     subset of its Nica–Sprague disk union;
   - a $2 \times 2$ matrix over $\mathbb{Q}_p$ failing both row and column Nica–Sprague strict
     diagonal dominance yet certified invertible by the Li–Li nonsingularity theorem;
   - a concrete monic quadratic polynomial in $\mathbb{Q}_p[X]$ whose non-Archimedean Brauer oval
     zero bound strictly improves the Nica–Sprague closed-unit-disk bound.

## Main declarations

- `Papers.arxiv_2601_04228.threeRowCounterexampleMatrix`,
  `Papers.arxiv_2601_04228.matrixSpectrum_threeRowCounterexampleMatrix`,
  `Papers.arxiv_2601_04228.iUnion_nonArchThreeRowRegion_counterexample_eq_singleton_one`,
  `Papers.arxiv_2601_04228.iUnion_nonArchThreeRowRegion_counterexample_ne_singleton_zero`,
  `Papers.arxiv_2601_04228.not_matrixSpectrum_subset_threeRowRegion_counterexample`,
  `Papers.arxiv_2601_04228.not_matrixSpectrum_subset_threeColRegion_counterexample`.
- `Papers.arxiv_2601_04228.not_forall_nat_brauer_oval_inclusion`,
  `Papers.arxiv_2601_04228.not_forall_nat_ostrowski_nonsingularity`,
  `Papers.arxiv_2601_04228.not_forall_nat_nonArch_brauer_oval_inclusion`,
  `Papers.arxiv_2601_04228.not_forall_nat_liLi_nonsingularity`.
- `Papers.arxiv_2601_04228.padicStrictRefinementMatrix`,
  `Papers.arxiv_2601_04228.padic_nonArchRowOval_ssubset_nonArchRowDisk`,
  `Papers.arxiv_2601_04228.padicLiLiWitnessMatrix`,
  `Papers.arxiv_2601_04228.padic_liLi_unit_not_nicaSprague_diagDom`,
  `Papers.arxiv_2601_04228.padicQuadraticWitnessPoly`,
  `Papers.arxiv_2601_04228.padic_brauer_poly_strict_refinement`.

## Source correspondence

- `BRAUER.tex` (`arXiv:2601.04228`):
  - Three-row/three-column non-extension example (lines 690–703):
    `threeRowCounterexampleMatrix`, `offDiagRowMax_threeRowCounterexampleMatrix`,
    `matrixSpectrum_threeRowCounterexampleMatrix`,
    `iUnion_nonArchThreeRowRegion_counterexample_eq_singleton_one`,
    `iUnion_nonArchThreeRowRegion_counterexample_ne_singleton_zero`,
    `not_matrixSpectrum_subset_threeRowRegion_counterexample`,
    `not_matrixSpectrum_subset_threeColRegion_counterexample`.
  - $n = 1$ boundary disproofs for `\label{BET}` (line 281), `\label{ONT}` (line 322),
    `\label{LLT}` (line 532), and `\label{NAB}` (line 553):
    `not_forall_nat_brauer_oval_inclusion`, `not_forall_nat_ostrowski_nonsingularity`,
    `not_forall_nat_nonArch_brauer_oval_inclusion`, `not_forall_nat_liLi_nonsingularity`.

## Formalization Notes

- On line 702 of `BRAUER.tex`, the union of three-row regions for `threeRowCounterexampleMatrix` is
  written as `= {0}`, whereas every diagonal entry equals $1$ and $h_1 h_2 h_3 = h_1 h_2 h_4 = 0$,
  so $|z - 1|^3 \le 0$ yields `{1}` (`iUnion_nonArchThreeRowRegion_counterexample_eq_singleton_one`,
  disproving `= {0}` in `iUnion_nonArchThreeRowRegion_counterexample_ne_singleton_zero`). Since
  $0 \in \sigma(A) \setminus \{1\}$, the paper's non-inclusion conclusion $\sigma(A) \not\subseteq
  \bigcup_{j,k,l\text{ distinct}} R_{j,k,l}(A)$ holds unconditionally.
- `\label{BET}`, and `\label{NAB}` omit the standing condition
  $n \ge 2$ (`not_forall_nat_*`).
-/

public section

namespace Papers.arxiv_2601_04228

open Polynomial
open scoped Matrix

/-! ### 1. The $4 \times 4$ Three-Row / Three-Column Non-Extension Counterexample -/

section ThreeRowCounterexample

/-- The $4 \times 4$ block-diagonal matrix $\mathrm{diag}(\begin{pmatrix} 1 & 1 \\ 1 & 1
\end{pmatrix}, 1, 1)$ showing that Brauer's oval theorem does not extend to triples of rows or
columns. -/
def threeRowCounterexampleMatrix {R : Type*} [Zero R] [One R] : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of fun i j ↦
    if i = j then 1
    else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1
    else 0

/-- Definitional expansion of `threeRowCounterexampleMatrix`. -/
theorem threeRowCounterexampleMatrix_def {R : Type*} [Zero R] [One R] :
    (threeRowCounterexampleMatrix : Matrix (Fin 4) (Fin 4) R) =
      Matrix.of fun i j ↦
        if i = j then 1
        else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1
        else 0 := by rfl

@[simp]
theorem threeRowCounterexampleMatrix_apply {R : Type*} [Zero R] [One R] (i j : Fin 4) :
    (threeRowCounterexampleMatrix : Matrix (Fin 4) (Fin 4) R) i j =
      if i = j then 1
      else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1
      else 0 := by rfl

/-- Every diagonal entry of `threeRowCounterexampleMatrix` equals `1`. -/
theorem threeRowCounterexampleMatrix_diag {R : Type*} [Zero R] [One R] (i : Fin 4) :
    (threeRowCounterexampleMatrix : Matrix (Fin 4) (Fin 4) R) i i = 1 := by
  simp [threeRowCounterexampleMatrix_apply]

/-- `threeRowCounterexampleMatrix` is symmetric. -/
@[simp]
theorem threeRowCounterexampleMatrix_transpose {R : Type*} [Zero R] [One R] :
    (threeRowCounterexampleMatrix : Matrix (Fin 4) (Fin 4) R)ᵀ = threeRowCounterexampleMatrix := by
  ext i j
  rw [Matrix.transpose_apply, threeRowCounterexampleMatrix_apply,
    threeRowCounterexampleMatrix_apply]
  by_cases hij : i = j
  · subst hij
    simp
  · have hji : j ≠ i := fun h ↦ hij h.symm
    simp only [hij, hji, ↓reduceIte]
    by_cases h1 : (j = 0 ∧ i = 1) ∨ (j = 1 ∧ i = 0)
    · have h2 : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by
        rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · exact Or.inl ⟨rfl, rfl⟩
      simp [h1, h2]
    · have h2 : ¬ ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)) := by
        intro h
        apply h1
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · exact Or.inl ⟨rfl, rfl⟩
      simp [h1, h2]

/-- Exact non-Archimedean off-diagonal row maxima of `threeRowCounterexampleMatrix`:
$h_0 = 1$, $h_1 = 1$, $h_2 = 0$, $h_3 = 0$. -/
theorem offDiagRowMax_threeRowCounterexampleMatrix {K : Type*} [NormedField K] (i : Fin 4) :
    offDiagRowMax (threeRowCounterexampleMatrix : Matrix (Fin 4) (Fin 4) K) i =
      if i.1 < 2 then 1 else 0 := by
  fin_cases i
  · rw [ite_eq_left (by decide)]
    apply le_antisymm
    · rw [offDiagRowMax_le_iff]
      refine ⟨zero_le_one, fun k hk ↦ ?_⟩
      fin_cases k
      · exact False.elim (hk rfl)
      · simp
      · simp
      · simp
    · have hne : (1 : Fin 4) ≠ 0 := by decide
      simpa using norm_le_offDiagRowMax
        (A := (threeRowCounterexampleMatrix : Matrix (Fin 4) (Fin 4) K)) hne
  · rw [ite_eq_left (by decide)]
    apply le_antisymm
    · rw [offDiagRowMax_le_iff]
      refine ⟨zero_le_one, fun k hk ↦ ?_⟩
      fin_cases k
      · simp
      · exact False.elim (hk rfl)
      · simp
      · simp
    · have hne : (0 : Fin 4) ≠ 1 := by decide
      simpa using norm_le_offDiagRowMax
        (A := (threeRowCounterexampleMatrix : Matrix (Fin 4) (Fin 4) K)) hne
  · rw [ite_eq_right (by decide)]
    apply le_antisymm
    · rw [offDiagRowMax_le_iff]
      refine ⟨le_rfl, fun k hk ↦ ?_⟩
      fin_cases k
      · simp
      · simp
      · exact False.elim (hk rfl)
      · simp
    · exact offDiagRowMax_nonneg _ _
  · rw [ite_eq_right (by decide)]
    apply le_antisymm
    · rw [offDiagRowMax_le_iff]
      refine ⟨le_rfl, fun k hk ↦ ?_⟩
      fin_cases k
      · simp
      · simp
      · simp
      · exact False.elim (hk rfl)
    · exact offDiagRowMax_nonneg _ _

/-- Exact non-Archimedean off-diagonal column maxima of `threeRowCounterexampleMatrix`:
$v_0 = 1$, $v_1 = 1$, $v_2 = 0$, $v_3 = 0$. -/
theorem offDiagColMax_threeRowCounterexampleMatrix {K : Type*} [NormedField K] (k : Fin 4) :
    offDiagColMax (threeRowCounterexampleMatrix : Matrix (Fin 4) (Fin 4) K) k =
      if k.1 < 2 then 1 else 0 := by
  rw [← offDiagRowMax_transpose, threeRowCounterexampleMatrix_transpose,
    offDiagRowMax_threeRowCounterexampleMatrix]

/-- Over every field `K`, the eigenvalue spectrum of `threeRowCounterexampleMatrix` equals
`({0, 1, 2} : Set K)`. -/
theorem matrixSpectrum_threeRowCounterexampleMatrix {K : Type*} [Field K] :
    matrixSpectrum (threeRowCounterexampleMatrix : Matrix (Fin 4) (Fin 4) K) =
      ({0, 1, 2} : Set K) := by
  let A : Matrix (Fin 4) (Fin 4) K := threeRowCounterexampleMatrix
  ext μ
  rw [mem_matrixSpectrum_iff_exists_mulVec]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hx_ne, hAx⟩
    have h0 : x 0 + x 1 = μ * x 0 := by
      have hc := congrFun hAx 0
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four] at hc
      simpa [A, threeRowCounterexampleMatrix_apply] using hc
    have h1 : x 0 + x 1 = μ * x 1 := by
      have hc := congrFun hAx 1
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four] at hc
      simpa [A, threeRowCounterexampleMatrix_apply] using hc
    have h2 : x 2 = μ * x 2 := by
      have hc := congrFun hAx 2
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four] at hc
      simpa [A, threeRowCounterexampleMatrix_apply] using hc
    have h3 : x 3 = μ * x 3 := by
      have hc := congrFun hAx 3
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four] at hc
      simpa [A, threeRowCounterexampleMatrix_apply] using hc
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hμ0, hμ1, hμ2⟩
    have hx2 : x 2 = 0 := by
      have hm : (μ - 1) * x 2 = 0 := by linear_combination -h2
      exact (mul_eq_zero.mp hm).resolve_left (sub_ne_zero.mpr hμ1)
    have hx3 : x 3 = 0 := by
      have hm : (μ - 1) * x 3 = 0 := by linear_combination -h3
      exact (mul_eq_zero.mp hm).resolve_left (sub_ne_zero.mpr hμ1)
    have hx01 : x 0 = x 1 := by
      have hm : μ * (x 0 - x 1) = 0 := by linear_combination h1 - h0
      exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left hμ0)
    have hx0 : x 0 = 0 := by
      have hm : (μ - 2) * x 0 = 0 := by
        rw [← hx01] at h0
        linear_combination -h0
      exact (mul_eq_zero.mp hm).resolve_left (sub_ne_zero.mpr hμ2)
    apply hx_ne
    ext i
    fin_cases i
    · exact hx0
    · exact hx01.symm.trans hx0
    · exact hx2
    · exact hx3
  · rintro (rfl | rfl | rfl)
    · refine ⟨![1, -1, 0, 0], ?_, ?_⟩
      · intro h
        exact one_ne_zero (congrFun h 0)
      · ext i
        rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
        fin_cases i
        · simp
        · simp
        · simp
        · simp
    · refine ⟨![0, 0, 1, 0], ?_, ?_⟩
      · intro h
        exact one_ne_zero (congrFun h 2)
      · ext i
        rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
        fin_cases i
        · simp
        · simp
        · simp
        · simp
    · refine ⟨![1, 1, 0, 0], ?_, ?_⟩
      · intro h
        exact one_ne_zero (congrFun h 0)
      · ext i
        rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
        fin_cases i
        · simp
          ring
        · simp
          ring
        · simp
        · simp

private lemma prod_offDiagRowMax_counterexample_eq_zero {K : Type*} [NormedField K]
    {j k l : Fin 4} (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    offDiagRowMax (threeRowCounterexampleMatrix : Matrix (Fin 4) (Fin 4) K) j *
      offDiagRowMax (threeRowCounterexampleMatrix : Matrix (Fin 4) (Fin 4) K) k *
      offDiagRowMax (threeRowCounterexampleMatrix : Matrix (Fin 4) (Fin 4) K) l = 0 := by
  have hjv : j.1 ≠ k.1 := Fin.val_ne_of_ne hjk
  have hjlv : j.1 ≠ l.1 := Fin.val_ne_of_ne hjl
  have hklv : k.1 ≠ l.1 := Fin.val_ne_of_ne hkl
  have hge2 : ¬ (j.1 < 2) ∨ ¬ (k.1 < 2) ∨ ¬ (l.1 < 2) := by omega
  rcases hge2 with hj2 | hk2 | hl2
  · rw [offDiagRowMax_threeRowCounterexampleMatrix j, ite_eq_right hj2, zero_mul, zero_mul]
  · rw [offDiagRowMax_threeRowCounterexampleMatrix k, ite_eq_right hk2, mul_zero, zero_mul]
  · rw [offDiagRowMax_threeRowCounterexampleMatrix l, ite_eq_right hl2, mul_zero]

/-- **Exact three-row region union for `threeRowCounterexampleMatrix`**: over any normed field `K`,
the union of `nonArchThreeRowRegion` over all pairwise distinct triples `(j, k, l)` equals `{1}`.
-/
theorem iUnion_nonArchThreeRowRegion_counterexample_eq_singleton_one {K : Type*} [NormedField K] :
    (⋃ (j : Fin 4) (k : Fin 4) (l : Fin 4) (_ : j ≠ k ∧ j ≠ l ∧ k ≠ l),
      nonArchThreeRowRegion (threeRowCounterexampleMatrix : Matrix (Fin 4) (Fin 4) K) j k l) =
    ({1} : Set K) := by
  ext z
  simp only [Set.mem_iUnion, mem_nonArchThreeRowRegion_iff, threeRowCounterexampleMatrix_diag,
    Set.mem_singleton_iff]
  refine ⟨?_, fun hz ↦ ?_⟩
  · rintro ⟨j, k, l, ⟨hjk, hjl, hkl⟩, hineq⟩
    rw [prod_offDiagRowMax_counterexample_eq_zero hjk hjl hkl] at hineq
    have hpow : ‖(z - 1) ^ 3‖ ≤ 0 := by
      rw [norm_pow]
      nlinarith [norm_nonneg (z - 1)]
    have hz0 : (z - 1) ^ 3 = 0 := norm_le_zero_iff.mp hpow
    exact sub_eq_zero.mp ((pow_eq_zero_iff (by decide : 3 ≠ 0)).mp hz0)
  · subst hz
    refine ⟨0, 1, 2, ⟨by decide, by decide, by decide⟩, ?_⟩
    rw [prod_offDiagRowMax_counterexample_eq_zero (by decide) (by decide) (by decide)]
    simp

/-- **Disproof of the literal `= {0}` right-hand side**: over any normed field `K`, the three-row
region union of `threeRowCounterexampleMatrix` does not equal `{0}`. -/
theorem iUnion_nonArchThreeRowRegion_counterexample_ne_singleton_zero {K : Type*} [NormedField K] :
    (⋃ (j : Fin 4) (k : Fin 4) (l : Fin 4) (_ : j ≠ k ∧ j ≠ l ∧ k ≠ l),
      nonArchThreeRowRegion (threeRowCounterexampleMatrix : Matrix (Fin 4) (Fin 4) K) j k l) ≠
    ({0} : Set K) := by
  rw [iUnion_nonArchThreeRowRegion_counterexample_eq_singleton_one]
  intro heq
  have h1 : (1 : K) ∈ ({0} : Set K) := heq ▸ Set.mem_singleton (1 : K)
  exact one_ne_zero (Set.mem_singleton_iff.mp h1)

/-- **Non-extension of Non-Archimedean Brauer's theorem to three rows**: over every normed field `K`
(including all non-Archimedean valued fields), the spectrum of `threeRowCounterexampleMatrix` is
not contained in the union of its distinct three-row product regions. -/
theorem not_matrixSpectrum_subset_threeRowRegion_counterexample {K : Type*} [NormedField K] :
    ¬ (matrixSpectrum (threeRowCounterexampleMatrix : Matrix (Fin 4) (Fin 4) K) ⊆
      ⋃ (j : Fin 4) (k : Fin 4) (l : Fin 4) (_ : j ≠ k ∧ j ≠ l ∧ k ≠ l),
        nonArchThreeRowRegion (threeRowCounterexampleMatrix : Matrix (Fin 4) (Fin 4) K) j k l) := by
  rw [matrixSpectrum_threeRowCounterexampleMatrix,
    iUnion_nonArchThreeRowRegion_counterexample_eq_singleton_one]
  intro hsub
  have h0 : (0 : K) ∈ ({1} : Set K) := hsub (by simp)
  exact zero_ne_one (Set.mem_singleton_iff.mp h0)

/-- **Non-extension of Non-Archimedean Brauer's theorem to three columns**: over every normed field
`K`, the spectrum of `threeRowCounterexampleMatrix` is not contained in the union of its distinct
three-column product regions. -/
theorem not_matrixSpectrum_subset_threeColRegion_counterexample {K : Type*} [NormedField K] :
    ¬ (matrixSpectrum (threeRowCounterexampleMatrix : Matrix (Fin 4) (Fin 4) K) ⊆
      ⋃ (j : Fin 4) (k : Fin 4) (l : Fin 4) (_ : j ≠ k ∧ j ≠ l ∧ k ≠ l),
        nonArchThreeColRegion (threeRowCounterexampleMatrix : Matrix (Fin 4) (Fin 4) K) j k l) := by
  have heq : (⋃ (j : Fin 4) (k : Fin 4) (l : Fin 4) (_ : j ≠ k ∧ j ≠ l ∧ k ≠ l),
      nonArchThreeColRegion (threeRowCounterexampleMatrix : Matrix (Fin 4) (Fin 4) K) j k l) =
      (⋃ (j : Fin 4) (k : Fin 4) (l : Fin 4) (_ : j ≠ k ∧ j ≠ l ∧ k ≠ l),
      nonArchThreeRowRegion (threeRowCounterexampleMatrix : Matrix (Fin 4) (Fin 4) K) j k l) := by
    ext z
    simp only [Set.mem_iUnion, mem_nonArchThreeColRegion_iff, mem_nonArchThreeRowRegion_iff,
      offDiagColMax_threeRowCounterexampleMatrix, offDiagRowMax_threeRowCounterexampleMatrix]
  rw [heq]
  exact not_matrixSpectrum_subset_threeRowRegion_counterexample

end ThreeRowCounterexample

/-! ### 2. Shared-Carrier Negated Universal Disproofs at Matrix Order $n = 1$ -/

section DimensionOneDisproofs

private lemma zero_mem_matrixSpectrum_zero_fin_one {K : Type*} [Field K] :
    (0 : K) ∈ matrixSpectrum (0 : Matrix (Fin 1) (Fin 1) K) := by
  rw [zero_mem_matrixSpectrum_iff_not_isUnit, Matrix.isUnit_iff_isUnit_det]
  simp

/-- **Disproof of unguarded classical Brauer oval inclusion at $n = 1$**: without $n \ge 2$,
quantifying over all $n \in \mathbb{N}$ fails at $n = 1$ over any normed field `K` (in particular
over `ℂ`). -/
theorem not_forall_nat_brauer_oval_inclusion (K : Type*) [NormedField K] :
    ¬ (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) K),
      matrixSpectrum A ⊆ ⋃ (j : Fin n) (k : Fin n) (_ : j ≠ k), A.brauerCassiniOval j k) := by
  intro hall
  have hmem := hall 1 0 zero_mem_matrixSpectrum_zero_fin_one
  simp only [Set.mem_iUnion] at hmem
  obtain ⟨j, k, hjk, -⟩ := hmem
  exact hjk (Subsingleton.elim j k)

/-- **Disproof of unguarded classical Ostrowski nonsingularity at $n = 1$**: without $n \ge 2$,
`A = 0 : Matrix (Fin 1) (Fin 1) K` vacuously satisfies the pairwise row condition $j \neq k$ yet
is not invertible. -/
theorem not_forall_nat_ostrowski_nonsingularity (K : Type*) [NormedField K] :
    ¬ (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) K),
      (∀ j k : Fin n, j ≠ k → A.offDiagRowSum j * A.offDiagRowSum k < ‖A j j‖ * ‖A k k‖) →
        IsUnit A) := by
  intro hall
  have hunit : IsUnit (0 : Matrix (Fin 1) (Fin 1) K) :=
    hall 1 0 fun j k hjk ↦ False.elim (hjk (Subsingleton.elim j k))
  exact zero_mem_matrixSpectrum_iff_not_isUnit.mp zero_mem_matrixSpectrum_zero_fin_one hunit

/-- **Disproof of unguarded Non-Archimedean Brauer oval inclusion at $n = 1$**: over any normed
field `K`, universal quantification over all $n \in \mathbb{N}$ fails at $n = 1$. -/
theorem not_forall_nat_nonArch_brauer_oval_inclusion (K : Type*) [NormedField K] :
    ¬ (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) K),
      matrixSpectrum A ⊆ ⋃ (j : Fin n) (k : Fin n) (_ : j ≠ k), nonArchRowOval A j k) := by
  intro hall
  have hmem := hall 1 0 zero_mem_matrixSpectrum_zero_fin_one
  simp only [Set.mem_iUnion] at hmem
  obtain ⟨j, k, hjk, -⟩ := hmem
  exact hjk (Subsingleton.elim j k)

/-- **Disproof of unguarded Li–Li nonsingularity at $n = 1$**: over any normed field `K`,
`0 : Matrix (Fin 1) (Fin 1) K` vacuously satisfies the pairwise condition $j \neq k$ yet is not
invertible. -/
theorem not_forall_nat_liLi_nonsingularity (K : Type*) [NormedField K] :
    ¬ (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) K),
      (∀ j k : Fin n, j ≠ k → offDiagRowMax A j * offDiagRowMax A k < ‖A j j‖ * ‖A k k‖) →
        IsUnit A) := by
  intro hall
  have hunit : IsUnit (0 : Matrix (Fin 1) (Fin 1) K) :=
    hall 1 0 fun j k hjk ↦ False.elim (hjk (Subsingleton.elim j k))
  exact zero_mem_matrixSpectrum_iff_not_isUnit.mp zero_mem_matrixSpectrum_zero_fin_one hunit

/-- Concrete $p$-adic (`ℚ_[p]`) instantiation of the $n = 1$ disproofs for unguarded
Non-Archimedean Brauer oval inclusion and Li–Li nonsingularity. -/
theorem not_forall_nat_nonArch_brauer_and_liLi_padic (p : ℕ) [Fact p.Prime] :
    ¬ (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℚ_[p]),
      matrixSpectrum A ⊆ ⋃ (j : Fin n) (k : Fin n) (_ : j ≠ k), nonArchRowOval A j k) ∧
    ¬ (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℚ_[p]),
      (∀ j k : Fin n, j ≠ k → offDiagRowMax A j * offDiagRowMax A k < ‖A j j‖ * ‖A k k‖) →
        IsUnit A) :=
  ⟨not_forall_nat_nonArch_brauer_oval_inclusion ℚ_[p],
    not_forall_nat_liLi_nonsingularity ℚ_[p]⟩

end DimensionOneDisproofs

/-! ### 3. Concrete $p$-Adic (`ℚ_[p]`) Matrix and Polynomial Witnesses -/

section PadicWitnesses
variable (p : ℕ) [Fact p.Prime]

/-- Concrete $2 \times 2$ $p$-adic matrix $\begin{pmatrix} 0 & 1 \\ p^2 & 0 \end{pmatrix} \in
\mathrm{M}_2(\mathbb{Q}_p)$ witnessing strict refinement of Nica–Sprague disks by non-Archimedean
Brauer ovals. -/
noncomputable def padicStrictRefinementMatrix : Matrix (Fin 2) (Fin 2) ℚ_[p] :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 1 then 1
    else if i = 1 ∧ j = 0 then (p : ℚ_[p]) ^ 2
    else 0

@[simp]
theorem padicStrictRefinementMatrix_apply (i j : Fin 2) :
    padicStrictRefinementMatrix p i j =
      if i = 0 ∧ j = 1 then 1
      else if i = 1 ∧ j = 0 then (p : ℚ_[p]) ^ 2
      else 0 := by rfl

/-- Over $\mathbb{Q}_p$, the union of non-Archimedean Brauer row ovals of
`padicStrictRefinementMatrix p` is a **strict** subset of the union of its Nica–Sprague row disks:
$1 \in \mathbb{Q}_p$ lies in the Nica–Sprague disk union (`‖1‖_p = 1`) but outside the Brauer oval
union (`‖1‖_p^2 = 1 > p^{-2}`). -/
theorem padic_nonArchRowOval_ssubset_nonArchRowDisk :
    (⋃ (j : Fin 2) (k : Fin 2) (_ : j ≠ k),
      nonArchRowOval (padicStrictRefinementMatrix p) j k) ⊂
    ⋃ j : Fin 2, nonArchRowDisk (padicStrictRefinementMatrix p) j := by
  let A := padicStrictRefinementMatrix p
  have hp_lt1 : ‖(p : ℚ_[p])‖ < 1 := Padic.norm_p_lt_one
  have hp_nn : 0 ≤ ‖(p : ℚ_[p])‖ := norm_nonneg _
  have hrow0 : offDiagRowMax A 0 = 1 := by
    apply le_antisymm
    · rw [offDiagRowMax_le_iff]
      refine ⟨zero_le_one, fun k hk ↦ ?_⟩
      fin_cases k
      · exact False.elim (hk rfl)
      · simp [A]
    · have hne : (1 : Fin 2) ≠ 0 := by decide
      simpa [A] using norm_le_offDiagRowMax (A := A) hne
  have hrow1 : offDiagRowMax A 1 = ‖(p : ℚ_[p])‖ ^ 2 := by
    apply le_antisymm
    · rw [offDiagRowMax_le_iff]
      refine ⟨sq_nonneg _, fun k hk ↦ ?_⟩
      fin_cases k
      · simp [A]
      · exact False.elim (hk rfl)
    · have hne : (0 : Fin 2) ≠ 1 := by decide
      simpa [A] using norm_le_offDiagRowMax (A := A) hne
  rw [ssubset_iff_subset_not_subset]
  refine ⟨iUnion_nonArchRowOval_subset_iUnion_nonArchRowDisk A, fun hrev ↦ ?_⟩
  have h1_disk : (1 : ℚ_[p]) ∈ ⋃ j : Fin 2, nonArchRowDisk A j :=
    Set.mem_iUnion.mpr ⟨0, by simp [mem_nonArchRowDisk_iff, hrow0, A]⟩
  have h1_oval := hrev h1_disk
  simp only [Set.mem_iUnion, mem_nonArchRowOval_iff] at h1_oval
  obtain ⟨j, k, hjk, hineq⟩ := h1_oval
  dsimp [A] at hrow0 hrow1
  have hsq_lt : ((p : ℝ) ^ 2)⁻¹ < 1 := by
    rw [← inv_pow, ← Padic.norm_p]
    exact pow_lt_one₀ hp_nn hp_lt1 (by decide)
  fin_cases j
  · fin_cases k
    · exact hjk rfl
    · simp [hrow0, hrow1] at hineq
      linarith
  · fin_cases k
    · simp [hrow0, hrow1] at hineq
      linarith
    · exact hjk rfl

/-- Concrete $2 \times 2$ $p$-adic matrix $\begin{pmatrix} 1 & 1 \\ p & 1 \end{pmatrix} \in
\mathrm{M}_2(\mathbb{Q}_p)$ that fails both row and column Nica–Sprague strict diagonal dominance
yet satisfies the Li–Li pairwise dominance criterion. -/
noncomputable def padicLiLiWitnessMatrix : Matrix (Fin 2) (Fin 2) ℚ_[p] :=
  Matrix.of fun i j ↦
    if i = j then 1
    else if i = 0 ∧ j = 1 then 1
    else (p : ℚ_[p])

@[simp]
theorem padicLiLiWitnessMatrix_apply (i j : Fin 2) :
    padicLiLiWitnessMatrix p i j =
      if i = j then 1
      else if i = 0 ∧ j = 1 then 1
      else (p : ℚ_[p]) := by rfl

/-- Over $\mathbb{Q}_p$, `padicLiLiWitnessMatrix p` fails both row and column Nica–Sprague strict
diagonal dominance (`h_0 = 1 = ‖B_{0,0}‖` and `v_1 = 1 = ‖B_{1,1}‖`), yet satisfies pairwise row
dominance `h_j * h_k < ‖B_{j,j}‖ * ‖B_{k,k}‖` and is therefore invertible by the Li–Li theorem. -/
theorem padic_liLi_unit_not_nicaSprague_diagDom :
    ¬ (∀ j : Fin 2, offDiagRowMax (padicLiLiWitnessMatrix p) j <
        ‖padicLiLiWitnessMatrix p j j‖) ∧
    ¬ (∀ k : Fin 2, offDiagColMax (padicLiLiWitnessMatrix p) k <
        ‖padicLiLiWitnessMatrix p k k‖) ∧
    (∀ j k : Fin 2, j ≠ k →
      offDiagRowMax (padicLiLiWitnessMatrix p) j * offDiagRowMax (padicLiLiWitnessMatrix p) k <
        ‖padicLiLiWitnessMatrix p j j‖ * ‖padicLiLiWitnessMatrix p k k‖) ∧
    IsUnit (padicLiLiWitnessMatrix p) := by
  have instUltra : IsUltrametricDist ℚ_[p] :=
    IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm Padic.nonarchimedean
  let B := padicLiLiWitnessMatrix p
  have hp_lt1 : ‖(p : ℚ_[p])‖ < 1 := Padic.norm_p_lt_one
  have hp_nn : 0 ≤ ‖(p : ℚ_[p])‖ := norm_nonneg _
  have hrow0 : offDiagRowMax B 0 = 1 := by
    apply le_antisymm
    · rw [offDiagRowMax_le_iff]
      refine ⟨zero_le_one, fun k hk ↦ ?_⟩
      fin_cases k
      · exact False.elim (hk rfl)
      · simp [B]
    · have hne : (1 : Fin 2) ≠ 0 := by decide
      simpa [B] using norm_le_offDiagRowMax (A := B) hne
  have hrow1 : offDiagRowMax B 1 = ‖(p : ℚ_[p])‖ := by
    apply le_antisymm
    · rw [offDiagRowMax_le_iff]
      refine ⟨hp_nn, fun k hk ↦ ?_⟩
      fin_cases k
      · simp [B]
      · exact False.elim (hk rfl)
    · have hne : (0 : Fin 2) ≠ 1 := by decide
      simpa [B] using norm_le_offDiagRowMax (A := B) hne
  have hcol1 : offDiagColMax B 1 = 1 := by
    apply le_antisymm
    · rw [offDiagColMax_le_iff]
      refine ⟨zero_le_one, fun j hj ↦ ?_⟩
      fin_cases j
      · simp [B]
      · exact False.elim (hj rfl)
    · have hne : (0 : Fin 2) ≠ 1 := by decide
      simpa [B] using norm_le_offDiagColMax (A := B) hne
  have hliLi : ∀ j k : Fin 2, j ≠ k → offDiagRowMax B j * offDiagRowMax B k <
      ‖B j j‖ * ‖B k k‖ := by
    dsimp [B] at hrow0 hrow1 ⊢
    intro j k hjk
    fin_cases j
    · fin_cases k
      · exact False.elim (hjk rfl)
      · simpa [hrow0, hrow1] using hp_lt1
    · fin_cases k
      · simpa [hrow0, hrow1] using hp_lt1
      · exact False.elim (hjk rfl)
  refine ⟨?_, ?_, hliLi, liLi_nonsingularity_theorem_fin (by decide) (Or.inl hliLi)⟩
  · intro hdom
    have h0 := hdom 0
    simp [hrow0, B] at h0
  · intro hdom
    have h1 := hdom 1
    simp [hcol1, B] at h1

/-- Concrete monic quadratic polynomial $(X - p)(X - p^2) \in \mathbb{Q}_p[X]$ with roots $p$ and
$p^2$ in $\mathbb{Q}_p$. -/
noncomputable def padicQuadraticWitnessPoly : ℚ_[p][X] :=
  (X - C (p : ℚ_[p])) * (X - C ((p : ℚ_[p]) ^ 2))

/-- For `padicQuadraticWitnessPoly p`, every root `lam` in $\mathbb{Q}_p$ satisfies the
non-Archimedean Brauer companion oval bound
`‖lam‖ * ‖lam - (p + p^2)‖ ≤ ‖(p : ℚ_[p])‖ ^ 3`, which strictly excludes $1 \in \mathbb{Q}_p$ even
though $1$ satisfies the Nica–Sprague upper bound `‖(1 : ℚ_[p])‖ ≤ 1`. -/
theorem padic_brauer_poly_strict_refinement :
    (padicQuadraticWitnessPoly p).Monic ∧
    (padicQuadraticWitnessPoly p).natDegree = 2 ∧
    (padicQuadraticWitnessPoly p).IsRoot (p : ℚ_[p]) ∧
    (padicQuadraticWitnessPoly p).IsRoot ((p : ℚ_[p]) ^ 2) ∧
    (∀ lam : ℚ_[p], (padicQuadraticWitnessPoly p).IsRoot lam →
      ‖lam‖ * ‖lam - ((p : ℚ_[p]) + (p : ℚ_[p]) ^ 2)‖ ≤ ‖(p : ℚ_[p])‖ ^ 3) ∧
    ¬ (‖(1 : ℚ_[p])‖ * ‖(1 : ℚ_[p]) - ((p : ℚ_[p]) + (p : ℚ_[p]) ^ 2)‖ ≤
        ‖(p : ℚ_[p])‖ ^ 3) := by
  have instUltra : IsUltrametricDist ℚ_[p] :=
    IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm Padic.nonarchimedean
  let f := padicQuadraticWitnessPoly p
  let a : ℚ_[p] := (p : ℚ_[p]) + (p : ℚ_[p]) ^ 2
  let b : ℚ_[p] := (p : ℚ_[p]) ^ 3
  have hf_exp : f = X ^ 2 - C a * X + C b := by
    dsimp [f, padicQuadraticWitnessPoly, a, b]
    rw [map_add, show (p : ℚ_[p]) ^ 3 = (p : ℚ_[p]) * (p : ℚ_[p]) ^ 2 by ring, map_mul]
    ring
  have hf_monic : f.Monic :=
    (Polynomial.monic_X_sub_C (p : ℚ_[p])).mul (Polynomial.monic_X_sub_C ((p : ℚ_[p]) ^ 2))
  have hf_deg : f.natDegree = 2 := by
    dsimp [f, padicQuadraticWitnessPoly]
    rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _),
      Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C]
  have hc0 : f.coeff 0 = b := by
    rw [hf_exp]
    simp
  have hc1 : f.coeff 1 = -a := by
    rw [hf_exp]
    simp [sq]
  have hroot1 : f.IsRoot (p : ℚ_[p]) := by
    dsimp [f, padicQuadraticWitnessPoly]
    simp [Polynomial.IsRoot.def]
  have hroot2 : f.IsRoot ((p : ℚ_[p]) ^ 2) := by
    dsimp [f, padicQuadraticWitnessPoly]
    simp [Polynomial.IsRoot.def]
  refine ⟨hf_monic, hf_deg, hroot1, hroot2, ?_, ?_⟩
  · intro lam hroot
    have hcol := nonArch_brauer_poly_col_bound hf_monic hf_deg hroot
    rcases hcol with ⟨j, hj, -⟩ | h2 | ⟨j, hj, -⟩ | ⟨j, hj, -⟩
    · simp at hj
    · rw [hc0, hc1] at h2
      dsimp [a, b] at h2
      rw [norm_pow] at h2
      simpa [sub_eq_add_neg] using h2
    · simp at hj
    · simp at hj
  · have hp_lt1 : ‖(p : ℚ_[p])‖ < 1 := Padic.norm_p_lt_one
    have hp_nn : 0 ≤ ‖(p : ℚ_[p])‖ := norm_nonneg _
    have hp3_lt1 : ‖(p : ℚ_[p])‖ ^ 3 < 1 := pow_lt_one₀ hp_nn hp_lt1 (by decide)
    have hsum_lt1 : ‖(p : ℚ_[p]) + (p : ℚ_[p]) ^ 2‖ < 1 := by
      calc
        ‖(p : ℚ_[p]) + (p : ℚ_[p]) ^ 2‖ ≤ max ‖(p : ℚ_[p])‖ ‖(p : ℚ_[p]) ^ 2‖ :=
          Padic.nonarchimedean _ _
        _ < 1 := by
          rw [norm_pow, max_lt_iff]
          exact ⟨hp_lt1, pow_lt_one₀ hp_nn hp_lt1 (by decide)⟩
    have hnorm_one_sub : ‖(1 : ℚ_[p]) - ((p : ℚ_[p]) + (p : ℚ_[p]) ^ 2)‖ = 1 := by
      have heq := Padic.norm_eq_of_norm_sub_lt_right (z1 := 1 - ((p : ℚ_[p]) + (p : ℚ_[p]) ^ 2))
        (z2 := 1)
      have hdiff : (1 : ℚ_[p]) - ((p : ℚ_[p]) + (p : ℚ_[p]) ^ 2) - 1 =
          -((p : ℚ_[p]) + (p : ℚ_[p]) ^ 2) := by ring
      have hlt : ‖(1 : ℚ_[p]) - ((p : ℚ_[p]) + (p : ℚ_[p]) ^ 2) - 1‖ < ‖(1 : ℚ_[p])‖ := by
        rw [hdiff, norm_neg, norm_one]
        exact hsum_lt1
      simpa using heq hlt
    rw [norm_one, one_mul, hnorm_one_sub, not_le]
    exact hp3_lt1

end PadicWitnesses

end Papers.arxiv_2601_04228
