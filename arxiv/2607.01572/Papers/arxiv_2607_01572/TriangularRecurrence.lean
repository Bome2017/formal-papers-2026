module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianxi Mao, Lijie Wang, "The Narayana
   transformation", arXiv:2607.01572, https://arxiv.org/abs/2607.01572v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_01572.NarayanaTransform
public import PaperLib.Analysis.Interlacing.PochhammerTransform
public import PaperLib.Analysis.Interlacing.Basic
public import PaperLib.Combinatorics.Enumerative.Stirling
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Substitution

import Mathlib.Algebra.Algebra.Rat

/-!
# Triangular Matrix Products and the Four-Parameter Recurrence Criterion

Formalizes Section 3 and the proof of Theorem 1.3 from Jianxi Mao and Lijie Wang, *The Narayana
transformation* (`arXiv:2607.01572`): lower-triangular Narayana matrices, row generating
polynomials of triangular matrix products, Brenti's falling-factorial lemma, the Stirling
second-kind exponential generating function and basis transformation, the Su--Yang--Zhang
generalized ascending Pochhammer transformation, and the full proof of the four-parameter
triangular recurrence preservation theorem across Cases 1, 2 (formal partial differential equation,
exponential generating function, and binomial-Stirling expansion), and 3 (generalized ascending
Pochhammer closed form).

## Main declarations

- `narayanaGenMatrix`, `narayanaAMatrix`, `narayanaBMatrix`, `narayanaAMatrix_eq`,
  `narayanaBMatrix_eq`, `rowGenPoly_triMul_eq_basisTransform`, `rowGenPoly_triMul_eq_sum`.
- `brenti_falling_factorial`, `stirlingSecondPoly_egf`,
  `splitsNonpos_stirlingSecondTransform_of_coeff_nonneg`,
  `isNonposRealRooted_stirlingSecondTransform_paper`,
  `coeff_genAscPochhammer_recurrence`, `genAscPochhammer_one_eq_ascPochhammer`,
  `splitsNonpos_nodup_genAscPochhammer_of_coeff_nonneg`,
  `isNonposRealRooted_nodup_genAscPochhammer_paper`.
- `recTriPoly`, `recTriMatrix`, `recTriMatrix_eq_of_recurrence`, `rowGenPoly_recTriMatrix`,
  `rowGenPoly_eq_recTriPoly_of_recurrence`, `recTriPoly_case1_closed_form`, `egfRecTriPoly`,
  `derivative_egfRecTriPoly`, `recTriPoly_case2_egf`, `recTriPoly_eq_sum_stirlingSecondPoly`,
  `recTriPoly_case3_closed_form`, `splitsNonpos_basisTransform_recTriPoly`.
- `splitsNonpos_rowGenPoly_triMul_pow`, `isNonposRealRooted_rowGenPoly_triMul_pow`.

## Source correspondence

- `MW-Narayana.tex` (`arXiv:2607.01572`):
  - Lemma 3.1 (`\ref{mul}`): `rowGenPoly_triMul_eq_sum`, `rowGenPoly_triMul_eq_basisTransform`.
  - Lemma 3.2 (`\ref{SST2}`): `brenti_falling_factorial`, `splitsNonpos_brenti_falling_factorial`.
  - `\eqref{egfs2}` & Corollary 3.3 (`\ref{ST2}`): `stirlingSecondPoly_egf`,
    `splitsNonpos_stirlingSecondTransform_of_coeff_nonneg`,
    `isNonposRealRooted_stirlingSecondTransform_paper`.
  - `L449-458` & Lemma 3.4 (`\ref{ST1}`): `coeff_genAscPochhammer_recurrence`,
    `genAscPochhammer_one_eq_ascPochhammer`,
    `splitsNonpos_nodup_genAscPochhammer_of_coeff_nonneg`,
    `isNonposRealRooted_nodup_genAscPochhammer_paper`.
  - Theorem 1.3 (`\ref{rr}`, `\eqref{recur}`, `\eqref{rec-rgf}`, `\eqref{Bn}`, `L565-567`,
    `\eqref{rec-rgf-2}`, Cases 1–3): `recTriPoly`, `recTriMatrix`,
    `rowGenPoly_eq_recTriPoly_of_recurrence`, `recTriPoly_case1_closed_form`,
    `derivative_egfRecTriPoly`, `recTriPoly_case2_egf`, `recTriPoly_eq_sum_stirlingSecondPoly`,
    `recTriPoly_case3_closed_form`, `splitsNonpos_basisTransform_recTriPoly`,
    `splitsNonpos_rowGenPoly_triMul_pow`, `isNonposRealRooted_rowGenPoly_triMul_pow`.

## Formalization Notes

None.
-/

public section

open Finset Polynomial PaperLib

namespace Papers.arxiv_2607_01572

/-! ### Lower-triangular Narayana matrices -/

section NarayanaMatrices

/-- Coefficient matrix of the generalized Narayana polynomial sequence `{N_{n,m}(X)}_{n ≥ 0}`. -/
noncomputable def narayanaGenMatrix (m : ℕ) : Matrix ℕ ℕ ℝ :=
  Matrix.of (fun n k ↦ narayanaGenCoeff m n k)

lemma narayanaGenMatrix_def (m : ℕ) :
    narayanaGenMatrix m = Matrix.of (fun n k ↦ narayanaGenCoeff m n k) := by rfl

@[simp] lemma narayanaGenMatrix_apply (m n k : ℕ) :
    narayanaGenMatrix m n k = narayanaGenCoeff m n k := by rfl

/-- `narayanaGenMatrix m` is lower triangular. -/
lemma isLowerTriangular_narayanaGenMatrix (m : ℕ) :
    (narayanaGenMatrix m).IsLowerTriangular := fun _ _ hnk ↦
  narayanaGenCoeff_eq_zero_of_lt (OrderDual.toDual_lt_toDual.mp hnk)

/-- The `n`-th row generating polynomial of `narayanaGenMatrix m` is `narayanaGenPoly n m`. -/
lemma rowGenPoly_narayanaGenMatrix_eq (m n : ℕ) :
    Matrix.rowGenPoly (narayanaGenMatrix m) n = narayanaGenPoly n m := by
  rw [Matrix.rowGenPoly_def, narayanaGenPoly_def]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [narayanaGenMatrix_apply]

/-- Type-$A$ Narayana triangle `[N_A(n, k)]_{n,k ≥ 0}`. -/
noncomputable def narayanaAMatrix : Matrix ℕ ℕ ℝ := Matrix.of (fun n k ↦ narayanaA n k)

lemma narayanaAMatrix_def : narayanaAMatrix = Matrix.of (fun n k ↦ narayanaA n k) := by rfl

@[simp] lemma narayanaAMatrix_apply (n k : ℕ) : narayanaAMatrix n k = narayanaA n k := by rfl

/-- `narayanaAMatrix` is lower triangular. -/
lemma isLowerTriangular_narayanaAMatrix : narayanaAMatrix.IsLowerTriangular := fun n k hnk ↦ by
  have hlt : n < k := OrderDual.toDual_lt_toDual.mp hnk
  rw [narayanaAMatrix_apply, narayanaA_def,
    Nat.narayanaNumber_eq_zero_of_lt (by omega : n + 1 < k + 1), Nat.cast_zero]

/-- `narayanaAMatrix` coincides with `narayanaGenMatrix 1`. -/
theorem narayanaAMatrix_eq : narayanaAMatrix = narayanaGenMatrix 1 := by
  ext n k
  rw [narayanaAMatrix_apply, narayanaGenMatrix_apply, ← coeff_narayanaAPoly,
    ← narayanaGenPoly_one_eq_narayanaAPoly, coeff_narayanaGenPoly_eq]

/-- The `n`-th row generating polynomial of `narayanaAMatrix` is `narayanaAPoly n`. -/
lemma rowGenPoly_narayanaAMatrix_eq (n : ℕ) :
    Matrix.rowGenPoly narayanaAMatrix n = narayanaAPoly n := by
  rw [narayanaAMatrix_eq, rowGenPoly_narayanaGenMatrix_eq, narayanaGenPoly_one_eq_narayanaAPoly]

/-- Type-$B$ Narayana triangle `[N_B(n, k)]_{n,k ≥ 0}`. -/
def narayanaBMatrix : Matrix ℕ ℕ ℝ := Matrix.of (fun n k ↦ narayanaB n k)

lemma narayanaBMatrix_def : narayanaBMatrix = Matrix.of (fun n k ↦ narayanaB n k) := by rfl

@[simp] lemma narayanaBMatrix_apply (n k : ℕ) : narayanaBMatrix n k = narayanaB n k := by rfl

/-- `narayanaBMatrix` is lower triangular. -/
lemma isLowerTriangular_narayanaBMatrix : narayanaBMatrix.IsLowerTriangular := fun _ _ hnk ↦
  narayanaB_eq_zero_of_lt (OrderDual.toDual_lt_toDual.mp hnk)

/-- `narayanaBMatrix` coincides with `narayanaGenMatrix 0`. -/
theorem narayanaBMatrix_eq : narayanaBMatrix = narayanaGenMatrix 0 := by
  ext n k
  rw [narayanaBMatrix_apply, narayanaGenMatrix_apply, ← coeff_narayanaBPoly,
    ← narayanaGenPoly_zero_eq_narayanaBPoly, coeff_narayanaGenPoly_eq]

/-- The `n`-th row generating polynomial of `narayanaBMatrix` is `narayanaBPoly n`. -/
lemma rowGenPoly_narayanaBMatrix_eq (n : ℕ) :
    Matrix.rowGenPoly narayanaBMatrix n = narayanaBPoly n := by
  rw [narayanaBMatrix_eq, rowGenPoly_narayanaGenMatrix_eq, narayanaGenPoly_zero_eq_narayanaBPoly]

end NarayanaMatrices

/-! ### Row generating polynomials of triangular matrix products -/

section MatrixProducts

/-- Row generating polynomial of `triMul M B` expressed via the basis transformation induced by
`B`. -/
theorem rowGenPoly_triMul_eq_basisTransform {R : Type*} [Semiring R] (M B : Matrix ℕ ℕ R)
    (n : ℕ) :
    Matrix.rowGenPoly (Matrix.triMul M B) n =
      basisTransform (Matrix.rowGenPoly B) (Matrix.rowGenPoly M n) :=
  Matrix.rowGenPoly_triMul M B n

/-- Row generating polynomial expansion `C_n(X) = ∑_{k=0}^n M(n, k) B_k(X)` for `C = M * B`. -/
theorem rowGenPoly_triMul_eq_sum {R : Type*} [Semiring R] (M B : Matrix ℕ ℕ R) (n : ℕ) :
    Matrix.rowGenPoly (Matrix.triMul M B) n =
      ∑ k ∈ range (n + 1), C (M n k) * Matrix.rowGenPoly B k := by
  have hdeg : (Matrix.rowGenPoly M n).natDegree ≤ n :=
    natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
      rw [Matrix.coeff_rowGenPoly, ite_eq_right (by omega : ¬ k ≤ n)]
  rw [rowGenPoly_triMul_eq_basisTransform, basisTransform_def]
  have hsub := Finset.sum_subset (s₁ := (Matrix.rowGenPoly M n).support) (s₂ := range (n + 1))
    (f := fun k ↦ C ((Matrix.rowGenPoly M n).coeff k) * Matrix.rowGenPoly B k)
    (fun k hk ↦ mem_range.mpr (Nat.lt_succ_of_le ((le_natDegree_of_mem_supp k hk).trans hdeg)))
    fun k _ hk ↦ by rw [notMem_support_iff.mp hk, map_zero, zero_mul]
  refine hsub.trans (Finset.sum_congr rfl fun k hk ↦ ?_)
  rw [Matrix.coeff_rowGenPoly, ite_eq_left (Nat.lt_succ_iff.mp (mem_range.mp hk))]

private lemma natDegree_and_leadingCoeff_pos_basisTransform {B : ℕ → ℝ[X]}
    (hB : ∀ k, (B k).natDegree = k ∧ 0 < (B k).leadingCoeff)
    {p : ℝ[X]} (hp : 0 < p.leadingCoeff) :
    (basisTransform B p).natDegree = p.natDegree ∧ 0 < (basisTransform B p).leadingCoeff := by
  set d := p.natDegree
  have hsum : basisTransform B p =
      (∑ k ∈ range d, C (p.coeff k) * B k) + C (p.coeff d) * B d := by
    rw [basisTransform_eq_sum, Finset.sum_range_succ]
  set lo : ℝ[X] := ∑ k ∈ range d, C (p.coeff k) * B k
  set hi : ℝ[X] := C (p.coeff d) * B d
  have hp_d : p.coeff d ≠ 0 := hp.ne'
  have hBd_ne : B d ≠ 0 := leadingCoeff_ne_zero.mp (hB d).2.ne'
  have hhi_ne : hi ≠ 0 := mul_ne_zero (C_ne_zero.mpr hp_d) hBd_ne
  have hhi_deg : hi.natDegree = d := by
    rw [show hi = C (p.coeff d) * B d from rfl, natDegree_C_mul hp_d, (hB d).1]
  have hhi_lc : 0 < hi.leadingCoeff := by
    rw [show hi = C (p.coeff d) * B d from rfl, leadingCoeff_mul, leadingCoeff_C]
    exact mul_pos hp (hB d).2
  have hlo_deg : lo.degree < hi.degree := by
    rw [degree_eq_natDegree hhi_ne, hhi_deg, degree_lt_iff_coeff_zero]
    intro m hm
    rw [show lo = ∑ k ∈ range d, C (p.coeff k) * B k from rfl, finsetSum_coeff]
    exact Finset.sum_eq_zero fun k hk ↦ by
      have hkm : (B k).natDegree < m := by rw [(hB k).1]; exact (mem_range.mp hk).trans_le hm
      rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt hkm, mul_zero]
  exact ⟨by rw [hsum, add_comm lo hi, natDegree_add_eq_left_of_degree_lt hlo_deg, hhi_deg],
    by rw [hsum, leadingCoeff_add_of_degree_lt hlo_deg]; exact hhi_lc⟩

/-- If all rows of `M` are `IsNonposRealRooted`, each row `B_k` of `B` has `natDegree = k` with
strictly positive leading coefficient, and `basisTransform (rowGenPoly B)` preserves
`SplitsNonpos`, then all rows of `triMul M B` are `IsNonposRealRooted`. -/
lemma isNonposRealRooted_rowGenPoly_triMul_of_basisTransform {M B : Matrix ℕ ℕ ℝ}
    (hM_rr : ∀ k, (Matrix.rowGenPoly M k).IsNonposRealRooted)
    (hB_deg : ∀ k, (Matrix.rowGenPoly B k).natDegree = k ∧
      0 < (Matrix.rowGenPoly B k).leadingCoeff)
    (hB_pres : ∀ ⦃p : ℝ[X]⦄, p.SplitsNonpos →
      (basisTransform (Matrix.rowGenPoly B) p).SplitsNonpos)
    (n : ℕ) :
    (Matrix.rowGenPoly (Matrix.triMul M B) n).IsNonposRealRooted := by
  rw [rowGenPoly_triMul_eq_basisTransform]
  exact (splitsNonpos_iff_isNonposRealRooted_of_pos
    (natDegree_and_leadingCoeff_pos_basisTransform hB_deg (hM_rr n).leadingCoeff_pos).2).mp
    (hB_pres (hM_rr n).splitsNonpos)

end MatrixProducts

/-! ### Brenti's falling-factorial lemma, Stirling EGF, and Su--Yang--Zhang's lemma -/

section StirlingAndPochhammer

private lemma monomialToDesc_sum_C_mul_X_pow (a : ℕ → ℝ) (n : ℕ) :
    monomialToDesc (∑ k ∈ range (n + 1), C (a k) * X ^ k) =
      ∑ k ∈ range (n + 1), C (a k) * descPochhammer ℝ k := by
  rw [monomialToDesc_def, map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [basisTransform_C_mul_X_pow]

/-- If `∑_{k=0}^n a_k ⟨X⟩_k` is nonpositive real-rooted, then `∑_{k=0}^n a_k X^k` is also
nonpositive real-rooted. -/
theorem brenti_falling_factorial (a : ℕ → ℝ) (n : ℕ)
    (hf : (∑ k ∈ range (n + 1), C (a k) * descPochhammer ℝ k).IsNonposRealRooted) :
    (∑ k ∈ range (n + 1), C (a k) * X ^ k).IsNonposRealRooted := by
  have hres := isNonposRealRooted_descToMonomial (monomialToDesc_sum_C_mul_X_pow a n ▸ hf)
  rwa [descToMonomial_monomialToDesc] at hres

/-- `SplitsNonpos` version of Brenti's falling-factorial lemma. -/
theorem splitsNonpos_brenti_falling_factorial (a : ℕ → ℝ) (n : ℕ)
    (hf : (∑ k ∈ range (n + 1), C (a k) * descPochhammer ℝ k).SplitsNonpos) :
    (∑ k ∈ range (n + 1), C (a k) * X ^ k).SplitsNonpos := by
  have hres := splitsNonpos_descToMonomial (monomialToDesc_sum_C_mul_X_pow a n ▸ hf)
  rwa [descToMonomial_monomialToDesc] at hres

/-- Exponential generating function `∑_{n ≥ 0} S_{n,2}(X) Z^n / n! = exp(X (e^Z - 1))`. -/
theorem stirlingSecondPoly_egf :
    PowerSeries.mk (fun n ↦ C ((n.factorial : ℝ)⁻¹) * stirlingSecondPoly ℝ n) =
      (PowerSeries.exp ℝ[X]).subst (PowerSeries.C X * (PowerSeries.exp ℝ[X] - 1)) := by
  simpa [one_div] using PowerSeries.hasGenFun_stirlingSecondPoly ℝ

/-- If `p ∈ ℝ_{≥ 0}[X]` splits over `ℝ`, then `∑_{k=0}^{deg p} coeff p k * S_{k,2}(X)` splits
with nonpositive roots. -/
theorem splitsNonpos_stirlingSecondTransform_of_coeff_nonneg {p : ℝ[X]}
    (hp_splits : p.Splits) (hp_coeff : ∀ k, 0 ≤ p.coeff k) :
    (∑ k ∈ range (p.natDegree + 1), C (p.coeff k) * stirlingSecondPoly ℝ k).SplitsNonpos := by
  rw [← basisTransform_eq_sum]
  exact splitsNonpos_stirlingSecondTransform
    (splitsNonpos_of_splits_of_coeff_nonneg hp_splits hp_coeff)

/-- If `p ∈ ℝ_{≥ 0}[X]` is nonzero and splits over `ℝ`, then
`∑_{k=0}^{deg p} coeff p k * S_{k,2}(X)` is nonpositive real-rooted. -/
theorem isNonposRealRooted_stirlingSecondTransform_paper {p : ℝ[X]}
    (hp_ne : p ≠ 0) (hp_splits : p.Splits) (hp_coeff : ∀ k, 0 ≤ p.coeff k) :
    (∑ k ∈ range (p.natDegree + 1), C (p.coeff k) * stirlingSecondPoly ℝ k).IsNonposRealRooted := by
  rw [← basisTransform_eq_sum]
  exact isNonposRealRooted_stirlingSecondTransform
    (IsPosLeadRealRooted.isNonposRealRooted_of_coeff_nonneg
      ⟨hp_splits, leadingCoeff_pos_of_coeff_nonneg hp_ne hp_coeff⟩ hp_coeff)

/-- `SplitsNonpos` version of the Stirling second-kind transformation preservation theorem. -/
theorem splitsNonpos_stirlingSecondTransform_paper {p : ℝ[X]} (hp : p.SplitsNonpos) :
    (∑ k ∈ range (p.natDegree + 1), C (p.coeff k) * stirlingSecondPoly ℝ k).SplitsNonpos := by
  rw [← basisTransform_eq_sum]
  exact splitsNonpos_stirlingSecondTransform hp

/-- Recurrence relation for coefficients of the generalized ascending Pochhammer polynomial
`(X | μ)_n`. -/
theorem coeff_genAscPochhammer_recurrence {R : Type*} [CommSemiring R] (μ : R) (n k : ℕ) :
    (genAscPochhammer R μ (n + 1)).coeff k =
      (if k = 0 then 0 else (genAscPochhammer R μ n).coeff (k - 1)) +
        (n : R) * μ * (genAscPochhammer R μ n).coeff k := by
  rw [genAscPochhammer_succ, mul_add, coeff_add, coeff_mul_C]
  cases k <;> simp [mul_comm]

/-- Specialization `(X | 1)_n = X^{\overline{n}}` linking `genAscPochhammer` to `ascPochhammer`. -/
lemma genAscPochhammer_one_eq_ascPochhammer (R : Type*) [Semiring R] (n : ℕ) :
    genAscPochhammer R 1 n = ascPochhammer R n := by
  induction n with
  | zero => simp [genAscPochhammer_zero]
  | succ n ih =>
    rw [genAscPochhammer_succ, ascPochhammer_succ_right, ih, mul_one, C_eq_natCast]

private lemma natDegree_and_leadingCoeff_genAscPochhammer (μ : ℝ) (k : ℕ) :
    (genAscPochhammer ℝ μ k).natDegree = k ∧ (genAscPochhammer ℝ μ k).leadingCoeff = 1 := by
  induction k with
  | zero => simp [genAscPochhammer_zero]
  | succ k ih =>
    have hk_ne : genAscPochhammer ℝ μ k ≠ 0 :=
      leadingCoeff_ne_zero.mp (by rw [ih.2]; exact one_ne_zero)
    rw [genAscPochhammer_succ]
    refine ⟨?_, ?_⟩
    · rw [natDegree_mul hk_ne (X_add_C_ne_zero _), ih.1, natDegree_X_add_C]
    · rw [leadingCoeff_mul, ih.2, (monic_X_add_C _).leadingCoeff, mul_one]

/-- If `μ > 0` and `p ∈ ℝ_{≥ 0}[X]` splits over `ℝ`, then
`∑_{k=0}^{deg p} coeff p k * (X | μ)_k` splits with simple nonpositive roots. -/
theorem splitsNonpos_nodup_genAscPochhammer_of_coeff_nonneg {μ : ℝ} (hμ : 0 < μ) {p : ℝ[X]}
    (hp_splits : p.Splits) (hp_coeff : ∀ k, 0 ≤ p.coeff k) :
    (∑ k ∈ range (p.natDegree + 1), C (p.coeff k) * genAscPochhammer ℝ μ k).SplitsNonpos ∧
      (∑ k ∈ range (p.natDegree + 1), C (p.coeff k) * genAscPochhammer ℝ μ k).roots.Nodup := by
  rw [← basisTransform_eq_sum]
  exact splitsNonpos_nodup_genAscPochhammerTransform hμ
    (splitsNonpos_of_splits_of_coeff_nonneg hp_splits hp_coeff)

/-- If `μ > 0` and `p ∈ ℝ_{≥ 0}[X]` is nonzero and splits over `ℝ`, then
`∑_{k=0}^{deg p} coeff p k * (X | μ)_k` is nonpositive real-rooted with simple roots. -/
theorem isNonposRealRooted_nodup_genAscPochhammer_paper {μ : ℝ} (hμ : 0 < μ) {p : ℝ[X]}
    (hp_ne : p ≠ 0) (hp_splits : p.Splits) (hp_coeff : ∀ k, 0 ≤ p.coeff k) :
    (∑ k ∈ range (p.natDegree + 1), C (p.coeff k) * genAscPochhammer ℝ μ k).IsNonposRealRooted ∧
      (∑ k ∈ range (p.natDegree + 1), C (p.coeff k) * genAscPochhammer ℝ μ k).roots.Nodup := by
  rw [← basisTransform_eq_sum]
  obtain ⟨hspl, hnd⟩ := splitsNonpos_nodup_genAscPochhammerTransform hμ
    (splitsNonpos_of_splits_of_coeff_nonneg hp_splits hp_coeff)
  have hpos := (natDegree_and_leadingCoeff_pos_basisTransform
    (fun k ↦ ⟨(natDegree_and_leadingCoeff_genAscPochhammer μ k).1,
      (natDegree_and_leadingCoeff_genAscPochhammer μ k).2 ▸ one_pos⟩)
    (leadingCoeff_pos_of_coeff_nonneg hp_ne hp_coeff)).2
  exact ⟨(splitsNonpos_iff_isNonposRealRooted_of_pos hpos).mp hspl, hnd⟩

end StirlingAndPochhammer

/-! ### Four-parameter triangular recurrence, formal PDE, EGF, and preservation theorem -/

section FourParameterRecurrence

/-- Row generating polynomial sequence `B_n(X)` satisfying the 4-parameter recurrence
`B_{n+1}(X) = (a X + c n + d) B_n(X) + b X B'_n(X)` with `B_0(X) = 1`. -/
noncomputable def recTriPoly (a b c d : ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | n + 1 => (C a * X + C (c * (n : ℝ) + d)) * recTriPoly a b c d n +
      C b * X * (recTriPoly a b c d n).derivative

lemma recTriPoly_def (a b c d : ℝ) (n : ℕ) : recTriPoly a b c d n = Nat.rec 1 (fun k p ↦
    (C a * X + C (c * (k : ℝ) + d)) * p + C b * X * p.derivative) n := by
  induction n with | zero => rfl | succ n ih => simp [recTriPoly, ih]

@[simp] lemma recTriPoly_zero (a b c d : ℝ) : recTriPoly a b c d 0 = 1 := by rfl

/-- Step recurrence `B_{n+1}(X) = (a X + c n + d) B_n(X) + b X B'_n(X)` for `recTriPoly`. -/
lemma recTriPoly_succ (a b c d : ℝ) (n : ℕ) : recTriPoly a b c d (n + 1) =
    (C a * X + C (c * (n : ℝ) + d)) * recTriPoly a b c d n +
      C b * X * (recTriPoly a b c d n).derivative := by rfl

/-- The 4-parameter infinite lower-triangular matrix `B(n, k)` satisfying
`B(n+1, k) = a B(n, k-1) + (b k + c n + d) B(n, k)` with `B(0, 0) = 1`. -/
def recTriMatrix (a b c d : ℝ) : Matrix ℕ ℕ ℝ :=
  Matrix.of (Nat.rec (fun k ↦ if k = 0 then 1 else 0) (fun n prev k ↦ match k with
    | 0 => (c * (n : ℝ) + d) * prev 0
    | k + 1 => a * prev k + (b * ((k : ℝ) + 1) + c * (n : ℝ) + d) * prev (k + 1)))

lemma recTriMatrix_def (a b c d : ℝ) : recTriMatrix a b c d = Matrix.of
    (Nat.rec (fun k ↦ if k = 0 then 1 else 0) (fun n prev k ↦ match k with
      | 0 => (c * (n : ℝ) + d) * prev 0
      | k + 1 => a * prev k + (b * ((k : ℝ) + 1) + c * (n : ℝ) + d) * prev (k + 1))) := by rfl

@[simp] lemma recTriMatrix_zero_zero (a b c d : ℝ) : recTriMatrix a b c d 0 0 = 1 := by rfl

@[simp] lemma recTriMatrix_zero_succ (a b c d : ℝ) (k : ℕ) :
    recTriMatrix a b c d 0 (k + 1) = 0 := by rfl

/-- Column-zero recurrence for `recTriMatrix`. -/
lemma recTriMatrix_succ_zero (a b c d : ℝ) (n : ℕ) :
    recTriMatrix a b c d (n + 1) 0 = (c * (n : ℝ) + d) * recTriMatrix a b c d n 0 := by rfl

/-- Positive-column recurrence for `recTriMatrix`. -/
lemma recTriMatrix_succ_succ (a b c d : ℝ) (n k : ℕ) :
    recTriMatrix a b c d (n + 1) (k + 1) = a * recTriMatrix a b c d n k +
      (b * ((k : ℝ) + 1) + c * (n : ℝ) + d) * recTriMatrix a b c d n (k + 1) := by rfl

/-- `recTriMatrix a b c d` is lower triangular. -/
lemma recTriMatrix_isLowerTriangular (a b c d : ℝ) : (recTriMatrix a b c d).IsLowerTriangular := by
  intro n k hnk; have hlt : n < k := OrderDual.toDual_lt_toDual.mp hnk
  induction n generalizing k with
  | zero => obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hlt; simp
  | succ n ih => cases k with | zero => omega | succ k =>
      rw [recTriMatrix_succ_succ, ih (OrderDual.toDual_lt_toDual.mpr (by omega)) (by omega),
        ih (OrderDual.toDual_lt_toDual.mpr (by omega)) (by omega), mul_zero, mul_zero, add_zero]

/-- Uniqueness of `recTriMatrix a b c d` from lower triangularity, `B 0 0 = 1`, and the entry
recurrence on `k ≤ n + 1`. -/
theorem recTriMatrix_eq_of_recurrence {B : Matrix ℕ ℕ ℝ} (hB_tri : B.IsLowerTriangular)
    (hB00 : B 0 0 = 1) (a b c d : ℝ)
    (hB_rec : ∀ n k, k ≤ n + 1 → B (n + 1) k =
      (if k = 0 then 0 else a * B n (k - 1)) + (b * (k : ℝ) + c * (n : ℝ) + d) * B n k) :
    B = recTriMatrix a b c d := by
  ext n k; induction n generalizing k with
  | zero => cases k with
    | zero => exact hB00
    | succ k =>
      rw [hB_tri (OrderDual.toDual_lt_toDual.mpr (Nat.zero_lt_succ k)), recTriMatrix_zero_succ]
  | succ n ih =>
    by_cases hkn : k ≤ n + 1
    · cases k with
      | zero => rw [hB_rec n 0 (Nat.zero_le _), ite_eq_left rfl, zero_add, Nat.cast_zero, mul_zero,
          zero_add, recTriMatrix_succ_zero, ih 0]
      | succ k => rw [hB_rec n (k + 1) hkn, ite_eq_right (Nat.succ_ne_zero k), Nat.add_sub_cancel,
          Nat.cast_succ, recTriMatrix_succ_succ, ih k, ih (k + 1)]
    · have hlt : n + 1 < k := Nat.lt_of_not_ge hkn
      rw [hB_tri (OrderDual.toDual_lt_toDual.mpr hlt),
        recTriMatrix_isLowerTriangular a b c d (OrderDual.toDual_lt_toDual.mpr hlt)]

/-- The `n`-th row generating polynomial of `recTriMatrix a b c d` equals `recTriPoly a b c d n`. -/
theorem rowGenPoly_recTriMatrix (a b c d : ℝ) (n : ℕ) :
    Matrix.rowGenPoly (recTriMatrix a b c d) n = recTriPoly a b c d n := by
  induction n with | zero => simp [Matrix.rowGenPoly_def] | succ n ih =>
    rw [recTriPoly_succ, ← ih]; ext k
    rw [Matrix.coeff_rowGenPoly_of_isLowerTriangular (recTriMatrix_isLowerTriangular a b c d)]
    have hsplit : (C a * X + C (c * (n : ℝ) + d)) * Matrix.rowGenPoly (recTriMatrix a b c d) n =
        C a * (X * Matrix.rowGenPoly (recTriMatrix a b c d) n) +
          C (c * (n : ℝ) + d) * Matrix.rowGenPoly (recTriMatrix a b c d) n := by ring
    cases k with
    | zero => rw [recTriMatrix_succ_zero, hsplit]; simp
        [Matrix.coeff_rowGenPoly_of_isLowerTriangular (recTriMatrix_isLowerTriangular a b c d)]
    | succ k => rw [recTriMatrix_succ_succ, hsplit]; simp only [coeff_add, mul_assoc, coeff_C_mul,
        coeff_X_mul, coeff_derivative,
        Matrix.coeff_rowGenPoly_of_isLowerTriangular (recTriMatrix_isLowerTriangular a b c d)]; ring

/-- If `B` is lower triangular with `B 0 0 = 1` and satisfies the 4-parameter recurrence for
`1 ≤ n` and `k ≤ n`, then its row generating polynomials equal `recTriPoly a b c d n`. -/
theorem rowGenPoly_eq_recTriPoly_of_recurrence {B : Matrix ℕ ℕ ℝ}
    (hB_tri : B.IsLowerTriangular) (hB00 : B 0 0 = 1) (a b c d : ℝ)
    (hB_rec : ∀ n k, 1 ≤ n → k ≤ n →
      B n k = (if k = 0 then 0 else a * B (n - 1) (k - 1)) +
        (b * (k : ℝ) + c * ((n - 1 : ℕ) : ℝ) + d) * B (n - 1) k)
    (n : ℕ) :
    Matrix.rowGenPoly B n = recTriPoly a b c d n := by
  have hB_eq : B = recTriMatrix a b c d :=
    recTriMatrix_eq_of_recurrence hB_tri hB00 a b c d fun m k hk ↦ by
      simpa using hB_rec (m + 1) k (Nat.succ_pos m) hk
  rw [hB_eq, rowGenPoly_recTriMatrix]

/-- Case 1 (`b = 0, c = 0`) of the recurrence: `recTriPoly a 0 0 d n = (a X + d)^n`. -/
theorem recTriPoly_case1_closed_form (a d : ℝ) (n : ℕ) :
    recTriPoly a 0 0 d n = (C a * X + C d) ^ n := by
  induction n with
  | zero => simp [recTriPoly_zero]
  | succ n ih =>
    rw [recTriPoly_succ, ih, zero_mul, zero_add, map_zero, zero_mul, zero_mul, add_zero,
      pow_succ']

private lemma recTriPoly_eq_basisTransform {a b d : ℝ} (hb : b ≠ 0) (n : ℕ) :
    recTriPoly a b 0 d n =
      (basisTransform (stirlingSecondPoly ℝ) ((C b * X + C d) ^ n)).comp (C (a / b) * X) := by
  have hba : C b * C (a / b) = C a := by rw [← C_mul, mul_div_cancel₀ _ hb]
  have hstep : ∀ p : ℝ[X],
      (basisTransform (stirlingSecondPoly ℝ) ((C b * X + C d) * p)).comp (C (a / b) * X) =
      (C a * X + C d) * (basisTransform (stirlingSecondPoly ℝ) p).comp (C (a / b) * X) +
        C b * X * ((basisTransform (stirlingSecondPoly ℝ) p).comp (C (a / b) * X)).derivative := by
    intro p; induction p using Polynomial.induction_on' with
    | add p q ihp ihq => simp only [mul_add, map_add, add_comp]; rw [ihp, ihq]; ring
    | monomial k r =>
      rw [← C_mul_X_pow_eq_monomial, show (C b * X + C d) * (C r * X ^ k) =
          C (r * b) * X ^ (k + 1) + C (r * d) * X ^ k by simp only [C_mul, pow_succ']; ring,
        map_add, basisTransform_C_mul_X_pow, basisTransform_C_mul_X_pow, basisTransform_C_mul_X_pow,
        stirlingSecondPoly_succ]
      simp only [add_comp, mul_comp, C_comp, X_comp, derivative_comp, derivative_mul, derivative_C,
        zero_mul, zero_add, derivative_X, mul_one, C_mul]
      calc C r * C b * (C (a / b) * X * ((stirlingSecondPoly ℝ k).comp (C (a / b) * X) +
            (derivative (stirlingSecondPoly ℝ k)).comp (C (a / b) * X))) +
          C r * C d * (stirlingSecondPoly ℝ k).comp (C (a / b) * X)
          = (C b * C (a / b)) * X * C r * ((stirlingSecondPoly ℝ k).comp (C (a / b) * X) +
              (derivative (stirlingSecondPoly ℝ k)).comp (C (a / b) * X)) +
            C d * (C r * (stirlingSecondPoly ℝ k).comp (C (a / b) * X)) := by ring
        _ = (C a * X + C d) * (C r * (stirlingSecondPoly ℝ k).comp (C (a / b) * X)) +
            (C b * C (a / b)) * X * (C r * (derivative (stirlingSecondPoly ℝ k)).comp
              (C (a / b) * X)) := by rw [hba]; ring
        _ = _ := by rw [← hba]; ring
  induction n with
  | zero =>
    rw [recTriPoly_zero, pow_zero, show basisTransform (stirlingSecondPoly ℝ) 1 = 1 from by
      simpa using basisTransform_X_pow (stirlingSecondPoly ℝ) 0, one_comp]
  | succ n ih => simp only [recTriPoly_succ, zero_mul, zero_add, ih, pow_succ', hstep]

/-- Explicit expansion of `recTriPoly a b 0 d n` in terms of `stirlingSecondPoly` when `b ≠ 0`. -/
theorem recTriPoly_eq_sum_stirlingSecondPoly {a b d : ℝ} (hb : b ≠ 0) (n : ℕ) :
    recTriPoly a b 0 d n = ∑ m ∈ range (n + 1),
      C ((n.choose m : ℝ) * d ^ (n - m) * b ^ m) *
        (stirlingSecondPoly ℝ m).comp (C (a / b) * X) := by
  rw [recTriPoly_eq_basisTransform hb, add_pow]
  simp_rw [map_sum, mul_pow, show ∀ m, (C b ^ m * X ^ m) * C d ^ (n - m) * (n.choose m : ℝ[X]) =
      C ((n.choose m : ℝ) * d ^ (n - m) * b ^ m) * X ^ m from fun m ↦ by
    simp only [← C_pow, ← C_eq_natCast, C_mul]; ring,
    basisTransform_C_mul_X_pow, Polynomial.sum_comp, mul_comp, C_comp]

/-- Exponential generating series `F(X, Z) = ∑_{n ≥ 0} B_n(X) Z^n / n!` of `recTriPoly a b c d`. -/
noncomputable def egfRecTriPoly (a b c d : ℝ) : PowerSeries ℝ[X] :=
  PowerSeries.mk fun n ↦ C ((n.factorial : ℝ)⁻¹) * recTriPoly a b c d n

lemma egfRecTriPoly_def (a b c d : ℝ) :
    egfRecTriPoly a b c d =
      PowerSeries.mk fun n ↦ C ((n.factorial : ℝ)⁻¹) * recTriPoly a b c d n := by rfl

/-- Formal partial differential equation satisfied by `F(X, Z) = egfRecTriPoly a b 0 d`:
`∂_Z F = (a X + d) F + b X ∂_X F` with initial value `F(X, 0) = 1`. -/
theorem derivative_egfRecTriPoly (a b d : ℝ) :
    PowerSeries.constantCoeff (egfRecTriPoly a b 0 d) = 1 ∧
      PowerSeries.derivative (egfRecTriPoly a b 0 d) =
        PowerSeries.C (C a * X + C d) * egfRecTriPoly a b 0 d +
          PowerSeries.C (C b * X) *
            PowerSeries.mk (fun n ↦
              (PowerSeries.coeff n (egfRecTriPoly a b 0 d)).derivative) := by
  refine ⟨by rw [← PowerSeries.coeff_zero_eq_constantCoeff, egfRecTriPoly_def]; simp, ?_⟩
  refine PowerSeries.ext fun n ↦ ?_
  rw [PowerSeries.coeff_derivative, egfRecTriPoly_def, PowerSeries.coeff_mk, recTriPoly_succ,
    zero_mul, zero_add, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_mk, derivative_C_mul]
  have hfac : (((n + 1).factorial : ℝ)⁻¹) * ((n : ℝ) + 1) = (n.factorial : ℝ)⁻¹ := by
    have h1 : ((n + 1).factorial : ℝ) = ((n : ℝ) + 1) * (n.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ n
    have hn : (n.factorial : ℝ) ≠ 0 := by positivity
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    rw [h1]; field_simp [hn, hn1]
  have hcast : ((n : ℝ[X]) + 1) = C ((n : ℝ) + 1) := by simp [C_add]
  rw [hcast, mul_right_comm, ← C_mul, hfac]
  ring

private lemma subst_exp_add {A : Type*} [CommRing A] [Algebra ℚ A] {f g : PowerSeries A}
    (hf0 : PowerSeries.constantCoeff f = 0) (hg0 : PowerSeries.constantCoeff g = 0) :
    (PowerSeries.exp A).subst (f + g) =
      (PowerSeries.exp A).subst f * (PowerSeries.exp A).subst g := by
  have : HasUniqueDiv A := .of_module_rat A
  have hf := PowerSeries.HasSubst.of_constantCoeff_zero' hf0
  have hg := PowerSeries.HasSubst.of_constantCoeff_zero' hg0
  have hfg := hf.add hg
  have hfg0 : PowerSeries.constantCoeff (f + g) = 0 := by rw [map_add, hf0, hg0, add_zero]
  have hn0 : PowerSeries.constantCoeff (-(f + g)) = 0 := by rw [map_neg, hfg0, neg_zero]
  have hn := PowerSeries.HasSubst.of_constantCoeff_zero' hn0
  have hd : ∀ {u : PowerSeries A}, PowerSeries.HasSubst u →
      PowerSeries.derivative ((PowerSeries.exp A).subst u) =
        (PowerSeries.exp A).subst u * PowerSeries.derivative u := fun hu ↦ by
    rw [PowerSeries.derivative_subst hu, PowerSeries.derivative_exp]
  have hc1 : ∀ {u : PowerSeries A}, PowerSeries.constantCoeff u = 0 →
      PowerSeries.constantCoeff ((PowerSeries.exp A).subst u) = 1 := fun hu ↦ by
    rw [PowerSeries.constantCoeff_eq, PowerSeries.constantCoeff_subst_of_constantCoeff_zero
      (by rwa [← PowerSeries.constantCoeff_eq])]; simp
  have hP1 : (PowerSeries.exp A).subst f * (PowerSeries.exp A).subst g *
      (PowerSeries.exp A).subst (-(f + g)) = 1 := PowerSeries.derivative.ext
    (by rw [Derivation.leibniz, Derivation.leibniz, hd hf, hd hg, hd hn, map_neg, map_add,
        PowerSeries.derivative_one]; simp only [smul_eq_mul]; ring)
    (by rw [map_mul, map_mul, hc1 hf0, hc1 hg0, hc1 hn0, map_one, mul_one, mul_one])
  have hQ1 : (PowerSeries.exp A).subst (f + g) * (PowerSeries.exp A).subst (-(f + g)) = 1 :=
    PowerSeries.derivative.ext
      (by rw [Derivation.leibniz, hd hfg, hd hn, map_neg, PowerSeries.derivative_one]
          simp only [smul_eq_mul]; ring)
      (by rw [map_mul, hc1 hfg0, hc1 hn0, map_one, mul_one])
  calc (PowerSeries.exp A).subst (f + g)
      = (PowerSeries.exp A).subst (f + g) * ((PowerSeries.exp A).subst f *
          (PowerSeries.exp A).subst g * (PowerSeries.exp A).subst (-(f + g))) := by
            rw [hP1, mul_one]
    _ = ((PowerSeries.exp A).subst (f + g) * (PowerSeries.exp A).subst (-(f + g))) *
          ((PowerSeries.exp A).subst f * (PowerSeries.exp A).subst g) := by ring
    _ = (PowerSeries.exp A).subst f * (PowerSeries.exp A).subst g := by rw [hQ1, one_mul]

/-- Case 2 (`b ≠ 0, c = 0`) exponential generating function of `recTriPoly a b 0 d`:
`egfRecTriPoly a b 0 d = exp(d Z + (a / b) X (e^{b Z} - 1))`. -/
theorem recTriPoly_case2_egf {a b d : ℝ} (hb : b ≠ 0) :
    egfRecTriPoly a b 0 d =
      (PowerSeries.exp ℝ[X]).subst (PowerSeries.C (C d) * PowerSeries.X +
        PowerSeries.C (C (a / b) * X) *
          (PowerSeries.rescale (C b) (PowerSeries.exp ℝ[X]) - 1)) := by
  rw [egfRecTriPoly_def]
  have hc_res : ∀ c : ℝ[X],
      PowerSeries.constantCoeff (PowerSeries.rescale c (PowerSeries.exp ℝ[X])) = 1 := fun c ↦ by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_rescale, pow_zero, one_mul,
      PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_exp]
  rw [subst_exp_add (by simp) (by rw [map_mul, map_sub, hc_res, map_one, sub_self, mul_zero])]
  have hfirst : (PowerSeries.exp ℝ[X]).subst (PowerSeries.C (C d) * PowerSeries.X) =
      PowerSeries.rescale (C d) (PowerSeries.exp ℝ[X]) := by
    rw [PowerSeries.rescale_eq_subst, PowerSeries.smul_eq_C_mul]
  have hsecond : (PowerSeries.exp ℝ[X]).subst (PowerSeries.C (C (a / b) * X) *
      (PowerSeries.rescale (C b) (PowerSeries.exp ℝ[X]) - 1)) =
      PowerSeries.mk fun m ↦ C ((m.factorial : ℝ)⁻¹ * b ^ m) *
        (stirlingSecondPoly ℝ m).comp (C (a / b) * X) := by
    let φ := Polynomial.compRingHom (C (a / b) * X)
    have hmap : ((PowerSeries.exp ℝ[X]).subst (PowerSeries.C (X : ℝ[X]) *
        (PowerSeries.exp ℝ[X] - 1))).map φ = (PowerSeries.exp ℝ[X]).subst
        (PowerSeries.C (C (a / b) * X) * (PowerSeries.exp ℝ[X] - 1)) := by
      rw [PowerSeries.map_subst ((PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)).mul_right)]
      have h1 : (PowerSeries.exp ℝ[X]).map φ = PowerSeries.exp ℝ[X] := PowerSeries.map_exp φ
      have h2 : (PowerSeries.C (X : ℝ[X]) * (PowerSeries.exp ℝ[X] - 1)).map φ =
          PowerSeries.C (C (a / b) * X) * (PowerSeries.exp ℝ[X] - 1) := by
        rw [map_mul, map_sub, map_one, h1]; congr 1; ext k; cases k <;> simp [φ]
      change PowerSeries.subst _ ((PowerSeries.exp ℝ[X]).map φ) = _; rw [h1]
      change PowerSeries.subst ((PowerSeries.C (X : ℝ[X]) *
        (PowerSeries.exp ℝ[X] - 1)).map φ) _ = _; rw [h2]
    have hres : PowerSeries.rescale (C b) ((PowerSeries.exp ℝ[X]).subst
        (PowerSeries.C (C (a / b) * X) * (PowerSeries.exp ℝ[X] - 1))) =
        (PowerSeries.exp ℝ[X]).subst (PowerSeries.C (C (a / b) * X) *
          (PowerSeries.rescale (C b) (PowerSeries.exp ℝ[X]) - 1)) := by
      have h2 : PowerSeries.HasSubst (PowerSeries.C (C (a / b) * X) *
          (PowerSeries.exp ℝ[X] - 1)) :=
        (PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)).mul_right
      have h3 : PowerSeries.HasSubst (PowerSeries.C (C b) * PowerSeries.X : PowerSeries ℝ[X]) :=
        PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
      rw [PowerSeries.rescale_eq_subst, PowerSeries.smul_eq_C_mul,
        PowerSeries.subst_comp_subst_apply h2 h3,
        PowerSeries.subst_mul h3, PowerSeries.subst_C, PowerSeries.subst_sub h3,
        ← PowerSeries.coe_substAlgHom h3, map_one, PowerSeries.coe_substAlgHom h3,
        ← PowerSeries.smul_eq_C_mul, ← PowerSeries.rescale_eq_subst]; rfl
    rw [← hres, ← congrArg (PowerSeries.rescale (C b)) hmap,
      ← PowerSeries.hasGenFun_stirlingSecondPoly ℝ]
    ext m; rw [PowerSeries.coeff_rescale, ← C_pow]
    have hcoe : (PowerSeries.coeff m) ((MvPowerSeries.map φ) (PowerSeries.mk fun n ↦
        C ((algebraMap ℚ ℝ) (1 / ↑n.factorial)) * stirlingSecondPoly ℝ n)) =
        (PowerSeries.coeff m) (PowerSeries.map φ (PowerSeries.mk fun n ↦
          C ((algebraMap ℚ ℝ) (1 / ↑n.factorial)) * stirlingSecondPoly ℝ n)) := rfl
    rw [hcoe, PowerSeries.coeff_map, PowerSeries.coeff_mk, coe_compRingHom_apply, mul_comp,
      C_comp, ← mul_assoc, ← C_mul, mul_comm (b ^ m)]; simp [one_div]
  rw [hfirst, hsecond]; refine PowerSeries.ext fun n ↦ ?_
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  dsimp only
  rw [← Finset.sum_range_reflect (fun m ↦
      PowerSeries.coeff m (PowerSeries.rescale (C d) (PowerSeries.exp ℝ[X])) *
      PowerSeries.coeff (n - m) (PowerSeries.mk fun m ↦ C ((m.factorial : ℝ)⁻¹ * b ^ m) *
        (stirlingSecondPoly ℝ m).comp (C (a / b) * X)))]
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, PowerSeries.coeff_rescale,
    PowerSeries.coeff_exp, PowerSeries.coeff_mk, recTriPoly_eq_sum_stirlingSecondPoly hb,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hsc : ((n - m).factorial : ℝ)⁻¹ * d ^ (n - m) * ((m.factorial : ℝ)⁻¹ * b ^ m) =
      (n.factorial : ℝ)⁻¹ * ((n.choose m : ℝ) * d ^ (n - m) * b ^ m) := by
    have hch : ((n.choose m : ℝ) * (m.factorial : ℝ) * ((n - m).factorial : ℝ)) =
        (n.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hmn
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m),
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - m)),
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]; rw [← hch]; ring
  have halg : algebraMap ℚ ℝ[X] (1 / ((n - m).factorial : ℚ)) =
      C (((n - m).factorial : ℝ)⁻¹) := by
    change C (algebraMap ℚ ℝ (1 / ((n - m).factorial : ℚ))) = _; simp [one_div]
  rw [Nat.sub_sub_self hmn, halg, ← C_pow, ← mul_assoc, ← C_mul,
    show (n.factorial : ℝ)⁻¹ * ((n.choose m : ℝ) * d ^ (n - m) * b ^ m) =
      d ^ (n - m) * ((n - m).factorial : ℝ)⁻¹ * ((m.factorial : ℝ)⁻¹ * b ^ m) by rw [← hsc]; ring,
    C_mul, C_mul, mul_assoc]

/-- Case 3 (`b = 0`) closed form: `recTriPoly a 0 c d n = (a X + d | c)_n`. -/
theorem recTriPoly_case3_closed_form (a c d : ℝ) (n : ℕ) :
    recTriPoly a 0 c d n = (genAscPochhammer ℝ c n).comp (C a * X + C d) := by
  induction n with | zero => simp | succ n ih =>
    rw [recTriPoly_succ, map_zero, zero_mul, zero_mul, add_zero, ih, genAscPochhammer_succ,
      mul_comp, add_comp, X_comp, C_comp, mul_comm (C a * X + C (c * n + d))]
    congr 1; rw [mul_comm c (n : ℝ), C_add]; ring

private lemma basisTransform_recTriPoly_zero_c {a b d : ℝ} (hb : b ≠ 0) (p : ℝ[X]) :
    basisTransform (recTriPoly a b 0 d) p =
      (basisTransform (stirlingSecondPoly ℝ) (p.comp (C b * X + C d))).comp (C (a / b) * X) := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq => simp only [map_add, add_comp, ihp, ihq]
  | monomial k r =>
    rw [← C_mul_X_pow_eq_monomial, basisTransform_C_mul_X_pow, recTriPoly_eq_basisTransform hb]
    have hlin : C r * ((basisTransform (stirlingSecondPoly ℝ) ((C b * X + C d) ^ k)).comp
        (C (a / b) * X)) = (basisTransform (stirlingSecondPoly ℝ)
          (C r * (C b * X + C d) ^ k)).comp (C (a / b) * X) := by
      rw [← smul_eq_C_mul, show r • ((basisTransform (stirlingSecondPoly ℝ)
            ((C b * X + C d) ^ k)).comp (C (a / b) * X)) =
          (r • basisTransform (stirlingSecondPoly ℝ) ((C b * X + C d) ^ k)).comp
            (C (a / b) * X) by simp only [smul_eq_C_mul, mul_comp, C_comp],
        ← map_smul, smul_eq_C_mul]
    rw [hlin]; congr 2; rw [mul_comp, C_comp, pow_comp, X_comp]

/-- Basis transformation preservation for the 4-parameter recurrence `recTriPoly a b c d`
(`a > 0`, `b * c = 0`, `b, c, d ≥ 0`). -/
theorem splitsNonpos_basisTransform_recTriPoly {a b c d : ℝ} (ha : 0 < a) (hbc : b * c = 0)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) {p : ℝ[X]} (hp : p.SplitsNonpos) :
    (basisTransform (recTriPoly a b c d) p).SplitsNonpos := by
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · rw [show recTriPoly a 0 c d = fun k ↦ (genAscPochhammer ℝ c k).comp (C a * X + C d) from
        _root_.funext (recTriPoly_case3_closed_form a c d), basisTransform_comp]
    rcases eq_or_lt_of_le hc with rfl | hc_pos
    · rw [show genAscPochhammer ℝ 0 = fun k ↦ X ^ k from _root_.funext fun k ↦ by
          induction k with | zero => simp | succ k ih =>
            rw [genAscPochhammer_succ, ih, mul_zero, map_zero, add_zero, pow_succ],
        basisTransform_eq_sum, ← p.as_sum_range_C_mul_X_pow]
      exact splitsNonpos_comp_linear hp ha hd
    · exact splitsNonpos_comp_linear (splitsNonpos_nodup_genAscPochhammerTransform hc_pos hp).1
        ha hd
  · have hc0 : c = 0 := (mul_eq_zero.mp hbc).resolve_left hb_pos.ne'; subst hc0
    rw [basisTransform_recTriPoly_zero_c hb_pos.ne',
      show C (a / b) * X = C (a / b) * X + C 0 by simp]
    exact splitsNonpos_comp_linear
      (splitsNonpos_stirlingSecondTransform (splitsNonpos_comp_linear hp hb_pos hd))
      (div_pos ha hb_pos) le_rfl

private lemma degree_C_mul_le' (c : ℝ) (q : ℝ[X]) : (C c * q).degree ≤ q.degree := by
  simpa using (degree_mul_le (C c) q).trans (add_le_add_left degree_C_le q.degree)

private lemma natDegree_and_leadingCoeff_recTriPoly {a b c d : ℝ} (ha : 0 < a) (k : ℕ) :
    (recTriPoly a b c d k).natDegree = k ∧ (recTriPoly a b c d k).leadingCoeff = a ^ k := by
  induction k with
  | zero => simp [recTriPoly_zero]
  | succ k ih =>
    set p := recTriPoly a b c d k
    have hp_ne : p ≠ 0 := leadingCoeff_ne_zero.mp (ih.2 ▸ (pow_pos ha k).ne')
    have hax_ne : C a * X ≠ 0 := mul_ne_zero (C_ne_zero.mpr ha.ne') X_ne_zero
    have hax_deg : (C a * X).natDegree = 1 := natDegree_C_mul_X (a := a) ha.ne'
    have hmain_ne : C a * X * p ≠ 0 := mul_ne_zero hax_ne hp_ne
    have hmain_deg : (C a * X * p).natDegree = k + 1 := by
      rw [natDegree_mul hax_ne hp_ne, hax_deg, ih.1]; ring
    have hmain_lc : (C a * X * p).leadingCoeff = a ^ (k + 1) := by
      rw [leadingCoeff_mul, leadingCoeff_C_mul_X, ih.2, pow_succ']
    have hrem1_deg : (C (c * (k : ℝ) + d) * p).degree < (C a * X * p).degree := by
      rw [degree_eq_natDegree hmain_ne, hmain_deg]
      exact (degree_C_mul_le' _ _).trans_lt (degree_le_natDegree.trans_lt (by
        rw [ih.1]; exact_mod_cast Nat.lt_succ_self k))
    have hrem2_deg : (C b * X * p.derivative).degree < (C a * X * p).degree := by
      rw [degree_eq_natDegree hmain_ne, hmain_deg]
      by_cases hpd : p.derivative = 0
      · simp [hpd]
      · have hk0 : k ≠ 0 := fun h0 ↦ hpd (by
          rw [eq_C_of_natDegree_eq_zero (ih.1.trans h0), derivative_C])
        have hp_lt := natDegree_derivative_lt (ih.1 ▸ hk0)
        rw [mul_assoc (C b) X p.derivative]
        refine (degree_C_mul_le' _ _).trans_lt ((degree_mul_le _ _).trans_lt ?_)
        refine (add_le_add degree_X_le degree_le_natDegree).trans_lt ?_
        have hlt : 1 + p.derivative.natDegree < k + 1 := by omega
        exact_mod_cast hlt
    have hsplit : recTriPoly a b c d (k + 1) =
        C a * X * p + (C (c * (k : ℝ) + d) * p + C b * X * p.derivative) := by
      rw [recTriPoly_succ]; ring
    have hrem_deg : (C (c * (k : ℝ) + d) * p + C b * X * p.derivative).degree <
        (C a * X * p).degree :=
      (degree_add_le _ _).trans_lt (max_lt hrem1_deg hrem2_deg)
    rw [hsplit]
    exact ⟨by rw [natDegree_add_eq_left_of_degree_lt hrem_deg, hmain_deg],
      by rw [add_comm (C a * X * p) _, leadingCoeff_add_of_degree_lt hrem_deg, hmain_lc]⟩

/-- If `M` is lower triangular with `SplitsNonpos` row generating polynomials and `B` is either a
generalized Narayana matrix `narayanaGenMatrix m` or satisfies the 4-parameter recurrence (`a > 0`,
`b * c = 0`, `b, c, d ≥ 0`, `B 0 0 = 1`), then all row generating polynomials of
`triMul M (triPow B r)` are `SplitsNonpos`. -/
theorem splitsNonpos_rowGenPoly_triMul_pow {M B : Matrix ℕ ℕ ℝ}
    (hM : M.IsLowerTriangular) (hM_rr : ∀ n, (Matrix.rowGenPoly M n).SplitsNonpos)
    (hB_tri : B.IsLowerTriangular)
    (hB : (∃ m : ℕ, B = narayanaGenMatrix m) ∨
      (∃ a b c d : ℝ, 0 < a ∧ b * c = 0 ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧ B 0 0 = 1 ∧
        ∀ n k, 1 ≤ n → k ≤ n → B n k = (if k = 0 then 0 else a * B (n - 1) (k - 1)) +
          (b * (k : ℝ) + c * ((n - 1 : ℕ) : ℝ) + d) * B (n - 1) k))
    (r n : ℕ) :
    (Matrix.rowGenPoly (Matrix.triMul M (Matrix.triPow B r)) n).SplitsNonpos := by
  have hB_pres : ∀ ⦃p : ℝ[X]⦄, p.SplitsNonpos →
      (basisTransform (Matrix.rowGenPoly B) p).SplitsNonpos := by
    rcases hB with ⟨m, rfl⟩ | ⟨a, b, c, d, ha, hbc, hb, hc, hd, hB00, hB_rec⟩
    · rw [show Matrix.rowGenPoly (narayanaGenMatrix m) = fun k ↦ narayanaGenPoly k m from
          _root_.funext (rowGenPoly_narayanaGenMatrix_eq m)]
      intro p hp; rw [← narayanaTransform_apply]; exact splitsNonpos_narayanaTransform m hp
    · rw [show Matrix.rowGenPoly B = recTriPoly a b c d from
          _root_.funext (rowGenPoly_eq_recTriPoly_of_recurrence hB_tri hB00 a b c d hB_rec)]
      exact fun _ hp ↦ splitsNonpos_basisTransform_recTriPoly ha hbc hb hc hd hp
  induction r generalizing n with
  | zero => rw [Matrix.triPow_zero, Matrix.triMul_one hM]; exact hM_rr n
  | succ r ih =>
    rw [Matrix.triPow_succ, ← Matrix.triMul_assoc, rowGenPoly_triMul_eq_basisTransform]
    exact hB_pres (ih n)

/-- If `M` is lower triangular with `IsNonposRealRooted` row generating polynomials and `B` is
either a generalized Narayana matrix `narayanaGenMatrix m` or satisfies the 4-parameter recurrence
(`a > 0`, `b * c = 0`, `b, c, d ≥ 0`, `B 0 0 = 1`), then all row generating polynomials of
`triMul M (triPow B r)` are `IsNonposRealRooted` for all `r : ℕ`. -/
theorem isNonposRealRooted_rowGenPoly_triMul_pow {M B : Matrix ℕ ℕ ℝ}
    (hM : M.IsLowerTriangular) (hM_rr : ∀ n, (Matrix.rowGenPoly M n).IsNonposRealRooted)
    (hB_tri : B.IsLowerTriangular)
    (hB : (∃ m : ℕ, B = narayanaGenMatrix m) ∨
      (∃ a b c d : ℝ, 0 < a ∧ b * c = 0 ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧ B 0 0 = 1 ∧
        ∀ n k, 1 ≤ n → k ≤ n → B n k = (if k = 0 then 0 else a * B (n - 1) (k - 1)) +
          (b * (k : ℝ) + c * ((n - 1 : ℕ) : ℝ) + d) * B (n - 1) k))
    (r n : ℕ) :
    (Matrix.rowGenPoly (Matrix.triMul M (Matrix.triPow B r)) n).IsNonposRealRooted := by
  have hB_step : (∀ k, (Matrix.rowGenPoly B k).natDegree = k ∧
      0 < (Matrix.rowGenPoly B k).leadingCoeff) ∧
      (∀ ⦃p : ℝ[X]⦄, p.SplitsNonpos →
        (basisTransform (Matrix.rowGenPoly B) p).SplitsNonpos) := by
    rcases hB with ⟨m, rfl⟩ | ⟨a, b, c, d, ha, hbc, hb, hc, hd, hB00, hB_rec⟩
    · have hrow : Matrix.rowGenPoly (narayanaGenMatrix m) = fun k ↦ narayanaGenPoly k m :=
        _root_.funext (rowGenPoly_narayanaGenMatrix_eq m)
      rw [hrow]
      exact ⟨fun k ↦ ⟨natDegree_narayanaGenPoly k m,
          (monic_narayanaGenPoly k m).leadingCoeff.symm ▸ one_pos⟩,
        fun p hp ↦ by rw [← narayanaTransform_apply]; exact splitsNonpos_narayanaTransform m hp⟩
    · have hrow : Matrix.rowGenPoly B = recTriPoly a b c d :=
        _root_.funext (rowGenPoly_eq_recTriPoly_of_recurrence hB_tri hB00 a b c d hB_rec)
      rw [hrow]
      exact ⟨fun k ↦ ⟨(natDegree_and_leadingCoeff_recTriPoly ha k).1,
          (natDegree_and_leadingCoeff_recTriPoly ha k).2 ▸ pow_pos ha k⟩,
        fun _ hp ↦ splitsNonpos_basisTransform_recTriPoly ha hbc hb hc hd hp⟩
  induction r generalizing n with
  | zero => rw [Matrix.triPow_zero, Matrix.triMul_one hM]; exact hM_rr n
  | succ r ih =>
    rw [Matrix.triPow_succ, ← Matrix.triMul_assoc]
    exact isNonposRealRooted_rowGenPoly_triMul_of_basisTransform ih hB_step.1 hB_step.2 n

end FourParameterRecurrence

end Papers.arxiv_2607_01572
