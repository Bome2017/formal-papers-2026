module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isabella Yin, Laura P. Schaposnik,
   "Movement Stability of D-Optimal Sensor Placement Under Projector Perturbations",
   arXiv:2610.08152, https://arxiv.org/abs/2610.08152. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.RingDivision
public import Papers.arxiv_2610_08152.PathLaplacian

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Characteristic Polynomials and Interlacing Roots for Weighted Path Laplacians

Constructs the monic-up-to-sign tridiagonal Sturm polynomial sequence `sturmPoly w k` for a
positively weighted path Laplacian `pathLaplacian w`, proves eigenvector recurrence relations
showing that eigenvalues are roots of `sturmPoly w n`, establishes strict root interlacing and
sign-between-roots properties (`sturmRoots`), and exposes clean accessor lemmas for the discrete
Sturm oscillation proof.

## Main declarations

- `pathDiag`, `pathSubSq`, `weightProd`, `sturmPoly`: diagonal entries, squared off-diagonals,
  cumulative edge-weight products, and tridiagonal Sturm polynomial sequence.
- `eigenvector_coord_eq_sturmPoly`, `sturmPoly_eval_last_eq_zero_of_eigenvector`: eigenvector
  coordinate formula and characteristic-root property.
- `sturmRoots`, `sturmRoots_strictMono`, `sturmRoots_eval_zero`, `sturmRoots_interlace`:
  interlacing roots of `sturmPoly w k` and uniqueness (`sturmPoly_no_extra_roots`).
- `sturmRoots_one_eval_zero`, `sturmRoots_one_pos_of_lt`, `sturmRoots_one_neg_of_gt`,
  `sturmRoots_pos_of_lt_zero`, `sturmRoots_sign_Ioo`, `sturmRoots_sign_of_gt_last`: sign
  accessors for intervals separated by roots.

## Source correspondence

`ArXivPaper1_Final.tex`, Section 4.2 (L647–658):
- Supporting Jacobi tridiagonal Sturm sequence infrastructure for Lemma 4.4 (`\label{lem:sturm}`).
-/

public section

noncomputable section

open scoped BigOperators Matrix

namespace Papers.arxiv_2610_08152

section SturmPolynomials

/-- Diagonal entry `(pathLaplacian w) k k` indexed by `k : ℕ`. -/
def pathDiag {n : ℕ} (w : Fin (n - 1) → ℝ) (k : ℕ) : ℝ :=
  (if h1 : 0 < k ∧ k - 1 < n - 1 then w ⟨k - 1, h1.2⟩ else 0) +
    (if h2 : k < n - 1 then w ⟨k, h2⟩ else 0)

theorem pathDiag_def {n : ℕ} (w : Fin (n - 1) → ℝ) (k : ℕ) :
    pathDiag w k =
      (if h1 : 0 < k ∧ k - 1 < n - 1 then w ⟨k - 1, h1.2⟩ else 0) +
        (if h2 : k < n - 1 then w ⟨k, h2⟩ else 0) := by
  unfold pathDiag; rfl

/-- Squared subdiagonal entry `w_k^2` (defaulting to `1` for `k ≥ n - 1`). -/
def pathSubSq {n : ℕ} (w : Fin (n - 1) → ℝ) (k : ℕ) : ℝ :=
  if h : k < n - 1 then (w ⟨k, h⟩) ^ 2 else 1

theorem pathSubSq_def {n : ℕ} (w : Fin (n - 1) → ℝ) (k : ℕ) :
    pathSubSq w k = if h : k < n - 1 then (w ⟨k, h⟩) ^ 2 else 1 := by
  unfold pathSubSq; rfl

/-- Positivity of `pathSubSq w k` when edge weights are strictly positive. -/
theorem pathSubSq_pos {n : ℕ} {w : Fin (n - 1) → ℝ} (hw : ∀ i, 0 < w i) (k : ℕ) :
    0 < pathSubSq w k := by
  simp only [pathSubSq_def]
  split_ifs with h
  · exact sq_pos_of_pos (hw ⟨k, h⟩)
  · exact zero_lt_one

/-- Three-term Sturm characteristic polynomial sequence `p_k` for `pathLaplacian w`. -/
def sturmPoly {n : ℕ} (w : Fin (n - 1) → ℝ) : ℕ → Polynomial ℝ
  | 0 => 1
  | 1 => Polynomial.C (pathDiag w 0) - Polynomial.X
  | k + 2 =>
      (Polynomial.C (pathDiag w (k + 1)) - Polynomial.X) * sturmPoly w (k + 1) -
        Polynomial.C (pathSubSq w k) * sturmPoly w k

theorem sturmPoly_zero {n : ℕ} (w : Fin (n - 1) → ℝ) : sturmPoly w 0 = 1 := by
  conv_lhs => unfold sturmPoly

theorem sturmPoly_one {n : ℕ} (w : Fin (n - 1) → ℝ) :
    sturmPoly w 1 = Polynomial.C (pathDiag w 0) - Polynomial.X := by
  conv_lhs => unfold sturmPoly

theorem sturmPoly_succ_succ {n : ℕ} (w : Fin (n - 1) → ℝ) (k : ℕ) :
    sturmPoly w (k + 2) =
      (Polynomial.C (pathDiag w (k + 1)) - Polynomial.X) * sturmPoly w (k + 1) -
        Polynomial.C (pathSubSq w k) * sturmPoly w k := by
  conv_lhs => unfold sturmPoly

/-- Degree and leading coefficient of `sturmPoly w k`. -/
theorem sturmPoly_natDegree_and_leadingCoeff {n : ℕ} (w : Fin (n - 1) → ℝ) :
    ∀ k : ℕ, (sturmPoly w k).natDegree = k ∧ (sturmPoly w k).leadingCoeff = (-1 : ℝ) ^ k
  | 0 => by simp [sturmPoly_zero]
  | 1 => by
    rw [sturmPoly_one, sub_eq_add_neg, add_comm]
    have hdeg : (-Polynomial.X + Polynomial.C (pathDiag w 0)).natDegree = 1 := by
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
      · simp
      · simp
    refine ⟨hdeg, ?_⟩
    rw [Polynomial.leadingCoeff, hdeg]
    simp
  | k + 2 => by
    obtain ⟨hdeg1, hlc1⟩ := sturmPoly_natDegree_and_leadingCoeff w (k + 1)
    obtain ⟨hdeg0, _⟩ := sturmPoly_natDegree_and_leadingCoeff w k
    have hlin_deg : (Polynomial.C (pathDiag w (k + 1)) - Polynomial.X).natDegree = 1 := by
      rw [sub_eq_add_neg, add_comm, Polynomial.natDegree_add_eq_left_of_natDegree_lt] <;> simp
    have hlin_lc : (Polynomial.C (pathDiag w (k + 1)) - Polynomial.X).leadingCoeff = -1 := by
      rw [Polynomial.leadingCoeff, hlin_deg]
      simp
    have hp1_ne : sturmPoly w (k + 1) ≠ 0 := by
      intro h0
      rw [h0, Polynomial.leadingCoeff_zero] at hlc1
      exact pow_ne_zero (k + 1) (by norm_num) hlc1.symm
    have hlin_ne : Polynomial.C (pathDiag w (k + 1)) - Polynomial.X ≠ 0 := by
      intro h0
      rw [h0, Polynomial.leadingCoeff_zero] at hlin_lc
      norm_num at hlin_lc
    have hmul_deg :
        ((Polynomial.C (pathDiag w (k + 1)) - Polynomial.X) * sturmPoly w (k + 1)).natDegree =
          k + 2 := by
      rw [Polynomial.natDegree_mul hlin_ne hp1_ne, hlin_deg, hdeg1]
      omega
    have hsub_deg_lt :
        (Polynomial.C (pathSubSq w k) * sturmPoly w k).natDegree <
          ((Polynomial.C (pathDiag w (k + 1)) - Polynomial.X) *
            sturmPoly w (k + 1)).natDegree := by
      rw [hmul_deg]
      exact lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _) (by omega)
    rw [sturmPoly_succ_succ, sub_eq_add_neg]
    have hdeg2 :
        ((Polynomial.C (pathDiag w (k + 1)) - Polynomial.X) * sturmPoly w (k + 1) +
          -(Polynomial.C (pathSubSq w k) * sturmPoly w k)).natDegree = k + 2 := by
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by simpa using hsub_deg_lt), hmul_deg]
    refine ⟨hdeg2, ?_⟩
    have hdeg_lt : (-(Polynomial.C (pathSubSq w k) * sturmPoly w k)).degree <
        ((Polynomial.C (pathDiag w (k + 1)) - Polynomial.X) * sturmPoly w (k + 1)).degree := by
      rw [Polynomial.degree_neg]
      exact Polynomial.degree_lt_degree hsub_deg_lt
    rw [Polynomial.leadingCoeff_add_of_degree_lt' hdeg_lt, Polynomial.leadingCoeff_mul,
      hlin_lc, hlc1, pow_succ']
    ring

/-- Every `sturmPoly w k` is nonzero. -/
theorem sturmPoly_ne_zero {n : ℕ} (w : Fin (n - 1) → ℝ) (k : ℕ) : sturmPoly w k ≠ 0 := by
  intro h0
  have hlc := (sturmPoly_natDegree_and_leadingCoeff w k).2
  rw [h0, Polynomial.leadingCoeff_zero] at hlc
  exact pow_ne_zero k (by norm_num) hlc.symm

/-- Adjacent polynomials `sturmPoly w k` and `sturmPoly w (k + 1)` have no common real root. -/
theorem sturmPoly_not_both_eval_zero {n : ℕ} {w : Fin (n - 1) → ℝ} (hw : ∀ i, 0 < w i)
    (μ : ℝ) :
    ∀ k : ℕ, ¬((sturmPoly w k).eval μ = 0 ∧ (sturmPoly w (k + 1)).eval μ = 0)
  | 0 => by simp [sturmPoly_zero]
  | k + 1 => by
    rintro ⟨hk1, hk2⟩
    have hrec := congrArg (Polynomial.eval μ) (sturmPoly_succ_succ w k)
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, hk1, hk2, mul_zero,
      zero_sub] at hrec
    have hneg : pathSubSq w k * (sturmPoly w k).eval μ = 0 := by linarith
    have hk0 : (sturmPoly w k).eval μ = 0 :=
      (mul_eq_zero.mp hneg).resolve_left (pathSubSq_pos hw k).ne'
    exact sturmPoly_not_both_eval_zero hw μ k ⟨hk0, hk1⟩

/-- Cumulative product `w_0 * w_1 * ⋯ * w_{k-1}` normalizing eigenvector coordinates. -/
def weightProd {n : ℕ} (w : Fin (n - 1) → ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => weightProd w k * (if h : k < n - 1 then w ⟨k, h⟩ else 1)

theorem weightProd_zero {n : ℕ} (w : Fin (n - 1) → ℝ) : weightProd w 0 = 1 := by
  conv_lhs => unfold weightProd

theorem weightProd_succ {n : ℕ} (w : Fin (n - 1) → ℝ) (k : ℕ) :
    weightProd w (k + 1) = weightProd w k * (if h : k < n - 1 then w ⟨k, h⟩ else 1) := by
  conv_lhs => unfold weightProd

/-- Positivity of `weightProd w k` for strictly positive edge weights. -/
theorem weightProd_pos {n : ℕ} {w : Fin (n - 1) → ℝ} (hw : ∀ i, 0 < w i) :
    ∀ k : ℕ, 0 < weightProd w k
  | 0 => by rw [weightProd_zero]; exact zero_lt_one
  | k + 1 => by
    rw [weightProd_succ]
    split_ifs with h
    · exact mul_pos (weightProd_pos hw k) (hw _)
    · exact mul_pos (weightProd_pos hw k) zero_lt_one

/-- Coordinate formula for an eigenvector `v` of `pathLaplacian w` in terms of `sturmPoly`. -/
theorem eigenvector_coord_eq_sturmPoly {n : ℕ} (hn : 1 ≤ n) {w : Fin (n - 1) → ℝ}
    (hw : ∀ i, 0 < w i) {μ : ℝ} {v : Fin n → ℝ} (heig : pathLaplacian w *ᵥ v = μ • v) :
    ∀ (k : ℕ) (hk : k < n),
      v ⟨k, hk⟩ = ((sturmPoly w k).eval μ / weightProd w k) * v ⟨0, hn⟩
  | 0, hk => by simp [sturmPoly_zero, weightProd_zero]
  | 1, hk => by
    have hrow := congrFun heig ⟨0, hn⟩
    rw [pathLaplacian_mulVec_apply] at hrow
    simp only [lt_irrefl, ↓reduceDIte, zero_add, hk, Pi.smul_apply, smul_eq_mul] at hrow
    have hd0 : pathDiag w 0 = w ⟨0, by omega⟩ := by
      simp [pathDiag_def, show 0 < n - 1 by omega]
    have hw0 : w ⟨0, by omega⟩ ≠ 0 := (hw _).ne'
    have hwp1 : weightProd w 1 = w ⟨0, by omega⟩ := by
      simp [weightProd_succ, weightProd_zero, show 0 < n - 1 by omega]
    rw [sturmPoly_one, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X, hd0, hwp1]
    field_simp [hw0]
    linarith
  | k + 2, hk => by
    have hk1 : k + 1 < n := by omega
    have ihk := eigenvector_coord_eq_sturmPoly hn hw heig k (by omega)
    have ihk1 := eigenvector_coord_eq_sturmPoly hn hw heig (k + 1) hk1
    have hrow := congrFun heig ⟨k + 1, hk1⟩
    rw [pathLaplacian_mulVec_apply] at hrow
    have hpos1 : 0 < k + 1 := by omega
    simp only [hpos1, ↓reduceDIte, Nat.add_sub_cancel, hk, Pi.smul_apply, smul_eq_mul] at hrow
    have hkn1 : k < n - 1 := by omega
    have hk1n1 : k + 1 < n - 1 := by omega
    have hwk : w ⟨k, hkn1⟩ ≠ 0 := (hw _).ne'
    have hwk1 : w ⟨k + 1, hk1n1⟩ ≠ 0 := (hw _).ne'
    have hwpk : 0 < weightProd w k := weightProd_pos hw k
    have hwpk1 : weightProd w (k + 1) = weightProd w k * w ⟨k, hkn1⟩ := by
      simp [weightProd_succ, hkn1]
    have hwpk2 : weightProd w (k + 2) = weightProd w (k + 1) * w ⟨k + 1, hk1n1⟩ := by
      simp [weightProd_succ, hk1n1]
    have hd : pathDiag w (k + 1) = w ⟨k, hkn1⟩ + w ⟨k + 1, hk1n1⟩ := by
      simp [pathDiag_def, hpos1, hkn1, hk1n1]
    have hcsq : pathSubSq w k = (w ⟨k, hkn1⟩) ^ 2 := by simp [pathSubSq_def, hkn1]
    rw [sturmPoly_succ_succ, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C, hd, hcsq,
      hwpk2, hwpk1]
    rw [ihk, ihk1, hwpk1] at hrow
    field_simp [hwk, hwk1, hwpk.ne'] at hrow ⊢
    linarith

/-- Every eigenvalue `μ` with nonzero eigenvector `v` is a root of `sturmPoly w n`. -/
theorem sturmPoly_eval_last_eq_zero_of_eigenvector {n : ℕ} (hn : 1 ≤ n)
    {w : Fin (n - 1) → ℝ} (hw : ∀ i, 0 < w i) {μ : ℝ} {v : Fin n → ℝ}
    (hv : v ≠ 0) (heig : pathLaplacian w *ᵥ v = μ • v) :
    (sturmPoly w n).eval μ = 0 := by
  have hv0 : v ⟨0, hn⟩ ≠ 0 := fun h0 ↦
    hv (pathLaplacian_eigenvector_eq_zero_of_zero_head hn hw heig h0)
  rcases Nat.eq_or_lt_of_le hn with rfl | hn2
  · have hrow := congrFun heig ⟨0, hn⟩
    rw [pathLaplacian_mulVec_apply] at hrow
    simp only [lt_irrefl, ↓reduceDIte, zero_add, Pi.smul_apply, smul_eq_mul] at hrow
    have hd0 : pathDiag w 0 = 0 := by simp [pathDiag_def]
    rw [sturmPoly_one, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X, hd0]
    have h0 : (0 - μ) * v ⟨0, hn⟩ = 0 := by linarith
    exact (mul_eq_zero.mp h0).resolve_right hv0
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have hrow := congrFun heig ⟨m + 1, by omega⟩
    rw [pathLaplacian_mulVec_apply] at hrow
    have hpos1 : 0 < m + 1 := by omega
    have hnot : ¬(m + 1) + 1 < m + 2 := by omega
    simp only [hpos1, ↓reduceDIte, Nat.add_sub_cancel, hnot, add_zero, Pi.smul_apply,
      smul_eq_mul] at hrow
    have hcm := eigenvector_coord_eq_sturmPoly hn hw heig m (by omega)
    have hcm1 := eigenvector_coord_eq_sturmPoly hn hw heig (m + 1) (by omega)
    have hmn1 : m < (m + 2) - 1 := by omega
    have hwpm : 0 < weightProd w m := weightProd_pos hw m
    have hwpm1 : weightProd w (m + 1) = weightProd w m * w ⟨m, hmn1⟩ := by
      simp [weightProd_succ]
    have hd : pathDiag w (m + 1) = w ⟨m, hmn1⟩ := by
      simp [pathDiag_def, hpos1]
    have hcsq : pathSubSq w m = (w ⟨m, hmn1⟩) ^ 2 := by simp [pathSubSq_def]
    rw [sturmPoly_succ_succ, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C, hd, hcsq]
    rw [hcm, hcm1, hwpm1] at hrow
    have hwm : w ⟨m, hmn1⟩ ≠ 0 := (hw _).ne'
    have hmul_eq :
        ((w ⟨m, hmn1⟩ - μ) * (sturmPoly w (m + 1)).eval μ -
          (w ⟨m, hmn1⟩) ^ 2 * (sturmPoly w m).eval μ) *
          (v ⟨0, hn⟩ / (weightProd w m * w ⟨m, hmn1⟩)) = 0 := by
      have hsub : w ⟨m, hmn1⟩ * ((sturmPoly w (m + 1)).eval μ / (weightProd w m * w ⟨m, hmn1⟩) *
            v ⟨0, hn⟩ -
          (sturmPoly w m).eval μ / weightProd w m * v ⟨0, hn⟩) -
          μ * ((sturmPoly w (m + 1)).eval μ / (weightProd w m * w ⟨m, hmn1⟩) *
            v ⟨0, hn⟩) = 0 := by linarith
      calc ((w ⟨m, hmn1⟩ - μ) * (sturmPoly w (m + 1)).eval μ -
            (w ⟨m, hmn1⟩) ^ 2 * (sturmPoly w m).eval μ) *
            (v ⟨0, hn⟩ / (weightProd w m * w ⟨m, hmn1⟩))
          = w ⟨m, hmn1⟩ * ((sturmPoly w (m + 1)).eval μ / (weightProd w m * w ⟨m, hmn1⟩) *
              v ⟨0, hn⟩ -
            (sturmPoly w m).eval μ / weightProd w m * v ⟨0, hn⟩) -
            μ * ((sturmPoly w (m + 1)).eval μ / (weightProd w m * w ⟨m, hmn1⟩) *
              v ⟨0, hn⟩) := by field_simp [hwpm.ne', hwm]; ring
        _ = 0 := hsub
    have hfac_ne : v ⟨0, hn⟩ / (weightProd w m * w ⟨m, hmn1⟩) ≠ 0 :=
      div_ne_zero hv0 (mul_ne_zero hwpm.ne' hwm)
    exact (mul_eq_zero.mp hmul_eq).resolve_right hfac_ne

private lemma sturmPoly_tendsto_atTop_and_atBot {n : ℕ} (w : Fin (n - 1) → ℝ) (k : ℕ) :
    (0 < k → Even k →
      Filter.Tendsto (fun x ↦ (sturmPoly w k).eval x) Filter.atTop Filter.atTop) ∧
    (0 < k → Odd k →
      Filter.Tendsto (fun x ↦ (sturmPoly w k).eval x) Filter.atTop Filter.atBot) ∧
    (0 < k → Filter.Tendsto (fun x ↦ (sturmPoly w k).eval x) Filter.atBot Filter.atTop) := by
  obtain ⟨hdeg, hlc⟩ := sturmPoly_natDegree_and_leadingCoeff w k
  have hp_ne : sturmPoly w k ≠ 0 := sturmPoly_ne_zero w k
  refine ⟨fun hk heven ↦ ?_, fun hk hodd ↦ ?_, fun hk ↦ ?_⟩
  · have hdeg_pos : 0 < (sturmPoly w k).degree := by
      rw [Polynomial.degree_eq_natDegree hp_ne, hdeg]
      exact_mod_cast hk
    have hlc_nonneg : 0 ≤ (sturmPoly w k).leadingCoeff := by
      rw [hlc, heven.neg_one_pow]
      norm_num
    exact Polynomial.tendsto_atTop_of_leadingCoeff_nonneg hdeg_pos hlc_nonneg
  · have hdeg_pos : 0 < (sturmPoly w k).degree := by
      rw [Polynomial.degree_eq_natDegree hp_ne, hdeg]
      exact_mod_cast hk
    have hlc_nonpos : (sturmPoly w k).leadingCoeff ≤ 0 := by
      rw [hlc, hodd.neg_one_pow]
      norm_num
    exact Polynomial.tendsto_atBot_of_leadingCoeff_nonpos hdeg_pos hlc_nonpos
  · have hdeg_pos : 0 < (sturmPoly w k).degree := by
      rw [Polynomial.degree_eq_natDegree hp_ne, hdeg]
      exact_mod_cast hk
    have hcomp_deg : 0 < ((sturmPoly w k).comp (-Polynomial.X)).degree := by
      rw [Polynomial.degree_comp_neg_X]
      exact hdeg_pos
    have hcomp_lc : 0 ≤ ((sturmPoly w k).comp (-Polynomial.X)).leadingCoeff := by
      rw [Polynomial.comp_neg_X_leadingCoeff_eq, hlc, hdeg, ← mul_pow]
      norm_num
    have htop := Polynomial.tendsto_atTop_of_leadingCoeff_nonneg hcomp_deg hcomp_lc
    simpa [Polynomial.eval_comp, Function.comp_def] using
      htop.comp Filter.tendsto_neg_atBot_atTop

private def SturmRootSpec {n : ℕ} (w : Fin (n - 1) → ℝ) : (k : ℕ) → (Fin k → ℝ) → Prop
  | 0, _ => True
  | 1, r =>
      (sturmPoly w 1).eval (r 0) = 0 ∧
      (∀ x < r 0, 0 < (sturmPoly w 1).eval x) ∧
      (∀ x > r 0, (sturmPoly w 1).eval x < 0)
  | k + 2, r =>
      StrictMono r ∧
      (∀ i : Fin (k + 2), (sturmPoly w (k + 2)).eval (r i) = 0) ∧
      (∀ x < r ⟨0, by omega⟩, 0 < (sturmPoly w (k + 2)).eval x) ∧
      (∀ (i : ℕ) (hi : i + 1 < k + 2) (x : ℝ),
        r ⟨i, by omega⟩ < x → x < r ⟨i + 1, hi⟩ →
          SignType.sign ((sturmPoly w (k + 2)).eval x) = (-1 : SignType) ^ (i + 1)) ∧
      (∀ x > r ⟨k + 1, by omega⟩,
        SignType.sign ((sturmPoly w (k + 2)).eval x) = (-1 : SignType) ^ (k + 2))

/-- A polynomial `sturmPoly w k` has no roots outside `k` distinct roots `r`. -/
theorem sturmPoly_no_extra_roots {n : ℕ} (w : Fin (n - 1) → ℝ) {k : ℕ}
    {r : Fin k → ℝ} (hmono : StrictMono r)
    (hroots : ∀ i : Fin k, (sturmPoly w k).eval (r i) = 0)
    {x : ℝ} (hx : ∀ i : Fin k, x ≠ r i) :
    (sturmPoly w k).eval x ≠ 0 := by
  intro hx0
  have hp_ne : sturmPoly w k ≠ 0 := sturmPoly_ne_zero w k
  let S : Finset ℝ := Finset.univ.image r
  have hScard : S.card = k := by
    rw [Finset.card_image_of_injective _ hmono.injective, Finset.card_fin]
  have hx_notMem : x ∉ S := by
    simp only [S, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    exact fun i hi ↦ hx i hi.symm
  let S' : Finset ℝ := insert x S
  have hS'card : S'.card = k + 1 := by
    rw [Finset.card_insert_of_notMem hx_notMem, hScard]
  have hsub : S'.val ≤ (sturmPoly w k).roots := by
    rw [Multiset.le_iff_count]
    intro a
    by_cases ha : a ∈ S'
    · have hnodup : S'.val.Nodup := S'.nodup
      rw [Multiset.count_eq_one_of_mem hnodup ha, Nat.succ_le_iff, Polynomial.count_roots]
      refine (Polynomial.rootMultiplicity_pos hp_ne).mpr ?_
      rcases Finset.mem_insert.mp ha with rfl | haS
      · exact hx0
      · rcases Finset.mem_image.mp haS with ⟨i, _, rfl⟩
        exact hroots i
    · have hc0 : Multiset.count a S'.val = 0 := Multiset.count_eq_zero.mpr ha
      rw [hc0]
      exact Nat.zero_le _
  have hle_deg := (Multiset.card_le_card hsub).trans (Polynomial.card_roots' (sturmPoly w k))
  have hcard_eq : S'.val.card = S'.card := rfl
  rw [hcard_eq, hS'card, (sturmPoly_natDegree_and_leadingCoeff w k).1] at hle_deg
  omega

private lemma sturmPoly_sign_const_on_Ioo {n : ℕ} (w : Fin (n - 1) → ℝ) (k : ℕ) {a b : ℝ}
    (hnz : ∀ x ∈ Set.Ioo a b, (sturmPoly w k).eval x ≠ 0) :
    ∀ x ∈ Set.Ioo a b, ∀ y ∈ Set.Ioo a b,
      SignType.sign ((sturmPoly w k).eval x) = SignType.sign ((sturmPoly w k).eval y) := by
  intro x hx y hy
  have hcont : ContinuousOn (fun t ↦ (sturmPoly w k).eval t) (Set.Icc a b) :=
    (sturmPoly w k).continuous.continuousOn
  have hxy_ne : ∀ t ∈ Set.Icc (min x y) (max x y), (sturmPoly w k).eval t ≠ 0 := by
    intro t ht
    refine hnz t ⟨?_, ?_⟩
    · exact lt_of_lt_of_le (lt_min hx.1 hy.1) ht.1
    · exact lt_of_le_of_lt ht.2 (max_lt hx.2 hy.2)
  rcases lt_or_gt_of_ne (hnz x hx) with hx_neg | hx_pos
  · have hy_neg : (sturmPoly w k).eval y < 0 := by
      by_contra hy_ge
      push Not at hy_ge
      have hy_pos : 0 < (sturmPoly w k).eval y := lt_of_le_of_ne hy_ge (Ne.symm (hnz y hy))
      rcases le_total x y with hxy | hyx
      · obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc hxy
          (hcont.mono (Set.Icc_subset_Icc hx.1.le hy.2.le)) ⟨hx_neg.le, hy_pos.le⟩
        exact hxy_ne t ⟨by simpa [min_eq_left hxy] using ht.1,
          by simpa [max_eq_right hxy] using ht.2⟩ ht0
      · obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc' hyx
          (hcont.mono (Set.Icc_subset_Icc hy.1.le hx.2.le)) ⟨hx_neg.le, hy_pos.le⟩
        exact hxy_ne t ⟨by simpa [min_eq_right hyx] using ht.1,
          by simpa [max_eq_left hyx] using ht.2⟩ ht0
    rw [sign_neg hx_neg, sign_neg hy_neg]
  · have hy_pos : 0 < (sturmPoly w k).eval y := by
      by_contra hy_le
      push Not at hy_le
      have hy_neg : (sturmPoly w k).eval y < 0 := lt_of_le_of_ne hy_le (hnz y hy)
      rcases le_total x y with hxy | hyx
      · obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc' hxy
          (hcont.mono (Set.Icc_subset_Icc hx.1.le hy.2.le)) ⟨hy_neg.le, hx_pos.le⟩
        exact hxy_ne t ⟨by simpa [min_eq_left hxy] using ht.1,
          by simpa [max_eq_right hxy] using ht.2⟩ ht0
      · obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc hyx
          (hcont.mono (Set.Icc_subset_Icc hy.1.le hx.2.le)) ⟨hy_neg.le, hx_pos.le⟩
        exact hxy_ne t ⟨by simpa [min_eq_right hyx] using ht.1,
          by simpa [max_eq_left hyx] using ht.2⟩ ht0
    rw [sign_pos hx_pos, sign_pos hy_pos]

private lemma sturmRootSpec_interlace_unique {n : ℕ} (w : Fin (n - 1) → ℝ) :
    ∀ (k : ℕ) {r₁ r₂ : Fin k → ℝ},
      SturmRootSpec w k r₁ → SturmRootSpec w k r₂ → r₁ = r₂
  | 0, _, _, _, _ => funext fun i ↦ Fin.elim0 i
  | 1, r₁, r₂, h1, h2 => by
    ext i
    fin_cases i
    rcases lt_trichotomy (r₁ 0) (r₂ 0) with hlt | heq | hgt
    · have hp := h2.2.1 (r₁ 0) hlt
      rw [h1.1] at hp
      linarith
    · exact heq
    · have hn := h2.2.2 (r₁ 0) hgt
      rw [h1.1] at hn
      linarith
  | k + 2, r₁, r₂, h1, h2 => by
    have huniq_range : ∀ i : Fin (k + 2), ∃ j : Fin (k + 2), r₁ i = r₂ j := by
      intro i
      by_contra hnone
      push Not at hnone
      have hne := sturmPoly_no_extra_roots w h2.1 h2.2.1 hnone
      exact hne (h1.2.1 i)
    choose f hf using huniq_range
    have hf_mono : StrictMono f := fun i j hij ↦ by
      have hlt : r₂ (f i) < r₂ (f j) := by rw [← hf i, ← hf j]; exact h1.1 hij
      exact h2.1.lt_iff_lt.mp hlt
    have hf_id : ∀ i : Fin (k + 2), f i = i := fun i ↦ by
      have hge : i.1 ≤ (f i).1 := by
        induction i using Fin.induction with
        | zero => exact Nat.zero_le _
        | succ i ih =>
          have hlt := hf_mono (show i.castSucc < i.succ from Fin.castSucc_lt_succ)
          have h1 : i.1 + 1 ≤ (f i.castSucc).1 + 1 := Nat.succ_le_succ ih
          have h2 : (f i.castSucc).1 < (f i.succ).1 := hlt
          have h3 : i.succ.1 = i.1 + 1 := rfl
          omega
      have hle_rev : ∀ d : ℕ, ∀ j : Fin (k + 2), k + 1 - j.1 = d → (f j).1 ≤ j.1 := by
        intro d
        induction d with
        | zero =>
          intro j hd
          have hj : j.1 = k + 1 := by omega
          have hlt := (f j).2
          omega
        | succ d ih =>
          intro j hd
          have hjlt : j.1 < k + 1 := by omega
          let j' : Fin (k + 2) := ⟨j.1 + 1, by omega⟩
          have hj_lt : j < j' := Fin.lt_def.mpr (by dsimp [j']; omega)
          have hlt : (f j).1 < (f j').1 := hf_mono hj_lt
          have ih' := ih j' (by dsimp [j']; omega)
          have hj1 : j'.1 = j.1 + 1 := rfl
          omega
      exact Fin.ext (le_antisymm (hle_rev (k + 1 - i.1) i rfl) hge)
    ext i
    rw [hf i, hf_id i]

private lemma sturmPoly_exists_roots_and_interlace {n : ℕ} {w : Fin (n - 1) → ℝ}
    (hw : ∀ i, 0 < w i) (k : ℕ) :
    ∃ r : Fin k → ℝ,
      SturmRootSpec w k r ∧
      (∀ (m : ℕ) (hm : m + 1 = k) (rPrev : Fin m → ℝ), SturmRootSpec w m rPrev →
        ∀ i : Fin m, r ⟨i.1, by omega⟩ < rPrev i ∧ rPrev i < r ⟨i.1 + 1, by omega⟩) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | k
    · exact ⟨Fin.elim0, trivial, fun _ hm _ _ i ↦ by have := i.2; omega⟩
    · let r : Fin 1 → ℝ := fun _ ↦ pathDiag w 0
      refine ⟨r, ⟨?_, ?_, ?_⟩, fun m hm _ _ i ↦ by have := i.2; omega⟩
      · simp [r, sturmPoly_one]
      · intro x hx
        rw [sturmPoly_one, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
        dsimp [r] at hx
        linarith
      · intro x hx
        rw [sturmPoly_one, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
        dsimp [r] at hx
        linarith
    · obtain ⟨rPrev, hPrevSpec, hPrevInter⟩ := ih (k + 1) (by omega)
      have hPrevMono : StrictMono rPrev := by
        rcases k with _ | k'
        · intro i j hij; omega
        · exact hPrevSpec.1
      have hPrevRoot : ∀ i : Fin (k + 1), (sturmPoly w (k + 1)).eval (rPrev i) = 0 := by
        rcases k with _ | k'
        · intro i
          fin_cases i
          exact hPrevSpec.1
        · exact hPrevSpec.2.1
      have hSignAtPrev : ∀ i : Fin (k + 1),
          SignType.sign ((sturmPoly w (k + 2)).eval (rPrev i)) =
            (-1 : SignType) ^ (i.1 + 1) := by
        intro i
        have hrec := congrArg (Polynomial.eval (rPrev i)) (sturmPoly_succ_succ w k)
        simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, hPrevRoot i,
          mul_zero, zero_sub] at hrec
        have hc_pos : 0 < pathSubSq w k := pathSubSq_pos hw k
        have hprev_prev :
            SignType.sign ((sturmPoly w k).eval (rPrev i)) = (-1 : SignType) ^ i.1 := by
          rcases k with _ | k'
          · have hi0 : i.1 = 0 := by omega
            simp [sturmPoly_zero]
          · obtain ⟨rPrev2, hPrev2Spec, _⟩ := ih (k' + 1) (by omega)
            have hInt := hPrevInter (k' + 1) rfl rPrev2 hPrev2Spec
            rcases i with ⟨_ | idx, hi⟩
            · have hlt : rPrev ⟨0, hi⟩ < rPrev2 ⟨0, by omega⟩ := (hInt ⟨0, by omega⟩).1
              have hpos : 0 < (sturmPoly w (k' + 1)).eval (rPrev ⟨0, hi⟩) := by
                rcases k' with _ | k''
                · exact hPrev2Spec.2.1 _ hlt
                · exact hPrev2Spec.2.2.1 _ hlt
              rw [show (⟨0, hi⟩ : Fin (k' + 2)).1 = 0 from rfl, pow_zero, sign_pos hpos]
            · rcases lt_or_eq_of_le (show idx + 1 ≤ k' + 1 by omega) with hlt_top | heq_top
              · have hlo : rPrev2 ⟨idx, by omega⟩ < rPrev ⟨idx + 1, hi⟩ :=
                  (hInt ⟨idx, by omega⟩).2
                have hhi : rPrev ⟨idx + 1, hi⟩ < rPrev2 ⟨idx + 1, hlt_top⟩ :=
                  (hInt ⟨idx + 1, hlt_top⟩).1
                rcases k' with _ | k''
                · omega
                · exact hPrev2Spec.2.2.2.1 idx hlt_top _ hlo hhi
              · have hgt : rPrev2 ⟨k', by omega⟩ < rPrev ⟨idx + 1, hi⟩ := by
                  have h2 := (hInt ⟨k', by omega⟩).2
                  have hidx : (⟨idx + 1, hi⟩ : Fin (k' + 2)) = ⟨k' + 1, by omega⟩ :=
                    Fin.ext heq_top
                  simpa [hidx] using h2
                rcases k' with _ | k''
                · have hneg := hPrev2Spec.2.2 _ hgt
                  have hidx : idx = 0 := by omega
                  rw [sign_neg hneg]
                  simp [hidx]
                · have hsign := hPrev2Spec.2.2.2.2 _ hgt
                  have hidx : idx + 1 = k'' + 2 := by omega
                  simpa [hidx] using hsign
        rw [hrec, Left.sign_neg, sign_mul, sign_pos hc_pos, one_mul, hprev_prev, pow_succ',
          neg_one_mul]
      obtain ⟨M_bot, hM_bot⟩ := Filter.eventually_atBot.mp
        (((sturmPoly_tendsto_atTop_and_atBot w (k + 2)).2.2 (by omega)).eventually
          (Filter.eventually_gt_atTop 0))
      let a0 : ℝ := min M_bot (rPrev ⟨0, by omega⟩ - 1)
      have ha0_lt : a0 < rPrev ⟨0, by omega⟩ := by
        have : a0 ≤ rPrev ⟨0, by omega⟩ - 1 := min_le_right _ _
        linarith
      have ha0_pos : 0 < (sturmPoly w (k + 2)).eval a0 := hM_bot a0 (min_le_left _ _)
      have hr0_neg : (sturmPoly w (k + 2)).eval (rPrev ⟨0, by omega⟩) < 0 := by
        have hs := hSignAtPrev ⟨0, by omega⟩
        simp only [zero_add, pow_one, sign_eq_neg_one_iff] at hs
        exact hs
      obtain ⟨z0, hz0_mem, hz0_root⟩ := intermediate_value_Icc' ha0_lt.le
        (sturmPoly w (k + 2)).continuous.continuousOn ⟨hr0_neg.le, ha0_pos.le⟩
      have hz0_lt : z0 < rPrev ⟨0, by omega⟩ :=
        lt_of_le_of_ne hz0_mem.2 fun h ↦ by rw [h] at hz0_root; linarith
      have hex_mid : ∀ i : Fin k,
          ∃ z : ℝ, rPrev ⟨i.1, by omega⟩ < z ∧ z < rPrev ⟨i.1 + 1, by omega⟩ ∧
            (sturmPoly w (k + 2)).eval z = 0 := by
        intro i
        have hlt := hPrevMono (show (⟨i.1, by omega⟩ : Fin (k + 1)) < ⟨i.1 + 1, by omega⟩ from
          Fin.lt_def.mpr (by simp))
        have hs1 := hSignAtPrev ⟨i.1, by omega⟩
        have hs2 := hSignAtPrev ⟨i.1 + 1, by omega⟩
        rcases Nat.even_or_odd (i.1 + 1) with hev | hodd
        · rw [hev.neg_one_pow, sign_eq_one_iff] at hs1
          have hodd2 : Odd (i.1 + 1 + 1) := hev.add_one
          rw [hodd2.neg_one_pow, sign_eq_neg_one_iff] at hs2
          obtain ⟨z, hz_mem, hz0⟩ := intermediate_value_Icc' hlt.le
            (sturmPoly w (k + 2)).continuous.continuousOn ⟨hs2.le, hs1.le⟩
          refine ⟨z, lt_of_le_of_ne hz_mem.1 (fun h ↦ by rw [← h] at hz0; linarith),
            lt_of_le_of_ne hz_mem.2 (fun h ↦ by rw [h] at hz0; linarith), hz0⟩
        · rw [hodd.neg_one_pow, sign_eq_neg_one_iff] at hs1
          have hev2 : Even (i.1 + 1 + 1) := hodd.add_one
          rw [hev2.neg_one_pow, sign_eq_one_iff] at hs2
          obtain ⟨z, hz_mem, hz0⟩ := intermediate_value_Icc hlt.le
            (sturmPoly w (k + 2)).continuous.continuousOn ⟨hs1.le, hs2.le⟩
          refine ⟨z, lt_of_le_of_ne hz_mem.1 (fun h ↦ by rw [← h] at hz0; linarith),
            lt_of_le_of_ne hz_mem.2 (fun h ↦ by rw [h] at hz0; linarith), hz0⟩
      choose zMid hzMid_lo hzMid_hi hzMid_root using hex_mid
      have hex_last : ∃ z : ℝ, rPrev ⟨k, by omega⟩ < z ∧ (sturmPoly w (k + 2)).eval z = 0 ∧
          ∃ b0 > z, SignType.sign ((sturmPoly w (k + 2)).eval b0) = (-1 : SignType) ^ (k + 2) := by
        have hslast := hSignAtPrev ⟨k, by omega⟩
        rcases Nat.even_or_odd (k + 1) with hev | hodd
        · rw [hev.neg_one_pow, sign_eq_one_iff] at hslast
          have hodd2 : Odd (k + 2) := hev.add_one
          obtain ⟨M_top, hM_top⟩ := Filter.eventually_atTop.mp
            (((sturmPoly_tendsto_atTop_and_atBot w (k + 2)).2.1 (by omega) hodd2).eventually
              (Filter.eventually_lt_atBot 0))
          let b0 : ℝ := max M_top (rPrev ⟨k, by omega⟩ + 1)
          have hb0_gt : rPrev ⟨k, by omega⟩ < b0 := by
            have : rPrev ⟨k, by omega⟩ + 1 ≤ b0 := le_max_right _ _
            linarith
          have hb0_neg : (sturmPoly w (k + 2)).eval b0 < 0 := hM_top b0 (le_max_left _ _)
          obtain ⟨z, hz_mem, hz0⟩ := intermediate_value_Icc' hb0_gt.le
            (sturmPoly w (k + 2)).continuous.continuousOn ⟨hb0_neg.le, hslast.le⟩
          have hz_gt : rPrev ⟨k, by omega⟩ < z :=
            lt_of_le_of_ne hz_mem.1 fun h ↦ by rw [← h] at hz0; linarith
          have hb0_gt_z : z < b0 :=
            lt_of_le_of_ne hz_mem.2 fun h ↦ by rw [h] at hz0; linarith
          exact ⟨z, hz_gt, hz0, b0, hb0_gt_z, by rw [sign_neg hb0_neg, hodd2.neg_one_pow]⟩
        · rw [hodd.neg_one_pow, sign_eq_neg_one_iff] at hslast
          have hev2 : Even (k + 2) := hodd.add_one
          obtain ⟨M_top, hM_top⟩ := Filter.eventually_atTop.mp
            (((sturmPoly_tendsto_atTop_and_atBot w (k + 2)).1 (by omega) hev2).eventually
              (Filter.eventually_gt_atTop 0))
          let b0 : ℝ := max M_top (rPrev ⟨k, by omega⟩ + 1)
          have hb0_gt : rPrev ⟨k, by omega⟩ < b0 := by
            have : rPrev ⟨k, by omega⟩ + 1 ≤ b0 := le_max_right _ _
            linarith
          have hb0_pos : 0 < (sturmPoly w (k + 2)).eval b0 := hM_top b0 (le_max_left _ _)
          obtain ⟨z, hz_mem, hz0⟩ := intermediate_value_Icc hb0_gt.le
            (sturmPoly w (k + 2)).continuous.continuousOn ⟨hslast.le, hb0_pos.le⟩
          have hz_gt : rPrev ⟨k, by omega⟩ < z :=
            lt_of_le_of_ne hz_mem.1 fun h ↦ by rw [← h] at hz0; linarith
          have hb0_gt_z : z < b0 :=
            lt_of_le_of_ne hz_mem.2 fun h ↦ by rw [h] at hz0; linarith
          exact ⟨z, hz_gt, hz0, b0, hb0_gt_z, by rw [sign_pos hb0_pos, hev2.neg_one_pow]⟩
      obtain ⟨zLast, hzLast_gt, hzLast_root, b0, hb0_gt_zLast, hb0_sign⟩ := hex_last
      let r : Fin (k + 2) → ℝ := fun j ↦
        if h0 : j.1 = 0 then z0
        else if hlast : j.1 = k + 1 then zLast
        else zMid ⟨j.1 - 1, by omega⟩
      have hr_zero : r ⟨0, by omega⟩ = z0 := by simp [r]
      have hr_last : r ⟨k + 1, by omega⟩ = zLast := by simp [r]
      have hr_mid : ∀ m : Fin k, r ⟨m.1 + 1, by omega⟩ = zMid m := fun m ↦ by
        have h2' : m.1 ≠ k := by omega
        simp [r, h2']
      have hr_inter : ∀ i : Fin (k + 1),
          r ⟨i.1, by omega⟩ < rPrev i ∧ rPrev i < r ⟨i.1 + 1, by omega⟩ := by
        intro i
        refine ⟨?_, ?_⟩
        · rcases i with ⟨_ | idx, hi⟩
          · have hr_eq : r ⟨(⟨0, hi⟩ : Fin (k + 1)).1, by omega⟩ = z0 := hr_zero
            rw [hr_eq]
            exact hz0_lt
          · have hne : idx + 1 ≠ k + 1 := by omega
            have hr_eq : r ⟨idx + 1, by omega⟩ = zMid ⟨idx, by omega⟩ := by
              simpa using hr_mid ⟨idx, by omega⟩
            rw [hr_eq]
            exact hzMid_hi ⟨idx, by omega⟩
        · rcases lt_or_eq_of_le (show i.1 ≤ k by omega) with hlt | heq
          · rw [hr_mid ⟨i.1, hlt⟩]
            exact hzMid_lo ⟨i.1, hlt⟩
          · have hlast_fin : (⟨i.1 + 1, by omega⟩ : Fin (k + 2)) = ⟨k + 1, by omega⟩ :=
              Fin.ext (by simp [heq])
            rw [hlast_fin, hr_last]
            have hi_fin : i = ⟨k, by omega⟩ := Fin.ext heq
            simpa [hi_fin] using hzLast_gt
      have hr_mono : StrictMono r := by
        have hstep : ∀ (m : ℕ) (hm : m + 1 < k + 2), r ⟨m, by omega⟩ < r ⟨m + 1, hm⟩ := by
          intro m hm
          exact (hr_inter ⟨m, by omega⟩).1.trans (hr_inter ⟨m, by omega⟩).2
        have hadd : ∀ (a d : ℕ) (ha : a + d < k + 2),
            d = 0 ∨ r ⟨a, by omega⟩ < r ⟨a + d, ha⟩ := by
          intro a d
          induction d with
          | zero => intro _; exact Or.inl rfl
          | succ d ih =>
            intro ha
            right
            rcases ih (by omega) with rfl | hlt
            · exact hstep a ha
            · exact hlt.trans (hstep (a + d) ha)
        intro i j hij
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt (show i.1 < j.1 from hij)
        have hi_lt : i.1 + (d + 1) < k + 2 := by omega
        have h := (hadd i.1 (d + 1) hi_lt).resolve_left (Nat.succ_ne_zero d)
        have hj_fin : (⟨i.1 + (d + 1), hi_lt⟩ : Fin (k + 2)) = j := Fin.ext (by dsimp; omega)
        have hi_fin : (⟨i.1, by omega⟩ : Fin (k + 2)) = i := rfl
        rw [hi_fin, hj_fin] at h
        exact h
      have hr_roots : ∀ j : Fin (k + 2), (sturmPoly w (k + 2)).eval (r j) = 0 := by
        intro j
        dsimp [r]
        split_ifs
        · exact hz0_root
        · exact hzLast_root
        · exact hzMid_root _
      have hno_root : ∀ {x : ℝ},
          (∀ j : Fin (k + 2), x ≠ r j) → (sturmPoly w (k + 2)).eval x ≠ 0 :=
        sturmPoly_no_extra_roots w hr_mono hr_roots
      refine ⟨r, ⟨hr_mono, hr_roots, ?_, ?_, ?_⟩, fun m hm rPrev' hPrev'Spec i ↦ ?_⟩
      · intro x hx
        have hnz : ∀ t ∈ Set.Ioo (min a0 x - 1) (r ⟨0, by omega⟩),
            (sturmPoly w (k + 2)).eval t ≠ 0 := by
          intro t ht
          refine hno_root fun j ↦ ?_
          have hle := hr_mono.monotone
            (show (⟨0, by omega⟩ : Fin (k + 2)) ≤ j from Fin.zero_le j)
          linarith [ht.2]
        have ha0_lt_z0 : a0 < z0 :=
          lt_of_le_of_ne hz0_mem.1 fun h ↦ by rw [← h] at hz0_root; linarith
        have ha0_mem : a0 ∈ Set.Ioo (min a0 x - 1) (r ⟨0, by omega⟩) :=
          ⟨by linarith [min_le_left a0 x], by rw [hr_zero]; exact ha0_lt_z0⟩
        have hx_mem : x ∈ Set.Ioo (min a0 x - 1) (r ⟨0, by omega⟩) :=
          ⟨by linarith [min_le_right a0 x], hx⟩
        have hsign := sturmPoly_sign_const_on_Ioo w (k + 2) hnz x hx_mem a0 ha0_mem
        rw [sign_pos ha0_pos, sign_eq_one_iff] at hsign
        exact hsign
      · intro idx hidx x hx_lo hx_hi
        have hnz : ∀ t ∈ Set.Ioo (r ⟨idx, by omega⟩) (r ⟨idx + 1, hidx⟩),
            (sturmPoly w (k + 2)).eval t ≠ 0 := by
          intro t ht
          refine hno_root fun j ↦ ?_
          rcases le_or_gt j.1 idx with hle | hgt
          · have hj_le := hr_mono.monotone (show j ≤ ⟨idx, by omega⟩ from Fin.le_def.mpr hle)
            linarith [ht.1]
          · have hj_ge := hr_mono.monotone (show (⟨idx + 1, hidx⟩ : Fin (k + 2)) ≤ j from
              Fin.le_def.mpr hgt)
            linarith [ht.2]
        have hprev_mem :
            rPrev ⟨idx, by omega⟩ ∈ Set.Ioo (r ⟨idx, by omega⟩) (r ⟨idx + 1, hidx⟩) :=
          hr_inter ⟨idx, by omega⟩
        have hx_mem : x ∈ Set.Ioo (r ⟨idx, by omega⟩) (r ⟨idx + 1, hidx⟩) := ⟨hx_lo, hx_hi⟩
        rw [sturmPoly_sign_const_on_Ioo w (k + 2) hnz x hx_mem _ hprev_mem]
        exact hSignAtPrev ⟨idx, by omega⟩
      · intro x hx
        have hnz : ∀ t ∈ Set.Ioo (r ⟨k + 1, by omega⟩) (max b0 x + 1),
            (sturmPoly w (k + 2)).eval t ≠ 0 := by
          intro t ht
          refine hno_root fun j ↦ ?_
          have hle := hr_mono.monotone (show j ≤ ⟨k + 1, by omega⟩ from Fin.le_last j)
          linarith [ht.1]
        have hb0_mem : b0 ∈ Set.Ioo (r ⟨k + 1, by omega⟩) (max b0 x + 1) :=
          ⟨by rw [hr_last]; exact hb0_gt_zLast, by linarith [le_max_left b0 x]⟩
        have hx_mem : x ∈ Set.Ioo (r ⟨k + 1, by omega⟩) (max b0 x + 1) :=
          ⟨hx, by linarith [le_max_right b0 x]⟩
        rw [sturmPoly_sign_const_on_Ioo w (k + 2) hnz x hx_mem b0 hb0_mem, hb0_sign]
      · obtain rfl : m = k + 1 := by omega
        obtain rfl : rPrev' = rPrev :=
          sturmRootSpec_interlace_unique w (k + 1) hPrev'Spec hPrevSpec
        exact hr_inter i

/-- Canonical ordered tuple of `k` simple real roots of `sturmPoly w k`. -/
def sturmRoots {n : ℕ} {w : Fin (n - 1) → ℝ} (hw : ∀ i, 0 < w i) (k : ℕ) : Fin k → ℝ :=
  Classical.choose (sturmPoly_exists_roots_and_interlace hw k)

private lemma sturmRoots_spec {n : ℕ} {w : Fin (n - 1) → ℝ} (hw : ∀ i, 0 < w i) (k : ℕ) :
    SturmRootSpec w k (sturmRoots hw k) :=
  (Classical.choose_spec (sturmPoly_exists_roots_and_interlace hw k)).1

/-- Strict interlacing of the roots of `sturmPoly w k` and `sturmPoly w (k + 1)`. -/
theorem sturmRoots_interlace {n : ℕ} {w : Fin (n - 1) → ℝ} (hw : ∀ i, 0 < w i) (k : ℕ)
    (i : Fin k) :
    sturmRoots hw (k + 1) ⟨i.1, by omega⟩ < sturmRoots hw k i ∧
      sturmRoots hw k i < sturmRoots hw (k + 1) ⟨i.1 + 1, by omega⟩ :=
  (Classical.choose_spec (sturmPoly_exists_roots_and_interlace hw (k + 1))).2 k rfl
    (sturmRoots hw k) (sturmRoots_spec hw k) i

/-- The roots `sturmRoots hw k` are strictly increasing. -/
theorem sturmRoots_strictMono {n : ℕ} {w : Fin (n - 1) → ℝ} (hw : ∀ i, 0 < w i) (k : ℕ) :
    StrictMono (sturmRoots hw k) := by
  rcases k with _ | _ | k
  · intro i; exact Fin.elim0 i
  · intro i j hij; omega
  · exact (sturmRoots_spec hw (k + 2)).1

/-- Each `sturmRoots hw k i` is a root of `sturmPoly w k`. -/
theorem sturmRoots_eval_zero {n : ℕ} {w : Fin (n - 1) → ℝ} (hw : ∀ i, 0 < w i) (k : ℕ)
    (i : Fin k) :
    (sturmPoly w k).eval (sturmRoots hw k i) = 0 := by
  rcases k with _ | _ | k
  · exact Fin.elim0 i
  · fin_cases i; exact (sturmRoots_spec hw 1).1
  · exact (sturmRoots_spec hw (k + 2)).2.1 i

/-- For `k = 1`, `sturmPoly w 1` vanishes at `sturmRoots hw 1 0`. -/
theorem sturmRoots_one_eval_zero {n : ℕ} {w : Fin (n - 1) → ℝ} (hw : ∀ i, 0 < w i) :
    (sturmPoly w 1).eval (sturmRoots hw 1 0) = 0 :=
  (sturmRoots_spec hw 1).1

/-- For `k = 1`, `sturmPoly w 1` is strictly positive to the left of `sturmRoots hw 1 0`. -/
theorem sturmRoots_one_pos_of_lt {n : ℕ} {w : Fin (n - 1) → ℝ} (hw : ∀ i, 0 < w i)
    {x : ℝ} (hx : x < sturmRoots hw 1 0) :
    0 < (sturmPoly w 1).eval x :=
  (sturmRoots_spec hw 1).2.1 x hx

/-- For `k = 1`, `sturmPoly w 1` is strictly negative to the right of `sturmRoots hw 1 0`. -/
theorem sturmRoots_one_neg_of_gt {n : ℕ} {w : Fin (n - 1) → ℝ} (hw : ∀ i, 0 < w i)
    {x : ℝ} (hx : sturmRoots hw 1 0 < x) :
    (sturmPoly w 1).eval x < 0 :=
  (sturmRoots_spec hw 1).2.2 x hx

/-- For `k + 2`, `sturmPoly w (k + 2)` is strictly positive to the left of its smallest root. -/
theorem sturmRoots_pos_of_lt_zero {n : ℕ} {w : Fin (n - 1) → ℝ} (hw : ∀ i, 0 < w i)
    (k : ℕ) {x : ℝ} (hx : x < sturmRoots hw (k + 2) ⟨0, by omega⟩) :
    0 < (sturmPoly w (k + 2)).eval x :=
  (sturmRoots_spec hw (k + 2)).2.2.1 x hx

/-- Sign of `sturmPoly w (k + 2)` between consecutive roots `i` and `i + 1`. -/
theorem sturmRoots_sign_Ioo {n : ℕ} {w : Fin (n - 1) → ℝ} (hw : ∀ i, 0 < w i)
    (k i : ℕ) (hi : i + 1 < k + 2) {x : ℝ}
    (hx_lo : sturmRoots hw (k + 2) ⟨i, by omega⟩ < x)
    (hx_hi : x < sturmRoots hw (k + 2) ⟨i + 1, hi⟩) :
    SignType.sign ((sturmPoly w (k + 2)).eval x) = (-1 : SignType) ^ (i + 1) :=
  (sturmRoots_spec hw (k + 2)).2.2.2.1 i hi x hx_lo hx_hi

/-- Sign of `sturmPoly w (k + 2)` to the right of its largest root. -/
theorem sturmRoots_sign_of_gt_last {n : ℕ} {w : Fin (n - 1) → ℝ} (hw : ∀ i, 0 < w i)
    (k : ℕ) {x : ℝ} (hx : sturmRoots hw (k + 2) ⟨k + 1, by omega⟩ < x) :
    SignType.sign ((sturmPoly w (k + 2)).eval x) = (-1 : SignType) ^ (k + 2) :=
  (sturmRoots_spec hw (k + 2)).2.2.2.2 x hx

end SturmPolynomials

end Papers.arxiv_2610_08152
