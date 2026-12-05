module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoyu Lei, Mohammad Jalali, Chin Wa Lau,
   Farzan Farnia, "On the Fragility of AI-Based Channel Decoders under Small Channel
   Perturbations", arXiv:2602.01582 (v1), https://arxiv.org/abs/2602.01582. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.MatrixBernstein.Intrinsic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic
public import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Measure.Module
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Repaired Sharp Davis–Kahan Bound and Counterexamples to Appendix A.3.3 (Lines 673–675)

This module formalizes the one-dimensional principal-angle sine distance `\sin \angle(u, v)`, the
second-largest eigenvalue `\lambda_2(A)`, the top spectral gap
`\Delta(A) = \lambda_1(A) - \lambda_2(A)`, the repaired sharp Davis–Kahan top-eigenvector
perturbation bounds, and two explicit `2 \times 2` counterexamples to the unscaled intermediate
inequality in Appendix A.3.3 (lines 673–675) of Lei, Jalali, Lau, and Farnia (arXiv:2602.01582v1).

## Main declarations

* `Papers.arxiv_2602_01582.IsUnitTopEigenvector`: predicate characterizing unit eigenvectors
  associated with the largest eigenvalue `\lambda_{\max}(A)`.
* `Papers.arxiv_2602_01582.subspaceSinAngle`: sine of the principal angle between
  one-dimensional subspaces spanned by unit vectors, `\sqrt{1 - \langle u, v \rangle^2}`, with
  symmetry, sign-invariance, and orthogonal-projection norm identities.
* `Papers.arxiv_2602_01582.secondEigenvalue`, `Papers.arxiv_2602_01582.eigengap`:
  second-largest eigenvalue `\lambda_2(A)` and spectral gap
  `\Delta(A) = \lambda_1(A) - \lambda_2(A)`.
* `Papers.arxiv_2602_01582.davisKahan_top_eigenvector_gap_sub_norm`: repaired sharp
  Davis–Kahan bound
  `\sin \angle(\hat u_1, u_1) \le \|E\|_{\mathrm{op}} / (\Delta - \|E\|_{\mathrm{op}})`
  (where `E = \widehat\Sigma - \Sigma`) whenever `\|E\|_{\mathrm{op}} < \Delta`.
* `Papers.arxiv_2602_01582.davisKahan_top_eigenvector` and
  `Papers.arxiv_2602_01582.davisKahan_top_eigenvector_le_min`: repaired sharp Davis–Kahan bound
  `\sin \angle(\hat u_1, u_1) \le \min(1, 2 \|\widehat\Sigma - \Sigma\|_{\mathrm{op}} / \Delta)`
  for `0 < \Delta`.
* `Papers.arxiv_2602_01582.sigmaPop2`, `Papers.arxiv_2602_01582.sigmaEmp2`,
  `Papers.arxiv_2602_01582.erratum_eq674_counterexample_posDef`,
  `Papers.arxiv_2602_01582.erratum_eq674_counterexample_posDef_mul`: positive-definite
  `2 \times 2` counterexample with
  `\|\widehat\Sigma - \Sigma\|_{\mathrm{op}} = \sqrt{13}/20 < 2/5 = \Delta` where
  `\sin \angle(\hat u_1, u_1) = \sqrt{(5 - \sqrt{5})/10} > \|E\|_{\mathrm{op}} / \Delta`
  for every choice of unit top eigenvectors.
* `Papers.arxiv_2602_01582.unitVec0`, `Papers.arxiv_2602_01582.unitVec1`,
  `Papers.arxiv_2602_01582.qSample`, `Papers.arxiv_2602_01582.μUnit`,
  `Papers.arxiv_2602_01582.sigmaPopUnit`, `Papers.arxiv_2602_01582.sigmaEmpUnit`,
  `Papers.arxiv_2602_01582.erratum_eq674_counterexample_unitSample`: counterexample built from
  genuine population and empirical second-moment matrices of unit vectors (`\|q\|_2 = 1`) with
  `\|E\|_{\mathrm{op}} = 7/15 < 3/5 = \Delta`, yielding
  `\sin \angle(\hat u_1, u_1) = 1 > 7/9 = \|E\|_{\mathrm{op}} / \Delta`.

## Source correspondence

* `main.tex`, Section 4, Theorem 4.3
  (, eq. (20) , lines 371–374): UAP-PCA
  top-eigenvector concentration statement.
* `main.tex`, Appendix A.3.3 (`Principal component concentration`,
  lines 671–678, unnumbered display at lines 673–675): intermediate Davis–Kahan step
  `\sin \angle(\hat u_1, u_1) \le \|E\|_{\mathrm{op}} / \Delta`.

## Formalization Notes

* `main.tex`, Appendix A.3.3 (`Principal component concentration`,
  lines 673–675, arXiv:2602.01582v1): the proof writes
  `\sin \angle(\hat u_1, u_1) \le \|E\|_{\mathrm{op}} / \Delta`, omitting either the factor of `2`
  in the standard Davis–Kahan bound `\sin \angle(\hat u_1, u_1) \le 2 \|E\|_{\mathrm{op}} / \Delta`
  or the `\Delta - \|E\|_{\mathrm{op}}` denominator in
  `\sin \angle(\hat u_1, u_1) \le \|E\|_{\mathrm{op}} / (\Delta - \|E\|_{\mathrm{op}})`. As shown by
  `erratum_eq674_counterexample_posDef` and `erratum_eq674_counterexample_unitSample`, the unscaled
  inequality does not hold in general even on positive-definite matrices or genuine second-moment
  matrices of unit vectors satisfying `\|E\|_{\mathrm{op}} < \Delta`. Theorem 4.3 itself remains
  valid as stated, because under `\|q\|_2 \le L` one has `\Delta \le \lambda_1(\Sigma_q) \le L^2`
  and matrix variance at most `L^4` (compared to the conservative `16 L^4` variance proxy used via
  `R = 2 L^2` at line 663), so the factor of `2` is absorbed into the `4\sqrt{2}` constant.
-/

public section

noncomputable section

open MeasureTheory
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2602_01582

/-! ### Top eigenvectors, principal-angle sine, and spectral gap -/

/-- A unit vector `u ∈ ℝ^n` is a top eigenvector of `A : Matrix (Fin n) (Fin n) ℝ` if `‖u‖ = 1`
and `A u = \lambda_{\max}(A) u`. -/
@[expose] def IsUnitTopEigenvector {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin n)) : Prop :=
  ‖u‖ = 1 ∧ A.toEuclideanLin u = A.lambdaMax • u

theorem isUnitTopEigenvector_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin n)) :
    IsUnitTopEigenvector A u ↔ ‖u‖ = 1 ∧ A.toEuclideanLin u = A.lambdaMax • u :=
  Iff.rfl

theorem IsUnitTopEigenvector.norm_eq_one {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {u : EuclideanSpace ℝ (Fin n)} (hu : IsUnitTopEigenvector A u) :
    ‖u‖ = 1 :=
  hu.1

theorem IsUnitTopEigenvector.toEuclideanLin_apply {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {u : EuclideanSpace ℝ (Fin n)} (hu : IsUnitTopEigenvector A u) :
    A.toEuclideanLin u = A.lambdaMax • u :=
  hu.2

theorem IsUnitTopEigenvector.neg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {u : EuclideanSpace ℝ (Fin n)} (hu : IsUnitTopEigenvector A u) :
    IsUnitTopEigenvector A (-u) :=
  ⟨by simp [hu.1], by simp [hu.2]⟩

/-- Every real symmetric `n × n` matrix with `0 < n` admits a unit top eigenvector. -/
theorem exists_isUnitTopEigenvector {n : ℕ} (hn : 0 < n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) :
    ∃ u : EuclideanSpace ℝ (Fin n), IsUnitTopEigenvector A u := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hAH : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
  obtain ⟨i, hi⟩ := hAH.exists_eigenvalues_eq_lambdaMax
  refine ⟨hAH.eigenvectorBasis i, hAH.eigenvectorBasis.norm_eq_one i, ?_⟩
  rw [hAH.toEuclideanLin_eigenvectorBasis i, RCLike.ofReal_real_eq_id, id_eq, hi]

/-- Sine of the principal angle between the one-dimensional subspaces spanned by `u` and `v`,
defined for unit vectors by `\sqrt{1 - \langle u, v \rangle^2}`. -/
@[expose] def subspaceSinAngle {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.sqrt (1 - ⟪u, v⟫_ℝ ^ 2)

theorem subspaceSinAngle_def {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    subspaceSinAngle u v = Real.sqrt (1 - ⟪u, v⟫_ℝ ^ 2) :=
  rfl

theorem subspaceSinAngle_nonneg {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    0 ≤ subspaceSinAngle u v :=
  Real.sqrt_nonneg _

theorem subspaceSinAngle_le_one {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    subspaceSinAngle u v ≤ 1 :=
  Real.sqrt_le_one.mpr (sub_le_self 1 (sq_nonneg _))

theorem subspaceSinAngle_symm {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    subspaceSinAngle u v = subspaceSinAngle v u := by
  simp only [subspaceSinAngle_def, real_inner_comm]

@[simp, grind =]
theorem subspaceSinAngle_neg_left {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    subspaceSinAngle (-u) v = subspaceSinAngle u v := by
  simp [subspaceSinAngle_def]

@[simp, grind =]
theorem subspaceSinAngle_neg_right {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    subspaceSinAngle u (-v) = subspaceSinAngle u v := by
  simp [subspaceSinAngle_def]

@[simp, grind =]
theorem subspaceSinAngle_zero_left {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    subspaceSinAngle 0 v = 1 := by
  simp [subspaceSinAngle_def]

@[simp, grind =]
theorem subspaceSinAngle_zero_right {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) :
    subspaceSinAngle u 0 = 1 := by
  simp [subspaceSinAngle_def]

theorem subspaceSinAngle_self_of_norm_eq_one {n : ℕ} {u : EuclideanSpace ℝ (Fin n)}
    (hu : ‖u‖ = 1) :
    subspaceSinAngle u u = 0 := by
  simp [subspaceSinAngle_def, hu]

private lemma norm_sub_proj_sq {n : ℕ} {u v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1) :
    ‖u - ⟪v, u⟫_ℝ • v‖ ^ 2 = ‖u‖ ^ 2 - ⟪u, v⟫_ℝ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hv, real_inner_comm v u]
  ring

theorem subspaceSinAngle_eq_norm_sub_proj {n : ℕ} {u v : EuclideanSpace ℝ (Fin n)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    subspaceSinAngle u v = ‖u - ⟪v, u⟫_ℝ • v‖ := by
  rw [subspaceSinAngle_def, ← Real.sqrt_sq (norm_nonneg (u - ⟪v, u⟫_ℝ • v)),
    norm_sub_proj_sq hv, hu, one_pow]

theorem subspaceSinAngle_sq {n : ℕ} {u v : EuclideanSpace ℝ (Fin n)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    subspaceSinAngle u v ^ 2 = 1 - ⟪u, v⟫_ℝ ^ 2 := by
  rw [subspaceSinAngle_eq_norm_sub_proj hu hv, norm_sub_proj_sq hv, hu, one_pow]

/-- Second-largest eigenvalue `\lambda_2(A)` of a real `n × n` matrix `A`, returning `0` when
`n ≤ 1` or `A` is not Hermitian. -/
@[expose] def secondEigenvalue {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  if h : 1 < n then
    @dite ℝ A.IsHermitian (Classical.propDecidable _)
      (fun hA ↦ hA.eigenvalues₀ ⟨1, by simpa using h⟩) (fun _ ↦ 0)
  else 0

theorem secondEigenvalue_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) [Decidable A.IsHermitian] :
    secondEigenvalue A =
      if h : 1 < n then if hA : A.IsHermitian then hA.eigenvalues₀ ⟨1, by simpa using h⟩ else 0
      else 0 := by
  unfold secondEigenvalue
  split_ifs <;> rfl

@[simp, grind =]
theorem secondEigenvalue_of_le_one {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hn : n ≤ 1) :
    secondEigenvalue A = 0 := by
  classical
  simp [secondEigenvalue_def, not_lt.mpr hn]

theorem secondEigenvalue_eq_eigenvalues₀_of_isHermitian {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hn : 1 < n) :
    secondEigenvalue A = hA.eigenvalues₀ ⟨1, by simpa using hn⟩ := by
  classical
  simp only [secondEigenvalue_def, hn, hA, ↓reduceDIte]

theorem secondEigenvalue_eq_eigenvalues₀_of_isSymm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (hn : 1 < n) :
    secondEigenvalue A =
      (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues₀ ⟨1, by simpa using hn⟩ :=
  secondEigenvalue_eq_eigenvalues₀_of_isHermitian (Matrix.isHermitian_iff_isSymm.mpr hA) hn

theorem secondEigenvalue_le_lambdaMax {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (hn : 1 < n) :
    secondEigenvalue A ≤ A.lambdaMax := by
  have hAH : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
  let _ : Nonempty (Fin n) := ⟨⟨0, Nat.zero_lt_of_lt hn⟩⟩
  rw [secondEigenvalue_eq_eigenvalues₀_of_isHermitian hAH hn, hAH.lambdaMax_eq_eigenvalues₀]
  exact hAH.eigenvalues₀_antitone (Fin.zero_le _)

/-- Spectral gap `\Delta(A) = \lambda_1(A) - \lambda_2(A)` between the top two eigenvalues of
`A : Matrix (Fin n) (Fin n) ℝ`. -/
@[expose] def eigengap {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  A.lambdaMax - secondEigenvalue A

theorem eigengap_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    eigengap A = A.lambdaMax - secondEigenvalue A :=
  rfl

theorem eigengap_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) (hn : 1 < n) :
    0 ≤ eigengap A :=
  sub_nonneg.mpr (secondEigenvalue_le_lambdaMax hA hn)

/-! ### Repaired sharp Davis–Kahan top-eigenvector bounds -/

private lemma norm_toEuclideanLin_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖A.toEuclideanLin x‖ ≤ ‖A‖ * ‖x‖ := by
  rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, ← Matrix.l2_opNorm_toEuclideanCLM]
  exact (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A).le_opNorm x

private lemma inner_toEuclideanLin_le_secondEigenvalue {n : ℕ} (hn : 2 ≤ n)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsSymm)
    {u₁ w : EuclideanSpace ℝ (Fin n)} (hu₁ : IsUnitTopEigenvector S u₁)
    (hw_orth : ⟪u₁, w⟫_ℝ = 0) :
    ⟪w, S.toEuclideanLin w⟫_ℝ ≤ secondEigenvalue S * ‖w‖ ^ 2 := by
  have h1n : 1 < n := by omega
  have h0n : 0 < n := by omega
  let _ : Nonempty (Fin n) := ⟨⟨0, h0n⟩⟩
  have hSH : S.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hS
  have hsymm := Matrix.isSymmetric_toEuclideanLin_iff.mpr hSH
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  let b : OrthonormalBasis (Fin (Fintype.card (Fin n))) ℝ (EuclideanSpace ℝ (Fin n)) :=
    hSH.eigenvectorBasis.reindex e.symm
  let i₀ : Fin (Fintype.card (Fin n)) := ⟨0, by simpa using h0n⟩
  let i₁ : Fin (Fintype.card (Fin n)) := ⟨1, by simpa using h1n⟩
  have hb (i : Fin (Fintype.card (Fin n))) : S.toEuclideanLin (b i) = hSH.eigenvalues₀ i • b i := by
    simp only [b, OrthonormalBasis.reindex_apply, Equiv.symm_symm,
      hSH.toEuclideanLin_eigenvectorBasis, RCLike.ofReal_real_eq_id, id_eq]
    rw [hSH.eigenvalues_apply_equivOfCardEq]
  have hquad : ⟪w, S.toEuclideanLin w⟫_ℝ =
      ∑ i : Fin (Fintype.card (Fin n)), hSH.eigenvalues₀ i * ‖b.repr w i‖ ^ 2 := by
    rw [(hsymm w w).symm]
    simpa only [RCLike.re_to_real] using
      LinearMap.re_inner_apply_self_eq_sum_of_eigenbasis S.toEuclideanLin b
        (fun i ↦ by simpa using hb i) w
  have hparseval : ‖w‖ ^ 2 = ∑ i : Fin (Fintype.card (Fin n)), ‖b.repr w i‖ ^ 2 := by
    rw [← b.repr.norm_map w, EuclideanSpace.norm_sq_eq]
  rw [hquad, hparseval, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases hi : i = i₀
  · subst hi
    by_cases hgap0 : S.lambdaMax ≤ secondEigenvalue S
    · refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      simpa only [hSH.lambdaMax_eq_eigenvalues₀] using hgap0
    · push Not at hgap0
      have hu_coord (j : Fin (Fintype.card (Fin n))) (hj : j ≠ i₀) : ⟪b j, u₁⟫_ℝ = 0 := by
        have hij : i₁ ≤ j := by
          rw [Fin.le_iff_val_le_val]
          have hj0 : j.val ≠ 0 := fun h0 ↦ hj (Fin.ext h0)
          change 1 ≤ j.val
          omega
        have hlt : hSH.eigenvalues₀ j < S.lambdaMax := by
          calc hSH.eigenvalues₀ j ≤ hSH.eigenvalues₀ i₁ := hSH.eigenvalues₀_antitone hij
            _ = secondEigenvalue S :=
                (secondEigenvalue_eq_eigenvalues₀_of_isHermitian hSH h1n).symm
            _ < S.lambdaMax := hgap0
        have heq : (S.lambdaMax - hSH.eigenvalues₀ j) * ⟪b j, u₁⟫_ℝ = 0 := by
          have h1 : ⟪b j, S.toEuclideanLin u₁⟫_ℝ = S.lambdaMax * ⟪b j, u₁⟫_ℝ := by
            rw [hu₁.2, inner_smul_right]
          have h2 : ⟪b j, S.toEuclideanLin u₁⟫_ℝ = hSH.eigenvalues₀ j * ⟪b j, u₁⟫_ℝ := by
            rw [← hsymm (b j) u₁, hb j, real_inner_smul_left]
          linarith
        exact (mul_eq_zero.mp heq).resolve_left (sub_ne_zero.mpr hlt.ne')
      have hu_eq : u₁ = ⟪b i₀, u₁⟫_ℝ • b i₀ := by
        have hrepr (j : Fin (Fintype.card (Fin n))) : b.repr u₁ j = ⟪b j, u₁⟫_ℝ :=
          b.repr_apply_apply u₁ j
        conv_lhs => rw [← b.sum_repr u₁]
        simp_rw [hrepr]
        refine Finset.sum_eq_single i₀ (fun j _ hj ↦ ?_) (fun hmem ↦ ?_)
        · rw [hu_coord j hj, zero_smul]
        · exact absurd (Finset.mem_univ i₀) hmem
      have hprod : ⟪b i₀, u₁⟫_ℝ * ⟪b i₀, w⟫_ℝ = 0 := by
        have horth' := hw_orth
        conv_lhs at horth' => rw [hu_eq]
        rwa [real_inner_smul_left] at horth'
      have hu_ne : ⟪b i₀, u₁⟫_ℝ ≠ 0 := by
        intro hzero
        have hu0 : u₁ = 0 := by rw [hu_eq, hzero, zero_smul]
        have hnorm := hu₁.1
        rw [hu0, norm_zero] at hnorm
        exact zero_ne_one hnorm
      have hw_i0 : ⟪b i₀, w⟫_ℝ = 0 := (mul_eq_zero.mp hprod).resolve_left hu_ne
      have hrepr0 : b.repr w i₀ = 0 := by
        rw [b.repr_apply_apply, hw_i0]
      simp [hrepr0]
  · refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hij : i₁ ≤ i := by
      rw [Fin.le_iff_val_le_val]
      have hi0 : i.val ≠ 0 := fun h0 ↦ hi (Fin.ext h0)
      change 1 ≤ i.val
      omega
    rw [secondEigenvalue_eq_eigenvalues₀_of_isHermitian hSH h1n]
    exact hSH.eigenvalues₀_antitone hij

/-- Repaired sharp Davis–Kahan bound for the top eigenvector of a real symmetric matrix: when
`‖Shat - S‖ < eigengap S`, the sine of the principal angle between any unit top eigenvectors `u₁`
of `S` and `uhat₁` of `Shat` satisfies
`subspaceSinAngle uhat₁ u₁ ≤ ‖Shat - S‖ / (eigengap S - ‖Shat - S‖)`. -/
theorem davisKahan_top_eigenvector_gap_sub_norm {n : ℕ} (hn : 2 ≤ n)
    {S Shat : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsSymm) (hShat : Shat.IsSymm)
    {u₁ uhat₁ : EuclideanSpace ℝ (Fin n)}
    (hu₁ : IsUnitTopEigenvector S u₁) (huhat₁ : IsUnitTopEigenvector Shat uhat₁)
    (hpert : ‖Shat - S‖ < eigengap S) :
    subspaceSinAngle uhat₁ u₁ ≤ ‖Shat - S‖ / (eigengap S - ‖Shat - S‖) := by
  have h0n : 0 < n := by omega
  let _ : Nonempty (Fin n) := ⟨⟨0, h0n⟩⟩
  have hSH : S.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hS
  have hShatH : Shat.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hShat
  let c : ℝ := ⟪u₁, uhat₁⟫_ℝ
  let w : EuclideanSpace ℝ (Fin n) := uhat₁ - c • u₁
  have hw_orth : ⟪u₁, w⟫_ℝ = 0 := by
    simp only [w, c, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      hu₁.1, one_pow, mul_one, sub_self]
  have hw_orth' : ⟪w, u₁⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact hw_orth
  have hw_norm : ‖w‖ = subspaceSinAngle uhat₁ u₁ := by
    rw [subspaceSinAngle_eq_norm_sub_proj huhat₁.1 hu₁.1]
  have hw_quad : ⟪w, S.toEuclideanLin w⟫_ℝ ≤ secondEigenvalue S * ‖w‖ ^ 2 :=
    inner_toEuclideanLin_le_secondEigenvalue hn hS hu₁ hw_orth
  have hdecomp : (Shat - S).toEuclideanLin uhat₁ =
      Shat.lambdaMax • w - S.toEuclideanLin w + (c * (Shat.lambdaMax - S.lambdaMax)) • u₁ := by
    have huhat_eq : uhat₁ = w + c • u₁ := (sub_add_cancel uhat₁ (c • u₁)).symm
    rw [map_sub, LinearMap.sub_apply, huhat₁.2]
    conv_lhs =>
      rw [huhat_eq, smul_add, map_add, map_smul, hu₁.2, smul_smul, smul_smul]
    module
  have hinner_eq : ⟪w, (Shat - S).toEuclideanLin uhat₁⟫_ℝ =
      Shat.lambdaMax * ‖w‖ ^ 2 - ⟪w, S.toEuclideanLin w⟫_ℝ := by
    rw [hdecomp, inner_add_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hw_orth', mul_zero, add_zero]
  have hinner_le : ⟪w, (Shat - S).toEuclideanLin uhat₁⟫_ℝ ≤ ‖Shat - S‖ * ‖w‖ := by
    calc ⟪w, (Shat - S).toEuclideanLin uhat₁⟫_ℝ
        ≤ ‖w‖ * ‖(Shat - S).toEuclideanLin uhat₁‖ := real_inner_le_norm w _
      _ ≤ ‖w‖ * (‖Shat - S‖ * ‖uhat₁‖) :=
          mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le (Shat - S) uhat₁) (norm_nonneg w)
      _ = ‖Shat - S‖ * ‖w‖ := by rw [huhat₁.1, mul_one, mul_comm]
  have hweyl : S.lambdaMax - ‖Shat - S‖ ≤ Shat.lambdaMax := by
    have h := hShatH.abs_eigenvalues₀_sub_le_norm hSH ⟨0, by simpa using h0n⟩
    rw [← hShatH.lambdaMax_eq_eigenvalues₀, ← hSH.lambdaMax_eq_eigenvalues₀] at h
    linarith [(abs_le.mp h).1]
  have hquad_chain : (eigengap S - ‖Shat - S‖) * ‖w‖ ^ 2 ≤ ‖Shat - S‖ * ‖w‖ := by
    have hgap_le : eigengap S - ‖Shat - S‖ ≤ Shat.lambdaMax - secondEigenvalue S := by
      rw [eigengap_def]
      linarith
    calc (eigengap S - ‖Shat - S‖) * ‖w‖ ^ 2
        ≤ (Shat.lambdaMax - secondEigenvalue S) * ‖w‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hgap_le (sq_nonneg ‖w‖)
      _ = Shat.lambdaMax * ‖w‖ ^ 2 - secondEigenvalue S * ‖w‖ ^ 2 := by ring
      _ ≤ Shat.lambdaMax * ‖w‖ ^ 2 - ⟪w, S.toEuclideanLin w⟫_ℝ := by linarith
      _ = ⟪w, (Shat - S).toEuclideanLin uhat₁⟫_ℝ := hinner_eq.symm
      _ ≤ ‖Shat - S‖ * ‖w‖ := hinner_le
  rw [← hw_norm]
  rcases eq_or_lt_of_le (norm_nonneg w) with hw0 | hwpos
  · rw [← hw0]
    exact div_nonneg (norm_nonneg _) (sub_nonneg.mpr hpert.le)
  · rw [le_div_iff₀ (sub_pos.mpr hpert)]
    nlinarith

/-- Repaired sharp Davis–Kahan bound for the top eigenvector of a real symmetric matrix: when
`0 < eigengap S`, the sine of the principal angle between any unit top eigenvectors `u₁` of `S`
and `uhat₁` of `Shat` satisfies `subspaceSinAngle uhat₁ u₁ ≤ 2 * ‖Shat - S‖ / eigengap S`. -/
theorem davisKahan_top_eigenvector {n : ℕ} (hn : 2 ≤ n)
    {S Shat : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsSymm) (hShat : Shat.IsSymm)
    {u₁ uhat₁ : EuclideanSpace ℝ (Fin n)}
    (hu₁ : IsUnitTopEigenvector S u₁) (huhat₁ : IsUnitTopEigenvector Shat uhat₁)
    (hgap : 0 < eigengap S) :
    subspaceSinAngle uhat₁ u₁ ≤ 2 * ‖Shat - S‖ / eigengap S := by
  rcases lt_or_ge ‖Shat - S‖ (eigengap S / 2) with hsmall | hlarge
  · have hpert : ‖Shat - S‖ < eigengap S := by linarith
    have hdk := davisKahan_top_eigenvector_gap_sub_norm hn hS hShat hu₁ huhat₁ hpert
    have hden : eigengap S / 2 ≤ eigengap S - ‖Shat - S‖ := by linarith
    calc subspaceSinAngle uhat₁ u₁
        ≤ ‖Shat - S‖ / (eigengap S - ‖Shat - S‖) := hdk
      _ ≤ ‖Shat - S‖ / (eigengap S / 2) :=
          div_le_div_of_nonneg_left (norm_nonneg _) (half_pos hgap) hden
      _ = 2 * ‖Shat - S‖ / eigengap S := by ring
  · have hone : 1 ≤ 2 * ‖Shat - S‖ / eigengap S := by
      rw [le_div_iff₀ hgap]
      linarith
    exact (subspaceSinAngle_le_one uhat₁ u₁).trans hone

/-- Clamped repaired sharp Davis–Kahan bound: for `0 < eigengap S`,
`subspaceSinAngle uhat₁ u₁ ≤ min 1 (2 * ‖Shat - S‖ / eigengap S)`. -/
theorem davisKahan_top_eigenvector_le_min {n : ℕ} (hn : 2 ≤ n)
    {S Shat : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsSymm) (hShat : Shat.IsSymm)
    {u₁ uhat₁ : EuclideanSpace ℝ (Fin n)}
    (hu₁ : IsUnitTopEigenvector S u₁) (huhat₁ : IsUnitTopEigenvector Shat uhat₁)
    (hgap : 0 < eigengap S) :
    subspaceSinAngle uhat₁ u₁ ≤ min 1 (2 * ‖Shat - S‖ / eigengap S) :=
  le_min (subspaceSinAngle_le_one uhat₁ u₁)
    (davisKahan_top_eigenvector hn hS hShat hu₁ huhat₁ hgap)

/-! ### Helper for `2 × 2` real symmetric eigenvalues -/

private lemma trace_and_det_fin_two {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.IsSymm) :
    let hAH := Matrix.isHermitian_iff_isSymm.mpr hA
    hAH.eigenvalues₀ 0 + hAH.eigenvalues₀ 1 = A 0 0 + A 1 1 ∧
      hAH.eigenvalues₀ 0 * hAH.eigenvalues₀ 1 = A 0 0 * A 1 1 - A 0 1 * A 1 0 ∧
      hAH.eigenvalues₀ 1 ≤ hAH.eigenvalues₀ 0 := by
  intro hAH
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 2)))
  let c : Fin 2 ≃ Fin (Fintype.card (Fin 2)) := finCongr (Fintype.card_fin 2).symm
  have htr : hAH.eigenvalues₀ 0 + hAH.eigenvalues₀ 1 = A 0 0 + A 1 1 := by
    have h1 := hAH.trace_eq_sum_eigenvalues
    simp only [RCLike.ofReal_real_eq_id, id_eq] at h1
    rw [← Equiv.sum_comp e, ← Equiv.sum_comp c] at h1
    simp only [e, c, hAH.eigenvalues_apply_equivOfCardEq, Fin.sum_univ_two,
      Matrix.trace_fin_two] at h1
    exact h1.symm
  have hdet : hAH.eigenvalues₀ 0 * hAH.eigenvalues₀ 1 = A 0 0 * A 1 1 - A 0 1 * A 1 0 := by
    have h1 := hAH.det_eq_prod_eigenvalues
    simp only [RCLike.ofReal_real_eq_id, id_eq] at h1
    rw [← Equiv.prod_comp e, ← Equiv.prod_comp c] at h1
    simp only [e, c, hAH.eigenvalues_apply_equivOfCardEq, Fin.prod_univ_two,
      Matrix.det_fin_two] at h1
    exact h1.symm
  exact ⟨htr, hdet, hAH.eigenvalues₀_antitone (Fin.zero_le 1)⟩

/-! ### Counterexample 1: Positive-definite `2 × 2` matrices -/

/-- Population matrix `\Sigma = \mathrm{diag}(7/10, 3/10)` in Counterexample 1. -/
@[expose] def sigmaPop2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then (7 / 10 : ℝ)
    else if i = 1 ∧ j = 1 then (3 / 10 : ℝ)
    else 0

theorem sigmaPop2_def :
    sigmaPop2 = Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then (7 / 10 : ℝ)
      else if i = 1 ∧ j = 1 then (3 / 10 : ℝ)
      else 0 :=
  rfl

@[simp, grind =]
theorem sigmaPop2_apply (i j : Fin 2) :
    sigmaPop2 i j =
      if i = 0 ∧ j = 0 then (7 / 10 : ℝ)
      else if i = 1 ∧ j = 1 then (3 / 10 : ℝ)
      else 0 :=
  rfl

/-- Perturbed empirical matrix `\widehat\Sigma` in Counterexample 1. -/
@[expose] def sigmaEmp2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then (11 / 20 : ℝ)
    else if i = 1 ∧ j = 1 then (9 / 20 : ℝ)
    else (1 / 10 : ℝ)

theorem sigmaEmp2_def :
    sigmaEmp2 = Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then (11 / 20 : ℝ)
      else if i = 1 ∧ j = 1 then (9 / 20 : ℝ)
      else (1 / 10 : ℝ) :=
  rfl

@[simp, grind =]
theorem sigmaEmp2_apply (i j : Fin 2) :
    sigmaEmp2 i j =
      if i = 0 ∧ j = 0 then (11 / 20 : ℝ)
      else if i = 1 ∧ j = 1 then (9 / 20 : ℝ)
      else (1 / 10 : ℝ) :=
  rfl

theorem sigmaPop2_isSymm : sigmaPop2.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem sigmaEmp2_isSymm : sigmaEmp2.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem sigmaPop2_posDef : sigmaPop2.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr sigmaPop2_isSymm, fun x hx ↦ ?_⟩
  have hquad : x ⬝ᵥ sigmaPop2 *ᵥ x = (7 / 10 : ℝ) * x 0 ^ 2 + (3 / 10 : ℝ) * x 1 ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, sigmaPop2_apply,
      Fin.isValue, and_true, zero_ne_one, one_ne_zero, and_false, ite_true, ite_false]
    ring
  rw [star_trivial, hquad]
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hx
    ext i
    fin_cases i <;> simp [h]
  rcases hne with h0 | h1
  · have hpos : 0 < x 0 ^ 2 := sq_pos_of_ne_zero h0
    nlinarith [sq_nonneg (x 1)]
  · have hpos : 0 < x 1 ^ 2 := sq_pos_of_ne_zero h1
    nlinarith [sq_nonneg (x 0)]

theorem sigmaEmp2_posDef : sigmaEmp2.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr sigmaEmp2_isSymm, fun x hx ↦ ?_⟩
  have hquad : x ⬝ᵥ sigmaEmp2 *ᵥ x =
      (11 / 20 : ℝ) * x 0 ^ 2 + (1 / 5 : ℝ) * x 0 * x 1 + (9 / 20 : ℝ) * x 1 ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, sigmaEmp2_apply,
      Fin.isValue, and_true, zero_ne_one, one_ne_zero, and_false, ite_true, ite_false]
    ring
  rw [star_trivial, hquad]
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hx
    ext i
    fin_cases i <;> simp [h]
  rcases hne with h0 | h1
  · have hpos : 0 < x 0 ^ 2 := sq_pos_of_ne_zero h0
    nlinarith [sq_nonneg (2 * x 0 + x 1), sq_nonneg (x 1)]
  · have hpos : 0 < x 1 ^ 2 := sq_pos_of_ne_zero h1
    nlinarith [sq_nonneg (2 * x 0 + x 1), sq_nonneg (x 0)]

private lemma eigenvalues_sigmaPop2 :
    let hH := Matrix.isHermitian_iff_isSymm.mpr sigmaPop2_isSymm
    hH.eigenvalues₀ 0 = 7 / 10 ∧ hH.eigenvalues₀ 1 = 3 / 10 := by
  intro hH
  obtain ⟨htr, hdet, hle⟩ := trace_and_det_fin_two sigmaPop2_isSymm
  simp only [sigmaPop2_apply] at htr hdet
  norm_num at htr hdet
  constructor <;> nlinarith

theorem lambdaMax_sigmaPop2 : sigmaPop2.lambdaMax = 7 / 10 := by
  rw [(Matrix.isHermitian_iff_isSymm.mpr sigmaPop2_isSymm).lambdaMax_eq_eigenvalues₀]
  exact eigenvalues_sigmaPop2.1

theorem secondEigenvalue_sigmaPop2 : secondEigenvalue sigmaPop2 = 3 / 10 := by
  rw [secondEigenvalue_eq_eigenvalues₀_of_isSymm sigmaPop2_isSymm one_lt_two]
  exact eigenvalues_sigmaPop2.2

theorem eigengap_sigmaPop2 : eigengap sigmaPop2 = 2 / 5 := by
  rw [eigengap_def, lambdaMax_sigmaPop2, secondEigenvalue_sigmaPop2]
  norm_num

theorem eigengap_sigmaPop2_pos : 0 < eigengap sigmaPop2 := by
  rw [eigengap_sigmaPop2]
  norm_num

theorem lambdaMax_sigmaEmp2 : sigmaEmp2.lambdaMax = (10 + Real.sqrt 5) / 20 := by
  have hH := Matrix.isHermitian_iff_isSymm.mpr sigmaEmp2_isSymm
  rw [hH.lambdaMax_eq_eigenvalues₀]
  obtain ⟨htr, hdet, hle⟩ := trace_and_det_fin_two sigmaEmp2_isSymm
  simp only [sigmaEmp2_apply] at htr hdet
  norm_num at htr hdet
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hdiff_sq : (hH.eigenvalues₀ 0 - hH.eigenvalues₀ 1) ^ 2 = (Real.sqrt 5 / 10) ^ 2 := by
    have hid : (hH.eigenvalues₀ 0 - hH.eigenvalues₀ 1) ^ 2 =
        (hH.eigenvalues₀ 0 + hH.eigenvalues₀ 1) ^ 2 -
          4 * (hH.eigenvalues₀ 0 * hH.eigenvalues₀ 1) := by ring
    rw [hid, htr, hdet, div_pow, hsq5]
    norm_num
  have hdiff : hH.eigenvalues₀ 0 - hH.eigenvalues₀ 1 = Real.sqrt 5 / 10 :=
    (sq_eq_sq₀ (sub_nonneg.mpr hle) (by positivity)).mp hdiff_sq
  change hH.eigenvalues₀ 0 = (10 + Real.sqrt 5) / 20
  linarith

theorem sub_sigmaEmp2_sigmaPop2_sq :
    (sigmaEmp2 - sigmaPop2) ^ 2 = (13 / 400 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  rw [pow_two]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, sigmaEmp2_apply, sigmaPop2_apply] <;>
    norm_num

theorem norm_sigmaEmp2_sub_sigmaPop2 : ‖sigmaEmp2 - sigmaPop2‖ = Real.sqrt 13 / 20 := by
  have hsymm : (sigmaEmp2 - sigmaPop2).IsSymm := sigmaEmp2_isSymm.sub sigmaPop2_isSymm
  have hH : (sigmaEmp2 - sigmaPop2).IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hsymm
  have hsq : ‖sigmaEmp2 - sigmaPop2‖ ^ 2 = 13 / 400 := by
    calc ‖sigmaEmp2 - sigmaPop2‖ ^ 2
        = ‖sigmaEmp2 - sigmaPop2‖ * ‖sigmaEmp2 - sigmaPop2‖ := pow_two _
      _ = ‖(sigmaEmp2 - sigmaPop2)ᴴ * (sigmaEmp2 - sigmaPop2)‖ :=
          (Matrix.l2_opNorm_conjTranspose_mul_self _).symm
      _ = ‖(sigmaEmp2 - sigmaPop2) ^ 2‖ := by rw [hH.eq, pow_two]
      _ = ‖(13 / 400 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)‖ := by
          rw [sub_sigmaEmp2_sigmaPop2_sq]
      _ = 13 / 400 := by
          rw [norm_smul, Real.norm_of_nonneg (by norm_num), ← Matrix.diagonal_one,
            Matrix.l2_opNorm_diagonal]
          simp
  have hsqrt : ‖sigmaEmp2 - sigmaPop2‖ = Real.sqrt (13 / 400) := by
    rw [← Real.sqrt_sq (norm_nonneg (sigmaEmp2 - sigmaPop2)), hsq]
  rw [hsqrt, Real.sqrt_div (by norm_num), show (400 : ℝ) = 20 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]

theorem norm_sigmaEmp2_sub_sigmaPop2_lt_eigengap :
    ‖sigmaEmp2 - sigmaPop2‖ < eigengap sigmaPop2 := by
  rw [norm_sigmaEmp2_sub_sigmaPop2, eigengap_sigmaPop2]
  have hsqrt13 : Real.sqrt 13 < 8 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

theorem exists_isUnitTopEigenvector_sigmaPop2 :
    ∃ u₁ : EuclideanSpace ℝ (Fin 2), IsUnitTopEigenvector sigmaPop2 u₁ :=
  exists_isUnitTopEigenvector (by norm_num) sigmaPop2_isSymm

theorem exists_isUnitTopEigenvector_sigmaEmp2 :
    ∃ uhat₁ : EuclideanSpace ℝ (Fin 2), IsUnitTopEigenvector sigmaEmp2 uhat₁ :=
  exists_isUnitTopEigenvector (by norm_num) sigmaEmp2_isSymm

/-- Counterexample to the unscaled Davis–Kahan top-eigenvector inequality on positive-definite
`2 × 2` matrices with `‖\widehat\Sigma - \Sigma‖_{\mathrm{op}} < \Delta`: for every choice of
unit top eigenvectors `u₁` of `sigmaPop2` and `uhat₁` of `sigmaEmp2`,
`‖sigmaEmp2 - sigmaPop2‖ / eigengap sigmaPop2 < subspaceSinAngle uhat₁ u₁`. -/
theorem erratum_eq674_counterexample_posDef {u₁ uhat₁ : EuclideanSpace ℝ (Fin 2)}
    (hu₁ : IsUnitTopEigenvector sigmaPop2 u₁)
    (huhat₁ : IsUnitTopEigenvector sigmaEmp2 uhat₁) :
    ‖sigmaEmp2 - sigmaPop2‖ / eigengap sigmaPop2 < subspaceSinAngle uhat₁ u₁ := by
  have hu₁_norm : u₁ 0 ^ 2 + u₁ 1 ^ 2 = 1 := by
    simpa only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs,
      hu₁.1, one_pow] using (EuclideanSpace.norm_sq_eq u₁).symm
  have hu₁_eig1 : (3 / 10 : ℝ) * u₁ 1 = (7 / 10 : ℝ) * u₁ 1 := by
    have hrow := congr_fun (congr_arg WithLp.ofLp hu₁.2) 1
    simpa [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      sigmaPop2_apply, lambdaMax_sigmaPop2] using hrow
  have hu₁_1 : u₁ 1 = 0 := by linarith
  have hu₁_0_sq : u₁ 0 ^ 2 = 1 := by nlinarith
  have huhat_norm : uhat₁ 0 ^ 2 + uhat₁ 1 ^ 2 = 1 := by
    simpa only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs,
      huhat₁.1, one_pow] using (EuclideanSpace.norm_sq_eq uhat₁).symm
  have huhat_row0 :
      (11 / 20 : ℝ) * uhat₁ 0 + (1 / 10 : ℝ) * uhat₁ 1 =
        ((10 + Real.sqrt 5) / 20) * uhat₁ 0 := by
    have hrow := congr_fun (congr_arg WithLp.ofLp huhat₁.2) 0
    simpa [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      sigmaEmp2_apply, lambdaMax_sigmaEmp2] using hrow
  have hrel : 2 * uhat₁ 1 = (Real.sqrt 5 - 1) * uhat₁ 0 := by linarith
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have huhat_0_sq : uhat₁ 0 ^ 2 = 1 - uhat₁ 1 ^ 2 := by linarith
  have hrel_sq : 4 * uhat₁ 1 ^ 2 = (6 - 2 * Real.sqrt 5) * (1 - uhat₁ 1 ^ 2) := by
    calc 4 * uhat₁ 1 ^ 2 = (2 * uhat₁ 1) ^ 2 := by ring
      _ = ((Real.sqrt 5 - 1) * uhat₁ 0) ^ 2 := by rw [hrel]
      _ = (Real.sqrt 5 ^ 2 - 2 * Real.sqrt 5 + 1) * uhat₁ 0 ^ 2 := by ring
      _ = (6 - 2 * Real.sqrt 5) * (1 - uhat₁ 1 ^ 2) := by rw [hsq5, huhat_0_sq]; ring
  have huhat_1_sq : uhat₁ 1 ^ 2 = (5 - Real.sqrt 5) / 10 := by
    have hlin : (10 - 2 * Real.sqrt 5) * uhat₁ 1 ^ 2 =
        (10 - 2 * Real.sqrt 5) * ((5 - Real.sqrt 5) / 10) := by
      have hid : (10 - 2 * Real.sqrt 5) * ((5 - Real.sqrt 5) / 10) =
          (50 - 20 * Real.sqrt 5 + 2 * Real.sqrt 5 ^ 2) / 10 := by ring
      rw [hid, hsq5]
      linarith
    have hsqrt5_lt3 : Real.sqrt 5 < 3 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    exact mul_left_cancel₀ (by linarith) hlin
  have hsin_sq : subspaceSinAngle uhat₁ u₁ ^ 2 = (5 - Real.sqrt 5) / 10 := by
    rw [subspaceSinAngle_sq huhat₁.1 hu₁.1, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial, hu₁_1, zero_mul, add_zero]
    calc 1 - (u₁ 0 * uhat₁ 0) ^ 2
        = 1 - uhat₁ 0 ^ 2 * u₁ 0 ^ 2 := by ring
      _ = 1 - uhat₁ 0 ^ 2 := by rw [hu₁_0_sq, mul_one]
      _ = uhat₁ 1 ^ 2 := by linarith
      _ = (5 - Real.sqrt 5) / 10 := huhat_1_sq
  have hratio_sq : (‖sigmaEmp2 - sigmaPop2‖ / eigengap sigmaPop2) ^ 2 = 13 / 64 := by
    rw [norm_sigmaEmp2_sub_sigmaPop2, eigengap_sigmaPop2, div_pow, div_pow,
      Real.sq_sqrt (by norm_num)]
    norm_num
  have hsq_lt : (‖sigmaEmp2 - sigmaPop2‖ / eigengap sigmaPop2) ^ 2 <
      subspaceSinAngle uhat₁ u₁ ^ 2 := by
    rw [hratio_sq, hsin_sq]
    have hsqrt5_lt : 32 * Real.sqrt 5 < 95 := by
      nlinarith [Real.sqrt_nonneg 5]
    linarith
  have hratio_nonneg : 0 ≤ ‖sigmaEmp2 - sigmaPop2‖ / eigengap sigmaPop2 :=
    div_nonneg (norm_nonneg _) eigengap_sigmaPop2_pos.le
  nlinarith [subspaceSinAngle_nonneg uhat₁ u₁]

/-- Multiplicative form of `erratum_eq674_counterexample_posDef`:
`‖sigmaEmp2 - sigmaPop2‖ < eigengap sigmaPop2 * subspaceSinAngle uhat₁ u₁`. -/
theorem erratum_eq674_counterexample_posDef_mul {u₁ uhat₁ : EuclideanSpace ℝ (Fin 2)}
    (hu₁ : IsUnitTopEigenvector sigmaPop2 u₁)
    (huhat₁ : IsUnitTopEigenvector sigmaEmp2 uhat₁) :
    ‖sigmaEmp2 - sigmaPop2‖ < eigengap sigmaPop2 * subspaceSinAngle uhat₁ u₁ := by
  simpa only [mul_comm] using
    (div_lt_iff₀ eigengap_sigmaPop2_pos).mp (erratum_eq674_counterexample_posDef hu₁ huhat₁)

/-! ### Counterexample 2: Second-moment matrices of unit vectors -/

/-- First standard basis vector `(1, 0)` in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def unitVec0 : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0)

theorem unitVec0_def :
    unitVec0 = WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0) :=
  rfl

@[simp, grind =]
theorem unitVec0_apply (i : Fin 2) :
    unitVec0 i = if i = 0 then (1 : ℝ) else 0 :=
  rfl

theorem norm_unitVec0 : ‖unitVec0‖ = 1 := by
  have hsq : ‖unitVec0‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [unitVec0_apply]
  nlinarith [norm_nonneg unitVec0]

/-- Second standard basis vector `(0, 1)` in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def unitVec1 : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 1 then (1 : ℝ) else 0)

theorem unitVec1_def :
    unitVec1 = WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 1 then (1 : ℝ) else 0) :=
  rfl

@[simp, grind =]
theorem unitVec1_apply (i : Fin 2) :
    unitVec1 i = if i = 1 then (1 : ℝ) else 0 :=
  rfl

theorem norm_unitVec1 : ‖unitVec1‖ = 1 := by
  have hsq : ‖unitVec1‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [unitVec1_apply]
  nlinarith [norm_nonneg unitVec1]

/-- Three-point sample of unit vectors `(1, 0), (0, 1), (0, 1)` in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def qSample (i : Fin 3) : EuclideanSpace ℝ (Fin 2) :=
  if i = 0 then unitVec0 else unitVec1

theorem qSample_def (i : Fin 3) :
    qSample i = if i = 0 then unitVec0 else unitVec1 :=
  rfl

@[simp, grind =]
theorem qSample_zero : qSample 0 = unitVec0 := rfl

@[simp, grind =]
theorem qSample_one : qSample 1 = unitVec1 := rfl

@[simp, grind =]
theorem qSample_two : qSample 2 = unitVec1 := rfl

theorem norm_qSample (i : Fin 3) : ‖qSample i‖ = 1 := by
  fin_cases i
  · exact norm_unitVec0
  · exact norm_unitVec1
  · exact norm_unitVec1

/-- Discrete probability law `(4/5) \delta_{e_1} + (1/5) \delta_{e_2}` supported on unit vectors
in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def μUnit : Measure (EuclideanSpace ℝ (Fin 2)) :=
  ENNReal.ofReal (4 / 5) • Measure.dirac unitVec0 +
    ENNReal.ofReal (1 / 5) • Measure.dirac unitVec1

theorem μUnit_def :
    μUnit = ENNReal.ofReal (4 / 5) • Measure.dirac unitVec0 +
      ENNReal.ofReal (1 / 5) • Measure.dirac unitVec1 :=
  rfl

theorem isProbabilityMeasure_μUnit : IsProbabilityMeasure μUnit := by
  refine ⟨?_⟩
  rw [μUnit_def, add_apply, smul_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Measure.dirac_apply' _ MeasurableSet.univ]
  simp only [Set.indicator_of_mem (Set.mem_univ _), Pi.one_apply, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

theorem ae_norm_eq_one_μUnit : ∀ᵐ v ∂μUnit, ‖v‖ = 1 := by
  rw [μUnit_def, ae_add_measure_iff]
  refine ⟨?_, ?_⟩
  · refine Measure.ae_smul_measure ?_ _
    rw [ae_dirac_iff (isClosed_eq continuous_norm continuous_const).measurableSet]
    exact norm_unitVec0
  · refine Measure.ae_smul_measure ?_ _
    rw [ae_dirac_iff (isClosed_eq continuous_norm continuous_const).measurableSet]
    exact norm_unitVec1

theorem ae_norm_le_one_μUnit : ∀ᵐ v ∂μUnit, ‖v‖ ≤ 1 := by
  filter_upwards [ae_norm_eq_one_μUnit] with v hv
  exact hv.le

/-- Population second-moment matrix `\Sigma_q = \mathbb{E}_{q \sim \mu_{\mathrm{unit}}}[q q^\top]`.
-/
@[expose] def sigmaPopUnit : Matrix (Fin 2) (Fin 2) ℝ :=
  ∫ v : EuclideanSpace ℝ (Fin 2), Matrix.vecMulVec (WithLp.ofLp v) (WithLp.ofLp v) ∂μUnit

theorem sigmaPopUnit_def :
    sigmaPopUnit =
      ∫ v : EuclideanSpace ℝ (Fin 2), Matrix.vecMulVec (WithLp.ofLp v) (WithLp.ofLp v) ∂μUnit :=
  rfl

/-- Empirical second-moment matrix `\widehat\Sigma_q = \frac{1}{3} \sum_{i=1}^3 q_i q_i^\top`. -/
@[expose] def sigmaEmpUnit : Matrix (Fin 2) (Fin 2) ℝ :=
  (3 : ℝ)⁻¹ • ∑ i : Fin 3, Matrix.vecMulVec (WithLp.ofLp (qSample i)) (WithLp.ofLp (qSample i))

theorem sigmaEmpUnit_def :
    sigmaEmpUnit =
      (3 : ℝ)⁻¹ •
        ∑ i : Fin 3, Matrix.vecMulVec (WithLp.ofLp (qSample i)) (WithLp.ofLp (qSample i)) :=
  rfl

theorem sigmaPopUnit_eq_diagonal :
    sigmaPopUnit = Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then (4 / 5 : ℝ) else 1 / 5) := by
  let f : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ :=
    fun v ↦ Matrix.vecMulVec (WithLp.ofLp v) (WithLp.ofLp v)
  have h0 : Integrable f (ENNReal.ofReal (4 / 5) • Measure.dirac unitVec0) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  have h1 : Integrable f (ENNReal.ofReal (1 / 5) • Measure.dirac unitVec1) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  have hint : sigmaPopUnit = (4 / 5 : ℝ) • f unitVec0 + (1 / 5 : ℝ) • f unitVec1 := by
    change ∫ v, f v ∂μUnit = _
    rw [μUnit_def, integral_add_measure h0 h1, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac, ENNReal.toReal_ofReal (by norm_num),
      ENNReal.toReal_ofReal (by norm_num)]
  rw [hint]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [f, Matrix.vecMulVec_apply, unitVec0_apply, unitVec1_apply]

theorem sigmaEmpUnit_eq_diagonal :
    sigmaEmpUnit = Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then (1 / 3 : ℝ) else 2 / 3) := by
  rw [sigmaEmpUnit_def, Fin.sum_univ_three]
  ext i j
  fin_cases i <;> fin_cases j
  · simp [Matrix.vecMulVec_apply, qSample_zero, qSample_one, qSample_two,
      unitVec0_apply, unitVec1_apply]
  · simp [Matrix.vecMulVec_apply, qSample_zero, qSample_one, qSample_two,
      unitVec0_apply, unitVec1_apply]
  · simp [Matrix.vecMulVec_apply, qSample_zero, qSample_one, qSample_two,
      unitVec0_apply, unitVec1_apply]
  · simp [Matrix.vecMulVec_apply, qSample_zero, qSample_one, qSample_two,
      unitVec0_apply, unitVec1_apply]
    norm_num

@[simp, grind =]
theorem sigmaPopUnit_apply (i j : Fin 2) :
    sigmaPopUnit i j =
      if i = 0 ∧ j = 0 then (4 / 5 : ℝ) else if i = 1 ∧ j = 1 then (1 / 5 : ℝ) else 0 := by
  rw [sigmaPopUnit_eq_diagonal]
  fin_cases i <;> fin_cases j <;> simp

@[simp, grind =]
theorem sigmaEmpUnit_apply (i j : Fin 2) :
    sigmaEmpUnit i j =
      if i = 0 ∧ j = 0 then (1 / 3 : ℝ) else if i = 1 ∧ j = 1 then (2 / 3 : ℝ) else 0 := by
  rw [sigmaEmpUnit_eq_diagonal]
  fin_cases i <;> fin_cases j <;> simp

theorem sigmaPopUnit_isSymm : sigmaPopUnit.IsSymm := by
  rw [sigmaPopUnit_eq_diagonal]
  exact Matrix.isSymm_diagonal _

theorem sigmaEmpUnit_isSymm : sigmaEmpUnit.IsSymm := by
  rw [sigmaEmpUnit_eq_diagonal]
  exact Matrix.isSymm_diagonal _

theorem sigmaPopUnit_posDef : sigmaPopUnit.PosDef := by
  rw [sigmaPopUnit_eq_diagonal, Matrix.posDef_diagonal_iff]
  intro i
  fin_cases i <;> norm_num

theorem sigmaEmpUnit_posDef : sigmaEmpUnit.PosDef := by
  rw [sigmaEmpUnit_eq_diagonal, Matrix.posDef_diagonal_iff]
  intro i
  fin_cases i <;> norm_num

private lemma eigenvalues_sigmaPopUnit :
    let hH := Matrix.isHermitian_iff_isSymm.mpr sigmaPopUnit_isSymm
    hH.eigenvalues₀ 0 = 4 / 5 ∧ hH.eigenvalues₀ 1 = 1 / 5 := by
  intro hH
  obtain ⟨htr, hdet, hle⟩ := trace_and_det_fin_two sigmaPopUnit_isSymm
  simp only [sigmaPopUnit_apply] at htr hdet
  norm_num at htr hdet
  constructor <;> nlinarith

private lemma eigenvalues_sigmaEmpUnit :
    let hH := Matrix.isHermitian_iff_isSymm.mpr sigmaEmpUnit_isSymm
    hH.eigenvalues₀ 0 = 2 / 3 ∧ hH.eigenvalues₀ 1 = 1 / 3 := by
  intro hH
  obtain ⟨htr, hdet, hle⟩ := trace_and_det_fin_two sigmaEmpUnit_isSymm
  simp only [sigmaEmpUnit_apply] at htr hdet
  norm_num at htr hdet
  constructor <;> nlinarith

theorem lambdaMax_sigmaPopUnit : sigmaPopUnit.lambdaMax = 4 / 5 := by
  rw [(Matrix.isHermitian_iff_isSymm.mpr sigmaPopUnit_isSymm).lambdaMax_eq_eigenvalues₀]
  exact eigenvalues_sigmaPopUnit.1

theorem secondEigenvalue_sigmaPopUnit : secondEigenvalue sigmaPopUnit = 1 / 5 := by
  rw [secondEigenvalue_eq_eigenvalues₀_of_isSymm sigmaPopUnit_isSymm one_lt_two]
  exact eigenvalues_sigmaPopUnit.2

theorem eigengap_sigmaPopUnit : eigengap sigmaPopUnit = 3 / 5 := by
  rw [eigengap_def, lambdaMax_sigmaPopUnit, secondEigenvalue_sigmaPopUnit]
  norm_num

theorem eigengap_sigmaPopUnit_pos : 0 < eigengap sigmaPopUnit := by
  rw [eigengap_sigmaPopUnit]
  norm_num

theorem lambdaMax_sigmaEmpUnit : sigmaEmpUnit.lambdaMax = 2 / 3 := by
  rw [(Matrix.isHermitian_iff_isSymm.mpr sigmaEmpUnit_isSymm).lambdaMax_eq_eigenvalues₀]
  exact eigenvalues_sigmaEmpUnit.1

theorem norm_sigmaEmpUnit_sub_sigmaPopUnit : ‖sigmaEmpUnit - sigmaPopUnit‖ = 7 / 15 := by
  have hdiff : sigmaEmpUnit - sigmaPopUnit =
      Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then (-7 / 15 : ℝ) else 7 / 15) := by
    ext i j
    rw [Matrix.sub_apply, sigmaEmpUnit_apply, sigmaPopUnit_apply, Matrix.diagonal_apply]
    fin_cases i <;> fin_cases j <;> norm_num
  rw [hdiff, Matrix.l2_opNorm_diagonal]
  refine le_antisymm ?_ ?_
  · refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ ?_
    fin_cases i <;> norm_num
  · simpa using norm_le_pi_norm
      (fun i : Fin 2 ↦ if i = 0 then (-7 / 15 : ℝ) else 7 / 15) 1

theorem norm_sigmaEmpUnit_sub_sigmaPopUnit_lt_eigengap :
    ‖sigmaEmpUnit - sigmaPopUnit‖ < eigengap sigmaPopUnit := by
  rw [norm_sigmaEmpUnit_sub_sigmaPopUnit, eigengap_sigmaPopUnit]
  norm_num

theorem exists_isUnitTopEigenvector_sigmaPopUnit :
    ∃ u₁ : EuclideanSpace ℝ (Fin 2), IsUnitTopEigenvector sigmaPopUnit u₁ :=
  exists_isUnitTopEigenvector (by norm_num) sigmaPopUnit_isSymm

theorem exists_isUnitTopEigenvector_sigmaEmpUnit :
    ∃ uhat₁ : EuclideanSpace ℝ (Fin 2), IsUnitTopEigenvector sigmaEmpUnit uhat₁ :=
  exists_isUnitTopEigenvector (by norm_num) sigmaEmpUnit_isSymm

/-- Counterexample to the unscaled Davis–Kahan top-eigenvector inequality on genuine population
and empirical second-moment matrices of unit vectors (`‖q‖₂ = 1`): for every choice of unit top
eigenvectors `u₁` of `sigmaPopUnit` and `uhat₁` of `sigmaEmpUnit`, `subspaceSinAngle uhat₁ u₁ = 1`
whereas `‖sigmaEmpUnit - sigmaPopUnit‖ / eigengap sigmaPopUnit = 7 / 9 < 1`. -/
theorem erratum_eq674_counterexample_unitSample {u₁ uhat₁ : EuclideanSpace ℝ (Fin 2)}
    (hu₁ : IsUnitTopEigenvector sigmaPopUnit u₁)
    (huhat₁ : IsUnitTopEigenvector sigmaEmpUnit uhat₁) :
    subspaceSinAngle uhat₁ u₁ = 1 ∧
      ‖sigmaEmpUnit - sigmaPopUnit‖ / eigengap sigmaPopUnit = 7 / 9 ∧
      ‖sigmaEmpUnit - sigmaPopUnit‖ / eigengap sigmaPopUnit < subspaceSinAngle uhat₁ u₁ := by
  have hu₁_eig1 : (1 / 5 : ℝ) * u₁ 1 = (4 / 5 : ℝ) * u₁ 1 := by
    have heig := hu₁.2
    rw [lambdaMax_sigmaPopUnit, sigmaPopUnit_eq_diagonal] at heig
    have hrow := congr_fun (congr_arg WithLp.ofLp heig) 1
    simpa [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.diagonal_apply] using hrow
  have hu₁_1 : u₁ 1 = 0 := by linarith
  have huhat_eig0 : (1 / 3 : ℝ) * uhat₁ 0 = (2 / 3 : ℝ) * uhat₁ 0 := by
    have heig := huhat₁.2
    rw [lambdaMax_sigmaEmpUnit, sigmaEmpUnit_eq_diagonal] at heig
    have hrow := congr_fun (congr_arg WithLp.ofLp heig) 0
    simpa [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.diagonal_apply] using hrow
  have huhat_0 : uhat₁ 0 = 0 := by linarith
  have hsin : subspaceSinAngle uhat₁ u₁ = 1 := by
    rw [subspaceSinAngle_def, PiLp.inner_apply, Fin.sum_univ_two]
    simp [RCLike.inner_apply, hu₁_1, huhat_0]
  have hratio : ‖sigmaEmpUnit - sigmaPopUnit‖ / eigengap sigmaPopUnit = 7 / 9 := by
    rw [norm_sigmaEmpUnit_sub_sigmaPopUnit, eigengap_sigmaPopUnit]
    norm_num
  refine ⟨hsin, hratio, ?_⟩
  linarith

end Papers.arxiv_2602_01582
