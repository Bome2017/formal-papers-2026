module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Don Li, "On the Condition Number Upper
   Bound of the L-BFGS Inverse Hessian Approximation Matrix with a Two-Sided Geometric Envelope
   Safeguarding Mechanism", arXiv:2607.05836, https://arxiv.org/abs/2607.05836. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Perturbation
public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic
public import PaperLib.Optimization.FirstOrder.LBFGS
public import PaperLib.Optimization.FirstOrder.QuasiNewton

import PaperLib.NumericalAnalysis.LinearAlgebra.LowRankPreconditioning
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Section 3: Trace-Determinant Analysis and Uniform Condition Number Upper Bound

This module formalizes Section 3 of Don Li, *On the Condition Number Upper Bound of the L-BFGS
Inverse Hessian Approximation Matrix with a Two-Sided Geometric Envelope Safeguarding Mechanism*
(`arXiv:2607.05836`), establishing the Byrd–Nocedal trace-determinant identities, the
transcendental root calculus for `λ - Real.log λ = C* - n + 1`, counterexamples to the
inverse-matrix Lemma 5 statement and the intermediate `[m₁, M₁]` / `ψ(H_{k+1}) ≤ C*` claims,
and an unconditional proof under standard Lean axioms of the headline uniform condition number
upper bound `κ(H_{k+1}) ≤ κ_max = M₁ / m₁`.

## Main declarations

- **Byrd–Nocedal potential & primal/inverse BFGS identities**: `byrdNocedalPsi`,
  `byrdNocedalPsi_eq_sum_eigenvalues`, `byrdNocedalPsi_bfgsUpdate_eq`,
  `byrdNocedalPsi_bfgsUpdate_le`, `byrdNocedalPsi_bfgsInvUpdate_eq`, and the concrete `Fin 2`
  counterexample `lemma5_inverse_psi_counterexample`.
- **Bounding constant `C*` & transcendental roots `m₁, M₁`**: `traceDetBoundCStar`,
  `transcendentalPsi`, `lowerTranscendentalRoot`, `upperTranscendentalRoot`,
  `twoSidedLowerRoot`, `twoSidedUpperRoot`, `twoSidedKappaMax`, monotonicity in `m`, root
  equations and interval enclosure `mem_Icc_transcendentalRoots_of_le`, and positivity/growth
  bounds (`traceDetBoundCStar_upper_bound`, `one_le_twoSidedKappaMax`).
- **Two-Sided L-BFGS uniform condition number bound (Theorem 6)**:
  `twoSidedLbfgs_spectralCond_le`, `twoSidedLbfgs_l2CondNumber_le`,
  `twoSidedLbfgs_scaled_spectralCond_le`, `twoSidedLbfgs_spectralCond_le_nil`, and the concrete
  `Fin 2` witness `psi_and_maxEigenvalue_exceed_cStar_and_M1_witness` showing that
  `ψ(H) > C*` and `λ_max(H) > M₁` can occur while `κ(H) ≤ M₁ / m₁` remains true.

## Source correspondence

- `Li_26.tex`, Section 3 (lines 406–614):
  - Eq. `(ψ)`: `byrdNocedalPsi` (`_def`, `_smul_one`, `_eq_sum_eigenvalues`).
  - Lemma 5 (Byrd–Nocedal trace-determinant lemma): `byrdNocedalPsi_bfgsUpdate_eq`,
    `byrdNocedalPsi_bfgsUpdate_le`, `byrdNocedalPsi_bfgsUpdate_one_eq`,
    `byrdNocedalPsi_bfgsInvUpdate_eq`, `lemma5_inverse_psi_counterexample`.
  - Eqs. (27)–(35): `traceDetBoundCStar`, `lowerTranscendentalRoot`, `upperTranscendentalRoot`,
    `twoSidedLowerRoot`, `twoSidedUpperRoot`, `twoSidedKappaMax`, `traceDetBoundCStar_mono_m`,
    `twoSidedKappaMax_mono_m`, `psi_and_maxEigenvalue_exceed_cStar_and_M1_witness`.
  - Theorem 6 (uniform bound `κ(H_{k+1}) ≤ κ_max`): `twoSidedLbfgs_spectralCond_le`,
    `twoSidedLbfgs_l2CondNumber_le`, `twoSidedLbfgs_scaled_spectralCond_le`,
    `twoSidedLbfgs_spectralCond_le_nil`.
  - Remark (asymptotic finiteness and explicit upper growth): `traceDetBoundCStar_upper_bound`,
    `twoSidedKappaMax_pos`, `one_le_twoSidedKappaMax`.

## Formalization Notes

- **Erratum 1 (Primal vs. inverse swap in Lemma 5)**: Lemma 5 in `Li_26.tex` states the primal
  Byrd–Nocedal trace-determinant inequality for the inverse BFGS matrix `H_{k+1}` with
  `‖s_k‖² / (y_k^T s_k)` in place of `‖y_k‖² / (y_k^T s_k)`. We prove both the exact primal
  identity/bound and the exact inverse identity, together with the concrete `Fin 2`
  counterexample `lemma5_inverse_psi_counterexample` satisfying all standing assumptions.
- **Erratum 2 (Intermediate `ψ(H_{k+1}) ≤ C*` and `λ_i(H_{k+1}) ∈ [m₁, M₁]` claims)**: The
  interleaving step in the proof of Theorem 6 combines inverse-BFGS `ψ` with primal-BFGS trace
  bounds and sums `m̂` terms of `ln(sᵀ B s / yᵀ s)` using `λ_max(B)` rather than `tr(B)`'s
  proper scale; `psi_and_maxEigenvalue_exceed_cStar_and_M1_witness` shows both `ψ(H) > C*` and
  `λ_max(H) > M₁` on a valid 2-step `Fin 2` buffer. Nevertheless, the headline bound
  `κ(H_{k+1}) ≤ M₁ / m₁` holds unconditionally for all `n ≥ 1`, `m`, and `0 < ε ≤ M`, proved
  here via primal Loewner bounds, inverse Rayleigh recursion, and concavity of `Real.log`.
-/

@[expose] public section

open Matrix
open scoped MatrixOrder

namespace Papers.arxiv_2607_05836

/-! ### Part 1: Byrd–Nocedal Trace-Determinant Potential and Primal/Inverse Identities -/

section ByrdNocedalPsi

private lemma dotProduct_self_nonneg_local {ι : Type*} [Fintype ι] (v : ι → ℝ) : 0 ≤ v ⬝ᵥ v := by
  simpa [dotProduct] using Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The **Byrd–Nocedal trace-determinant potential** `ψ(A) := tr(A) - ln(det(A))`. -/
noncomputable def byrdNocedalPsi (A : Matrix ι ι ℝ) : ℝ :=
  A.trace - Real.log A.det

/-- Definitional unfolding of `byrdNocedalPsi`. -/
theorem byrdNocedalPsi_def (A : Matrix ι ι ℝ) :
    byrdNocedalPsi A = A.trace - Real.log A.det := rfl

/-- Evaluation of `byrdNocedalPsi` on a scalar multiple `γ • 1` of the identity matrix. -/
theorem byrdNocedalPsi_smul_one (γ : ℝ) :
    byrdNocedalPsi (γ • (1 : Matrix ι ι ℝ)) =
      (Fintype.card ι : ℝ) * γ - (Fintype.card ι : ℝ) * Real.log γ := by
  rw [byrdNocedalPsi_def, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, mul_comm,
    Matrix.det_smul, Matrix.det_one, mul_one, Real.log_pow]

/-- Spectral expansion of `byrdNocedalPsi A` for positive definite `A`:
`ψ(A) = ∑ i, (λ_i - Real.log λ_i)`. -/
theorem byrdNocedalPsi_eq_sum_eigenvalues {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    byrdNocedalPsi A =
      ∑ i : ι, (hA.isHermitian.eigenvalues i - Real.log (hA.isHermitian.eigenvalues i)) := by
  have htr : A.trace = ∑ i : ι, hA.isHermitian.eigenvalues i := by
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using hA.isHermitian.trace_eq_sum_eigenvalues
  have hdet : A.det = ∏ i : ι, hA.isHermitian.eigenvalues i := by
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using hA.isHermitian.det_eq_prod_eigenvalues
  have hne : ∀ i ∈ (Finset.univ : Finset ι), hA.isHermitian.eigenvalues i ≠ 0 :=
    fun i _ ↦ (hA.eigenvalues_pos i).ne'
  rw [byrdNocedalPsi_def, htr, hdet, Real.log_prod hne]
  simp only [Finset.sum_sub_distrib]

/-- For every `x > 0`, `1 ≤ x - Real.log x`. -/
private lemma one_le_sub_log {x : ℝ} (hx : 0 < x) : 1 ≤ x - Real.log x := by
  linarith [Real.log_le_sub_one_of_pos hx]

/-- For `x > 0`, `x - Real.log x = 1` if and only if `x = 1`. -/
private lemma sub_log_eq_one_iff {x : ℝ} (hx : 0 < x) : x - Real.log x = 1 ↔ x = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  by_contra hne
  linarith [Real.log_lt_sub_one_of_pos hx hne]

/-- Global lower bound on `byrdNocedalPsi A` for positive definite `A`:
`Fintype.card ι ≤ byrdNocedalPsi A`. -/
theorem card_le_byrdNocedalPsi {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    (Fintype.card ι : ℝ) ≤ byrdNocedalPsi A := by
  rw [byrdNocedalPsi_eq_sum_eigenvalues hA]
  calc (Fintype.card ι : ℝ) = ∑ _i : ι, (1 : ℝ) := by simp
    _ ≤ ∑ i : ι, (hA.isHermitian.eigenvalues i - Real.log (hA.isHermitian.eigenvalues i)) :=
      Finset.sum_le_sum fun i _ ↦ one_le_sub_log (hA.eigenvalues_pos i)

/-- Single-eigenvalue Byrd–Nocedal upper bound: for every `k : ι`,
`λ_k - Real.log λ_k ≤ byrdNocedalPsi A - Fintype.card ι + 1`. -/
theorem eigenvalue_sub_log_le_byrdNocedalPsi {A : Matrix ι ι ℝ} (hA : A.PosDef) (k : ι) :
    hA.isHermitian.eigenvalues k - Real.log (hA.isHermitian.eigenvalues k) ≤
      byrdNocedalPsi A - (Fintype.card ι : ℝ) + 1 := by
  rw [byrdNocedalPsi_eq_sum_eigenvalues hA]
  set f : ι → ℝ := fun i ↦ hA.isHermitian.eigenvalues i - Real.log (hA.isHermitian.eigenvalues i)
  have hsplit : ∑ i : ι, f i = f k + ∑ i ∈ Finset.univ.erase k, f i :=
    (Finset.add_sum_erase Finset.univ f (Finset.mem_univ k)).symm
  have hrest : (Fintype.card ι : ℝ) - 1 ≤ ∑ i ∈ Finset.univ.erase k, f i := by
    have hpos : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.mpr ⟨k⟩
    have hcard : ((Finset.univ.erase k : Finset ι).card : ℝ) = (Fintype.card ι : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Nat.cast_sub hpos,
        Nat.cast_one]
    calc (Fintype.card ι : ℝ) - 1 = ∑ _i ∈ Finset.univ.erase k, (1 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
      _ ≤ ∑ i ∈ Finset.univ.erase k, f i :=
          Finset.sum_le_sum fun i _ ↦ one_le_sub_log (hA.eigenvalues_pos i)
  linarith

/-- **Exact primal BFGS trace-determinant identity**: for positive definite `B`, `s ≠ 0`, and
`0 < y ⬝ᵥ s`,
`ψ(bfgsUpdate B s y) = ψ(B) - (B s)ᵀ(B s) / (sᵀ B s) + ‖y‖² / (yᵀ s) - ln((yᵀ s)/(sᵀ B s))`. -/
theorem byrdNocedalPsi_bfgsUpdate_eq {B : Matrix ι ι ℝ} {s y : ι → ℝ}
    (hB : B.PosDef) (hs : s ≠ 0) (hys : 0 < y ⬝ᵥ s) :
    byrdNocedalPsi (Optimization.bfgsUpdate B s y) =
      byrdNocedalPsi B - ((B *ᵥ s) ⬝ᵥ (B *ᵥ s)) / (s ⬝ᵥ (B *ᵥ s)) +
        (y ⬝ᵥ y) / (y ⬝ᵥ s) - Real.log ((y ⬝ᵥ s) / (s ⬝ᵥ (B *ᵥ s))) := by
  have hsBs : 0 < s ⬝ᵥ (B *ᵥ s) := by simpa only [star_trivial] using hB.dotProduct_mulVec_pos hs
  have hdet_pos : 0 < B.det := hB.det_pos
  have hratio_pos : 0 < (y ⬝ᵥ s) / (s ⬝ᵥ (B *ᵥ s)) := div_pos hys hsBs
  rw [byrdNocedalPsi_def, byrdNocedalPsi_def, Optimization.trace_bfgsUpdate,
    Optimization.det_bfgsUpdate hB hs hys.ne', Real.log_mul hratio_pos.ne' hdet_pos.ne']
  ring

/-- **Sharp primal Byrd–Nocedal trace-determinant inequality**:
`ψ(bfgsUpdate B s y) ≤ ψ(B) + ‖y‖² / (yᵀ s) - ln((yᵀ s)/(sᵀ B s)) - ‖Bs‖²/(sᵀ B s)`. -/
theorem byrdNocedalPsi_bfgsUpdate_le_sharp {B : Matrix ι ι ℝ} {s y : ι → ℝ}
    (hB : B.PosDef) (hs : s ≠ 0) (hys : 0 < y ⬝ᵥ s) :
    byrdNocedalPsi (Optimization.bfgsUpdate B s y) ≤
      byrdNocedalPsi B + (y ⬝ᵥ y) / (y ⬝ᵥ s) -
        Real.log ((y ⬝ᵥ s) / (s ⬝ᵥ (B *ᵥ s))) -
        ((B *ᵥ s) ⬝ᵥ (B *ᵥ s)) / (s ⬝ᵥ (B *ᵥ s)) := by
  linarith [byrdNocedalPsi_bfgsUpdate_eq hB hs hys]

/-- **Repaired Byrd–Nocedal Lemma 5 for primal BFGS updates**:
`ψ(bfgsUpdate B s y) ≤ ψ(B) + ‖y‖² / (yᵀ s) - ln((yᵀ s)/(sᵀ B s))`.
The dropped term `((B *ᵥ s) ⬝ᵥ (B *ᵥ s)) / (s ⬝ᵥ (B *ᵥ s))` is bounded below by `λ_min(B)`
(not `1` in general, though it equals `1` when `B = 1` or `B *ᵥ s = s`). -/
theorem byrdNocedalPsi_bfgsUpdate_le {B : Matrix ι ι ℝ} {s y : ι → ℝ}
    (hB : B.PosDef) (hs : s ≠ 0) (hys : 0 < y ⬝ᵥ s) :
    byrdNocedalPsi (Optimization.bfgsUpdate B s y) ≤
      byrdNocedalPsi B + (y ⬝ᵥ y) / (y ⬝ᵥ s) -
        Real.log ((y ⬝ᵥ s) / (s ⬝ᵥ (B *ᵥ s))) := by
  have hsBs : 0 < s ⬝ᵥ (B *ᵥ s) := by simpa only [star_trivial] using hB.dotProduct_mulVec_pos hs
  have hnonneg : 0 ≤ ((B *ᵥ s) ⬝ᵥ (B *ᵥ s)) / (s ⬝ᵥ (B *ᵥ s)) :=
    div_nonneg (dotProduct_self_nonneg_local (B *ᵥ s)) hsBs.le
  linarith [byrdNocedalPsi_bfgsUpdate_eq hB hs hys]

/-- When `B = 1`, the subtracted Rayleigh quotient equals `1`, giving the `- 1` term on the
primal update directly from `byrdNocedalPsi_bfgsUpdate_eq`. -/
theorem byrdNocedalPsi_bfgsUpdate_one_eq {s y : ι → ℝ} (hs : s ≠ 0) (hys : 0 < y ⬝ᵥ s) :
    byrdNocedalPsi (Optimization.bfgsUpdate (1 : Matrix ι ι ℝ) s y) =
      byrdNocedalPsi (1 : Matrix ι ι ℝ) + (y ⬝ᵥ y) / (y ⬝ᵥ s) - 1 -
        Real.log ((y ⬝ᵥ s) / (s ⬝ᵥ s)) := by
  have hss : s ⬝ᵥ s ≠ 0 :=
    (by simpa only [star_trivial] using (dotProduct_self_star_pos_iff (v := s)).mpr hs :
      0 < s ⬝ᵥ s).ne'
  rw [byrdNocedalPsi_bfgsUpdate_eq Matrix.PosDef.one hs hys, one_mulVec, div_self hss]
  ring

/-- **Exact dual identity for inverse BFGS updates**: for `H.PosDef`, `s ≠ 0`, and `0 < y ⬝ᵥ s`,
`ψ(bfgsInvUpdate H s y) = ψ(H) - 2 (sᵀ H y)/(yᵀ s) + (1/(yᵀ s))(1 + yᵀ H y /(yᵀ s))(sᵀ s)`
`+ ln((yᵀ s)/(sᵀ H⁻¹ s))`. -/
theorem byrdNocedalPsi_bfgsInvUpdate_eq {H : Matrix ι ι ℝ} {s y : ι → ℝ}
    (hH : H.PosDef) (hs : s ≠ 0) (hys : 0 < y ⬝ᵥ s) :
    byrdNocedalPsi (Optimization.bfgsInvUpdate H s y) =
      byrdNocedalPsi H - 2 * (s ⬝ᵥ (H *ᵥ y)) / (y ⬝ᵥ s) +
        (1 / (y ⬝ᵥ s)) * (1 + (y ⬝ᵥ (H *ᵥ y)) / (y ⬝ᵥ s)) * (s ⬝ᵥ s) +
        Real.log ((y ⬝ᵥ s) / (s ⬝ᵥ (H⁻¹ *ᵥ s))) := by
  have hB : H⁻¹.PosDef := hH.inv
  have hH_det : IsUnit H.det := isUnit_iff_ne_zero.mpr hH.det_pos.ne'
  have hinv_eq : Optimization.bfgsInvUpdate H s y = (Optimization.bfgsUpdate H⁻¹ s y)⁻¹ := by
    have h := Optimization.inv_bfgsUpdate hB hs hys
    rw [Matrix.nonsing_inv_nonsing_inv H hH_det] at h
    exact h.symm
  have hHdet_pos : 0 < H.det := hH.det_pos
  have hsBs : 0 < s ⬝ᵥ (H⁻¹ *ᵥ s) := by
    simpa only [star_trivial] using hB.dotProduct_mulVec_pos hs
  have hratio_pos : 0 < (y ⬝ᵥ s) / (s ⬝ᵥ (H⁻¹ *ᵥ s)) := div_pos hys hsBs
  have hdet_inv : (Optimization.bfgsInvUpdate H s y).det =
      ((y ⬝ᵥ s) / (s ⬝ᵥ (H⁻¹ *ᵥ s)) * H⁻¹.det)⁻¹ := by
    rw [hinv_eq, Matrix.det_nonsing_inv, Ring.inverse_eq_inv',
      Optimization.det_bfgsUpdate hB hs hys.ne']
  have hHinv_det : H⁻¹.det = H.det⁻¹ := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  have hlog_det : Real.log (Optimization.bfgsInvUpdate H s y).det =
      Real.log H.det - Real.log ((y ⬝ᵥ s) / (s ⬝ᵥ (H⁻¹ *ᵥ s))) := by
    rw [hdet_inv, Real.log_inv, hHinv_det, Real.log_mul hratio_pos.ne'
      (inv_ne_zero hHdet_pos.ne'), Real.log_inv]
    ring
  rw [byrdNocedalPsi_def, Optimization.trace_bfgsInvUpdate hH.isHermitian.isSymm s y, hlog_det,
    byrdNocedalPsi_def]
  ring

/-- **Erratum 1 counterexample**: On `Fin 2` with `H = B = 1`, `s = ![2 / 11, 2 / 11]`, and
`y = ![2 / 11, 20 / 11]` (arising from exact Strong-Wolfe steepest descent on
`f(x₁, x₂) = (1/2) x₁² + 5 x₂²` from `(-1, -1/10)`), all standing assumptions hold (`s ≠ 0`,
`0 < y ⬝ᵥ s`, `y ⬝ᵥ s / (s ⬝ᵥ s) = 11 / 2 > 0`, `(y ⬝ᵥ y) / (y ⬝ᵥ s) = 101 / 11`), yet
`ψ(bfgsInvUpdate H s y) > ψ(H) + (s ⬝ᵥ s) / (y ⬝ᵥ s) - 1 - ln((y ⬝ᵥ s) / (s ⬝ᵥ (B *ᵥ s)))`. -/
theorem lemma5_inverse_psi_counterexample :
    let H : Matrix (Fin 2) (Fin 2) ℝ := 1
    let B : Matrix (Fin 2) (Fin 2) ℝ := 1
    let s : Fin 2 → ℝ := ![2 / 11, 2 / 11]
    let y : Fin 2 → ℝ := ![2 / 11, 20 / 11]
    s ≠ 0 ∧ 0 < y ⬝ᵥ s ∧
      (y ⬝ᵥ s) / (s ⬝ᵥ s) = 11 / 2 ∧
      (y ⬝ᵥ y) / (y ⬝ᵥ s) = 101 / 11 ∧
      byrdNocedalPsi H + (s ⬝ᵥ s) / (y ⬝ᵥ s) - 1 - Real.log ((y ⬝ᵥ s) / (s ⬝ᵥ (B *ᵥ s))) <
        byrdNocedalPsi (Optimization.bfgsInvUpdate H s y) := by
  intro H B s y
  have hs : s ≠ 0 := fun h0 ↦ by have h := congr_fun h0 0; norm_num [s] at h
  have hss : s ⬝ᵥ s = 8 / 121 := by norm_num [s, dotProduct, Fin.sum_univ_two]
  have hyy : y ⬝ᵥ y = 404 / 121 := by norm_num [y, dotProduct, Fin.sum_univ_two]
  have hys : y ⬝ᵥ s = 4 / 11 := by norm_num [y, s, dotProduct, Fin.sum_univ_two]
  have hys_pos : 0 < y ⬝ᵥ s := by linarith
  have hsy : s ⬝ᵥ y = 4 / 11 := by rw [dotProduct_comm, hys]
  have hcurv : (y ⬝ᵥ s) / (s ⬝ᵥ s) = 11 / 2 := by rw [hys, hss]; norm_num
  have hupper : (y ⬝ᵥ y) / (y ⬝ᵥ s) = 101 / 11 := by rw [hyy, hys]; norm_num
  have hpsiH : byrdNocedalPsi H = 2 := by
    simp [H, byrdNocedalPsi_def, Matrix.trace_one]
  have hpsi_inv : byrdNocedalPsi (Optimization.bfgsInvUpdate H s y) =
      224 / 121 + Real.log (11 / 2) := by
    rw [byrdNocedalPsi_bfgsInvUpdate_eq Matrix.PosDef.one hs hys_pos, inv_one, one_mulVec,
      one_mulVec, hpsiH, hsy, hys, hyy, hss]
    norm_num
  have hrhs : byrdNocedalPsi H + (s ⬝ᵥ s) / (y ⬝ᵥ s) - 1 -
      Real.log ((y ⬝ᵥ s) / (s ⬝ᵥ (B *ᵥ s))) = 13 / 11 - Real.log (11 / 2) := by
    rw [one_mulVec, hpsiH, hss, hys]
    norm_num
  have hlog_pos : 0 < Real.log (11 / 2) := Real.log_pos (by norm_num)
  refine ⟨hs, hys_pos, hcurv, hupper, ?_⟩
  rw [hpsi_inv, hrhs]
  linarith

end ByrdNocedalPsi

/-! ### Part 2: Bounding Constant `C*` and Transcendental Root Calculus -/

section TranscendentalRoots

/-- The transcendental envelope bounding constant `C*(n, m, ε, M)` from Eqs. (27)–(28):
`max (n/M - n ln(1/M)) (n/ε - n ln(1/ε)) + m/ε + m ln((n + m) M / ε)`. -/
noncomputable def traceDetBoundCStar (n m : ℕ) (ε M : ℝ) : ℝ :=
  max ((n : ℝ) / M - (n : ℝ) * Real.log (1 / M)) ((n : ℝ) / ε - (n : ℝ) * Real.log (1 / ε)) +
    (m : ℝ) / ε + (m : ℝ) * Real.log (((n + m : ℕ) : ℝ) * M / ε)

/-- Definitional unfolding of `traceDetBoundCStar`. -/
theorem traceDetBoundCStar_def (n m : ℕ) (ε M : ℝ) :
    traceDetBoundCStar n m ε M =
      max ((n : ℝ) / M - (n : ℝ) * Real.log (1 / M)) ((n : ℝ) / ε - (n : ℝ) * Real.log (1 / ε)) +
        (m : ℝ) / ε + (m : ℝ) * Real.log (((n + m : ℕ) : ℝ) * M / ε) := rfl

/-- Monotonicity of `traceDetBoundCStar` in the memory depth `m`. -/
theorem traceDetBoundCStar_mono_m {n m₁ m₂ : ℕ} (hn : 1 ≤ n) (hm : m₁ ≤ m₂)
    {ε M : ℝ} (hε : 0 < ε) (hεM : ε ≤ M) :
    traceDetBoundCStar n m₁ ε M ≤ traceDetBoundCStar n m₂ ε M := by
  have hM : 0 < M := lt_of_lt_of_le hε hεM
  have hm12 : (m₁ : ℝ) ≤ (m₂ : ℝ) := by exact_mod_cast hm
  have harg1 : 1 ≤ ((n + m₁ : ℕ) : ℝ) * M / ε := by
    have h1 : (1 : ℝ) ≤ ((n + m₁ : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_trans hn (Nat.le_add_right n m₁)
    rw [one_le_div hε]
    nlinarith
  have harg12 : ((n + m₁ : ℕ) : ℝ) * M / ε ≤ ((n + m₂ : ℕ) : ℝ) * M / ε := by gcongr
  have hlog1 : 0 ≤ Real.log (((n + m₁ : ℕ) : ℝ) * M / ε) := Real.log_nonneg harg1
  have hlog2 : Real.log (((n + m₁ : ℕ) : ℝ) * M / ε) ≤
      Real.log (((n + m₂ : ℕ) : ℝ) * M / ε) :=
    Real.log_le_log (by positivity) harg12
  rw [traceDetBoundCStar_def, traceDetBoundCStar_def]
  have hdiv : (m₁ : ℝ) / ε ≤ (m₂ : ℝ) / ε := div_le_div_of_nonneg_right hm12 hε.le
  have hmul : (m₁ : ℝ) * Real.log (((n + m₁ : ℕ) : ℝ) * M / ε) ≤
      (m₂ : ℝ) * Real.log (((n + m₂ : ℕ) : ℝ) * M / ε) :=
    mul_le_mul hm12 hlog2 hlog1 (by positivity)
  linarith

/-- Lower bound `n ≤ traceDetBoundCStar n m ε M` (so `1 ≤ C* - n + 1`) for `n ≥ 1`, `0 < ε ≤ M`. -/
theorem natCast_le_traceDetBoundCStar {n m : ℕ} (hn : 1 ≤ n) {ε M : ℝ}
    (hε : 0 < ε) (hεM : ε ≤ M) :
    (n : ℝ) ≤ traceDetBoundCStar n m ε M := by
  have hM : 0 < M := lt_of_lt_of_le hε hεM
  have h1 : 1 ≤ 1 / M - Real.log (1 / M) := one_le_sub_log (one_div_pos.mpr hM)
  have hmax : (n : ℝ) ≤
      max ((n : ℝ) / M - (n : ℝ) * Real.log (1 / M))
        ((n : ℝ) / ε - (n : ℝ) * Real.log (1 / ε)) := by
    refine le_max_of_le_left ?_
    calc (n : ℝ) = (n : ℝ) * 1 := (mul_one _).symm
      _ ≤ (n : ℝ) * (1 / M - Real.log (1 / M)) := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg n)
      _ = (n : ℝ) / M - (n : ℝ) * Real.log (1 / M) := by ring
  have harg : 1 ≤ ((n + m : ℕ) : ℝ) * M / ε := by
    have h1n : (1 : ℝ) ≤ ((n + m : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_trans hn (Nat.le_add_right n m)
    rw [one_le_div hε]
    nlinarith
  have hm_nonneg : 0 ≤ (m : ℝ) / ε := div_nonneg (Nat.cast_nonneg m) hε.le
  have hlog_nonneg : 0 ≤ (m : ℝ) * Real.log (((n + m : ℕ) : ℝ) * M / ε) :=
    mul_nonneg (Nat.cast_nonneg m) (Real.log_nonneg harg)
  rw [traceDetBoundCStar_def]
  linarith

/-- `1 ≤ traceDetBoundCStar n m ε M - (n : ℝ) + 1` for `n ≥ 1` and `0 < ε ≤ M`. -/
theorem one_le_traceDetBoundCStar_sub_add_one {n m : ℕ} (hn : 1 ≤ n) {ε M : ℝ}
    (hε : 0 < ε) (hεM : ε ≤ M) :
    1 ≤ traceDetBoundCStar n m ε M - (n : ℝ) + 1 := by
  linarith [natCast_le_traceDetBoundCStar (m := m) hn hε hεM]

/-- Strict bound `1 < traceDetBoundCStar n m ε M - (n : ℝ) + 1` whenever `1 ≤ m` or
`ε ≠ 1 ∨ M ≠ 1`. -/
theorem one_lt_traceDetBoundCStar_sub_add_one {n m : ℕ} (hn : 1 ≤ n) {ε M : ℝ}
    (hε : 0 < ε) (hεM : ε ≤ M) (hstrict : 1 ≤ m ∨ ε ≠ 1 ∨ M ≠ 1) :
    1 < traceDetBoundCStar n m ε M - (n : ℝ) + 1 := by
  have hM : 0 < M := lt_of_lt_of_le hε hεM
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h1M : 1 ≤ 1 / M - Real.log (1 / M) := one_le_sub_log (one_div_pos.mpr hM)
  have h1ε : 1 ≤ 1 / ε - Real.log (1 / ε) := one_le_sub_log (one_div_pos.mpr hε)
  have hmax : (n : ℝ) ≤
      max ((n : ℝ) / M - (n : ℝ) * Real.log (1 / M))
        ((n : ℝ) / ε - (n : ℝ) * Real.log (1 / ε)) := by
    refine le_max_of_le_left ?_
    calc (n : ℝ) = (n : ℝ) * 1 := (mul_one _).symm
      _ ≤ (n : ℝ) * (1 / M - Real.log (1 / M)) := mul_le_mul_of_nonneg_left h1M hn_pos.le
      _ = (n : ℝ) / M - (n : ℝ) * Real.log (1 / M) := by ring
  have harg : 1 ≤ ((n + m : ℕ) : ℝ) * M / ε := by
    have h1n : (1 : ℝ) ≤ ((n + m : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_trans hn (Nat.le_add_right n m)
    rw [one_le_div hε]; nlinarith
  have hm_nonneg : 0 ≤ (m : ℝ) / ε := div_nonneg (Nat.cast_nonneg m) hε.le
  have hlog_nonneg : 0 ≤ (m : ℝ) * Real.log (((n + m : ℕ) : ℝ) * M / ε) :=
    mul_nonneg (Nat.cast_nonneg m) (Real.log_nonneg harg)
  rw [traceDetBoundCStar_def]
  rcases hstrict with hm1 | hε1 | hM1
  · have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have hmeps : 0 < (m : ℝ) / ε := div_pos hm_pos hε
    linarith
  · have hinv : 1 / ε ≠ 1 := fun heq ↦ hε1 (by rw [one_div, inv_eq_one] at heq; exact heq)
    have hlt : 1 < 1 / ε - Real.log (1 / ε) :=
      lt_of_le_of_ne h1ε (Ne.symm (mt (sub_log_eq_one_iff (one_div_pos.mpr hε)).mp hinv))
    have hmax_lt : (n : ℝ) <
        max ((n : ℝ) / M - (n : ℝ) * Real.log (1 / M))
          ((n : ℝ) / ε - (n : ℝ) * Real.log (1 / ε)) := by
      refine lt_max_of_lt_right ?_
      calc (n : ℝ) = (n : ℝ) * 1 := (mul_one _).symm
        _ < (n : ℝ) * (1 / ε - Real.log (1 / ε)) := mul_lt_mul_of_pos_left hlt hn_pos
        _ = (n : ℝ) / ε - (n : ℝ) * Real.log (1 / ε) := by ring
    linarith
  · have hinv : 1 / M ≠ 1 := fun heq ↦ hM1 (by rw [one_div, inv_eq_one] at heq; exact heq)
    have hlt : 1 < 1 / M - Real.log (1 / M) :=
      lt_of_le_of_ne h1M (Ne.symm (mt (sub_log_eq_one_iff (one_div_pos.mpr hM)).mp hinv))
    have hmax_lt : (n : ℝ) <
        max ((n : ℝ) / M - (n : ℝ) * Real.log (1 / M))
          ((n : ℝ) / ε - (n : ℝ) * Real.log (1 / ε)) := by
      refine lt_max_of_lt_left ?_
      calc (n : ℝ) = (n : ℝ) * 1 := (mul_one _).symm
        _ < (n : ℝ) * (1 / M - Real.log (1 / M)) := mul_lt_mul_of_pos_left hlt hn_pos
        _ = (n : ℝ) / M - (n : ℝ) * Real.log (1 / M) := by ring
    linarith

/-- Elementary explicit upper bound on `traceDetBoundCStar n m ε M` (proving finiteness and
explicit dependence on `(n, m, ε, M)` without hidden parameters). -/
theorem traceDetBoundCStar_upper_bound {n m : ℕ} (hn : 1 ≤ n) {ε M : ℝ}
    (hε : 0 < ε) (hεM : ε ≤ M) :
    traceDetBoundCStar n m ε M ≤
      (n : ℝ) * (1 / ε + M) + (m : ℝ) / ε + (m : ℝ) * (((n + m : ℕ) : ℝ) * M / ε - 1) := by
  have hM : 0 < M := lt_of_lt_of_le hε hεM
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have h1M : (n : ℝ) / M - (n : ℝ) * Real.log (1 / M) ≤ (n : ℝ) * (1 / ε + M) := by
    have hlog : -Real.log (1 / M) ≤ M - 1 := by
      rw [one_div, Real.log_inv, neg_neg]
      exact Real.log_le_sub_one_of_pos hM
    have hdiv : (n : ℝ) / M ≤ (n : ℝ) / ε := div_le_div_of_nonneg_left hn_nonneg hε hεM
    calc (n : ℝ) / M - (n : ℝ) * Real.log (1 / M)
        = (n : ℝ) / M + (n : ℝ) * (-Real.log (1 / M)) := by ring
      _ ≤ (n : ℝ) / ε + (n : ℝ) * (M - 1) := by gcongr
      _ ≤ (n : ℝ) * (1 / ε + M) := by
          have : (n : ℝ) / ε + (n : ℝ) * (M - 1) = (n : ℝ) * (1 / ε + M) - (n : ℝ) := by ring
          linarith
  have h1ε : (n : ℝ) / ε - (n : ℝ) * Real.log (1 / ε) ≤ (n : ℝ) * (1 / ε + M) := by
    have hlog : -Real.log (1 / ε) ≤ ε - 1 := by
      rw [one_div, Real.log_inv, neg_neg]
      exact Real.log_le_sub_one_of_pos hε
    calc (n : ℝ) / ε - (n : ℝ) * Real.log (1 / ε)
        = (n : ℝ) / ε + (n : ℝ) * (-Real.log (1 / ε)) := by ring
      _ ≤ (n : ℝ) / ε + (n : ℝ) * (ε - 1) := by gcongr
      _ ≤ (n : ℝ) / ε + (n : ℝ) * M - (n : ℝ) := by
          have : (n : ℝ) * (ε - 1) ≤ (n : ℝ) * M - (n : ℝ) := by nlinarith
          linarith
      _ ≤ (n : ℝ) * (1 / ε + M) := by
          have : (n : ℝ) / ε + (n : ℝ) * M = (n : ℝ) * (1 / ε + M) := by ring
          linarith
  have harg_pos : 0 < ((n + m : ℕ) : ℝ) * M / ε := by
    have hn_pos : (0 : ℝ) < ((n + m : ℕ) : ℝ) := by
      exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_trans hn (Nat.le_add_right n m))
    positivity
  have hlog_nm : Real.log (((n + m : ℕ) : ℝ) * M / ε) ≤ ((n + m : ℕ) : ℝ) * M / ε - 1 :=
    Real.log_le_sub_one_of_pos harg_pos
  rw [traceDetBoundCStar_def]
  have hmax : max ((n : ℝ) / M - (n : ℝ) * Real.log (1 / M))
      ((n : ℝ) / ε - (n : ℝ) * Real.log (1 / ε)) ≤ (n : ℝ) * (1 / ε + M) := max_le h1M h1ε
  gcongr

/-- The transcendental potential function `h(λ) := λ - Real.log λ`. -/
noncomputable def transcendentalPsi (x : ℝ) : ℝ :=
  x - Real.log x

/-- Definitional unfolding of `transcendentalPsi`. -/
theorem transcendentalPsi_def (x : ℝ) : transcendentalPsi x = x - Real.log x := rfl

@[simp, grind =]
theorem transcendentalPsi_one : transcendentalPsi 1 = 1 := by
  simp [transcendentalPsi_def]

theorem continuousOn_transcendentalPsi : ContinuousOn transcendentalPsi (Set.Ioi 0) :=
  continuousOn_id.sub (Real.continuousOn_log.mono fun _ hx ↦ ne_of_gt hx)

/-- `transcendentalPsi` is strictly decreasing on `(0, 1]`. -/
theorem strictAntiOn_transcendentalPsi_Ioc : StrictAntiOn transcendentalPsi (Set.Ioc 0 1) := by
  intro x hx y hy hxy
  have hx0 : 0 < x := hx.1
  have hy0 : 0 < y := hx0.trans hxy
  have hr_pos : 0 < x / y := div_pos hx0 hy0
  have hr_ne : x / y ≠ 1 := fun hdiv ↦ hxy.ne ((div_eq_one_iff_eq hy0.ne').mp hdiv)
  have hlog : Real.log (x / y) < x / y - 1 := Real.log_lt_sub_one_of_pos hr_pos hr_ne
  rw [Real.log_div hx0.ne' hy0.ne'] at hlog
  have hmul : y * (Real.log x - Real.log y) < x - y := by
    calc y * (Real.log x - Real.log y) < y * (x / y - 1) := mul_lt_mul_of_pos_left hlog hy0
      _ = x - y := by field_simp [hy0.ne']
  have hlog_neg : Real.log x - Real.log y < 0 := sub_neg.mpr (Real.log_lt_log hx0 hxy)
  have h1 : y * (Real.log x - Real.log y) ≥ Real.log x - Real.log y := by
    have hmul' : (1 - y) * (Real.log x - Real.log y) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hy.2) hlog_neg.le
    linarith
  rw [transcendentalPsi_def, transcendentalPsi_def]
  linarith

/-- `transcendentalPsi` is strictly increasing on `[1, +∞)`. -/
theorem strictMonoOn_transcendentalPsi_Ici : StrictMonoOn transcendentalPsi (Set.Ici 1) := by
  intro x hx y hy hxy
  have hx1 : 1 ≤ x := hx
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hy0 : 0 < y := hx0.trans hxy
  have hr_pos : 0 < y / x := div_pos hy0 hx0
  have hr_ne : y / x ≠ 1 := fun hdiv ↦ hxy.ne' ((div_eq_one_iff_eq hx0.ne').mp hdiv)
  have hlog : Real.log (y / x) < y / x - 1 := Real.log_lt_sub_one_of_pos hr_pos hr_ne
  rw [Real.log_div hy0.ne' hx0.ne'] at hlog
  have hmul : x * (Real.log y - Real.log x) < y - x := by
    calc x * (Real.log y - Real.log x) < x * (y / x - 1) := mul_lt_mul_of_pos_left hlog hx0
      _ = y - x := by field_simp [hx0.ne']
  have hlog_pos : 0 < Real.log y - Real.log x := sub_pos.mpr (Real.log_lt_log hx0 hxy)
  have h1 : Real.log y - Real.log x ≤ x * (Real.log y - Real.log x) :=
    le_mul_of_one_le_left hlog_pos.le hx1
  rw [transcendentalPsi_def, transcendentalPsi_def]
  linarith

/-- Unboundedness of `transcendentalPsi` near `0⁺`: for `c ≥ 1`, `x = Real.exp (-c)` satisfies
`c ≤ transcendentalPsi x` and `x ∈ Set.Ioc 0 1`. -/
theorem exists_mem_Ioc_le_transcendentalPsi {c : ℝ} (hc : 1 ≤ c) :
    ∃ a ∈ Set.Ioc (0 : ℝ) 1, c ≤ transcendentalPsi a := by
  refine ⟨Real.exp (-c), ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (by linarith)⟩, ?_⟩
  rw [transcendentalPsi_def, Real.log_exp]
  linarith [Real.exp_pos (-c)]

/-- Unboundedness of `transcendentalPsi` at `+∞`: for `c ≥ 1`, `b = 2 * c + 2` satisfies `1 ≤ b`
and `c ≤ transcendentalPsi b`. -/
theorem exists_mem_Ici_le_transcendentalPsi {c : ℝ} (hc : 1 ≤ c) :
    ∃ b ∈ Set.Ici (1 : ℝ), c ≤ transcendentalPsi b := by
  refine ⟨2 * c + 2, show (1 : ℝ) ≤ 2 * c + 2 by linarith, ?_⟩
  have hpos : 0 < c + 1 := by linarith
  have hlog2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hlogc : Real.log (c + 1) ≤ c := by
    have h := Real.log_le_sub_one_of_pos hpos
    linarith
  have hmul : (2 * c + 2 : ℝ) = 2 * (c + 1) := by ring
  rw [transcendentalPsi_def, hmul, Real.log_mul two_ne_zero hpos.ne']
  linarith

/-- Unique existence of the lower root `m₁ ∈ (0, 1]` of `λ - Real.log λ = c` for `1 ≤ c`. -/
theorem existsUnique_lowerTranscendentalRoot {c : ℝ} (hc : 1 ≤ c) :
    ∃! m₁ : ℝ, m₁ ∈ Set.Ioc (0 : ℝ) 1 ∧ transcendentalPsi m₁ = c := by
  obtain ⟨a, ha, hca⟩ := exists_mem_Ioc_le_transcendentalPsi hc
  have ha1 : a ≤ 1 := ha.2
  have hcont : ContinuousOn transcendentalPsi (Set.Icc a 1) :=
    continuousOn_transcendentalPsi.mono fun x hx ↦ lt_of_lt_of_le ha.1 hx.1
  have hmem : c ∈ Set.Icc (transcendentalPsi 1) (transcendentalPsi a) := by
    rw [transcendentalPsi_one]
    exact ⟨hc, hca⟩
  obtain ⟨m₁, hm₁_icc, hm₁_eq⟩ := intermediate_value_Icc' ha1 hcont hmem
  have hm₁_ioc : m₁ ∈ Set.Ioc (0 : ℝ) 1 := ⟨ha.1.trans_le hm₁_icc.1, hm₁_icc.2⟩
  refine ⟨m₁, ⟨hm₁_ioc, hm₁_eq⟩, fun y ⟨hy_ioc, hy_eq⟩ ↦ ?_⟩
  exact strictAntiOn_transcendentalPsi_Ioc.injOn hy_ioc hm₁_ioc (hy_eq.trans hm₁_eq.symm)

/-- Unique existence of the upper root `M₁ ∈ [1, ∞)` of `λ - Real.log λ = c` for `1 ≤ c`. -/
theorem existsUnique_upperTranscendentalRoot {c : ℝ} (hc : 1 ≤ c) :
    ∃! M₁ : ℝ, M₁ ∈ Set.Ici (1 : ℝ) ∧ transcendentalPsi M₁ = c := by
  obtain ⟨b, hb, hcb⟩ := exists_mem_Ici_le_transcendentalPsi hc
  have hcont : ContinuousOn transcendentalPsi (Set.Icc 1 b) :=
    continuousOn_transcendentalPsi.mono fun x hx ↦ lt_of_lt_of_le zero_lt_one hx.1
  have hmem : c ∈ Set.Icc (transcendentalPsi 1) (transcendentalPsi b) := by
    rw [transcendentalPsi_one]
    exact ⟨hc, hcb⟩
  obtain ⟨M₁, hM₁_icc, hM₁_eq⟩ := intermediate_value_Icc hb hcont hmem
  have hM₁_ici : M₁ ∈ Set.Ici (1 : ℝ) := hM₁_icc.1
  refine ⟨M₁, ⟨hM₁_ici, hM₁_eq⟩, fun y ⟨hy_ici, hy_eq⟩ ↦ ?_⟩
  exact strictMonoOn_transcendentalPsi_Ici.injOn hy_ici hM₁_ici (hy_eq.trans hM₁_eq.symm)

/-- Lower positive root `m₁ ∈ (0, 1]` of `λ - Real.log λ = c` (defined as `1` if `c < 1`). -/
noncomputable def lowerTranscendentalRoot (c : ℝ) : ℝ :=
  if hc : 1 ≤ c then Classical.choose (existsUnique_lowerTranscendentalRoot hc).exists else 1

/-- Upper positive root `M₁ ∈ [1, ∞)` of `λ - Real.log λ = c` (defined as `1` if `c < 1`). -/
noncomputable def upperTranscendentalRoot (c : ℝ) : ℝ :=
  if hc : 1 ≤ c then Classical.choose (existsUnique_upperTranscendentalRoot hc).exists else 1

/-- Properties of `lowerTranscendentalRoot c` when `1 ≤ c`: membership in `(0, 1]` and root
equation `m₁ - Real.log m₁ = c`. -/
theorem lowerTranscendentalRoot_spec {c : ℝ} (hc : 1 ≤ c) :
    lowerTranscendentalRoot c ∈ Set.Ioc (0 : ℝ) 1 ∧
      transcendentalPsi (lowerTranscendentalRoot c) = c := by
  rw [lowerTranscendentalRoot, dite_eq_left_of_eq_true (eq_true hc)]
  exact Classical.choose_spec (existsUnique_lowerTranscendentalRoot hc).exists

/-- Properties of `upperTranscendentalRoot c` when `1 ≤ c`: membership in `[1, ∞)` and root
equation `M₁ - Real.log M₁ = c`. -/
theorem upperTranscendentalRoot_spec {c : ℝ} (hc : 1 ≤ c) :
    upperTranscendentalRoot c ∈ Set.Ici (1 : ℝ) ∧
      transcendentalPsi (upperTranscendentalRoot c) = c := by
  rw [upperTranscendentalRoot, dite_eq_left_of_eq_true (eq_true hc)]
  exact Classical.choose_spec (existsUnique_upperTranscendentalRoot hc).exists

theorem lowerTranscendentalRoot_pos {c : ℝ} (hc : 1 ≤ c) : 0 < lowerTranscendentalRoot c :=
  (lowerTranscendentalRoot_spec hc).1.1

theorem lowerTranscendentalRoot_le_one {c : ℝ} (hc : 1 ≤ c) : lowerTranscendentalRoot c ≤ 1 :=
  (lowerTranscendentalRoot_spec hc).1.2

theorem one_le_upperTranscendentalRoot {c : ℝ} (hc : 1 ≤ c) : 1 ≤ upperTranscendentalRoot c :=
  (upperTranscendentalRoot_spec hc).1

theorem lowerTranscendentalRoot_eq_of_mem {c x : ℝ} (hc : 1 ≤ c) (hx : x ∈ Set.Ioc (0 : ℝ) 1)
    (heq : transcendentalPsi x = c) : x = lowerTranscendentalRoot c :=
  (existsUnique_lowerTranscendentalRoot hc).unique ⟨hx, heq⟩ (lowerTranscendentalRoot_spec hc)

theorem upperTranscendentalRoot_eq_of_mem {c x : ℝ} (hc : 1 ≤ c) (hx : x ∈ Set.Ici (1 : ℝ))
    (heq : transcendentalPsi x = c) : x = upperTranscendentalRoot c :=
  (existsUnique_upperTranscendentalRoot hc).unique ⟨hx, heq⟩ (upperTranscendentalRoot_spec hc)

/-- Interval enclosure: any `x > 0` satisfying `x - Real.log x ≤ c` (for `1 ≤ c`) belongs to
`[lowerTranscendentalRoot c, upperTranscendentalRoot c]`. -/
theorem mem_Icc_transcendentalRoots_of_le {c x : ℝ} (hc : 1 ≤ c) (hx : 0 < x)
    (hle : transcendentalPsi x ≤ c) :
    x ∈ Set.Icc (lowerTranscendentalRoot c) (upperTranscendentalRoot c) := by
  obtain ⟨hm₁_ioc, hm₁_eq⟩ := lowerTranscendentalRoot_spec hc
  obtain ⟨hM₁_ici, hM₁_eq⟩ := upperTranscendentalRoot_spec hc
  constructor
  · by_cases hx1 : x ≤ 1
    · by_contra hlt
      push Not at hlt
      have hgt := strictAntiOn_transcendentalPsi_Ioc ⟨hx, hx1⟩ hm₁_ioc hlt
      linarith
    · exact hm₁_ioc.2.trans (le_of_not_ge hx1)
  · by_cases hx1 : 1 ≤ x
    · by_contra hlt
      push Not at hlt
      have hgt := strictMonoOn_transcendentalPsi_Ici hM₁_ici hx1 hlt
      linarith
    · exact (le_of_not_ge hx1).trans hM₁_ici

/-- Monotonicity of `lowerTranscendentalRoot` (antitone in `c`). -/
theorem lowerTranscendentalRoot_antitone {c₁ c₂ : ℝ} (hc₁ : 1 ≤ c₁) (h12 : c₁ ≤ c₂) :
    lowerTranscendentalRoot c₂ ≤ lowerTranscendentalRoot c₁ := by
  have hc₂ : 1 ≤ c₂ := hc₁.trans h12
  exact (mem_Icc_transcendentalRoots_of_le hc₂ (lowerTranscendentalRoot_pos hc₁)
    ((lowerTranscendentalRoot_spec hc₁).2.le.trans h12)).1

/-- Monotonicity of `upperTranscendentalRoot` (monotone in `c`). -/
theorem upperTranscendentalRoot_mono {c₁ c₂ : ℝ} (hc₁ : 1 ≤ c₁) (h12 : c₁ ≤ c₂) :
    upperTranscendentalRoot c₁ ≤ upperTranscendentalRoot c₂ := by
  have hc₂ : 1 ≤ c₂ := hc₁.trans h12
  exact (mem_Icc_transcendentalRoots_of_le hc₂
    (lt_of_lt_of_le zero_lt_one (one_le_upperTranscendentalRoot hc₁))
    ((upperTranscendentalRoot_spec hc₁).2.le.trans h12)).2

/-- Lower bound `c ≤ upperTranscendentalRoot c` when `1 ≤ c`, since `h(c) = c - ln c ≤ c = h(M₁)`
and `h` is strictly increasing on `[1, ∞)`. -/
theorem le_upperTranscendentalRoot {c : ℝ} (hc : 1 ≤ c) : c ≤ upperTranscendentalRoot c := by
  have hlog : 0 ≤ Real.log c := Real.log_nonneg hc
  have hpsi : transcendentalPsi c ≤ c := by
    rw [transcendentalPsi_def]
    linarith
  exact (mem_Icc_transcendentalRoots_of_le hc (lt_of_lt_of_le zero_lt_one hc) hpsi).2

/-- The lower positive root `m₁(n, m, ε, M)` of `λ - Real.log λ = C*(n, m, ε, M) - n + 1`. -/
noncomputable def twoSidedLowerRoot (n m : ℕ) (ε M : ℝ) : ℝ :=
  lowerTranscendentalRoot (traceDetBoundCStar n m ε M - (n : ℝ) + 1)

/-- The upper positive root `M₁(n, m, ε, M)` of `λ - Real.log λ = C*(n, m, ε, M) - n + 1`. -/
noncomputable def twoSidedUpperRoot (n m : ℕ) (ε M : ℝ) : ℝ :=
  upperTranscendentalRoot (traceDetBoundCStar n m ε M - (n : ℝ) + 1)

/-- The uniform condition number upper bound `κ_max(n, m, ε, M) := M₁ / m₁` from Theorem 6. -/
noncomputable def twoSidedKappaMax (n m : ℕ) (ε M : ℝ) : ℝ :=
  twoSidedUpperRoot n m ε M / twoSidedLowerRoot n m ε M

theorem twoSidedKappaMax_def (n m : ℕ) (ε M : ℝ) :
    twoSidedKappaMax n m ε M = twoSidedUpperRoot n m ε M / twoSidedLowerRoot n m ε M := rfl

theorem twoSidedLowerRoot_pos {n m : ℕ} (hn : 1 ≤ n) {ε M : ℝ} (hε : 0 < ε) (hεM : ε ≤ M) :
    0 < twoSidedLowerRoot n m ε M :=
  lowerTranscendentalRoot_pos (one_le_traceDetBoundCStar_sub_add_one hn hε hεM)

theorem twoSidedLowerRoot_le_one {n m : ℕ} (hn : 1 ≤ n) {ε M : ℝ} (hε : 0 < ε) (hεM : ε ≤ M) :
    twoSidedLowerRoot n m ε M ≤ 1 :=
  lowerTranscendentalRoot_le_one (one_le_traceDetBoundCStar_sub_add_one hn hε hεM)

theorem one_le_twoSidedUpperRoot {n m : ℕ} (hn : 1 ≤ n) {ε M : ℝ} (hε : 0 < ε) (hεM : ε ≤ M) :
    1 ≤ twoSidedUpperRoot n m ε M :=
  one_le_upperTranscendentalRoot (one_le_traceDetBoundCStar_sub_add_one hn hε hεM)

theorem twoSidedLowerRoot_eq {n m : ℕ} (hn : 1 ≤ n) {ε M : ℝ} (hε : 0 < ε) (hεM : ε ≤ M) :
    twoSidedLowerRoot n m ε M - Real.log (twoSidedLowerRoot n m ε M) =
      traceDetBoundCStar n m ε M - (n : ℝ) + 1 :=
  (lowerTranscendentalRoot_spec (one_le_traceDetBoundCStar_sub_add_one hn hε hεM)).2

theorem twoSidedUpperRoot_eq {n m : ℕ} (hn : 1 ≤ n) {ε M : ℝ} (hε : 0 < ε) (hεM : ε ≤ M) :
    twoSidedUpperRoot n m ε M - Real.log (twoSidedUpperRoot n m ε M) =
      traceDetBoundCStar n m ε M - (n : ℝ) + 1 :=
  (upperTranscendentalRoot_spec (one_le_traceDetBoundCStar_sub_add_one hn hε hεM)).2

theorem twoSidedKappaMax_pos {n m : ℕ} (hn : 1 ≤ n) {ε M : ℝ} (hε : 0 < ε) (hεM : ε ≤ M) :
    0 < twoSidedKappaMax n m ε M :=
  div_pos (lt_of_lt_of_le zero_lt_one (one_le_twoSidedUpperRoot hn hε hεM))
    (twoSidedLowerRoot_pos hn hε hεM)

theorem one_le_twoSidedKappaMax {n m : ℕ} (hn : 1 ≤ n) {ε M : ℝ} (hε : 0 < ε) (hεM : ε ≤ M) :
    1 ≤ twoSidedKappaMax n m ε M := by
  rw [twoSidedKappaMax_def, one_le_div (twoSidedLowerRoot_pos hn hε hεM)]
  exact (twoSidedLowerRoot_le_one hn hε hεM).trans (one_le_twoSidedUpperRoot hn hε hεM)

/-- Monotonicity of `twoSidedKappaMax` in the memory depth `m`. -/
theorem twoSidedKappaMax_mono_m {n m₁ m₂ : ℕ} (hn : 1 ≤ n) (hm : m₁ ≤ m₂)
    {ε M : ℝ} (hε : 0 < ε) (hεM : ε ≤ M) :
    twoSidedKappaMax n m₁ ε M ≤ twoSidedKappaMax n m₂ ε M := by
  have hc1 : 1 ≤ traceDetBoundCStar n m₁ ε M - (n : ℝ) + 1 :=
    one_le_traceDetBoundCStar_sub_add_one hn hε hεM
  have hle : traceDetBoundCStar n m₁ ε M - (n : ℝ) + 1 ≤
      traceDetBoundCStar n m₂ ε M - (n : ℝ) + 1 := by
    linarith [traceDetBoundCStar_mono_m hn hm hε hεM]
  have hm_pos : 0 < twoSidedLowerRoot n m₂ ε M := twoSidedLowerRoot_pos hn hε hεM
  have hM2_nonneg : 0 ≤ twoSidedUpperRoot n m₂ ε M :=
    zero_le_one.trans (one_le_twoSidedUpperRoot hn hε hεM)
  exact div_le_div₀ hM2_nonneg (upperTranscendentalRoot_mono hc1 hle) hm_pos
    (lowerTranscendentalRoot_antitone hc1 hle)

end TranscendentalRoots

/-! ### Part 3: Erratum 2 Counterexample to Intermediate `[m₁, M₁]` / `ψ ≤ C*` Claims -/

section ErratumTwoCounterexample

/-- **Erratum 2 counterexample**: On `Fin 2` (`n = 2, m = 2, ε = 1, M = 101`), taking the valid
two-sided envelope pairs `s₁ = ![1, 0], y₁ = ![1, 10]` and `s₂ = ![0, 1], y₂ = ![0, 1]`
(with `γ = s₂ᵀ y₂ / ‖y₂‖² = 1`), the L-BFGS inverse Hessian
`H = lbfgsInvMatrix (γ • 1) [(s₂, y₂), (s₁, y₁)]` equals `Matrix.diagonal ![101, 1]`, whose
trace-determinant potential satisfies `ψ(H) = 102 - ln 101 > C*(2, 2, 1, 101)` and whose largest
eigenvalue `101` exceeds `twoSidedUpperRoot 2 2 1 101` (since `M₁ < 30 < 101`).
Yet Theorem 6's headline inequality `κ(H) = 101 ≤ twoSidedKappaMax 2 2 1 101` still holds. -/
theorem psi_and_maxEigenvalue_exceed_cStar_and_M1_witness :
    let s₁ : Fin 2 → ℝ := ![1, 0]
    let y₁ : Fin 2 → ℝ := ![1, 10]
    let s₂ : Fin 2 → ℝ := ![0, 1]
    let y₂ : Fin 2 → ℝ := ![0, 1]
    let pairs : List ((Fin 2 → ℝ) × (Fin 2 → ℝ)) := [(s₂, y₂), (s₁, y₁)]
    let γ : ℝ := Optimization.lbfgsScaleGamma pairs
    let H : Matrix (Fin 2) (Fin 2) ℝ :=
      Optimization.lbfgsInvMatrix (γ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) pairs
    (∀ p ∈ pairs, p.1 ≠ 0 ∧ (1 : ℝ) ≤ (p.2 ⬝ᵥ p.1) / (p.1 ⬝ᵥ p.1) ∧
      (p.2 ⬝ᵥ p.2) / (p.2 ⬝ᵥ p.1) ≤ 101) ∧
    γ = 1 ∧
    H = Matrix.diagonal ![101, 1] ∧
    traceDetBoundCStar 2 2 1 101 < byrdNocedalPsi H ∧
    twoSidedUpperRoot 2 2 1 101 < 101 ∧
    ∃ i : Fin 2, twoSidedUpperRoot 2 2 1 101 <
      (Optimization.posDef_lbfgsInvMatrix_scaled (pairs := pairs)
        (by intro p hp; simp only [pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl <;>
              norm_num [s₁, y₁, s₂, y₂, dotProduct,
                Fin.sum_univ_two])).isHermitian.eigenvalues i := by
  intro s₁ y₁ s₂ y₂ pairs γ H
  have hcurv : ∀ p ∈ pairs, p.1 ≠ 0 ∧ (1 : ℝ) ≤ (p.2 ⬝ᵥ p.1) / (p.1 ⬝ᵥ p.1) ∧
      (p.2 ⬝ᵥ p.2) / (p.2 ⬝ᵥ p.1) ≤ 101 := by
    intro p hp
    simp only [pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · refine ⟨fun h0 ↦ by have h := congr_fun h0 1; norm_num [s₂] at h, ?_, ?_⟩ <;>
        norm_num [s₂, y₂, dotProduct, Fin.sum_univ_two]
    · refine ⟨fun h0 ↦ by have h := congr_fun h0 0; norm_num [s₁] at h, ?_, ?_⟩ <;>
        norm_num [s₁, y₁, dotProduct, Fin.sum_univ_two]
  have hγ : γ = 1 := by
    dsimp [γ]
    rw [Optimization.lbfgsScaleGamma_cons]
    norm_num [s₂, y₂, dotProduct, Fin.sum_univ_two]
  have hH_diag : H = Matrix.diagonal ![101, 1] := by
    have h1 : Optimization.bfgsInvUpdate (1 : Matrix (Fin 2) (Fin 2) ℝ) s₁ y₁ =
        Matrix.of ![![101, -10], ![-10, 1]] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [Optimization.bfgsInvUpdate_apply, s₁, y₁, vecMul, dotProduct, Fin.sum_univ_two]
    have h2 : Optimization.bfgsInvUpdate (Matrix.of ![![(101 : ℝ), -10], ![-10, 1]]) s₂ y₂ =
        Matrix.diagonal ![101, 1] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Optimization.bfgsInvUpdate_apply, s₂, y₂, vecMul, dotProduct, Fin.sum_univ_two]
    dsimp [H]
    rw [hγ, one_smul, Optimization.lbfgsInvMatrix_cons, Optimization.lbfgsInvMatrix_cons,
      Optimization.lbfgsInvMatrix_nil, h1, h2]
  have hpsiH : byrdNocedalPsi H = 102 - Real.log 101 := by
    rw [byrdNocedalPsi_def, hH_diag, Matrix.trace_diagonal, Matrix.det_diagonal]
    norm_num [Fin.sum_univ_two, Fin.prod_univ_two]
  have hlog2 : Real.log 2 < 7 / 10 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hlog101 : Real.log 101 < 49 / 10 := by
    have hlt : Real.log 101 < Real.log ((2 : ℝ) ^ 7) := Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_pow] at hlt
    norm_num at hlt
    linarith
  have hlog404 : Real.log 404 < 63 / 10 := by
    have hlt : Real.log 404 < Real.log ((2 : ℝ) ^ 9) := Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_pow] at hlt
    norm_num at hlt
    linarith
  have hcStar_lt : traceDetBoundCStar 2 2 1 101 < 25 := by
    rw [traceDetBoundCStar_def]
    have h1 : (2 : ℝ) / 101 - (2 : ℝ) * Real.log (1 / 101) < 10 := by
      rw [one_div, Real.log_inv]; linarith
    have h2 : (2 : ℝ) / 1 - (2 : ℝ) * Real.log (1 / 1) = 2 := by simp
    have hmax : max ((2 : ℝ) / 101 - (2 : ℝ) * Real.log (1 / 101))
        ((2 : ℝ) / 1 - (2 : ℝ) * Real.log (1 / 1)) < 10 := max_lt h1 (by linarith)
    have hmul404 : ((2 + 2 : ℕ) : ℝ) * 101 / 1 = 404 := by norm_num
    rw [hmul404]
    linarith
  have hpsi_gt : traceDetBoundCStar 2 2 1 101 < byrdNocedalPsi H := by
    rw [hpsiH]; linarith
  have hlog30 : Real.log 30 < 7 / 2 := by
    have hlt : Real.log 30 < Real.log ((2 : ℝ) ^ 5) := Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_pow] at hlt
    norm_num at hlt
    linarith
  have hM1_lt : twoSidedUpperRoot 2 2 1 101 < 101 := by
    have hc_lt : traceDetBoundCStar 2 2 1 101 - (2 : ℝ) + 1 < 24 := by linarith
    have hpsi30 : traceDetBoundCStar 2 2 1 101 - (2 : ℝ) + 1 < transcendentalPsi 30 := by
      rw [transcendentalPsi_def]; linarith
    have hM1_lt30 : twoSidedUpperRoot 2 2 1 101 < 30 := by
      by_contra hge
      push Not at hge
      have h1M : 1 ≤ twoSidedUpperRoot 2 2 1 101 :=
        one_le_twoSidedUpperRoot (n := 2) (m := 2) (by decide) one_pos (by norm_num)
      have hmono : transcendentalPsi 30 ≤ transcendentalPsi (twoSidedUpperRoot 2 2 1 101) :=
        strictMonoOn_transcendentalPsi_Ici.monotoneOn
          (Set.mem_Ici.mpr (by norm_num : (1 : ℝ) ≤ 30))
          (Set.mem_Ici.mpr h1M) hge
      have heq := twoSidedUpperRoot_eq (by decide : 1 ≤ 2) (m := 2)
        (ε := (1 : ℝ)) (M := (101 : ℝ)) one_pos (by norm_num)
      rw [← transcendentalPsi_def] at heq
      norm_num at heq
      linarith
    linarith
  have hpd_H :
      (Optimization.lbfgsInvMatrix (γ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) pairs).PosDef :=
    Optimization.posDef_lbfgsInvMatrix_scaled
      (by intro p hp; simp only [pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl <;> norm_num [s₁, y₁, s₂, y₂, dotProduct, Fin.sum_univ_two])
  have h101_mem : ∃ i : Fin 2, twoSidedUpperRoot 2 2 1 101 < hpd_H.isHermitian.eigenvalues i := by
    have htr : H.trace = hpd_H.isHermitian.eigenvalues 0 + hpd_H.isHermitian.eigenvalues 1 := by
      have h := hpd_H.isHermitian.trace_eq_sum_eigenvalues
      simpa only [RCLike.ofReal_real_eq_id, id_eq, Fin.sum_univ_two] using h
    have hdet : H.det = hpd_H.isHermitian.eigenvalues 0 * hpd_H.isHermitian.eigenvalues 1 := by
      have h := hpd_H.isHermitian.det_eq_prod_eigenvalues
      simpa only [RCLike.ofReal_real_eq_id, id_eq, Fin.prod_univ_two] using h
    have htr_eq : H.trace = 102 := by
      rw [hH_diag, Matrix.trace_diagonal]; norm_num [Fin.sum_univ_two]
    have hdet_eq : H.det = 101 := by
      rw [hH_diag, Matrix.det_diagonal]; norm_num [Fin.prod_univ_two]
    have hprod0 : (101 - hpd_H.isHermitian.eigenvalues 0) *
        (101 - hpd_H.isHermitian.eigenvalues 1) = 0 := by
      nlinarith
    rcases mul_eq_zero.mp hprod0 with h0 | h1
    · exact ⟨0, by linarith⟩
    · exact ⟨1, by linarith⟩
  exact ⟨hcurv, hγ, hH_diag, hpsi_gt, hM1_lt, h101_mem⟩

end ErratumTwoCounterexample

/-! ### Part 4: Unconditional Proof of Theorem 6 (`κ(H) ≤ M₁ / m₁`) -/

section TheoremSixProof
open scoped MatrixOrder

/-- Auxiliary Loewner bound on a primal BFGS step: for `B.PosDef` and `s ≠ 0`,
`Optimization.bfgsUpdate B s y ≤ B + (1 / (y ⬝ᵥ s)) • Matrix.vecMulVec y y`
in the Loewner positive-semidefinite order (`(B + y yᵀ / (yᵀ s) - bfgsUpdate B s y).PosSemidef`). -/
theorem bfgsUpdate_le_add_vecMulVec {ι : Type*} [Fintype ι]
    {B : Matrix ι ι ℝ} (hB : B.PosDef) {s : ι → ℝ} (hs : s ≠ 0) (y : ι → ℝ) :
    (B + (1 / (y ⬝ᵥ s)) • Matrix.vecMulVec y y - Optimization.bfgsUpdate B s y).PosSemidef := by
  classical
  have hsBs : 0 < s ⬝ᵥ (B *ᵥ s) := by simpa only [star_trivial] using hB.dotProduct_mulVec_pos hs
  have hdiff : B + (1 / (y ⬝ᵥ s)) • Matrix.vecMulVec y y - Optimization.bfgsUpdate B s y =
      (1 / (s ⬝ᵥ (B *ᵥ s))) • Matrix.vecMulVec (B *ᵥ s) (B *ᵥ s) := by
    rw [Optimization.bfgsUpdate_def]
    abel
  rw [hdiff]
  refine Matrix.PosSemidef.smul ?_ (one_div_pos.mpr hsBs).le
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (IsHermitian.ext fun i j ↦ by simp [Matrix.vecMulVec_apply, mul_comm]) fun x ↦ ?_
  rw [star_trivial, Matrix.vecMulVec_mulVec, dotProduct_smul, op_smul_eq_smul, smul_eq_mul,
    dotProduct_comm x (B *ᵥ s)]
  exact mul_self_nonneg ((B *ᵥ s) ⬝ᵥ x)

/-- Step A: Upper bound on `λ_max((lbfgsInvMatrix (γ • 1) pairs)⁻¹)`:
for `0 < γ`, `1 / γ ≤ M`, and admissible pairs with `(y ⬝ᵥ y) / (y ⬝ᵥ s) ≤ M`,
`λ_max(H⁻¹) ≤ (pairs.length + 1 : ℝ) * M`. -/
private lemma maxEigenvalue_inv_lbfgsInvMatrix_le {n : ℕ} [NeZero n]
    {γ M : ℝ} (hγ : 0 < γ) (hγM : 1 / γ ≤ M)
    {pairs : List ((Fin n → ℝ) × (Fin n → ℝ))}
    (hcurv : ∀ p ∈ pairs, p.1 ≠ 0 ∧ 0 < p.2 ⬝ᵥ p.1 ∧ (p.2 ⬝ᵥ p.2) / (p.2 ⬝ᵥ p.1) ≤ M) :
    let H := Optimization.lbfgsInvMatrix (γ • (1 : Matrix (Fin n) (Fin n) ℝ)) pairs
    let hH : H.PosDef :=
      Optimization.posDef_lbfgsInvMatrix (Matrix.PosDef.one.smul hγ) fun p hp ↦ (hcurv p hp).2.1
    hH.inv.isHermitian.isSymm.maxEigenvalue ≤ ((pairs.length : ℝ) + 1) * M := by
  induction pairs with
  | nil =>
    intro H hH
    have hH_eq : H = γ • (1 : Matrix (Fin n) (Fin n) ℝ) := rfl
    have hinv_eq : H⁻¹ = γ⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      let _ : Invertible γ := invertibleOfNonzero hγ.ne'
      rw [hH_eq, Matrix.inv_smul _ γ (by simp), inv_one, invOf_eq_inv]
    have hmax_le : hH.inv.isHermitian.isSymm.maxEigenvalue ≤ γ⁻¹ := by
      refine hH.inv.isHermitian.isSymm.maxEigenvalue_le_of_forall_le_dotProduct fun c ↦ ?_
      change c ⬝ᵥ (H⁻¹ *ᵥ c) ≤ γ⁻¹ * (c ⬝ᵥ c)
      rw [hinv_eq, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    rw [List.length_nil, Nat.cast_zero, zero_add, one_mul]
    rw [one_div] at hγM
    exact hmax_le.trans hγM
  | cons p tail ih =>
    intro H hH
    have hp := hcurv p List.mem_cons_self
    have hcurv_tail : ∀ q ∈ tail,
        q.1 ≠ 0 ∧ 0 < q.2 ⬝ᵥ q.1 ∧ (q.2 ⬝ᵥ q.2) / (q.2 ⬝ᵥ q.1) ≤ M :=
      fun q hq ↦ hcurv q (List.mem_cons_of_mem p hq)
    set H_tail := Optimization.lbfgsInvMatrix (γ • (1 : Matrix (Fin n) (Fin n) ℝ)) tail
    have hH_tail : H_tail.PosDef :=
      Optimization.posDef_lbfgsInvMatrix (Matrix.PosDef.one.smul hγ)
        fun q hq ↦ (hcurv_tail q hq).2.1
    have hH_tail_det : IsUnit H_tail.det := isUnit_iff_ne_zero.mpr hH_tail.det_pos.ne'
    have hB_eq : H⁻¹ = Optimization.bfgsUpdate H_tail⁻¹ p.1 p.2 := by
      have hstep := Optimization.inv_bfgsUpdate hH_tail.inv hp.1 hp.2.1
      rw [Matrix.nonsing_inv_nonsing_inv H_tail hH_tail_det] at hstep
      have hH_eq : H = Optimization.bfgsInvUpdate H_tail p.1 p.2 := rfl
      have hunit : IsUnit (Optimization.bfgsUpdate H_tail⁻¹ p.1 p.2).det :=
        isUnit_iff_ne_zero.mpr (Optimization.posDef_bfgsUpdate hH_tail.inv hp.1 hp.2.1).det_pos.ne'
      rw [hH_eq, ← hstep, Matrix.nonsing_inv_nonsing_inv _ hunit]
    have ih_tail : hH_tail.inv.isHermitian.isSymm.maxEigenvalue ≤ ((tail.length : ℝ) + 1) * M :=
      ih hcurv_tail
    set R : Matrix (Fin n) (Fin n) ℝ := (1 / (p.2 ⬝ᵥ p.1)) • Matrix.vecMulVec p.2 p.2
    have hR_symm : R.IsSymm :=
      IsSymm.ext fun i j ↦ by simp [R, Matrix.vecMulVec_apply, mul_comm]
    have hR_max : hR_symm.maxEigenvalue ≤ M := by
      refine hR_symm.maxEigenvalue_le_of_forall_le_dotProduct fun c ↦ ?_
      have hcs : (p.2 ⬝ᵥ c) ^ 2 ≤ (p.2 ⬝ᵥ p.2) * (c ⬝ᵥ c) := by
        simpa only [one_mulVec] using
          Optimization.sq_dotProduct_mulVec_le_of_posDef
            (Matrix.PosDef.one (n := Fin n) (R := ℝ)) p.2 c
      have hquad : c ⬝ᵥ (R *ᵥ c) = (p.2 ⬝ᵥ c) ^ 2 / (p.2 ⬝ᵥ p.1) := by
        dsimp [R]
        rw [Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, dotProduct_smul, smul_eq_mul,
          dotProduct_smul, op_smul_eq_smul, smul_eq_mul, dotProduct_comm c p.2]
        ring
      rw [hquad, div_le_iff₀ hp.2.1]
      calc (p.2 ⬝ᵥ c) ^ 2 ≤ (p.2 ⬝ᵥ p.2) * (c ⬝ᵥ c) := hcs
        _ = ((p.2 ⬝ᵥ p.2) / (p.2 ⬝ᵥ p.1)) * (p.2 ⬝ᵥ p.1) * (c ⬝ᵥ c) := by
            field_simp [hp.2.1.ne']
        _ ≤ M * (p.2 ⬝ᵥ p.1) * (c ⬝ᵥ c) := by
            have hc_nn : 0 ≤ c ⬝ᵥ c := dotProduct_self_nonneg_local c
            have hp_nn : 0 ≤ p.2 ⬝ᵥ p.1 := hp.2.1.le
            have := hp.2.2
            gcongr
        _ = M * (c ⬝ᵥ c) * (p.2 ⬝ᵥ p.1) := by ring
    have hLoewner := bfgsUpdate_le_add_vecMulVec hH_tail.inv hp.1 p.2
    have hle1 : hH.inv.isHermitian.isSymm.maxEigenvalue ≤
        (hH_tail.inv.isHermitian.isSymm.add hR_symm).maxEigenvalue := by
      refine hH.inv.isHermitian.isSymm.maxEigenvalue_le_of_forall_le_dotProduct fun c ↦ ?_
      have hdiff_nn : 0 ≤ c ⬝ᵥ ((H_tail⁻¹ + R - H⁻¹) *ᵥ c) := by
        rw [hB_eq]
        simpa only [star_trivial] using hLoewner.dotProduct_mulVec_nonneg c
      have hquad_le : c ⬝ᵥ (H⁻¹ *ᵥ c) ≤ c ⬝ᵥ ((H_tail⁻¹ + R) *ᵥ c) := by
        rw [Matrix.sub_mulVec, dotProduct_sub] at hdiff_nn
        linarith
      exact hquad_le.trans
        ((hH_tail.inv.isHermitian.isSymm.add hR_symm).dotProduct_mulVec_le_maxEigenvalue_mul c)
    have hle2 : (hH_tail.inv.isHermitian.isSymm.add hR_symm).maxEigenvalue ≤
        hH_tail.inv.isHermitian.isSymm.maxEigenvalue + hR_symm.maxEigenvalue :=
      hH_tail.inv.isHermitian.isSymm.maxEigenvalue_add_le hR_symm
    rw [List.length_cons, Nat.cast_succ]
    linarith

private lemma geom_sum_le_succ_mul {q : ℝ} (hq : 1 ≤ q) (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), q ^ j ≤ ((k : ℝ) + 1) * q ^ k := by
  calc ∑ j ∈ Finset.range (k + 1), q ^ j
      ≤ ∑ _j ∈ Finset.range (k + 1), q ^ k := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        exact pow_le_pow_right₀ hq hjk
    _ = ((k : ℝ) + 1) * q ^ k := by simp

/-- Step B: Upper bound on `λ_max(lbfgsInvMatrix (γ • 1) pairs)` via direct Rayleigh recursion:
`λ_max(H) ≤ (1 / ε) * ((pairs.length + 1 : ℝ) * (4 * (M / ε)) ^ pairs.length)`. -/
private lemma maxEigenvalue_lbfgsInvMatrix_le {n : ℕ} [NeZero n]
    {γ ε M : ℝ} (hγ : 0 < γ) (hγε : γ ≤ 1 / ε) (hε : 0 < ε) (hεM : ε ≤ M)
    {pairs : List ((Fin n → ℝ) × (Fin n → ℝ))}
    (hcurv : ∀ p ∈ pairs,
      0 < p.2 ⬝ᵥ p.1 ∧ (p.1 ⬝ᵥ p.1) / (p.2 ⬝ᵥ p.1) ≤ 1 / ε ∧ (p.2 ⬝ᵥ p.2) / (p.2 ⬝ᵥ p.1) ≤ M) :
    let H := Optimization.lbfgsInvMatrix (γ • (1 : Matrix (Fin n) (Fin n) ℝ)) pairs
    let hH : H.PosDef :=
      Optimization.posDef_lbfgsInvMatrix (Matrix.PosDef.one.smul hγ) fun p hp ↦ (hcurv p hp).1
    hH.isHermitian.isSymm.maxEigenvalue ≤
      (1 / ε) * (((pairs.length : ℝ) + 1) * (4 * (M / ε)) ^ pairs.length) := by
  have hK : 1 ≤ M / ε := (one_le_div hε).mpr hεM
  set q : ℝ := 4 * (M / ε)
  have hq : 1 ≤ q := by linarith
  suffices hsum : ∀ (ps : List ((Fin n → ℝ) × (Fin n → ℝ)))
      (hps : ∀ p ∈ ps, 0 < p.2 ⬝ᵥ p.1 ∧ (p.1 ⬝ᵥ p.1) / (p.2 ⬝ᵥ p.1) ≤ 1 / ε ∧
        (p.2 ⬝ᵥ p.2) / (p.2 ⬝ᵥ p.1) ≤ M),
      let H := Optimization.lbfgsInvMatrix (γ • (1 : Matrix (Fin n) (Fin n) ℝ)) ps
      let hH : H.PosDef := Optimization.posDef_lbfgsInvMatrix (Matrix.PosDef.one.smul hγ)
        fun p hp ↦ (hps p hp).1
      hH.isHermitian.isSymm.maxEigenvalue ≤ (1 / ε) * ∑ j ∈ Finset.range (ps.length + 1), q ^ j by
    intro H hH
    have h1 := hsum pairs hcurv
    have h2 := geom_sum_le_succ_mul hq pairs.length
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (one_div_pos.mpr hε).le)
  intro ps
  induction ps with
  | nil =>
    intro hps H hH
    have hH_eq : H = γ • (1 : Matrix (Fin n) (Fin n) ℝ) := rfl
    have hmax_le : hH.isHermitian.isSymm.maxEigenvalue ≤ γ := by
      refine hH.isHermitian.isSymm.maxEigenvalue_le_of_forall_le_dotProduct fun c ↦ ?_
      rw [hH_eq, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    simp only [List.length_nil, zero_add, Finset.range_one, Finset.sum_singleton, pow_zero,
      mul_one]
    exact hmax_le.trans hγε
  | cons p tail ih =>
    intro hps H hH
    have hp := hps p List.mem_cons_self
    have hps_tail : ∀ q' ∈ tail, 0 < q'.2 ⬝ᵥ q'.1 ∧ (q'.1 ⬝ᵥ q'.1) / (q'.2 ⬝ᵥ q'.1) ≤ 1 / ε ∧
        (q'.2 ⬝ᵥ q'.2) / (q'.2 ⬝ᵥ q'.1) ≤ M :=
      fun q' hq' ↦ hps q' (List.mem_cons_of_mem p hq')
    set H_tail := Optimization.lbfgsInvMatrix (γ • (1 : Matrix (Fin n) (Fin n) ℝ)) tail
    have hH_tail : H_tail.PosDef :=
      Optimization.posDef_lbfgsInvMatrix (Matrix.PosDef.one.smul hγ)
        fun q' hq' ↦ (hps_tail q' hq').1
    have ih_tail : hH_tail.isHermitian.isSymm.maxEigenvalue ≤
        (1 / ε) * ∑ j ∈ Finset.range (tail.length + 1), q ^ j := ih hps_tail
    set lam_t := hH_tail.isHermitian.isSymm.maxEigenvalue
    have hstep : hH.isHermitian.isSymm.maxEigenvalue ≤ q * lam_t + 1 / ε := by
      refine hH.isHermitian.isSymm.maxEigenvalue_le_of_forall_le_dotProduct fun u ↦ ?_
      have hH_eq : H = Optimization.bfgsInvUpdate H_tail p.1 p.2 := rfl
      rw [hH_eq, Optimization.dotProduct_bfgsInvUpdate_mulVec_self]
      set z : Fin n → ℝ := u - ((p.1 ⬝ᵥ u) / (p.2 ⬝ᵥ p.1)) • p.2
      have hray : z ⬝ᵥ (H_tail *ᵥ z) ≤ lam_t * (z ⬝ᵥ z) :=
        hH_tail.isHermitian.isSymm.dotProduct_mulVec_le_maxEigenvalue_mul z
      have hcs_su : (p.1 ⬝ᵥ u) ^ 2 ≤ (p.1 ⬝ᵥ p.1) * (u ⬝ᵥ u) := by
        simpa only [one_mulVec] using
          Optimization.sq_dotProduct_mulVec_le_of_posDef
            (Matrix.PosDef.one (n := Fin n) (R := ℝ)) p.1 u
      have hterm2 : (p.1 ⬝ᵥ u) ^ 2 / (p.2 ⬝ᵥ p.1) ≤ (1 / ε) * (u ⬝ᵥ u) := by
        rw [div_le_iff₀ hp.1]
        calc (p.1 ⬝ᵥ u) ^ 2 ≤ (p.1 ⬝ᵥ p.1) * (u ⬝ᵥ u) := hcs_su
          _ = ((p.1 ⬝ᵥ p.1) / (p.2 ⬝ᵥ p.1)) * (p.2 ⬝ᵥ p.1) * (u ⬝ᵥ u) := by
              field_simp [hp.1.ne']
          _ ≤ (1 / ε) * (p.2 ⬝ᵥ p.1) * (u ⬝ᵥ u) := by
              have hu_nn : 0 ≤ u ⬝ᵥ u := dotProduct_self_nonneg_local u
              have hp_nn : 0 ≤ p.2 ⬝ᵥ p.1 := hp.1.le
              have := hp.2.1
              gcongr
          _ = (1 / ε) * (u ⬝ᵥ u) * (p.2 ⬝ᵥ p.1) := by ring
      have hzz_expand : z ⬝ᵥ z = u ⬝ᵥ u - 2 * ((p.1 ⬝ᵥ u) / (p.2 ⬝ᵥ p.1)) * (u ⬝ᵥ p.2) +
          ((p.1 ⬝ᵥ u) / (p.2 ⬝ᵥ p.1)) ^ 2 * (p.2 ⬝ᵥ p.2) := by
        dsimp [z]
        rw [dotProduct_sub, sub_dotProduct, sub_dotProduct, dotProduct_smul, smul_dotProduct,
          dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
          dotProduct_comm p.2 u]
        ring
      have htri_2 : z ⬝ᵥ z ≤
          2 * (u ⬝ᵥ u) + 2 * (((p.1 ⬝ᵥ u) / (p.2 ⬝ᵥ p.1)) ^ 2 * (p.2 ⬝ᵥ p.2)) := by
        have hadd :
            (u + ((p.1 ⬝ᵥ u) / (p.2 ⬝ᵥ p.1)) • p.2) ⬝ᵥ
              (u + ((p.1 ⬝ᵥ u) / (p.2 ⬝ᵥ p.1)) • p.2) ≥ 0 := dotProduct_self_nonneg_local _
        rw [dotProduct_add, add_dotProduct, add_dotProduct, dotProduct_smul, smul_dotProduct,
          dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
          dotProduct_comm p.2 u] at hadd
        linarith
      have hprod_le : ((p.1 ⬝ᵥ u) / (p.2 ⬝ᵥ p.1)) ^ 2 * (p.2 ⬝ᵥ p.2) ≤ (M / ε) * (u ⬝ᵥ u) := by
        have hdiv_sq : (p.1 ⬝ᵥ u) ^ 2 / (p.2 ⬝ᵥ p.1) ^ 2 * (p.2 ⬝ᵥ p.2) =
            ((p.1 ⬝ᵥ u) ^ 2 / (p.2 ⬝ᵥ p.1)) * ((p.2 ⬝ᵥ p.2) / (p.2 ⬝ᵥ p.1)) := by ring
        rw [div_pow, hdiv_sq]
        calc ((p.1 ⬝ᵥ u) ^ 2 / (p.2 ⬝ᵥ p.1)) * ((p.2 ⬝ᵥ p.2) / (p.2 ⬝ᵥ p.1))
            ≤ ((1 / ε) * (u ⬝ᵥ u)) * M := by
              refine mul_le_mul hterm2 hp.2.2 ?_ (mul_nonneg (one_div_pos.mpr hε).le
                (dotProduct_self_nonneg_local u))
              exact div_nonneg (dotProduct_self_nonneg_local p.2) hp.1.le
          _ = (M / ε) * (u ⬝ᵥ u) := by ring
      have hzz_le : z ⬝ᵥ z ≤ q * (u ⬝ᵥ u) := by
        have hu_nn : 0 ≤ u ⬝ᵥ u := dotProduct_self_nonneg_local u
        have hK_le : 2 * (u ⬝ᵥ u) ≤ 2 * ((M / ε) * (u ⬝ᵥ u)) := by nlinarith
        dsimp [q]
        linarith
      have hlamt_nn : 0 ≤ lam_t := hH_tail.maxEigenvalue_pos.le
      calc z ⬝ᵥ (H_tail *ᵥ z) + (p.1 ⬝ᵥ u) ^ 2 / (p.2 ⬝ᵥ p.1)
          ≤ lam_t * (z ⬝ᵥ z) + (1 / ε) * (u ⬝ᵥ u) := add_le_add hray hterm2
        _ ≤ lam_t * (q * (u ⬝ᵥ u)) + (1 / ε) * (u ⬝ᵥ u) := by gcongr
        _ = (q * lam_t + 1 / ε) * (u ⬝ᵥ u) := by ring
    have hq_nn : 0 ≤ q := by positivity
    calc hH.isHermitian.isSymm.maxEigenvalue
        ≤ q * lam_t + 1 / ε := hstep
      _ ≤ q * ((1 / ε) * ∑ j ∈ Finset.range (tail.length + 1), q ^ j) + 1 / ε := by
          gcongr
      _ = (1 / ε) * (1 + q * ∑ j ∈ Finset.range (tail.length + 1), q ^ j) := by ring
      _ = (1 / ε) * ∑ j ∈ Finset.range ((p :: tail).length + 1), q ^ j := by
          rw [List.length_cons]
          congr 1
          have hsum_succ : ∑ j ∈ Finset.range (tail.length + 1 + 1), q ^ j =
              ∑ k ∈ Finset.range (tail.length + 1), q ^ (k + 1) + q ^ 0 :=
            Finset.sum_range_succ' (fun j ↦ q ^ j) (tail.length + 1)
          rw [hsum_succ, Finset.mul_sum]
          have hsum_eq : ∑ k ∈ Finset.range (tail.length + 1), q * q ^ k =
              ∑ k ∈ Finset.range (tail.length + 1), q ^ (k + 1) :=
            Finset.sum_congr rfl fun k _ ↦ (pow_succ' q k).symm
          rw [hsum_eq, pow_zero]
          ring

/-- Step E numerical case `k = 1`: `16 ≤ 6 * (Real.log 6 + 1)`. -/
private lemma sixteen_le_six_mul_log_six_add_one :
    (16 : ℝ) ≤ 6 * (Real.log 6 + 1) := by
  have hexp : Real.exp (5 / 3 : ℝ) ≤ 6 := by
    have hpow : Real.exp (5 / 3 : ℝ) ^ 3 ≤ (6 : ℝ) ^ 3 := by
      rw [← Real.exp_nat_mul]
      have hexp5 : Real.exp (((3 : ℕ) : ℝ) * (5 / 3 : ℝ)) = (Real.exp 1) ^ 5 := by
        have h3 : ((3 : ℕ) : ℝ) * (5 / 3 : ℝ) = ((5 : ℕ) : ℝ) * 1 := by norm_num
        rw [h3, Real.exp_nat_mul]
      rw [hexp5]
      have h1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      calc (Real.exp 1) ^ 5 ≤ (2.72 : ℝ) ^ 5 := pow_le_pow_left₀ (Real.exp_pos 1).le h1.le 5
        _ ≤ (6 : ℝ) ^ 3 := by norm_num
    by_contra hlt
    push Not at hlt
    have hpow_gt : (6 : ℝ) ^ 3 < Real.exp (5 / 3 : ℝ) ^ 3 :=
      pow_lt_pow_left₀ hlt (by norm_num) (by norm_num)
    linarith
  have hlog : (5 / 3 : ℝ) ≤ Real.log 6 := (Real.le_log_iff_exp_le (by norm_num)).mpr hexp
  linarith

/-- Step E pure-`k` algebraic core: for every `k ≥ 1`,
`2 * Real.log (k + 1) + k * Real.log 4 ≤ S₀ + Real.log (S₀ + 1)`
where `S₀ = Real.log (2 * k) + k * Real.log (k + 2)`. -/
private lemma log_cond_poly_le_log_cStar {k : ℕ} (hk : 1 ≤ k) :
    let S₀ : ℝ := Real.log (2 * (k : ℝ)) + (k : ℝ) * Real.log ((k : ℝ) + 2)
    2 * Real.log ((k : ℝ) + 1) + (k : ℝ) * Real.log 4 ≤ S₀ + Real.log (S₀ + 1) := by
  intro S₀
  rcases eq_or_lt_of_le hk with rfl | hk2
  · have hS₀ : S₀ = Real.log 6 := by
      dsimp [S₀]
      rw [Nat.cast_one, one_mul, mul_one, ← Real.log_mul (by norm_num) (by norm_num)]
      norm_num
    rw [hS₀]
    have h1 : (2 : ℝ) * Real.log ((1 : ℝ) + 1) + (1 : ℝ) * Real.log 4 = Real.log 16 := by
      rw [show (1 : ℝ) + 1 = 2 by ring, one_mul, show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num,
        Real.log_pow, show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, Real.log_pow]
      norm_num; ring
    have h2 : Real.log 6 + Real.log (Real.log 6 + 1) = Real.log (6 * (Real.log 6 + 1)) := by
      have hpos : 0 < Real.log 6 + 1 := by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 6)]
      rw [Real.log_mul (by norm_num) hpos.ne']
    rw [Nat.cast_one, h1, h2]
    exact Real.log_le_log (by norm_num) sixteen_le_six_mul_log_six_add_one
  · have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    have hlog2 : 0 ≤ Real.log (2 * (k : ℝ)) := Real.log_nonneg (by linarith)
    have hlog4 : 1 ≤ Real.log ((k : ℝ) + 2) := by
      have he4 : Real.exp 1 ≤ (k : ℝ) + 2 :=
        (Real.exp_one_lt_three.le).trans (by linarith)
      exact (Real.le_log_iff_exp_le (by linarith)).mpr he4
    have hS₀_ge : (k : ℝ) + 1 ≤ S₀ + 1 := by
      dsimp [S₀]
      have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      nlinarith
    have hlog_S₀ : Real.log ((k : ℝ) + 1) ≤ Real.log (S₀ + 1) :=
      Real.log_le_log (by linarith) hS₀_ge
    have h1 : Real.log ((k : ℝ) + 1) ≤ Real.log (2 * (k : ℝ)) :=
      Real.log_le_log (by linarith) (by linarith)
    have h2 : (k : ℝ) * Real.log 4 ≤ (k : ℝ) * Real.log ((k : ℝ) + 2) :=
      mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) (by linarith)) (Nat.cast_nonneg k)
    dsimp [S₀] at hlog_S₀ ⊢
    linarith

/-- Step E concavity step for `n ≥ 2`: `(n : ℝ) * Real.log (1 + t / n) ≥ Real.log (2 * t)` for
`t ≥ 1`. -/
private lemma nat_mul_log_one_add_div_ge {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : 1 ≤ t) :
    Real.log (2 * t) ≤ (n : ℝ) * Real.log (1 + t / (n : ℝ)) := by
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hcomb : (2 / (n : ℝ)) * (1 + t / 2) + (1 - 2 / (n : ℝ)) * 1 = 1 + t / (n : ℝ) := by
    field_simp [hn_pos.ne']; ring
  have hw1 : 0 ≤ 2 / (n : ℝ) := by positivity
  have hw2 : 0 ≤ 1 - 2 / (n : ℝ) := sub_nonneg.mpr ((div_le_one hn_pos).mpr hn_real)
  have hsum : 2 / (n : ℝ) + (1 - 2 / (n : ℝ)) = 1 := by ring
  have hx1 : (1 + t / 2 : ℝ) ∈ Set.Ioi (0 : ℝ) := by
    rw [Set.mem_Ioi]; linarith
  have hx2 : (1 : ℝ) ∈ Set.Ioi (0 : ℝ) := zero_lt_one
  have hconc := strictConcaveOn_log_Ioi.concaveOn.2 hx1 hx2 hw1 hw2 hsum
  simp only [smul_eq_mul, Real.log_one, mul_zero, add_zero] at hconc
  rw [hcomb] at hconc
  have hmul : 2 * Real.log (1 + t / 2) ≤ (n : ℝ) * Real.log (1 + t / (n : ℝ)) := by
    have h := mul_le_mul_of_nonneg_left hconc hn_pos.le
    have hsimp : (n : ℝ) * ((2 / (n : ℝ)) * Real.log (1 + t / 2)) = 2 * Real.log (1 + t / 2) := by
      field_simp [hn_pos.ne']
    linarith
  have hsq : 2 * t ≤ (1 + t / 2) ^ 2 := by nlinarith [sq_nonneg (1 - t / 2)]
  have hlog_sq : Real.log (2 * t) ≤ 2 * Real.log (1 + t / 2) := by
    have h := Real.log_le_log (by linarith) hsq
    rwa [Real.log_pow, Nat.cast_ofNat] at h
  exact hlog_sq.trans hmul

/-- **Uniform upper bound on `Matrix.PosDef.spectralCond` for Two-Sided L-BFGS**:
For every dimension `n ≥ 1` (`[NeZero n]`), memory depth `m : ℕ`, envelope bounds `0 < ε ≤ M`,
history list `pairs` of length `≤ m` satisfying the two-sided `[ε, M]` geometric envelope,
and initial OS scaling factor `γ ∈ [1 / M, 1 / ε]`:
`κ₂(lbfgsInvMatrix (γ • 1) pairs) ≤ twoSidedKappaMax n m ε M = M₁ / m₁`. -/
theorem twoSidedLbfgs_spectralCond_le {n m : ℕ} [NeZero n] {ε M γ : ℝ}
    (hε : 0 < ε) (hεM : ε ≤ M) (hγ_lo : 1 / M ≤ γ) (hγ_hi : γ ≤ 1 / ε)
    {pairs : List ((Fin n → ℝ) × (Fin n → ℝ))} (hlen : pairs.length ≤ m)
    (henv : ∀ p ∈ pairs, p.1 ≠ 0 ∧ ε ≤ (p.2 ⬝ᵥ p.1) / (p.1 ⬝ᵥ p.1) ∧
      (p.2 ⬝ᵥ p.2) / (p.2 ⬝ᵥ p.1) ≤ M) :
    have hγ_pos : 0 < γ := lt_of_lt_of_le (one_div_pos.mpr (lt_of_lt_of_le hε hεM)) hγ_lo
    have hcurv : ∀ p ∈ pairs, 0 < p.2 ⬝ᵥ p.1 := fun p hp ↦ by
      have hp' := henv p hp
      have hss_pos : 0 < p.1 ⬝ᵥ p.1 := by
        simpa only [star_trivial] using (dotProduct_self_star_pos_iff (v := p.1)).mpr hp'.1
      exact lt_of_lt_of_le (mul_pos hε hss_pos) ((le_div_iff₀ hss_pos).mp hp'.2.1)
    (Optimization.posDef_lbfgsInvMatrix ((Matrix.PosDef.one (n := Fin n) (R := ℝ)).smul hγ_pos)
      hcurv).spectralCond ≤ twoSidedKappaMax n m ε M := by
  intro hγ_pos hcurv
  have hn_pos : 1 ≤ n := Nat.one_le_of_lt (NeZero.pos n)
  set H := Optimization.lbfgsInvMatrix (γ • (1 : Matrix (Fin n) (Fin n) ℝ)) pairs
  set hH := Optimization.posDef_lbfgsInvMatrix
    ((Matrix.PosDef.one (n := Fin n) (R := ℝ)).smul hγ_pos) hcurv
  rcases Nat.lt_or_ge n 2 with hn1 | hn2
  · have hn_eq : n = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp hn1) hn_pos
    subst hn_eq
    have hcond1 : hH.spectralCond = 1 := by
      have heq : hH.isHermitian.isSymm.maxEigenvalue = hH.isHermitian.isSymm.minEigenvalue := by
        have hlo : hH.isHermitian.isSymm.maxEigenvalue ≤ H 0 0 :=
          hH.isHermitian.isSymm.maxEigenvalue_le_of_forall_le_dotProduct fun c ↦ by
            simp only [dotProduct, mulVec, Fin.sum_univ_one, Fin.isValue]
            exact le_of_eq (by ring)
        have hhi : H 0 0 ≤ hH.isHermitian.isSymm.minEigenvalue :=
          hH.isHermitian.isSymm.le_minEigenvalue_of_forall_dotProduct_le fun c ↦ by
            simp only [dotProduct, mulVec, Fin.sum_univ_one, Fin.isValue]
            exact le_of_eq (by ring)
        exact le_antisymm (hlo.trans hhi) hH.isHermitian.isSymm.minEigenvalue_le_maxEigenvalue
      rw [Matrix.PosDef.spectralCond_def, heq, div_self hH.isSymm_minEigenvalue_pos.ne']
    rw [hcond1]
    exact one_le_twoSidedKappaMax hn_pos hε hεM
  · rcases Nat.eq_zero_or_pos pairs.length with hk0 | hk_pos
    · have hnil : pairs = [] := List.length_eq_zero_iff.mp hk0
      have hH_eq : H = γ • (1 : Matrix (Fin n) (Fin n) ℝ) := by simp [H, hnil]
      have hcond1 : hH.spectralCond ≤ 1 := by
        have hle := hH.spectralCond_le_of_rayleigh_bounds hγ_pos
          (fun c ↦ by
            change γ * (c ⬝ᵥ c) ≤ c ⬝ᵥ (H *ᵥ c)
            rw [hH_eq, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul])
          (fun c ↦ by
            change c ⬝ᵥ (H *ᵥ c) ≤ γ * (c ⬝ᵥ c)
            rw [hH_eq, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul])
        rwa [div_self hγ_pos.ne'] at hle
      exact hcond1.trans (one_le_twoSidedKappaMax hn_pos hε hεM)
    · refine le_trans ?_ (twoSidedKappaMax_mono_m hn_pos hlen hε hεM)
      set k := pairs.length
      have hM_pos : 0 < M := lt_of_lt_of_le hε hεM
      have hcurv_all : ∀ p ∈ pairs, p.1 ≠ 0 ∧ 0 < p.2 ⬝ᵥ p.1 ∧
          (p.1 ⬝ᵥ p.1) / (p.2 ⬝ᵥ p.1) ≤ 1 / ε ∧ (p.2 ⬝ᵥ p.2) / (p.2 ⬝ᵥ p.1) ≤ M := by
        intro p hp
        have hp' := henv p hp
        have hys : 0 < p.2 ⬝ᵥ p.1 := hcurv p hp
        have h1 : (p.1 ⬝ᵥ p.1) / (p.2 ⬝ᵥ p.1) ≤ 1 / ε := by
          have hss_pos : 0 < p.1 ⬝ᵥ p.1 := by
            simpa only [star_trivial] using (dotProduct_self_star_pos_iff (v := p.1)).mpr hp'.1
          rw [div_le_div_iff₀ hys hε, one_mul]
          linarith [(le_div_iff₀ hss_pos).mp hp'.2.1]
        exact ⟨hp'.1, hys, h1, hp'.2.2⟩
      have hγ_inv : 1 / γ ≤ M := by
        rw [one_div_le hγ_pos hM_pos]
        exact hγ_lo
      have hA_max : hH.inv.isHermitian.isSymm.maxEigenvalue ≤ ((k : ℝ) + 1) * M :=
        maxEigenvalue_inv_lbfgsInvMatrix_le hγ_pos hγ_inv
          fun p hp ↦ ⟨(hcurv_all p hp).1, (hcurv_all p hp).2.1, (hcurv_all p hp).2.2.2⟩
      have hB_max : hH.isHermitian.isSymm.maxEigenvalue ≤
          (1 / ε) * (((k : ℝ) + 1) * (4 * (M / ε)) ^ k) :=
        maxEigenvalue_lbfgsInvMatrix_le hγ_pos hγ_hi hε hεM
          fun p hp ↦ ⟨(hcurv_all p hp).2.1, (hcurv_all p hp).2.2.1, (hcurv_all p hp).2.2.2⟩
      set K : ℝ := M / ε
      have hK : 1 ≤ K := (one_le_div hε).mpr hεM
      have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK
      have hcond_eq : hH.spectralCond =
          hH.isHermitian.isSymm.maxEigenvalue * hH.inv.isHermitian.isSymm.maxEigenvalue := by
        rw [Matrix.PosDef.spectralCond_def, hH.maxEigenvalue_inv]
        have hmin_ne : hH.isHermitian.isSymm.minEigenvalue ≠ 0 :=
          hH.isSymm_minEigenvalue_pos.ne'
        field_simp [hmin_ne]
      have hcond_ub : hH.spectralCond ≤ ((k : ℝ) + 1) ^ 2 * K * (4 * K) ^ k := by
        have hBmax_nn : 0 ≤ hH.inv.isHermitian.isSymm.maxEigenvalue := hH.inv.maxEigenvalue_pos.le
        rw [hcond_eq]
        calc hH.isHermitian.isSymm.maxEigenvalue * hH.inv.isHermitian.isSymm.maxEigenvalue
            ≤ ((1 / ε) * (((k : ℝ) + 1) * (4 * K) ^ k)) * (((k : ℝ) + 1) * M) :=
              mul_le_mul hB_max hA_max hBmax_nn (by positivity)
          _ = ((k : ℝ) + 1) ^ 2 * (M / ε) * (4 * K) ^ k := by ring
      have hcond_pos : 0 < hH.spectralCond := by linarith [hH.one_le_spectralCond]
      have hkappa_pos : 0 < twoSidedKappaMax n k ε M := twoSidedKappaMax_pos hn_pos hε hεM
      rw [← Real.log_le_log_iff hcond_pos hkappa_pos]
      have hlog_cond : Real.log hH.spectralCond ≤
          2 * Real.log ((k : ℝ) + 1) + ((k : ℝ) + 1) * Real.log K + (k : ℝ) * Real.log 4 := by
        have h1 : Real.log hH.spectralCond ≤ Real.log (((k : ℝ) + 1) ^ 2 * K * (4 * K) ^ k) :=
          Real.log_le_log hcond_pos hcond_ub
        have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have h4K_pos : 0 < (4 * K) ^ k := by positivity
        rw [Real.log_mul (by positivity) h4K_pos.ne', Real.log_mul (by positivity) hK_pos.ne',
          Real.log_pow, Real.log_pow, Real.log_mul (by norm_num) hK_pos.ne'] at h1
        norm_num at h1
        linarith
      set rhs : ℝ := traceDetBoundCStar n k ε M - (n : ℝ) + 1
      have hrhs_ge : 1 ≤ rhs := one_le_traceDetBoundCStar_sub_add_one hn_pos hε hεM
      have hM1_ge : rhs ≤ twoSidedUpperRoot n k ε M := le_upperTranscendentalRoot hrhs_ge
      have hm1_pos : 0 < twoSidedLowerRoot n k ε M := twoSidedLowerRoot_pos hn_pos hε hεM
      have hm1_le : twoSidedLowerRoot n k ε M ≤ 1 := twoSidedLowerRoot_le_one hn_pos hε hεM
      have hm1_eq : twoSidedLowerRoot n k ε M - Real.log (twoSidedLowerRoot n k ε M) = rhs :=
        twoSidedLowerRoot_eq hn_pos hε hεM
      have hM1_pos : 0 < twoSidedUpperRoot n k ε M :=
        lt_of_lt_of_le zero_lt_one (one_le_twoSidedUpperRoot hn_pos hε hεM)
      have hlog_kappa : (rhs - 1) + Real.log rhs ≤ Real.log (twoSidedKappaMax n k ε M) := by
        rw [twoSidedKappaMax_def, Real.log_div hM1_pos.ne' hm1_pos.ne']
        have hlog_M1 : Real.log rhs ≤ Real.log (twoSidedUpperRoot n k ε M) :=
          Real.log_le_log (lt_of_lt_of_le zero_lt_one hrhs_ge) hM1_ge
        have hlog_m1 : rhs - 1 ≤ -Real.log (twoSidedLowerRoot n k ε M) := by linarith
        linarith
      set S₀ : ℝ := Real.log (2 * (k : ℝ)) + (k : ℝ) * Real.log ((k : ℝ) + 2)
      have hM_eq_Kε : M = K * ε := by simp [K, div_mul_cancel₀ _ hε.ne']
      have hk_pos_r : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
      have hn_r_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hrhs_sub : S₀ + ((k : ℝ) + 1) * Real.log K ≤ rhs - 1 := by
        have hmax_le : (n : ℝ) / M - (n : ℝ) * Real.log (1 / M) ≤
            max ((n : ℝ) / M - (n : ℝ) * Real.log (1 / M))
              ((n : ℝ) / ε - (n : ℝ) * Real.log (1 / ε)) := le_max_left _ _
        have hrhs_ge1 : (n : ℝ) / M + (n : ℝ) * Real.log M - (n : ℝ) + (k : ℝ) / ε +
            (k : ℝ) * Real.log (((n + k : ℕ) : ℝ) * K) ≤ rhs - 1 := by
          have hlog_inv : -((n : ℝ) * Real.log (1 / M)) = (n : ℝ) * Real.log M := by
            rw [one_div, Real.log_inv]; ring
          have harg_eq : ((n + k : ℕ) : ℝ) * M / ε = ((n + k : ℕ) : ℝ) * K := by
            dsimp [K]; ring
          dsimp [rhs]
          rw [traceDetBoundCStar_def, harg_eq]
          linarith
        have hk_div : (k : ℝ) / ε = (k : ℝ) * K / M := by
          rw [hM_eq_Kε]; field_simp [hε.ne', hK_pos.ne']
        set t : ℝ := (k : ℝ) * K
        have ht : 1 ≤ t := by nlinarith [show (1 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk_pos]
        set x : ℝ := ((n : ℝ) + t) / ((n : ℝ) * M)
        have hx_pos : 0 < x := by positivity
        have hx_log : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos hx_pos
        have hlogx : Real.log x = Real.log (1 + t / (n : ℝ)) - Real.log M := by
          have h1 : x = (1 + t / (n : ℝ)) / M := by
            dsimp [x]; field_simp [hn_r_pos.ne', hM_pos.ne']
          rw [h1, Real.log_div (by positivity) hM_pos.ne']
        have hfirst : (n : ℝ) * Real.log (1 + t / (n : ℝ)) ≤
            (n : ℝ) / M + (n : ℝ) * Real.log M - (n : ℝ) + (k : ℝ) / ε := by
          have hx_mul : (n : ℝ) * (Real.log (1 + t / (n : ℝ)) - Real.log M) ≤
              (n : ℝ) * (x - 1) := mul_le_mul_of_nonneg_left (by linarith) hn_r_pos.le
          have hx_eq : (n : ℝ) * (x - 1) = (n : ℝ) / M + t / M - (n : ℝ) := by
            dsimp [x]; field_simp [hn_r_pos.ne', hM_pos.ne']
          rw [hk_div]
          dsimp [t] at hx_eq ⊢
          linarith
        have hconc :
            Real.log (2 * (k : ℝ)) + Real.log K ≤ (n : ℝ) * Real.log (1 + t / (n : ℝ)) := by
          have h1 := nat_mul_log_one_add_div_ge hn2 ht
          rwa [show 2 * t = 2 * (k : ℝ) * K by dsimp [t]; ring,
            Real.log_mul (by positivity) hK_pos.ne'] at h1
        have hsecond : (k : ℝ) * Real.log ((k : ℝ) + 2) + (k : ℝ) * Real.log K ≤
            (k : ℝ) * Real.log (((n + k : ℕ) : ℝ) * K) := by
          have hnk_ge : (k : ℝ) + 2 ≤ ((n + k : ℕ) : ℝ) := by
            rw [Nat.cast_add]; linarith [show (2 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn2]
          have hlog_nk : Real.log ((k : ℝ) + 2) + Real.log K ≤
              Real.log (((n + k : ℕ) : ℝ) * K) := by
            rw [← Real.log_mul (by positivity) hK_pos.ne']
            exact Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_right hnk_ge hK_pos.le)
          have hmul_nk := mul_le_mul_of_nonneg_left hlog_nk (Nat.cast_nonneg k)
          rw [mul_add] at hmul_nk
          exact hmul_nk
        dsimp [S₀]
        linarith
      have hlogK_nn : 0 ≤ Real.log K := Real.log_nonneg hK
      have hrhs_S₀ : S₀ + 1 ≤ rhs := by
        have : 0 ≤ ((k : ℝ) + 1) * Real.log K := mul_nonneg (by positivity) hlogK_nn
        linarith
      have hS₀_nn : 0 ≤ S₀ := by
        dsimp [S₀]
        have h1 : 0 ≤ Real.log (2 * (k : ℝ)) :=
          Real.log_nonneg (by linarith [show (1 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk_pos])
        have h2 : 0 ≤ (k : ℝ) * Real.log ((k : ℝ) + 2) :=
          mul_nonneg (Nat.cast_nonneg k) (Real.log_nonneg (by linarith))
        linarith
      have hlog_rhs : Real.log (S₀ + 1) ≤ Real.log rhs := Real.log_le_log (by linarith) hrhs_S₀
      have hcore := log_cond_poly_le_log_cStar hk_pos
      dsimp only at hcore
      linarith

section L2CondNumberForm
open scoped Matrix.Norms.L2Operator

/-- Euclidean `l2CondNumber` form of the uniform Two-Sided L-BFGS condition number bound
(`H.l2CondNumber ≤ twoSidedKappaMax n m ε M`). -/
theorem twoSidedLbfgs_l2CondNumber_le {n m : ℕ} [NeZero n] {ε M γ : ℝ}
    (hε : 0 < ε) (hεM : ε ≤ M) (hγ_lo : 1 / M ≤ γ) (hγ_hi : γ ≤ 1 / ε)
    {pairs : List ((Fin n → ℝ) × (Fin n → ℝ))} (hlen : pairs.length ≤ m)
    (henv : ∀ p ∈ pairs, p.1 ≠ 0 ∧ ε ≤ (p.2 ⬝ᵥ p.1) / (p.1 ⬝ᵥ p.1) ∧
      (p.2 ⬝ᵥ p.2) / (p.2 ⬝ᵥ p.1) ≤ M) :
    (Optimization.lbfgsInvMatrix (γ • (1 : Matrix (Fin n) (Fin n) ℝ)) pairs).l2CondNumber ≤
      twoSidedKappaMax n m ε M := by
  have hγ_pos : 0 < γ := lt_of_lt_of_le (one_div_pos.mpr (lt_of_lt_of_le hε hεM)) hγ_lo
  have hcurv : ∀ p ∈ pairs, 0 < p.2 ⬝ᵥ p.1 := fun p hp ↦ by
    have hp' := henv p hp
    have hss_pos : 0 < p.1 ⬝ᵥ p.1 := by
      simpa only [star_trivial] using (dotProduct_self_star_pos_iff (v := p.1)).mpr hp'.1
    exact lt_of_lt_of_le (mul_pos hε hss_pos) ((le_div_iff₀ hss_pos).mp hp'.2.1)
  set H := Optimization.lbfgsInvMatrix (γ • (1 : Matrix (Fin n) (Fin n) ℝ)) pairs
  set hH := Optimization.posDef_lbfgsInvMatrix
    ((Matrix.PosDef.one (n := Fin n) (R := ℝ)).smul hγ_pos) hcurv
  have hl2_eq : H.l2CondNumber = hH.spectralCond := by
    rw [Matrix.l2CondNumber_def, Matrix.PosDef.spectralCond_def]
    have hmax1 : ‖H‖ = hH.isHermitian.isSymm.maxEigenvalue := by
      rw [hH.posSemidef.maxEigenvalue_eq_l2_opNorm]; rfl
    have hmax2 : ‖H⁻¹‖ = hH.inv.isHermitian.isSymm.maxEigenvalue := by
      rw [hH.inv.posSemidef.maxEigenvalue_eq_l2_opNorm]; rfl
    rw [hmax1, hmax2, hH.maxEigenvalue_inv]
    have hmin_ne : hH.isHermitian.isSymm.minEigenvalue ≠ 0 := hH.isSymm_minEigenvalue_pos.ne'
    field_simp [hmin_ne]
  rw [hl2_eq]
  exact twoSidedLbfgs_spectralCond_le hε hεM hγ_lo hγ_hi hlen henv

end L2CondNumberForm

/-- Specialization of the uniform Two-Sided L-BFGS condition number bound to the standard
Oren–Spedicato initialization `γ = Optimization.lbfgsScaleGamma pairs` on `pairs ≠ []`. -/
theorem twoSidedLbfgs_scaled_spectralCond_le {n m : ℕ} [NeZero n] {ε M : ℝ}
    (hε : 0 < ε) (hεM : ε ≤ M)
    {pairs : List ((Fin n → ℝ) × (Fin n → ℝ))} (hne : pairs ≠ []) (hlen : pairs.length ≤ m)
    (henv : ∀ p ∈ pairs, p.1 ≠ 0 ∧ ε ≤ (p.2 ⬝ᵥ p.1) / (p.1 ⬝ᵥ p.1) ∧
      (p.2 ⬝ᵥ p.2) / (p.2 ⬝ᵥ p.1) ≤ M) :
    have hcurv : ∀ p ∈ pairs, 0 < p.2 ⬝ᵥ p.1 := fun p hp ↦ by
      have hp' := henv p hp
      have hss_pos : 0 < p.1 ⬝ᵥ p.1 := by
        simpa only [star_trivial] using (dotProduct_self_star_pos_iff (v := p.1)).mpr hp'.1
      exact lt_of_lt_of_le (mul_pos hε hss_pos) ((le_div_iff₀ hss_pos).mp hp'.2.1)
    (Optimization.posDef_lbfgsInvMatrix_scaled hcurv).spectralCond ≤
      twoSidedKappaMax n m ε M := by
  intro hcurv
  cases pairs with
  | nil => exact absurd rfl hne
  | cons p tail =>
    have hp := henv p List.mem_cons_self
    have hys : 0 < p.2 ⬝ᵥ p.1 := hcurv p List.mem_cons_self
    have hss_pos : 0 < p.1 ⬝ᵥ p.1 := by
      simpa only [star_trivial] using (dotProduct_self_star_pos_iff (v := p.1)).mpr hp.1
    have hy_ne : p.2 ≠ 0 := fun h0 ↦ by simp [h0] at hys
    have hyy_pos : 0 < p.2 ⬝ᵥ p.2 := by
      simpa only [star_trivial] using (dotProduct_self_star_pos_iff (v := p.2)).mpr hy_ne
    have hγ_eq : Optimization.lbfgsScaleGamma (p :: tail) = (p.1 ⬝ᵥ p.2) / (p.2 ⬝ᵥ p.2) := rfl
    have hγ_lo : 1 / M ≤ Optimization.lbfgsScaleGamma (p :: tail) := by
      rw [hγ_eq, dotProduct_comm p.1 p.2, one_div_le (lt_of_lt_of_le hε hεM) (div_pos hys hyy_pos),
        one_div_div]
      exact hp.2.2
    have hγ_hi : Optimization.lbfgsScaleGamma (p :: tail) ≤ 1 / ε := by
      rw [hγ_eq, dotProduct_comm p.1 p.2]
      have hcs : (p.2 ⬝ᵥ p.1) ^ 2 ≤ (p.2 ⬝ᵥ p.2) * (p.1 ⬝ᵥ p.1) := by
        simpa only [one_mulVec] using
          Optimization.sq_dotProduct_mulVec_le_of_posDef
            (Matrix.PosDef.one (n := Fin n) (R := ℝ)) p.2 p.1
      have hss_le : p.1 ⬝ᵥ p.1 ≤ (p.2 ⬝ᵥ p.1) / ε := (le_div_iff₀ hε).mpr (by
        have := (le_div_iff₀ hss_pos).mp hp.2.1; linarith)
      have hquad : (p.2 ⬝ᵥ p.1) ^ 2 ≤ (p.2 ⬝ᵥ p.2) * ((p.2 ⬝ᵥ p.1) / ε) :=
        hcs.trans (mul_le_mul_of_nonneg_left hss_le hyy_pos.le)
      rw [div_le_div_iff₀ hyy_pos hε, one_mul]
      have hmul : (p.2 ⬝ᵥ p.1) * ((p.2 ⬝ᵥ p.1) * ε) ≤ (p.2 ⬝ᵥ p.1) * (p.2 ⬝ᵥ p.2) := by
        have h1 : (p.2 ⬝ᵥ p.1) ^ 2 * ε ≤ (p.2 ⬝ᵥ p.2) * (p.2 ⬝ᵥ p.1) := by
          have := mul_le_mul_of_nonneg_right hquad hε.le
          rwa [mul_assoc, div_mul_cancel₀ _ hε.ne'] at this
        linarith [show (p.2 ⬝ᵥ p.1) * ((p.2 ⬝ᵥ p.1) * ε) = (p.2 ⬝ᵥ p.1) ^ 2 * ε by ring,
          show (p.2 ⬝ᵥ p.1) * (p.2 ⬝ᵥ p.2) = (p.2 ⬝ᵥ p.2) * (p.2 ⬝ᵥ p.1) by ring]
      exact le_of_mul_le_mul_left hmul hys
    exact twoSidedLbfgs_spectralCond_le hε hεM hγ_lo hγ_hi hlen henv

/-- Base case `pairs = []` for arbitrary `γ > 0` (covering initial/skipped steps where `γ₀ = 1`
even if `1 ∉ [1/M, 1/ε]`): `κ₂(γ • 1) = 1 ≤ twoSidedKappaMax n m ε M`. -/
theorem twoSidedLbfgs_spectralCond_le_nil {n m : ℕ} [NeZero n] {ε M γ : ℝ}
    (hε : 0 < ε) (hεM : ε ≤ M) (hγ : 0 < γ) :
    (Optimization.posDef_lbfgsInvMatrix
      ((Matrix.PosDef.one (n := Fin n) (R := ℝ)).smul hγ)
      (pairs := ([] : List ((Fin n → ℝ) × (Fin n → ℝ))))
      (fun _ hp ↦ by simp at hp)).spectralCond ≤ twoSidedKappaMax n m ε M := by
  have hn_pos : 1 ≤ n := Nat.one_le_of_lt (NeZero.pos n)
  have hcond1 :
      (Optimization.posDef_lbfgsInvMatrix
        ((Matrix.PosDef.one (n := Fin n) (R := ℝ)).smul hγ)
        (pairs := ([] : List ((Fin n → ℝ) × (Fin n → ℝ))))
        (fun _ hp ↦ by simp at hp)).spectralCond ≤ 1 := by
    have heq : Optimization.lbfgsInvMatrix (γ • (1 : Matrix (Fin n) (Fin n) ℝ)) [] =
        γ • (1 : Matrix (Fin n) (Fin n) ℝ) := rfl
    refine (Matrix.PosDef.spectralCond_le_of_rayleigh_bounds _ hγ
      (fun c ↦ by rw [heq, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul])
      (fun c ↦ by
        rw [heq, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul])).trans_eq
      (div_self hγ.ne')
  exact hcond1.trans (one_le_twoSidedKappaMax hn_pos hε hεM)

end TheoremSixProof

end Papers.arxiv_2607_05836
