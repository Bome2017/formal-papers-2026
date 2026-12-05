module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Hennessy, Nikola Popović, Zak
   Sattar, "A minimal model for rate-induced tipping to extinction", arXiv:2610.12319 (v1),
   https://arxiv.org/abs/2610.12319. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import PaperLib.Analysis.ODE.PlanarStability
public import Papers.arxiv_2610_12319.FoldedSaddle

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic

/-!
# Folded Saddle Linearization, Eigenvalues, and Eigenvectors

Formalizes Item 2 of Proposition 4 (`\label{prop-4}`, `\eqref{eq-11}`, `\eqref{eq-12}`) of
`main.tex`:
- Jacobian `J` of the desingularized planar vector field `\eqref{eq-10}` at `FS_{\phi,r}`,
  negative determinant and negative trace, and saddle instability via
  `ODE.not_isLyapunovStable_of_contDiffAt_det_neg`.
- Eigenvalues `\lambda_\pm` (`\eqref{eq-11}`) and their `r \to 0^+` asymptotics.
- Stable and unstable eigenvectors `\mathbf{v}_\pm` (`\eqref{eq-12}`) and their `r \to 0^+`
  asymptotics.

## Main declarations

- `Papers.arxiv_2610_12319.desingJacobian`, `desingVecField_hasFDerivAt`, `fsJacobian`,
  `fsJacobian_det_neg`, `fsJacobian_trace_neg`, `fsJacobian_not_isLyapunovStable`.
- `Papers.arxiv_2610_12319.fsEigenDisc`, `fsLambdaMinus`, `fsLambdaPlus`,
  `fsLambda_properties`, `fsLambdaMinus_asymptotic`, `fsLambdaPlus_asymptotic`.
- `Papers.arxiv_2610_12319.fsVecMinusSnd`, `fsVecMinus`, `fsVecPlusFst`, `fsVecPlus`,
  `fsVecMinus_eigenvector`, `fsVecPlus_eigenvector`, `fsVecMinusSnd_asymptotic`,
  `fsVecPlusFst_asymptotic`.
- `Papers.arxiv_2610_12319.prop4_foldedSaddle_asymptotics_and_linearization`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2610.12319v1`), Section 4
(`Proposition~\ref{prop-4}`, `\eqref{eq-11}`, `\eqref{eq-12}`) and Appendix A.5 (second half).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology
open scoped Asymptotics

namespace Papers.arxiv_2610_12319

/-! ### 1. Desingularized Jacobian and Saddle Linearization at `FS_{\phi,r}` -/

section SaddleLinearization

private noncomputable def mat2 (m00 m01 m10 m11 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then m00 else m01) else (if j = 0 then m10 else m11)

private lemma mat2_trace (m00 m01 m10 m11 : ℝ) :
    (mat2 m00 m01 m10 m11).trace = m00 + m11 := by
  simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two, mat2]

private lemma mat2_det (m00 m01 m10 m11 : ℝ) :
    (mat2 m00 m01 m10 m11).det = m00 * m11 - m01 * m10 := by
  simp [Matrix.det_fin_two, mat2]

private lemma mat2_00 (m00 m01 m10 m11 : ℝ) :
    (mat2 m00 m01 m10 m11) 0 0 = m00 := rfl

private lemma mat2_01 (m00 m01 m10 m11 : ℝ) :
    (mat2 m00 m01 m10 m11) 0 1 = m01 := rfl

private lemma mat2_10 (m00 m01 m10 m11 : ℝ) :
    (mat2 m00 m01 m10 m11) 1 0 = m10 := rfl

private lemma mat2_11 (m00 m01 m10 m11 : ℝ) :
    (mat2 m00 m01 m10 m11) 1 1 = m11 := rfl

private lemma prodMatrixCLM_mat2 (m00 m01 m10 m11 : ℝ) :
    ODE.prodMatrixCLM (mat2 m00 m01 m10 m11) =
      ((m00 • ContinuousLinearMap.fst ℝ ℝ ℝ + m01 • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (m10 • ContinuousLinearMap.fst ℝ ℝ ℝ + m11 • ContinuousLinearMap.snd ℝ ℝ ℝ)) := by
  refine ContinuousLinearMap.ext fun z ↦ ?_
  simp [ODE.prodMatrixCLM_apply, mat2]

/-- Jacobian matrix of the desingularized planar vector field at `(u, \phi)`. -/
noncomputable def desingJacobian (a r u φ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then
      if j = 0 then -((1 - φ * u) * (u - 1) + r * u) - (u - a) * (1 + φ - 2 * φ * u + r)
      else (u - a) * u * (u - 1)
    else
      if j = 0 then 2 * r * φ else r * (2 * u - a)

theorem desingJacobian_def (a r u φ : ℝ) :
    desingJacobian a r u φ =
      Matrix.of fun i j ↦
        if i = 0 then
          if j = 0 then -((1 - φ * u) * (u - 1) + r * u) - (u - a) * (1 + φ - 2 * φ * u + r)
          else (u - a) * u * (u - 1)
        else
          if j = 0 then 2 * r * φ else r * (2 * u - a) := rfl

private lemma desingJacobian_eq_mat2 (a r u φ : ℝ) :
    desingJacobian a r u φ =
      mat2 (-((1 - φ * u) * (u - 1) + r * u) - (u - a) * (1 + φ - 2 * φ * u + r))
        ((u - a) * u * (u - 1)) (2 * r * φ) (r * (2 * u - a)) := rfl

theorem desingVecField_hasFDerivAt (a r u φ : ℝ) :
    HasFDerivAt (desingVecField a r) (ODE.prodMatrixCLM (desingJacobian a r u φ)) (u, φ) := by
  have hfun : desingVecField a r = fun z : ℝ × ℝ ↦
      (-(z.1 - a) * ((1 - z.2 * z.1) * (z.1 - 1) + r * z.1), -r * (1 + a * z.2 - 2 * z.2 * z.1)) :=
    rfl
  rw [hfun, desingJacobian_eq_mat2, prodMatrixCLM_mat2]
  have hf : HasFDerivAt (fun z : ℝ × ℝ ↦ z.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (u, φ) :=
    hasFDerivAt_fst
  have hs : HasFDerivAt (fun z : ℝ × ℝ ↦ z.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (u, φ) :=
    hasFDerivAt_snd
  have h1a : HasFDerivAt (fun z : ℝ × ℝ ↦ -(z.1 - a))
      ((-1 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ) (u, φ) := by
    refine (hf.sub_const a).neg.congr_fderiv (ContinuousLinearMap.ext fun z ↦ ?_)
    simp
  have h1b1 : HasFDerivAt (fun z : ℝ × ℝ ↦ 1 - z.2 * z.1)
      ((-φ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (-u) • ContinuousLinearMap.snd ℝ ℝ ℝ) (u, φ) := by
    refine ((hasFDerivAt_const (1 : ℝ) (u, φ)).sub (hs.mul hf)).congr_fderiv
      (ContinuousLinearMap.ext fun z ↦ ?_)
    simp [smul_eq_mul]
    ring
  have h1b : HasFDerivAt (fun z : ℝ × ℝ ↦ (1 - z.2 * z.1) * (z.1 - 1) + r * z.1)
      ((1 + φ - 2 * φ * u + r) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-u * (u - 1)) • ContinuousLinearMap.snd ℝ ℝ ℝ) (u, φ) := by
    have hp := (h1b1.mul (hf.sub_const 1)).add (hf.const_mul r)
    refine hp.congr_fderiv (ContinuousLinearMap.ext fun z ↦ ?_)
    simp [smul_eq_mul]
    ring
  have h1 : HasFDerivAt
      (fun z : ℝ × ℝ ↦ -(z.1 - a) * ((1 - z.2 * z.1) * (z.1 - 1) + r * z.1))
      ((-((1 - φ * u) * (u - 1) + r * u) - (u - a) * (1 + φ - 2 * φ * u + r)) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
        ((u - a) * u * (u - 1)) • ContinuousLinearMap.snd ℝ ℝ ℝ) (u, φ) := by
    refine (h1a.mul h1b).congr_fderiv (ContinuousLinearMap.ext fun z ↦ ?_)
    simp [smul_eq_mul]
    ring
  have h2 : HasFDerivAt (fun z : ℝ × ℝ ↦ -r * (1 + a * z.2 - 2 * z.2 * z.1))
      ((2 * r * φ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (r * (2 * u - a)) • ContinuousLinearMap.snd ℝ ℝ ℝ) (u, φ) := by
    have hinner := ((hasFDerivAt_const (1 : ℝ) (u, φ)).add (hs.const_mul a)).sub
      ((hs.const_mul 2).mul hf)
    refine (hinner.const_mul (-r)).congr_fderiv (ContinuousLinearMap.ext fun z ↦ ?_)
    simp [smul_eq_mul]
    ring
  exact h1.prodMk h2

/-- Jacobian of `\eqref{eq-10}` evaluated at the folded saddle `FS_{\phi,r}`. -/
noncomputable def fsJacobian (a r : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  desingJacobian a r (fsUPlus a r) (fsPhiPlus a r)

theorem fsJacobian_def (a r : ℝ) :
    fsJacobian a r = desingJacobian a r (fsUPlus a r) (fsPhiPlus a r) := rfl

private theorem fsJacobian_eq_simplified {a r : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hr0 : 0 ≤ r)
    (hr : r ≤ fsRateBound a) :
    fsJacobian a r =
      mat2 (-(fsUPlus a r - a) * ((1 - a) * fsPhiPlus a r + r))
        ((fsUPlus a r - a) * fsUPlus a r * (fsUPlus a r - 1))
        (2 * r * fsPhiPlus a r) (r * (2 * fsUPlus a r - a)) := by
  have hdisc : 0 ≤ fsDisc a r :=
    (lt_trans (by positivity) (fsDisc_lower_bound ha0 ha1 hr0 hr)).le
  have hua : a < fsUPlus a r := by
    rcases eq_or_lt_of_le hr0 with rfl | hrpos
    · rwa [fsUPlus_at_zero ha1.le]
    · exact (fsUPlus_bounds ha0 ha1 hrpos hr).2.2.1
  have h2u : 2 * fsUPlus a r - a ≠ 0 := by linarith
  have hz := fsPoint_zero hr0 hdisc h2u
  have h1 : -(fsUPlus a r - a) * ((1 - fsPhiPlus a r * fsUPlus a r) * (fsUPlus a r - 1) +
      r * fsUPlus a r) = 0 := by
    simpa [fsPoint_def, desingVecField_apply] using congrArg Prod.fst hz
  have hrel1 : (1 - fsPhiPlus a r * fsUPlus a r) * (fsUPlus a r - 1) + r * fsUPlus a r = 0 :=
    (mul_eq_zero.mp h1).resolve_left (by linarith)
  have hinv : (2 * fsUPlus a r - a) * fsPhiPlus a r = 1 := by
    rw [fsPhiPlus_def]; exact mul_inv_cancel₀ h2u
  have hrel2 : 1 + fsPhiPlus a r - 2 * fsPhiPlus a r * fsUPlus a r + r =
      (1 - a) * fsPhiPlus a r + r := by linarith
  rw [fsJacobian_def, desingJacobian_eq_mat2, hrel1, hrel2, neg_zero, zero_sub, neg_mul]

theorem fsJacobian_entry_signs {a r : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hr0 : 0 < r)
    (hr : r ≤ fsRateBound a) :
    fsJacobian a r 0 0 < -(1 - a) ^ 2 / 4 ∧
    fsJacobian a r 0 1 < 0 ∧
    0 < fsJacobian a r 1 0 ∧
    0 < fsJacobian a r 1 1 ∧
    fsJacobian a r 1 1 < 2 * r := by
  have hbd := fsUPlus_bounds ha0 ha1 hr0 hr
  rw [fsJacobian_eq_simplified ha0 ha1 hr0.le hr, mat2_00, mat2_01, mat2_10, mat2_11]
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  have hua : (1 - a) / 2 < fsUPlus a r - a := by linarith [hbd.1]
  have hphi_gt : 1 / 2 < fsPhiPlus a r :=
    (phiMin_mem_Ioo ha0 ha1).1.trans hbd.2.2.2.1
  have h00 : -(fsUPlus a r - a) * ((1 - a) * fsPhiPlus a r + r) < -(1 - a) ^ 2 / 4 := by
    have hfac : (1 - a) / 2 < (1 - a) * fsPhiPlus a r + r := by nlinarith
    nlinarith
  have h01 : (fsUPlus a r - a) * fsUPlus a r * (fsUPlus a r - 1) < 0 :=
    mul_neg_of_pos_of_neg (mul_pos (by linarith) (by linarith)) (by linarith [hbd.2.1])
  have h10 : 0 < 2 * r * fsPhiPlus a r := mul_pos (by positivity) (by linarith)
  have h11_pos : 0 < r * (2 * fsUPlus a r - a) := mul_pos hr0 (by linarith [hbd.1])
  have h11_lt : r * (2 * fsUPlus a r - a) < 2 * r := by
    have : 2 * fsUPlus a r - a < 2 := by linarith [hbd.2.1]
    nlinarith
  exact ⟨h00, h01, h10, h11_pos, h11_lt⟩

theorem fsJacobian_det_neg {a r : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hr0 : 0 < r)
    (hr : r ≤ fsRateBound a) :
    (fsJacobian a r).det ≤ -r * (1 - a) ^ 2 / 4 ∧ (fsJacobian a r).det < 0 := by
  have hbd := fsUPlus_bounds ha0 ha1 hr0 hr
  have h2u : 2 * fsUPlus a r - a ≠ 0 := by linarith [hbd.1]
  rw [fsJacobian_eq_simplified ha0 ha1 hr0.le hr, mat2_det]
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  have hinv : fsPhiPlus a r * (2 * fsUPlus a r - a) = 1 := by
    rw [fsPhiPlus_def]; exact inv_mul_cancel₀ h2u
  have hdet_eq : -(fsUPlus a r - a) * ((1 - a) * fsPhiPlus a r + r) * (r * (2 * fsUPlus a r - a)) -
      (fsUPlus a r - a) * fsUPlus a r * (fsUPlus a r - 1) * (2 * r * fsPhiPlus a r) =
      r * (fsUPlus a r - a) * (-(1 - a) - r * (2 * fsUPlus a r - a) +
        2 * fsPhiPlus a r * fsUPlus a r * (1 - fsUPlus a r)) := by
    calc -(fsUPlus a r - a) * ((1 - a) * fsPhiPlus a r + r) * (r * (2 * fsUPlus a r - a)) -
          (fsUPlus a r - a) * fsUPlus a r * (fsUPlus a r - 1) * (2 * r * fsPhiPlus a r)
        = r * (fsUPlus a r - a) * (-(1 - a) * (fsPhiPlus a r * (2 * fsUPlus a r - a)) -
            r * (2 * fsUPlus a r - a) + 2 * fsPhiPlus a r * fsUPlus a r * (1 - fsUPlus a r)) := by
          ring
      _ = r * (fsUPlus a r - a) * (-(1 - a) - r * (2 * fsUPlus a r - a) +
            2 * fsPhiPlus a r * fsUPlus a r * (1 - fsUPlus a r)) := by
          rw [hinv, mul_one]
  rw [hdet_eq]
  have h1u := (fsUPlus_one_sub_bounds ha0 ha1 hr0.le hr).2
  have hcross : 2 * fsPhiPlus a r * fsUPlus a r * (1 - fsUPlus a r) ≤ (1 - a) / 2 := by
    have hphi_le : fsPhiPlus a r ≤ 1 := hbd.2.2.2.2.le
    have hu_le : fsUPlus a r ≤ 1 := hbd.2.1.le
    have h1u_nonneg : 0 ≤ 1 - fsUPlus a r := by linarith [hbd.2.1]
    have hr_bd : r ≤ (1 - a) ^ 2 / 16 := by rwa [fsRateBound_def] at hr
    calc 2 * fsPhiPlus a r * fsUPlus a r * (1 - fsUPlus a r)
        ≤ 2 * 1 * 1 * (4 / (1 - a) * r) := by
          gcongr; linarith [(phiMin_mem_Ioo ha0 ha1).1, hbd.2.2.2.1]
      _ = 8 / (1 - a) * r := by ring
      _ ≤ 8 / (1 - a) * ((1 - a) ^ 2 / 16) := by gcongr
      _ = (1 - a) / 2 := by field_simp [h1a.ne']; ring
  have h2u_pos : 0 ≤ r * (2 * fsUPlus a r - a) := mul_nonneg hr0.le (by linarith [hbd.1])
  have hbrack : -(1 - a) - r * (2 * fsUPlus a r - a) +
      2 * fsPhiPlus a r * fsUPlus a r * (1 - fsUPlus a r) ≤ -(1 - a) / 2 := by linarith
  have hua : (1 - a) / 2 < fsUPlus a r - a := by linarith [hbd.1]
  have hdet_le : r * (fsUPlus a r - a) * (-(1 - a) - r * (2 * fsUPlus a r - a) +
      2 * fsPhiPlus a r * fsUPlus a r * (1 - fsUPlus a r)) ≤ -r * (1 - a) ^ 2 / 4 := by
    have hmul_pos : 0 ≤ r * (fsUPlus a r - a) := mul_nonneg hr0.le (by linarith)
    calc r * (fsUPlus a r - a) * (-(1 - a) - r * (2 * fsUPlus a r - a) +
          2 * fsPhiPlus a r * fsUPlus a r * (1 - fsUPlus a r))
        ≤ r * (fsUPlus a r - a) * (-(1 - a) / 2) :=
          mul_le_mul_of_nonneg_left hbrack hmul_pos
      _ = -(r * ((1 - a) / 2) * (fsUPlus a r - a)) := by ring
      _ ≤ -(r * ((1 - a) / 2) * ((1 - a) / 2)) := by gcongr
      _ = -r * (1 - a) ^ 2 / 4 := by ring
  exact ⟨hdet_le, hdet_le.trans_lt (by nlinarith [sq_pos_of_pos h1a])⟩

private lemma fsJacobian_trace_eq (a r : ℝ) :
    (fsJacobian a r).trace = fsJacobian a r 0 0 + fsJacobian a r 1 1 := by
  rw [fsJacobian_def, desingJacobian_eq_mat2, mat2_trace]; rfl

private lemma fsJacobian_det_eq (a r : ℝ) :
    (fsJacobian a r).det =
      fsJacobian a r 0 0 * fsJacobian a r 1 1 - fsJacobian a r 0 1 * fsJacobian a r 1 0 := by
  rw [fsJacobian_def, desingJacobian_eq_mat2, mat2_det]; rfl

theorem fsJacobian_trace_neg {a r : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hr0 : 0 < r)
    (hr : r ≤ fsRateBound a) :
    (fsJacobian a r).trace < -(1 - a) ^ 2 / 8 ∧ (fsJacobian a r).trace < 0 := by
  have hs := fsJacobian_entry_signs ha0 ha1 hr0 hr
  have htr_eq := fsJacobian_trace_eq a r
  have hr_bd : r ≤ (1 - a) ^ 2 / 16 := by rwa [fsRateBound_def] at hr
  have hlt : (fsJacobian a r).trace < -(1 - a) ^ 2 / 8 := by linarith
  have hneg : -(1 - a) ^ 2 / 8 < 0 := by
    have := sq_pos_of_pos (sub_pos.mpr ha1)
    linarith
  exact ⟨hlt, hlt.trans hneg⟩

theorem fsJacobian_not_isLyapunovStable {a r : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hr0 : 0 < r)
    (hr : r ≤ fsRateBound a) :
    ¬ ODE.IsLyapunovStable (desingVecField a r) (fsPoint a r) := by
  have hdisc : 0 ≤ fsDisc a r :=
    (lt_trans (by positivity) (fsDisc_lower_bound ha0 ha1 hr0.le hr)).le
  have hbd := fsUPlus_bounds ha0 ha1 hr0 hr
  have h0 : desingVecField a r (fsPoint a r) = 0 := fsPoint_zero hr0.le hdisc (by linarith [hbd.1])
  have hc1 : ContDiffAt ℝ 1 (desingVecField a r) (fsPoint a r) :=
    ((desingVecField_contDiff a r).of_le (by norm_num)).contDiffAt
  have hf := desingVecField_hasFDerivAt a r (fsUPlus a r) (fsPhiPlus a r)
  have hdet := (fsJacobian_det_neg ha0 ha1 hr0 hr).2
  exact ODE.not_isLyapunovStable_of_contDiffAt_det_neg h0 hc1 hf hdet

end SaddleLinearization

/-! ### 2. Eigenvalues, Eigenvectors, and Asymptotics (`eq-11`, `eq-12`) -/

section EigenAndAsymptotics

/-- Eigenvalue discriminant `\mathrm{tr}(J)^2 - 4 \det(J)` at `FS_{\phi,r}`. -/
noncomputable def fsEigenDisc (a r : ℝ) : ℝ :=
  (fsJacobian a r).trace ^ 2 - 4 * (fsJacobian a r).det

theorem fsEigenDisc_def (a r : ℝ) :
    fsEigenDisc a r = (fsJacobian a r).trace ^ 2 - 4 * (fsJacobian a r).det := rfl

/-- Negative saddle eigenvalue `\lambda_-(a, r)` of `J|_{FS_{\phi,r}}` (`\eqref{eq-11}`). -/
noncomputable def fsLambdaMinus (a r : ℝ) : ℝ :=
  ((fsJacobian a r).trace - √(fsEigenDisc a r)) / 2

theorem fsLambdaMinus_def (a r : ℝ) :
    fsLambdaMinus a r = ((fsJacobian a r).trace - √(fsEigenDisc a r)) / 2 := rfl

/-- Positive saddle eigenvalue `\lambda_+(a, r)` of `J|_{FS_{\phi,r}}` (`\eqref{eq-11}`), written in
rationalized form `-2 \det(J) / (-\mathrm{tr}(J) + \sqrt{\mathrm{tr}(J)^2 - 4 \det(J)})`. -/
noncomputable def fsLambdaPlus (a r : ℝ) : ℝ :=
  (-2 * (fsJacobian a r).det) / (-(fsJacobian a r).trace + √(fsEigenDisc a r))

theorem fsLambdaPlus_def (a r : ℝ) :
    fsLambdaPlus a r =
      (-2 * (fsJacobian a r).det) / (-(fsJacobian a r).trace + √(fsEigenDisc a r)) := rfl

theorem fsLambda_properties {a r : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hr0 : 0 < r)
    (hr : r ≤ fsRateBound a) :
    0 < fsEigenDisc a r ∧
    fsLambdaMinus a r < (fsJacobian a r).trace ∧
    fsLambdaMinus a r < 0 ∧
    0 < fsLambdaPlus a r ∧
    fsLambdaPlus a r = ((fsJacobian a r).trace + √(fsEigenDisc a r)) / 2 ∧
    fsLambdaMinus a r + fsLambdaPlus a r = (fsJacobian a r).trace ∧
    fsLambdaMinus a r * fsLambdaPlus a r = (fsJacobian a r).det ∧
    ODE.IsPlanarCharRoot (fsJacobian a r 0 0) (fsJacobian a r 0 1)
      (fsJacobian a r 1 0) (fsJacobian a r 1 1) (fsLambdaMinus a r) ∧
    ODE.IsPlanarCharRoot (fsJacobian a r 0 0) (fsJacobian a r 0 1)
      (fsJacobian a r 1 0) (fsJacobian a r 1 1) (fsLambdaPlus a r) := by
  have hdet := (fsJacobian_det_neg ha0 ha1 hr0 hr).2
  have htr := (fsJacobian_trace_neg ha0 ha1 hr0 hr).2
  have hdisc_pos : 0 < fsEigenDisc a r := by
    rw [fsEigenDisc]; nlinarith [sq_nonneg (fsJacobian a r).trace]
  have hsq : √(fsEigenDisc a r) ^ 2 = fsEigenDisc a r := Real.sq_sqrt hdisc_pos.le
  have hsqrt_gt : -(fsJacobian a r).trace < √(fsEigenDisc a r) := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ -(fsJacobian a r).trace)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by rw [fsEigenDisc]; linarith)
  have hden_pos : 0 < -(fsJacobian a r).trace + √(fsEigenDisc a r) := by linarith
  have hlam_minus_lt : fsLambdaMinus a r < (fsJacobian a r).trace := by
    rw [fsLambdaMinus]; linarith
  have hlam_minus_neg : fsLambdaMinus a r < 0 := hlam_minus_lt.trans htr
  have hlam_plus_pos : 0 < fsLambdaPlus a r := by
    rw [fsLambdaPlus]; exact div_pos (by linarith) hden_pos
  have hlam_plus_eq : fsLambdaPlus a r =
      ((fsJacobian a r).trace + √(fsEigenDisc a r)) / 2 := by
    rw [fsLambdaPlus, eq_div_iff (by norm_num), div_mul_eq_mul_div, div_eq_iff hden_pos.ne']
    calc (-2 * (fsJacobian a r).det) * 2 = -4 * (fsJacobian a r).det := by ring
      _ = (fsEigenDisc a r - (fsJacobian a r).trace ^ 2) := by rw [fsEigenDisc]; ring
      _ = (√(fsEigenDisc a r) ^ 2 - (fsJacobian a r).trace ^ 2) := by rw [hsq]
      _ = ((fsJacobian a r).trace + √(fsEigenDisc a r)) *
            (-(fsJacobian a r).trace + √(fsEigenDisc a r)) := by ring
  have hsum : fsLambdaMinus a r + fsLambdaPlus a r = (fsJacobian a r).trace := by
    rw [fsLambdaMinus, hlam_plus_eq]; ring
  have hprod : fsLambdaMinus a r * fsLambdaPlus a r = (fsJacobian a r).det := by
    rw [fsLambdaMinus, hlam_plus_eq]
    calc (((fsJacobian a r).trace - √(fsEigenDisc a r)) / 2) *
          (((fsJacobian a r).trace + √(fsEigenDisc a r)) / 2)
        = ((fsJacobian a r).trace ^ 2 - √(fsEigenDisc a r) ^ 2) / 4 := by ring
      _ = ((fsJacobian a r).trace ^ 2 - fsEigenDisc a r) / 4 := by rw [hsq]
      _ = (fsJacobian a r).det := by rw [fsEigenDisc]; ring
  have htr_eq := fsJacobian_trace_eq a r
  have hdet_eq := fsJacobian_det_eq a r
  have hchar : ∀ lam₀ : ℝ,
      lam₀ ^ 2 - (fsJacobian a r).trace * lam₀ + (fsJacobian a r).det = 0 →
      ODE.IsPlanarCharRoot (fsJacobian a r 0 0) (fsJacobian a r 0 1)
        (fsJacobian a r 1 0) (fsJacobian a r 1 1) lam₀ := by
    intro lam₀ h0
    rw [ODE.isPlanarCharRoot_iff, ← htr_eq, ← hdet_eq]
    exact_mod_cast h0
  refine ⟨hdisc_pos, hlam_minus_lt, hlam_minus_neg, hlam_plus_pos, hlam_plus_eq, hsum, hprod,
    hchar _ ?_, hchar _ ?_⟩
  · nlinarith
  · nlinarith

/-- Stable eigenvector vertical component `v_{-,2}(a, r) = J_{10} / (\lambda_- - J_{11})`
(`\eqref{eq-12}`). -/
noncomputable def fsVecMinusSnd (a r : ℝ) : ℝ :=
  fsJacobian a r 1 0 / (fsLambdaMinus a r - fsJacobian a r 1 1)

theorem fsVecMinusSnd_def (a r : ℝ) :
    fsVecMinusSnd a r = fsJacobian a r 1 0 / (fsLambdaMinus a r - fsJacobian a r 1 1) := rfl

/-- Stable eigenvector `\mathbf{v}_-(a, r) = (1, v_{-,2}(a, r))^T` (`\eqref{eq-12}`). -/
noncomputable def fsVecMinus (a r : ℝ) : ℝ × ℝ := (1, fsVecMinusSnd a r)

theorem fsVecMinus_def (a r : ℝ) : fsVecMinus a r = (1, fsVecMinusSnd a r) := rfl

/-- Unstable eigenvector horizontal component `v_{+,1}(a, r) = J_{01} / (\lambda_+ - J_{00})`
(`\eqref{eq-12}`). -/
noncomputable def fsVecPlusFst (a r : ℝ) : ℝ :=
  fsJacobian a r 0 1 / (fsLambdaPlus a r - fsJacobian a r 0 0)

theorem fsVecPlusFst_def (a r : ℝ) :
    fsVecPlusFst a r = fsJacobian a r 0 1 / (fsLambdaPlus a r - fsJacobian a r 0 0) := rfl

/-- Unstable eigenvector `\mathbf{v}_+(a, r) = (v_{+,1}(a, r), 1)^T` (`\eqref{eq-12}`). -/
noncomputable def fsVecPlus (a r : ℝ) : ℝ × ℝ := (fsVecPlusFst a r, 1)

theorem fsVecPlus_def (a r : ℝ) : fsVecPlus a r = (fsVecPlusFst a r, 1) := rfl

theorem fsVecMinus_eigenvector {a r : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hr0 : 0 < r)
    (hr : r ≤ fsRateBound a) :
    fsVecMinusSnd a r < 0 ∧
    fsJacobian a r 0 1 * fsVecMinusSnd a r ^ 2 +
        (fsJacobian a r 0 0 - fsJacobian a r 1 1) * fsVecMinusSnd a r -
        fsJacobian a r 1 0 = 0 ∧
    fsJacobian a r 0 0 + fsJacobian a r 0 1 * fsVecMinusSnd a r = fsLambdaMinus a r ∧
    (fsJacobian a r 1 1 - fsJacobian a r 0 1 * fsVecMinusSnd a r) /
        (fsJacobian a r 0 0 + fsJacobian a r 0 1 * fsVecMinusSnd a r) =
      fsLambdaPlus a r / fsLambdaMinus a r ∧
    fsLambdaPlus a r / fsLambdaMinus a r < 0 ∧
    ODE.prodMatrixCLM (fsJacobian a r) (fsVecMinus a r) =
      fsLambdaMinus a r • fsVecMinus a r := by
  have hs := fsJacobian_entry_signs ha0 ha1 hr0 hr
  have hl := fsLambda_properties ha0 ha1 hr0 hr
  have hden_neg : fsLambdaMinus a r - fsJacobian a r 1 1 < 0 := by linarith [hl.2.2.1, hs.2.2.2.1]
  have hm_neg : fsVecMinusSnd a r < 0 :=
    div_neg_of_pos_of_neg hs.2.2.1 hden_neg
  have hmul : fsVecMinusSnd a r * (fsLambdaMinus a r - fsJacobian a r 1 1) =
      fsJacobian a r 1 0 := by
    rw [fsVecMinusSnd]; exact div_mul_cancel₀ _ hden_neg.ne
  have htr_eq := fsJacobian_trace_eq a r
  have hdet_eq := fsJacobian_det_eq a r
  have hchar_m : (fsLambdaMinus a r - fsJacobian a r 0 0) *
      (fsLambdaMinus a r - fsJacobian a r 1 1) = fsJacobian a r 0 1 * fsJacobian a r 1 0 := by
    have h0 : fsLambdaMinus a r ^ 2 - (fsJacobian a r).trace * fsLambdaMinus a r +
        (fsJacobian a r).det = 0 := by
      have hc := hl.2.2.2.2.2.2.2.1
      rw [ODE.isPlanarCharRoot_iff] at hc
      have hre := congrArg Complex.re hc
      simpa [htr_eq, hdet_eq, sq] using hre
    nlinarith
  have hlin0 : fsJacobian a r 0 0 + fsJacobian a r 0 1 * fsVecMinusSnd a r =
      fsLambdaMinus a r := by
    have hprod : (fsLambdaMinus a r - fsJacobian a r 0 0) *
        (fsLambdaMinus a r - fsJacobian a r 1 1) =
        (fsJacobian a r 0 1 * fsVecMinusSnd a r) *
          (fsLambdaMinus a r - fsJacobian a r 1 1) := by
      calc (fsLambdaMinus a r - fsJacobian a r 0 0) * (fsLambdaMinus a r - fsJacobian a r 1 1)
          = fsJacobian a r 0 1 * fsJacobian a r 1 0 := hchar_m
        _ = fsJacobian a r 0 1 *
              (fsVecMinusSnd a r * (fsLambdaMinus a r - fsJacobian a r 1 1)) := by
            rw [hmul]
        _ = (fsJacobian a r 0 1 * fsVecMinusSnd a r) *
              (fsLambdaMinus a r - fsJacobian a r 1 1) := by ring
    have heq := mul_right_cancel₀ hden_neg.ne hprod
    linarith
  have hlin1 : fsJacobian a r 1 0 + fsJacobian a r 1 1 * fsVecMinusSnd a r =
      fsLambdaMinus a r * fsVecMinusSnd a r := by linarith
  have hslope : fsJacobian a r 0 1 * fsVecMinusSnd a r ^ 2 +
      (fsJacobian a r 0 0 - fsJacobian a r 1 1) * fsVecMinusSnd a r -
      fsJacobian a r 1 0 = 0 := by
    nlinarith
  have hratio_num : fsJacobian a r 1 1 - fsJacobian a r 0 1 * fsVecMinusSnd a r =
      fsLambdaPlus a r := by
    linarith [hl.2.2.2.2.2.1]
  have hratio_neg : fsLambdaPlus a r / fsLambdaMinus a r < 0 :=
    div_neg_of_pos_of_neg hl.2.2.2.1 hl.2.2.1
  refine ⟨hm_neg, hslope, hlin0, ?_, hratio_neg, ?_⟩
  · rw [hratio_num, hlin0]
  · ext
    · simpa [ODE.prodMatrixCLM_apply, fsVecMinus] using hlin0
    · simpa [ODE.prodMatrixCLM_apply, fsVecMinus] using hlin1

theorem fsVecPlus_eigenvector {a r : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hr0 : 0 < r)
    (hr : r ≤ fsRateBound a) :
    fsVecPlusFst a r < 0 ∧
    ODE.prodMatrixCLM (fsJacobian a r) (fsVecPlus a r) =
      fsLambdaPlus a r • fsVecPlus a r := by
  have hs := fsJacobian_entry_signs ha0 ha1 hr0 hr
  have hl := fsLambda_properties ha0 ha1 hr0 hr
  have hden_pos : 0 < fsLambdaPlus a r - fsJacobian a r 0 0 := by
    linarith [hl.2.2.2.1, hs.1, sq_nonneg (1 - a)]
  have hm_neg : fsVecPlusFst a r < 0 := div_neg_of_neg_of_pos hs.2.1 hden_pos
  have hmul : fsVecPlusFst a r * (fsLambdaPlus a r - fsJacobian a r 0 0) =
      fsJacobian a r 0 1 := by
    rw [fsVecPlusFst]; exact div_mul_cancel₀ _ hden_pos.ne'
  have htr_eq := fsJacobian_trace_eq a r
  have hdet_eq := fsJacobian_det_eq a r
  have hchar_p : (fsLambdaPlus a r - fsJacobian a r 0 0) *
      (fsLambdaPlus a r - fsJacobian a r 1 1) = fsJacobian a r 0 1 * fsJacobian a r 1 0 := by
    have h0 : fsLambdaPlus a r ^ 2 - (fsJacobian a r).trace * fsLambdaPlus a r +
        (fsJacobian a r).det = 0 := by
      have hc := hl.2.2.2.2.2.2.2.2
      rw [ODE.isPlanarCharRoot_iff] at hc
      have hre := congrArg Complex.re hc
      simpa [htr_eq, hdet_eq, sq] using hre
    nlinarith
  have hlin0 : fsJacobian a r 0 0 * fsVecPlusFst a r + fsJacobian a r 0 1 =
      fsLambdaPlus a r * fsVecPlusFst a r := by linarith
  have hlin1 : fsJacobian a r 1 0 * fsVecPlusFst a r + fsJacobian a r 1 1 =
      fsLambdaPlus a r := by
    have hprod : (fsLambdaPlus a r - fsJacobian a r 0 0) *
        (fsLambdaPlus a r - fsJacobian a r 1 1) =
        (fsLambdaPlus a r - fsJacobian a r 0 0) *
          (fsJacobian a r 1 0 * fsVecPlusFst a r) := by
      calc (fsLambdaPlus a r - fsJacobian a r 0 0) * (fsLambdaPlus a r - fsJacobian a r 1 1)
          = fsJacobian a r 0 1 * fsJacobian a r 1 0 := hchar_p
        _ = (fsVecPlusFst a r * (fsLambdaPlus a r - fsJacobian a r 0 0)) *
              fsJacobian a r 1 0 := by rw [hmul]
        _ = (fsLambdaPlus a r - fsJacobian a r 0 0) *
              (fsJacobian a r 1 0 * fsVecPlusFst a r) := by ring
    have heq := mul_left_cancel₀ hden_pos.ne' hprod
    linarith
  refine ⟨hm_neg, ?_⟩
  ext
  · simpa [ODE.prodMatrixCLM_apply, fsVecPlus] using hlin0
  · simpa [ODE.prodMatrixCLM_apply, fsVecPlus] using hlin1

private lemma fsJacobian_entry_asymptotics {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    (fun r ↦ fsJacobian a r 0 0 - (-(1 - a) ^ 2 / (2 - a))) =O[𝓝[>] 0] id ∧
    (fun r ↦ fsJacobian a r 0 1 - (-(2 - a) * r)) =O[𝓝[>] 0] (fun r ↦ r ^ 2) ∧
    (fun r ↦ fsJacobian a r 1 0 - (2 / (2 - a) * r)) =O[𝓝[>] 0] (fun r ↦ r ^ 2) ∧
    (fun r ↦ fsJacobian a r 1 1) =O[𝓝[>] 0] id := by
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  have h2a : 0 < 2 - a := by linarith
  have hR_bound : ∃ R > 0, R ≤ fsRateBound a ∧
      ∀ r ∈ Ioo 0 R,
        |fsUPlus a r - 1| ≤ 4 / (1 - a) * r ∧
        |fsUPlus a r - (1 - (2 - a) / (1 - a) * r)| ≤ (4 / (1 - a) ^ 3 + 21 / (1 - a) ^ 5) * r ^ 2 ∧
        |fsPhiPlus a r - (2 - a)⁻¹| ≤ 10 / (1 - a) ^ 2 * r := by
    refine ⟨min (fsRateBound a) 1, lt_min (fsRateBound_pos ha1) zero_lt_one, min_le_left _ _,
      fun r hr ↦ ?_⟩
    have hr_fs : r ≤ fsRateBound a := hr.2.le.trans (min_le_left _ _)
    have hr_1 : r ≤ 1 := hr.2.le.trans (min_le_right _ _)
    have h1u := fsUPlus_one_sub_bounds ha0 ha1 hr.1.le hr_fs
    have hu_bd := fsUPlus_sub_approx2_bound ha0 ha1 hr.1.le hr_fs
    refine ⟨?_, ?_, ?_⟩
    · rw [abs_sub_comm, abs_of_nonneg (by linarith [h1u.1, hr.1])]; exact h1u.2
    · have hq : |(2 - a) * (2 - 4 * a + a ^ 2) / (1 - a) ^ 3 * r ^ 2| ≤
          4 / (1 - a) ^ 3 * r ^ 2 := by
        rw [abs_mul, abs_div, abs_of_pos (pow_pos h1a 3), abs_of_nonneg (sq_nonneg r)]
        have : |(2 - a) * (2 - 4 * a + a ^ 2)| ≤ 4 := by
          rw [abs_mul, abs_of_pos h2a]
          have : |2 - 4 * a + a ^ 2| ≤ 2 := by
            rw [abs_le]; constructor <;> nlinarith [sq_nonneg (a - 1)]
          nlinarith
        gcongr
      calc |fsUPlus a r - (1 - (2 - a) / (1 - a) * r)|
          ≤ |fsUPlus a r - fsUPlusApprox2 a r| +
              |(2 - a) * (2 - 4 * a + a ^ 2) / (1 - a) ^ 3 * r ^ 2| := by
            rw [show fsUPlus a r - (1 - (2 - a) / (1 - a) * r) =
              (fsUPlus a r - fsUPlusApprox2 a r) +
                (2 - a) * (2 - 4 * a + a ^ 2) / (1 - a) ^ 3 * r ^ 2 by
                rw [fsUPlusApprox2_def]; ring]
            exact abs_add_le _ _
        _ ≤ 21 / (1 - a) ^ 5 * r ^ 3 + 4 / (1 - a) ^ 3 * r ^ 2 := add_le_add hu_bd hq
        _ ≤ 21 / (1 - a) ^ 5 * r ^ 2 + 4 / (1 - a) ^ 3 * r ^ 2 := by
            have hr32 : r ^ 3 ≤ r ^ 2 := by nlinarith [sq_nonneg r, hr.1, hr_1]
            exact add_le_add (mul_le_mul_of_nonneg_left hr32 (by positivity)) le_rfl
        _ = (4 / (1 - a) ^ 3 + 21 / (1 - a) ^ 5) * r ^ 2 := by ring
    · have hbd := fsUPlus_bounds ha0 ha1 hr.1 hr_fs
      have h2u : 0 < 2 * fsUPlus a r - a := by linarith [hbd.1]
      have hphi_pos : 0 < fsPhiPlus a r :=
        (by norm_num : (0 : ℝ) < 1 / 2).trans ((phiMin_mem_Ioo ha0 ha1).1.trans hbd.2.2.2.1)
      have h1u_nonneg : 0 ≤ 1 - fsUPlus a r := by linarith [h1u.1, hr.1]
      have heq := fsPhiPlus_sub_eq (a := a) (r₁ := 0) (r₂ := r)
        (by rw [fsUPlus_at_zero ha1.le]; linarith) h2u.ne'
      rw [fsPhiPlus_at_zero ha1.le, phiMin_def, fsUPlus_at_zero ha1.le] at heq
      rw [heq, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num),
        abs_of_pos (inv_pos.mpr h2a), abs_of_pos hphi_pos, abs_of_nonneg h1u_nonneg]
      have hphi_le1 : fsPhiPlus a r ≤ 1 := hbd.2.2.2.2.le
      have h2a_ge1 : (2 - a)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      have h8le : 8 / (1 - a) ≤ 10 / (1 - a) ^ 2 := by
        calc 8 / (1 - a) ≤ 10 / (1 - a) := by gcongr; norm_num
          _ = 10 * (1 - a) / (1 - a) ^ 2 := by field_simp [h1a.ne']
          _ ≤ 10 * 1 / (1 - a) ^ 2 := by gcongr; linarith
          _ = 10 / (1 - a) ^ 2 := by ring
      calc 2 * (2 - a)⁻¹ * fsPhiPlus a r * (1 - fsUPlus a r)
          ≤ 2 * 1 * 1 * (4 / (1 - a) * r) := by
            have hmul1 : 2 * (2 - a)⁻¹ * fsPhiPlus a r ≤ 2 * 1 * 1 := by
              gcongr
            exact mul_le_mul hmul1 h1u.2 h1u_nonneg (by positivity)
        _ = 8 / (1 - a) * r := by ring
        _ ≤ 10 / (1 - a) ^ 2 * r := mul_le_mul_of_nonneg_right h8le hr.1.le
  obtain ⟨R, hR, hR_fs, hR_bd⟩ := hR_bound
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine Asymptotics.isBigO_iff.mpr ⟨18 / (1 - a) + 1, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT hR] with r hr
    have hr_fs := hr.2.le.trans hR_fs
    have hbd := fsUPlus_bounds ha0 ha1 hr.1 hr_fs
    have hphi_pos : 0 < fsPhiPlus a r :=
      (by norm_num : (0 : ℝ) < 1 / 2).trans ((phiMin_mem_Ioo ha0 ha1).1.trans hbd.2.2.2.1)
    rw [fsJacobian_eq_simplified ha0 ha1 hr.1.le hr_fs, mat2_00]
    obtain ⟨hu_bd, _, hφ_bd⟩ := hR_bd r hr
    have hid : -(fsUPlus a r - a) * ((1 - a) * fsPhiPlus a r + r) - (-(1 - a) ^ 2 / (2 - a)) =
        -(fsUPlus a r - 1) * ((1 - a) * fsPhiPlus a r + r) -
          (1 - a) ^ 2 * (fsPhiPlus a r - (2 - a)⁻¹) - (1 - a) * r := by ring
    simp only [Real.norm_eq_abs, id_eq, abs_of_pos hr.1]
    rw [hid]
    have hc1 : |(1 - a) * fsPhiPlus a r + r| ≤ 2 := by
      have hnn : 0 ≤ (1 - a) * fsPhiPlus a r + r :=
        add_nonneg (mul_nonneg h1a.le hphi_pos.le) hr.1.le
      rw [abs_of_nonneg hnn]
      have : r ≤ 1 := by
        have := hr_fs; rw [fsRateBound_def] at this; nlinarith [sq_nonneg (1 - a)]
      nlinarith [hbd.2.2.2.2]
    calc |-(fsUPlus a r - 1) * ((1 - a) * fsPhiPlus a r + r) -
            (1 - a) ^ 2 * (fsPhiPlus a r - (2 - a)⁻¹) - (1 - a) * r|
        ≤ |-(fsUPlus a r - 1) * ((1 - a) * fsPhiPlus a r + r) -
            (1 - a) ^ 2 * (fsPhiPlus a r - (2 - a)⁻¹)| + |(1 - a) * r| := abs_sub _ _
      _ ≤ (|-(fsUPlus a r - 1) * ((1 - a) * fsPhiPlus a r + r)| +
            |(1 - a) ^ 2 * (fsPhiPlus a r - (2 - a)⁻¹)|) + |(1 - a) * r| :=
          add_le_add (abs_sub _ _) le_rfl
      _ = |fsUPlus a r - 1| * |(1 - a) * fsPhiPlus a r + r| +
            (1 - a) ^ 2 * |fsPhiPlus a r - (2 - a)⁻¹| + (1 - a) * r := by
          rw [abs_mul, abs_neg, abs_mul, abs_of_pos (sq_pos_of_pos h1a),
            abs_mul, abs_of_pos h1a, abs_of_pos hr.1]
      _ ≤ (4 / (1 - a) * r) * 2 + (1 - a) ^ 2 * (10 / (1 - a) ^ 2 * r) + (1 - a) * r := by
          have h4r : 0 ≤ 4 / (1 - a) * r := mul_nonneg (div_nonneg (by norm_num) h1a.le) hr.1.le
          refine add_le_add (add_le_add (mul_le_mul hu_bd hc1 (abs_nonneg _) h4r)
            (mul_le_mul_of_nonneg_left hφ_bd (sq_pos_of_pos h1a).le)) le_rfl
      _ = (8 / (1 - a) + 10 + (1 - a)) * r := by field_simp [h1a.ne']; ring
      _ ≤ (8 / (1 - a) + 10 / (1 - a) + 1) * r := by
          have h10 : (10 : ℝ) ≤ 10 / (1 - a) := le_div_self (by norm_num) h1a (by linarith)
          exact mul_le_mul_of_nonneg_right (by linarith) hr.1.le
      _ = (18 / (1 - a) + 1) * r := by ring
  · refine Asymptotics.isBigO_iff.mpr
      ⟨(4 / (1 - a) ^ 3 + 21 / (1 - a) ^ 5) + 16 * (2 - a) / (1 - a) ^ 2, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT hR] with r hr
    have hr_fs := hr.2.le.trans hR_fs
    have hbd := fsUPlus_bounds ha0 ha1 hr.1 hr_fs
    rw [fsJacobian_eq_simplified ha0 ha1 hr.1.le hr_fs, mat2_01]
    obtain ⟨hu_bd, hu_lin, _⟩ := hR_bd r hr
    have hid : (fsUPlus a r - a) * fsUPlus a r * (fsUPlus a r - 1) - (-(2 - a) * r) =
        (1 - a) * (fsUPlus a r - (1 - (2 - a) / (1 - a) * r)) +
          ((fsUPlus a r - 1) * (2 - a + (fsUPlus a r - 1))) * (fsUPlus a r - 1) := by
      field_simp [h1a.ne']; ring
    simp only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg r)]
    rw [hid]
    have h4r : 0 ≤ 4 / (1 - a) * r := mul_nonneg (div_nonneg (by norm_num) h1a.le) hr.1.le
    have hquad_bd : |(fsUPlus a r - 1) * (2 - a + (fsUPlus a r - 1))| ≤
        4 / (1 - a) * (2 - a) * r := by
      rw [abs_mul]
      have h2a_bd : |2 - a + (fsUPlus a r - 1)| ≤ 2 - a := by
        rw [abs_of_nonneg (by linarith [hbd.1])]
        linarith [hbd.2.1]
      calc |fsUPlus a r - 1| * |2 - a + (fsUPlus a r - 1)|
          ≤ (4 / (1 - a) * r) * (2 - a) := mul_le_mul hu_bd h2a_bd (abs_nonneg _) h4r
        _ = 4 / (1 - a) * (2 - a) * r := by ring
    calc |(1 - a) * (fsUPlus a r - (1 - (2 - a) / (1 - a) * r)) +
            ((fsUPlus a r - 1) * (2 - a + (fsUPlus a r - 1))) * (fsUPlus a r - 1)|
        ≤ |(1 - a) * (fsUPlus a r - (1 - (2 - a) / (1 - a) * r))| +
            |((fsUPlus a r - 1) * (2 - a + (fsUPlus a r - 1))) * (fsUPlus a r - 1)| :=
          abs_add_le _ _
      _ = (1 - a) * |fsUPlus a r - (1 - (2 - a) / (1 - a) * r)| +
            |(fsUPlus a r - 1) * (2 - a + (fsUPlus a r - 1))| * |fsUPlus a r - 1| := by
          rw [abs_mul, abs_mul, abs_of_pos h1a]
      _ ≤ 1 * ((4 / (1 - a) ^ 3 + 21 / (1 - a) ^ 5) * r ^ 2) +
            (4 / (1 - a) * (2 - a) * r) * (4 / (1 - a) * r) :=
          add_le_add
            (mul_le_mul (by linarith) hu_lin (abs_nonneg _) zero_le_one)
            (mul_le_mul hquad_bd hu_bd (abs_nonneg _)
              (mul_nonneg (mul_nonneg (div_nonneg (by norm_num) h1a.le) h2a.le) hr.1.le))
      _ = ((4 / (1 - a) ^ 3 + 21 / (1 - a) ^ 5) + 16 * (2 - a) / (1 - a) ^ 2) * r ^ 2 := by
          field_simp [h1a.ne']; ring
  · refine Asymptotics.isBigO_iff.mpr ⟨20 / (1 - a) ^ 2, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT hR] with r hr
    have hr_fs := hr.2.le.trans hR_fs
    rw [fsJacobian_eq_simplified ha0 ha1 hr.1.le hr_fs, mat2_10]
    obtain ⟨_, _, hφ_bd⟩ := hR_bd r hr
    simp only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg r)]
    calc |2 * r * fsPhiPlus a r - 2 / (2 - a) * r|
        = 2 * r * |fsPhiPlus a r - (2 - a)⁻¹| := by
          rw [show 2 * r * fsPhiPlus a r - 2 / (2 - a) * r =
            (2 * r) * (fsPhiPlus a r - (2 - a)⁻¹) by ring, abs_mul,
            abs_of_pos (mul_pos zero_lt_two hr.1)]
      _ ≤ 2 * r * (10 / (1 - a) ^ 2 * r) :=
          mul_le_mul_of_nonneg_left hφ_bd (mul_nonneg zero_le_two hr.1.le)
      _ = 20 / (1 - a) ^ 2 * r ^ 2 := by ring
  · refine Asymptotics.isBigO_iff.mpr ⟨2, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT hR] with r hr
    have hs := fsJacobian_entry_signs ha0 ha1 hr.1 (hr.2.le.trans hR_fs)
    simp only [Real.norm_eq_abs, id_eq, abs_of_pos hr.1, abs_of_pos hs.2.2.2.1]
    exact hs.2.2.2.2.le

/-- Asymptotics of `\lambda_-(a, r)` as `r \to 0^+` (`\eqref{eq-11}`). -/
theorem fsLambdaMinus_asymptotic {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    (fun r ↦ fsLambdaMinus a r - (-(1 - a) ^ 2 / (2 - a))) =O[𝓝[>] 0] id := by
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  have h2a : 0 < 2 - a := by linarith
  have he := fsJacobian_entry_asymptotics ha0 ha1
  have htr : (fun r ↦ (fsJacobian a r).trace - (-(1 - a) ^ 2 / (2 - a))) =O[𝓝[>] 0] id := by
    have hsum := he.1.add he.2.2.2
    refine hsum.congr' (Eventually.of_forall fun r ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
    dsimp only
    rw [fsJacobian_trace_eq]
    ring
  have hdiff : (fun r ↦ fsLambdaMinus a r - (fsJacobian a r).trace) =O[𝓝[>] 0] id := by
    refine Asymptotics.isBigO_iff.mpr ⟨32 / (1 - a) ^ 2, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT (fsRateBound_pos ha1)] with r hr
    have hdet := fsJacobian_det_neg ha0 ha1 hr.1 hr.2.le
    have htr_neg := (fsJacobian_trace_neg ha0 ha1 hr.1 hr.2.le).1
    have hl := fsLambda_properties ha0 ha1 hr.1 hr.2.le
    have hsum : fsLambdaMinus a r + fsLambdaPlus a r = (fsJacobian a r).trace := hl.2.2.2.2.2.1
    have hlam_eq : fsLambdaMinus a r - (fsJacobian a r).trace = -fsLambdaPlus a r := by linarith
    have hden_ge : (1 - a) ^ 2 / 4 ≤ -(fsJacobian a r).trace + √(fsEigenDisc a r) := by
      have hsqrt_gt : -(fsJacobian a r).trace < √(fsEigenDisc a r) := by
        rw [← Real.sqrt_sq (by linarith [htr_neg, sq_nonneg (1 - a)] :
          0 ≤ -(fsJacobian a r).trace)]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) (by rw [fsEigenDisc]; linarith [hdet.2])
      linarith
    have hdet_bd : -2 * (fsJacobian a r).det ≤ 8 * r := by
      have hbd := fsUPlus_bounds ha0 ha1 hr.1 hr.2.le
      rw [fsJacobian_eq_simplified ha0 ha1 hr.1.le hr.2.le, mat2_det]
      have h00_le : -(fsUPlus a r - a) * ((1 - a) * fsPhiPlus a r + r) ≥ -2 := by
        have h1 : fsUPlus a r - a ≤ 1 := by linarith [hbd.2.1]
        have h2 : (1 - a) * fsPhiPlus a r + r ≤ 2 := by
          have : r ≤ 1 := by
            have := hr.2.le; rw [fsRateBound_def] at this; nlinarith [sq_nonneg (1 - a)]
          nlinarith [hbd.2.2.2.2]
        nlinarith [hbd.2.2.1, hbd.2.2.2.1]
      have h11_nn : 0 ≤ r * (2 * fsUPlus a r - a) := mul_nonneg hr.1.le (by linarith [hbd.1])
      have h11_le : r * (2 * fsUPlus a r - a) ≤ 2 * r := by
        calc r * (2 * fsUPlus a r - a) ≤ r * 2 :=
              mul_le_mul_of_nonneg_left (by linarith [hbd.2.1]) hr.1.le
          _ = 2 * r := mul_comm r 2
      have hprod0011 : -4 * r ≤ -(fsUPlus a r - a) * ((1 - a) * fsPhiPlus a r + r) *
          (r * (2 * fsUPlus a r - a)) := by
        calc -4 * r = (-2) * (2 * r) := by ring
          _ ≤ (-2) * (r * (2 * fsUPlus a r - a)) :=
              mul_le_mul_of_nonpos_left h11_le (by norm_num)
          _ ≤ -(fsUPlus a r - a) * ((1 - a) * fsPhiPlus a r + r) *
                (r * (2 * fsUPlus a r - a)) :=
              mul_le_mul_of_nonneg_right h00_le h11_nn
      have h01_np : (fsUPlus a r - a) * fsUPlus a r * (fsUPlus a r - 1) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg (by linarith [hbd.2.2.1]) (by linarith [hbd.2.2.1]))
          (by linarith [hbd.2.1])
      have h10_nn : 0 ≤ 2 * r * fsPhiPlus a r :=
        mul_nonneg (mul_nonneg zero_le_two hr.1.le)
          (by linarith [(phiMin_mem_Ioo ha0 ha1).1, hbd.2.2.2.1])
      have h0110_np : (fsUPlus a r - a) * fsUPlus a r * (fsUPlus a r - 1) *
          (2 * r * fsPhiPlus a r) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h01_np h10_nn
      linarith
    rw [hlam_eq]
    simp only [Real.norm_eq_abs, abs_neg, abs_of_pos hl.2.2.2.1, id_eq, abs_of_pos hr.1]
    rw [fsLambdaPlus]
    calc (-2 * (fsJacobian a r).det) / (-(fsJacobian a r).trace + √(fsEigenDisc a r))
        ≤ (8 * r) / ((1 - a) ^ 2 / 4) :=
          div_le_div₀ (by linarith [hr.1]) hdet_bd (by positivity) hden_ge
      _ = 32 / (1 - a) ^ 2 * r := by field_simp [h1a.ne']; ring
  have hcomb := hdiff.add htr
  refine hcomb.congr' (Eventually.of_forall fun r ↦ by ring) (Eventually.of_forall fun _ ↦ rfl)

/-- Asymptotics of `\lambda_+(a, r)` as `r \to 0^+` (`\eqref{eq-11}`). -/
theorem fsLambdaPlus_asymptotic {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    (fun r ↦ fsLambdaPlus a r - (2 - a) * r) =O[𝓝[>] 0] (fun r ↦ r ^ 2) := by
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  have h2a : 0 < 2 - a := by linarith
  have he := fsJacobian_entry_asymptotics ha0 ha1
  obtain ⟨C0, hC0⟩ := Asymptotics.isBigO_iff.mp he.1
  obtain ⟨C1, hC1⟩ := Asymptotics.isBigO_iff.mp he.2.1
  obtain ⟨C2, hC2⟩ := Asymptotics.isBigO_iff.mp he.2.2.1
  obtain ⟨C3, hC3⟩ := Asymptotics.isBigO_iff.mp he.2.2.2
  have hdet_ev :
      (fun r ↦ (fsJacobian a r).det - (-(1 - a) ^ 2 * r)) =O[𝓝[>] 0] (fun r ↦ r ^ 2) := by
    have hj00_bd : ∀ᶠ r in 𝓝[>] 0,
        |fsJacobian a r 0 0 - (-(1 - a) ^ 2 / (2 - a))| ≤ max C0 0 * r := by
      filter_upwards [hC0, Ioo_mem_nhdsGT zero_lt_one] with r hr1 hr2
      simp only [Real.norm_eq_abs, id_eq, abs_of_pos hr2.1] at hr1
      exact hr1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hr2.1.le)
    have hj11_bd : ∀ᶠ r in 𝓝[>] 0, |fsJacobian a r 1 1| ≤ max C3 0 * r := by
      filter_upwards [hC3, Ioo_mem_nhdsGT zero_lt_one] with r hr1 hr2
      simp only [Real.norm_eq_abs, id_eq, abs_of_pos hr2.1] at hr1
      exact hr1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hr2.1.le)
    have h11_as : (fun r ↦ fsJacobian a r 0 0 * fsJacobian a r 1 1 -
        (-(1 - a) ^ 2 / (2 - a) * fsJacobian a r 1 1)) =O[𝓝[>] 0] (fun r ↦ r ^ 2) := by
      refine Asymptotics.isBigO_iff.mpr ⟨max C0 0 * max C3 0, ?_⟩
      filter_upwards [hj00_bd, hj11_bd] with r ha hb
      rw [show fsJacobian a r 0 0 * fsJacobian a r 1 1 -
          (-(1 - a) ^ 2 / (2 - a) * fsJacobian a r 1 1) =
        (fsJacobian a r 0 0 - (-(1 - a) ^ 2 / (2 - a))) * fsJacobian a r 1 1 by ring]
      simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg r)]
      calc |fsJacobian a r 0 0 - (-(1 - a) ^ 2 / (2 - a))| * |fsJacobian a r 1 1|
          ≤ (max C0 0 * r) * (max C3 0 * r) :=
            mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)
        _ = max C0 0 * max C3 0 * r ^ 2 := by ring
    have h0110_as : (fun r ↦ fsJacobian a r 0 1 * fsJacobian a r 1 0) =O[𝓝[>] 0]
        (fun r ↦ r ^ 2) := by
      refine Asymptotics.isBigO_iff.mpr ⟨(2 - a + max C1 0) * (2 / (2 - a) + max C2 0), ?_⟩
      filter_upwards [hC1, hC2, Ioo_mem_nhdsGT zero_lt_one] with r h1 h2 hr
      simp only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg r)] at h1 h2 ⊢
      have hb1 : |fsJacobian a r 0 1| ≤ (2 - a + max C1 0) * r := by
        have htri : |fsJacobian a r 0 1| ≤
            |-(2 - a) * r| + |fsJacobian a r 0 1 - (-(2 - a) * r)| := by
          simpa using abs_add_le (-(2 - a) * r) (fsJacobian a r 0 1 - -(2 - a) * r)
        have hr2 : r ^ 2 ≤ r := by nlinarith [hr.1, hr.2]
        calc |fsJacobian a r 0 1|
            ≤ (2 - a) * r + max C1 0 * r ^ 2 := by
              have : |-(2 - a) * r| = (2 - a) * r := by
                rw [abs_mul, abs_neg, abs_of_pos h2a, abs_of_pos hr.1]
              nlinarith [h1, le_max_left C1 0, sq_nonneg r]
          _ ≤ (2 - a + max C1 0) * r := by nlinarith [le_max_right C1 0]
      have hb2 : |fsJacobian a r 1 0| ≤ (2 / (2 - a) + max C2 0) * r := by
        have htri : |fsJacobian a r 1 0| ≤
            |2 / (2 - a) * r| + |fsJacobian a r 1 0 - 2 / (2 - a) * r| := by
          simpa using abs_add_le (2 / (2 - a) * r) (fsJacobian a r 1 0 - 2 / (2 - a) * r)
        have hr2 : r ^ 2 ≤ r := by nlinarith [hr.1, hr.2]
        calc |fsJacobian a r 1 0|
            ≤ 2 / (2 - a) * r + max C2 0 * r ^ 2 := by
              have : |2 / (2 - a) * r| = 2 / (2 - a) * r := by
                rw [abs_mul, abs_of_pos (div_pos zero_lt_two h2a), abs_of_pos hr.1]
              nlinarith [h2, le_max_left C2 0, sq_nonneg r]
          _ ≤ (2 / (2 - a) + max C2 0) * r := by nlinarith [le_max_right C2 0]
      rw [abs_mul]
      calc |fsJacobian a r 0 1| * |fsJacobian a r 1 0|
          ≤ ((2 - a + max C1 0) * r) * ((2 / (2 - a) + max C2 0) * r) :=
            mul_le_mul hb1 hb2 (abs_nonneg _) ((abs_nonneg _).trans hb1)
        _ = (2 - a + max C1 0) * (2 / (2 - a) + max C2 0) * r ^ 2 := by ring
    have hj11_diff : (fun r ↦ -(1 - a) ^ 2 / (2 - a) * fsJacobian a r 1 1 -
        (-(1 - a) ^ 2 * r)) =O[𝓝[>] 0] (fun r ↦ r ^ 2) := by
      refine Asymptotics.isBigO_iff.mpr ⟨8 * (1 - a) / (2 - a), ?_⟩
      filter_upwards [Ioo_mem_nhdsGT (fsRateBound_pos ha1)] with r hr
      have hbd := fsUPlus_bounds ha0 ha1 hr.1 hr.2.le
      rw [fsJacobian_eq_simplified ha0 ha1 hr.1.le hr.2.le, mat2_11]
      have h1u := (fsUPlus_one_sub_bounds ha0 ha1 hr.1.le hr.2.le).2
      have hid : -(1 - a) ^ 2 / (2 - a) * (r * (2 * fsUPlus a r - a)) - -(1 - a) ^ 2 * r =
          (1 - a) ^ 2 / (2 - a) * (2 * r * (1 - fsUPlus a r)) := by
        field_simp [h2a.ne']; ring
      simp only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg r)]
      rw [hid, abs_mul, abs_of_pos (div_pos (sq_pos_of_pos h1a) h2a)]
      have hmul_bd : |2 * r * (1 - fsUPlus a r)| ≤ 8 / (1 - a) * r ^ 2 := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hr.1,
          abs_of_nonneg (by linarith [hbd.2.1])]
        calc 2 * r * (1 - fsUPlus a r)
            ≤ 2 * r * (4 / (1 - a) * r) :=
              mul_le_mul_of_nonneg_left h1u (mul_nonneg zero_le_two hr.1.le)
          _ = 8 / (1 - a) * r ^ 2 := by ring
      calc (1 - a) ^ 2 / (2 - a) * |2 * r * (1 - fsUPlus a r)|
          ≤ (1 - a) ^ 2 / (2 - a) * (8 / (1 - a) * r ^ 2) :=
            mul_le_mul_of_nonneg_left hmul_bd (div_pos (sq_pos_of_pos h1a) h2a).le
        _ = 8 * (1 - a) / (2 - a) * r ^ 2 := by field_simp [h1a.ne', h2a.ne']
    have hfull := (h11_as.add hj11_diff).sub h0110_as
    refine hfull.congr' (Eventually.of_forall fun r ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
    dsimp only
    rw [fsJacobian_det_eq]
    ring
  obtain ⟨Cdet, hCdet⟩ := Asymptotics.isBigO_iff.mp hdet_ev
  have htr_id_ev : (fun r ↦ fsLambdaMinus a r - (-(1 - a) ^ 2 / (2 - a))) =O[𝓝[>] 0] id :=
    fsLambdaMinus_asymptotic ha0 ha1
  obtain ⟨Clam, hClam⟩ := Asymptotics.isBigO_iff.mp htr_id_ev
  refine Asymptotics.isBigO_iff.mpr
    ⟨(max Cdet 0 + (2 - a) * max Clam 0) / ((1 - a) ^ 2 / 8), ?_⟩
  filter_upwards [hCdet, hClam, Ioo_mem_nhdsGT (lt_min (fsRateBound_pos ha1) zero_lt_one)]
    with r hdet_r hlam_r hr
  have hr_fs := hr.2.le.trans (min_le_left _ _)
  have hl := fsLambda_properties ha0 ha1 hr.1 hr_fs
  have htr_neg := (fsJacobian_trace_neg ha0 ha1 hr.1 hr_fs).1
  have hden_ge : (1 - a) ^ 2 / 8 ≤ -fsLambdaMinus a r := by
    have := hl.2.1
    linarith
  have hprod : fsLambdaMinus a r * (fsLambdaPlus a r - (2 - a) * r) =
      ((fsJacobian a r).det - (-(1 - a) ^ 2 * r)) -
        (2 - a) * r * (fsLambdaMinus a r - (-(1 - a) ^ 2 / (2 - a))) := by
    have hmul := hl.2.2.2.2.2.2.1
    calc fsLambdaMinus a r * (fsLambdaPlus a r - (2 - a) * r)
        = (fsJacobian a r).det - (2 - a) * r * fsLambdaMinus a r := by linarith
      _ = ((fsJacobian a r).det - (-(1 - a) ^ 2 * r)) -
            (2 - a) * r * (fsLambdaMinus a r - (-(1 - a) ^ 2 / (2 - a))) := by
          field_simp [h2a.ne']; ring
  simp only [Real.norm_eq_abs, id_eq, abs_of_pos hr.1, abs_of_nonneg (sq_nonneg r)]
    at hdet_r hlam_r ⊢
  have hlam_m_neg : fsLambdaMinus a r < 0 := hl.2.2.1
  have h1 : (1 - a) ^ 2 / 8 * |fsLambdaPlus a r - (2 - a) * r| ≤
      |fsLambdaMinus a r * (fsLambdaPlus a r - (2 - a) * r)| := by
    rw [abs_mul, abs_of_neg hlam_m_neg]
    exact mul_le_mul_of_nonneg_right hden_ge (abs_nonneg _)
  have h2 : |fsLambdaMinus a r * (fsLambdaPlus a r - (2 - a) * r)| ≤
      (max Cdet 0 + (2 - a) * max Clam 0) * r ^ 2 := by
    rw [hprod]
    calc |(fsJacobian a r).det - -(1 - a) ^ 2 * r -
            (2 - a) * r * (fsLambdaMinus a r - -(1 - a) ^ 2 / (2 - a))|
        ≤ |(fsJacobian a r).det - -(1 - a) ^ 2 * r| +
            (2 - a) * r * |fsLambdaMinus a r - -(1 - a) ^ 2 / (2 - a)| := by
          have := abs_sub ((fsJacobian a r).det - -(1 - a) ^ 2 * r)
            ((2 - a) * r * (fsLambdaMinus a r - -(1 - a) ^ 2 / (2 - a)))
          simpa only [abs_mul, abs_of_pos h2a, abs_of_pos hr.1] using this
      _ ≤ max Cdet 0 * r ^ 2 + (2 - a) * r * (max Clam 0 * r) := by
          have hdet_bd : |(fsJacobian a r).det - -(1 - a) ^ 2 * r| ≤ max Cdet 0 * r ^ 2 :=
            hdet_r.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg r))
          have hlam_bd : |fsLambdaMinus a r - -(1 - a) ^ 2 / (2 - a)| ≤ max Clam 0 * r :=
            hlam_r.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hr.1.le)
          exact add_le_add hdet_bd
            (mul_le_mul_of_nonneg_left hlam_bd (mul_nonneg h2a.le hr.1.le))
      _ = (max Cdet 0 + (2 - a) * max Clam 0) * r ^ 2 := by ring
  have hdiv_pos : 0 < (1 - a) ^ 2 / 8 := by positivity
  exact ((le_div_iff₀' hdiv_pos).mpr (h1.trans h2)).trans_eq (by ring)

/-- Asymptotics of the stable eigenvector component
`v_{-,2}(a, r) = -\frac{2}{(1 - a)^2} r + O(r^2)` as `r \to 0^+` (`\eqref{eq-12}`). -/
theorem fsVecMinusSnd_asymptotic {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    (fun r ↦ fsVecMinusSnd a r - (-2 / (1 - a) ^ 2 * r)) =O[𝓝[>] 0] (fun r ↦ r ^ 2) := by
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  have h2a : 0 < 2 - a := by linarith
  have he := fsJacobian_entry_asymptotics ha0 ha1
  obtain ⟨C2, hC2⟩ := Asymptotics.isBigO_iff.mp he.2.2.1
  obtain ⟨Clam, hClam⟩ := Asymptotics.isBigO_iff.mp (fsLambdaMinus_asymptotic ha0 ha1)
  refine Asymptotics.isBigO_iff.mpr
    ⟨(max C2 0 + 2 / (1 - a) ^ 2 * (max Clam 0 + 2)) / ((1 - a) ^ 2 / 8), ?_⟩
  filter_upwards [hC2, hClam, Ioo_mem_nhdsGT (fsRateBound_pos ha1)] with r h2_r hlam_r hr
  have hs := fsJacobian_entry_signs ha0 ha1 hr.1 hr.2.le
  have hl := fsLambda_properties ha0 ha1 hr.1 hr.2.le
  have htr_neg := (fsJacobian_trace_neg ha0 ha1 hr.1 hr.2.le).1
  have hden_neg : fsLambdaMinus a r - fsJacobian a r 1 1 ≤ -(1 - a) ^ 2 / 8 := by
    linarith [hl.2.1, hs.2.2.2.1]
  have hden_ge : (1 - a) ^ 2 / 8 ≤ |fsLambdaMinus a r - fsJacobian a r 1 1| := by
    rw [abs_of_neg (by linarith)]; linarith
  have hmul : (fsLambdaMinus a r - fsJacobian a r 1 1) * fsVecMinusSnd a r =
      fsJacobian a r 1 0 := by
    rw [fsVecMinusSnd]; exact mul_div_cancel₀ _ (by linarith)
  have hid : (fsLambdaMinus a r - fsJacobian a r 1 1) *
        (fsVecMinusSnd a r - (-2 / (1 - a) ^ 2 * r)) =
      (fsJacobian a r 1 0 - 2 / (2 - a) * r) +
        2 / (1 - a) ^ 2 * r *
          ((fsLambdaMinus a r - (-(1 - a) ^ 2 / (2 - a))) - fsJacobian a r 1 1) := by
    calc (fsLambdaMinus a r - fsJacobian a r 1 1) * (fsVecMinusSnd a r - (-2 / (1 - a) ^ 2 * r))
        = fsJacobian a r 1 0 + 2 / (1 - a) ^ 2 * r * (fsLambdaMinus a r - fsJacobian a r 1 1) := by
          rw [mul_sub, hmul]; ring
      _ = (fsJacobian a r 1 0 - 2 / (2 - a) * r) +
            2 / (1 - a) ^ 2 * r *
              ((fsLambdaMinus a r - (-(1 - a) ^ 2 / (2 - a))) - fsJacobian a r 1 1) := by
          field_simp [h1a.ne', h2a.ne']; ring
  simp only [Real.norm_eq_abs, id_eq, abs_of_pos hr.1, abs_of_nonneg (sq_nonneg r)]
    at h2_r hlam_r ⊢
  have h1 : (1 - a) ^ 2 / 8 * |fsVecMinusSnd a r - (-2 / (1 - a) ^ 2 * r)| ≤
      |(fsLambdaMinus a r - fsJacobian a r 1 1) *
        (fsVecMinusSnd a r - (-2 / (1 - a) ^ 2 * r))| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hden_ge (abs_nonneg _)
  have h2 : |(fsLambdaMinus a r - fsJacobian a r 1 1) *
        (fsVecMinusSnd a r - (-2 / (1 - a) ^ 2 * r))| ≤
      (max C2 0 + 2 / (1 - a) ^ 2 * (max Clam 0 + 2)) * r ^ 2 := by
    rw [hid]
    have hdiff_bd : |(fsLambdaMinus a r - (-(1 - a) ^ 2 / (2 - a))) - fsJacobian a r 1 1| ≤
        (max Clam 0 + 2) * r := by
      calc |(fsLambdaMinus a r - (-(1 - a) ^ 2 / (2 - a))) - fsJacobian a r 1 1|
          ≤ |fsLambdaMinus a r - (-(1 - a) ^ 2 / (2 - a))| + |fsJacobian a r 1 1| := abs_sub _ _
        _ ≤ max Clam 0 * r + 2 * r := by
            refine add_le_add ?_ ?_
            · exact hlam_r.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hr.1.le)
            · rw [abs_of_pos hs.2.2.2.1]; exact hs.2.2.2.2.le
        _ = (max Clam 0 + 2) * r := by ring
    calc |(fsJacobian a r 1 0 - 2 / (2 - a) * r) +
            2 / (1 - a) ^ 2 * r *
              ((fsLambdaMinus a r - (-(1 - a) ^ 2 / (2 - a))) - fsJacobian a r 1 1)|
        ≤ |fsJacobian a r 1 0 - 2 / (2 - a) * r| +
            2 / (1 - a) ^ 2 * r *
              |(fsLambdaMinus a r - (-(1 - a) ^ 2 / (2 - a))) - fsJacobian a r 1 1| := by
          have := abs_add_le (fsJacobian a r 1 0 - 2 / (2 - a) * r)
            (2 / (1 - a) ^ 2 * r *
              ((fsLambdaMinus a r - (-(1 - a) ^ 2 / (2 - a))) - fsJacobian a r 1 1))
          simpa only [abs_mul, abs_of_pos (div_pos zero_lt_two (sq_pos_of_pos h1a)),
            abs_of_pos hr.1] using this
      _ ≤ max C2 0 * r ^ 2 + 2 / (1 - a) ^ 2 * r * ((max Clam 0 + 2) * r) := by
          have h0c : 0 ≤ 2 / (1 - a) ^ 2 * r :=
            mul_nonneg (div_pos zero_lt_two (sq_pos_of_pos h1a)).le hr.1.le
          have h2le : |fsJacobian a r 1 0 - 2 / (2 - a) * r| ≤ max C2 0 * r ^ 2 :=
            h2_r.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg r))
          exact add_le_add h2le (mul_le_mul_of_nonneg_left hdiff_bd h0c)
      _ = (max C2 0 + 2 / (1 - a) ^ 2 * (max Clam 0 + 2)) * r ^ 2 := by ring
  exact ((le_div_iff₀' (by positivity)).mpr (h1.trans h2)).trans_eq (by ring)

/-- Asymptotics of the unstable eigenvector component
`v_{+,1}(a, r) = -\frac{(2 - a)^2}{(1 - a)^2} r + O(r^2)` as `r \to 0^+` (`\eqref{eq-12}`). -/
theorem fsVecPlusFst_asymptotic {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    (fun r ↦ fsVecPlusFst a r - (-(2 - a) ^ 2 / (1 - a) ^ 2 * r)) =O[𝓝[>] 0] (fun r ↦ r ^ 2) := by
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  have h2a : 0 < 2 - a := by linarith
  have he := fsJacobian_entry_asymptotics ha0 ha1
  obtain ⟨C0, hC0⟩ := Asymptotics.isBigO_iff.mp he.1
  obtain ⟨C1, hC1⟩ := Asymptotics.isBigO_iff.mp he.2.1
  obtain ⟨Clp, hClp⟩ := Asymptotics.isBigO_iff.mp (fsLambdaPlus_asymptotic ha0 ha1)
  refine Asymptotics.isBigO_iff.mpr
    ⟨(max C1 0 + (2 - a) ^ 2 / (1 - a) ^ 2 * ((2 - a) + max Clp 0 + max C0 0)) /
        ((1 - a) ^ 2 / 4), ?_⟩
  filter_upwards [hC0, hC1, hClp, Ioo_mem_nhdsGT (lt_min (fsRateBound_pos ha1) zero_lt_one)]
    with r h0_r h1_r hlp_r hr
  have hr_fs := hr.2.le.trans (min_le_left _ _)
  have hs := fsJacobian_entry_signs ha0 ha1 hr.1 hr_fs
  have hl := fsLambda_properties ha0 ha1 hr.1 hr_fs
  have hden_ge : (1 - a) ^ 2 / 4 ≤ fsLambdaPlus a r - fsJacobian a r 0 0 := by
    linarith [hl.2.2.2.1, hs.1]
  have hden_pos : 0 < fsLambdaPlus a r - fsJacobian a r 0 0 :=
    lt_of_lt_of_le (div_pos (sq_pos_of_pos h1a) (by norm_num)) hden_ge
  have hmul : (fsLambdaPlus a r - fsJacobian a r 0 0) * fsVecPlusFst a r =
      fsJacobian a r 0 1 := by
    rw [fsVecPlusFst]; exact mul_div_cancel₀ _ hden_pos.ne'
  have hid : (fsLambdaPlus a r - fsJacobian a r 0 0) *
        (fsVecPlusFst a r - (-(2 - a) ^ 2 / (1 - a) ^ 2 * r)) =
      (fsJacobian a r 0 1 - (-(2 - a) * r)) +
        (2 - a) ^ 2 / (1 - a) ^ 2 * r *
          (fsLambdaPlus a r - (fsJacobian a r 0 0 - (-(1 - a) ^ 2 / (2 - a)))) := by
    calc (fsLambdaPlus a r - fsJacobian a r 0 0) *
            (fsVecPlusFst a r - (-(2 - a) ^ 2 / (1 - a) ^ 2 * r))
        = fsJacobian a r 0 1 +
            (2 - a) ^ 2 / (1 - a) ^ 2 * r * (fsLambdaPlus a r - fsJacobian a r 0 0) := by
          rw [mul_sub, hmul]; ring
      _ = (fsJacobian a r 0 1 - (-(2 - a) * r)) +
            (2 - a) ^ 2 / (1 - a) ^ 2 * r *
              (fsLambdaPlus a r - (fsJacobian a r 0 0 - (-(1 - a) ^ 2 / (2 - a)))) := by
          field_simp [h1a.ne', h2a.ne']; ring
  simp only [Real.norm_eq_abs, id_eq, abs_of_pos hr.1, abs_of_nonneg (sq_nonneg r)]
    at h0_r h1_r hlp_r ⊢
  have h1 : (1 - a) ^ 2 / 4 * |fsVecPlusFst a r - (-(2 - a) ^ 2 / (1 - a) ^ 2 * r)| ≤
      |(fsLambdaPlus a r - fsJacobian a r 0 0) *
        (fsVecPlusFst a r - (-(2 - a) ^ 2 / (1 - a) ^ 2 * r))| := by
    rw [abs_mul, abs_of_pos hden_pos]
    exact mul_le_mul_of_nonneg_right hden_ge (abs_nonneg _)
  have h2 : |(fsLambdaPlus a r - fsJacobian a r 0 0) *
        (fsVecPlusFst a r - (-(2 - a) ^ 2 / (1 - a) ^ 2 * r))| ≤
      (max C1 0 + (2 - a) ^ 2 / (1 - a) ^ 2 * ((2 - a) + max Clp 0 + max C0 0)) * r ^ 2 := by
    rw [hid]
    have hlp_bd : |fsLambdaPlus a r| ≤ ((2 - a) + max Clp 0) * r := by
      have htri : |fsLambdaPlus a r| ≤ |(2 - a) * r| + |fsLambdaPlus a r - (2 - a) * r| := by
        simpa using abs_add_le ((2 - a) * r) (fsLambdaPlus a r - (2 - a) * r)
      have hr_1 : r ≤ 1 := hr.2.le.trans (min_le_right _ _)
      have hr2 : r ^ 2 ≤ r := by nlinarith [hr.1, hr_1]
      calc |fsLambdaPlus a r|
          ≤ (2 - a) * r + max Clp 0 * r ^ 2 := by
            rw [abs_mul, abs_of_pos h2a, abs_of_pos hr.1] at htri
            exact htri.trans (add_le_add le_rfl
              (hlp_r.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg r))))
        _ ≤ ((2 - a) + max Clp 0) * r := by nlinarith [le_max_right Clp 0]
    have hdiff_bd : |fsLambdaPlus a r - (fsJacobian a r 0 0 - (-(1 - a) ^ 2 / (2 - a)))| ≤
        ((2 - a) + max Clp 0 + max C0 0) * r := by
      calc |fsLambdaPlus a r - (fsJacobian a r 0 0 - (-(1 - a) ^ 2 / (2 - a)))|
          ≤ |fsLambdaPlus a r| + |fsJacobian a r 0 0 - (-(1 - a) ^ 2 / (2 - a))| := abs_sub _ _
        _ ≤ ((2 - a) + max Clp 0) * r + max C0 0 * r := by
            exact add_le_add hlp_bd
              (h0_r.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hr.1.le))
        _ = ((2 - a) + max Clp 0 + max C0 0) * r := by ring
    calc |(fsJacobian a r 0 1 - (-(2 - a) * r)) +
            (2 - a) ^ 2 / (1 - a) ^ 2 * r *
              (fsLambdaPlus a r - (fsJacobian a r 0 0 - (-(1 - a) ^ 2 / (2 - a))))|
        ≤ |fsJacobian a r 0 1 - (-(2 - a) * r)| +
            (2 - a) ^ 2 / (1 - a) ^ 2 * r *
              |fsLambdaPlus a r - (fsJacobian a r 0 0 - (-(1 - a) ^ 2 / (2 - a)))| := by
          have := abs_add_le (fsJacobian a r 0 1 - (-(2 - a) * r))
            ((2 - a) ^ 2 / (1 - a) ^ 2 * r *
              (fsLambdaPlus a r - (fsJacobian a r 0 0 - (-(1 - a) ^ 2 / (2 - a)))))
          simpa only [abs_mul,
            abs_of_pos (div_pos (sq_pos_of_pos h2a) (sq_pos_of_pos h1a)),
            abs_of_pos hr.1] using this
      _ ≤ max C1 0 * r ^ 2 +
            (2 - a) ^ 2 / (1 - a) ^ 2 * r * (((2 - a) + max Clp 0 + max C0 0) * r) := by
          have h1le : |fsJacobian a r 0 1 - (-(2 - a) * r)| ≤ max C1 0 * r ^ 2 :=
            h1_r.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg r))
          have hcoef : 0 ≤ (2 - a) ^ 2 / (1 - a) ^ 2 * r :=
            mul_nonneg (div_pos (sq_pos_of_pos h2a) (sq_pos_of_pos h1a)).le hr.1.le
          exact add_le_add h1le (mul_le_mul_of_nonneg_left hdiff_bd hcoef)
      _ = (max C1 0 +
            (2 - a) ^ 2 / (1 - a) ^ 2 * ((2 - a) + max Clp 0 + max C0 0)) * r ^ 2 := by
          ring
  exact ((le_div_iff₀' (by positivity)).mpr (h1.trans h2)).trans_eq (by ring)

/-- Coordinate `r \to 0^+` asymptotics (including `FS_{\phi,0} = (1, \phi_{\min})`),
saddle determinant and instability, eigenvalues `\lambda_- < 0 < \lambda_+`, eigenvectors
`\mathbf{v}_\pm`, and their `O(r)`/`O(r^2)` expansions (`\eqref{eq-13}`, `\eqref{eq-11}`,
`\eqref{eq-12}`). -/
theorem prop4_foldedSaddle_asymptotics_and_linearization {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    fsPoint a 0 = (1, phiMin a) ∧
    (fun r ↦ fsUPlus a r - (1 - (2 - a) / (1 - a) * r)) =O[𝓝[>] 0] (fun r ↦ r ^ 2) ∧
    (fun r ↦ fsPhiPlus a r - (phiMin a + 2 / ((1 - a) * (2 - a)) * r)) =O[𝓝[>] 0]
      (fun r ↦ r ^ 2) ∧
    (∀ r ∈ Ioc 0 (fsRateBound a),
      (fsJacobian a r).det < 0 ∧
      ¬ ODE.IsLyapunovStable (desingVecField a r) (fsPoint a r) ∧
      fsLambdaMinus a r < 0 ∧ 0 < fsLambdaPlus a r ∧
      ODE.prodMatrixCLM (fsJacobian a r) (fsVecMinus a r) = fsLambdaMinus a r • fsVecMinus a r ∧
      ODE.prodMatrixCLM (fsJacobian a r) (fsVecPlus a r) = fsLambdaPlus a r • fsVecPlus a r) ∧
    (fun r ↦ fsLambdaMinus a r - (-(1 - a) ^ 2 / (2 - a))) =O[𝓝[>] 0] id ∧
    (fun r ↦ fsLambdaPlus a r - (2 - a) * r) =O[𝓝[>] 0] (fun r ↦ r ^ 2) ∧
    (fun r ↦ fsVecMinusSnd a r - (-2 / (1 - a) ^ 2 * r)) =O[𝓝[>] 0] (fun r ↦ r ^ 2) ∧
    (fun r ↦ fsVecPlusFst a r - (-(2 - a) ^ 2 / (1 - a) ^ 2 * r)) =O[𝓝[>] 0] (fun r ↦ r ^ 2) := by
  refine ⟨fsPoint_at_zero ha1.le, fsUPlus_asymptotic ha0 ha1, fsPhiPlus_asymptotic ha0 ha1,
    fun r hr ↦ ?_, fsLambdaMinus_asymptotic ha0 ha1, fsLambdaPlus_asymptotic ha0 ha1,
    fsVecMinusSnd_asymptotic ha0 ha1, fsVecPlusFst_asymptotic ha0 ha1⟩
  have hl := fsLambda_properties ha0 ha1 hr.1 hr.2
  exact ⟨(fsJacobian_det_neg ha0 ha1 hr.1 hr.2).2,
    fsJacobian_not_isLyapunovStable ha0 ha1 hr.1 hr.2, hl.2.2.1, hl.2.2.2.1,
    (fsVecMinus_eigenvector ha0 ha1 hr.1 hr.2).2.2.2.2.2,
    (fsVecPlus_eigenvector ha0 ha1 hr.1 hr.2).2⟩

end EigenAndAsymptotics

end Papers.arxiv_2610_12319
