module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chetan Singh, Harish Kumar, Deepak Bhoriya,
   Dinshaw S. Balsara, "Entropy stable numerical schemes for divergence diminishing Chew,
   Goldberger & Low equations for plasma flows", arXiv:2602.20757 (v2),
   https://arxiv.org/abs/2602.20757. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_20757.PrimConsEigen
public import Papers.arxiv_2602_20757.Symmetrization
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Barth Eigenvector Scaling for the GLM-CGL System

Formalization of the Barth diagonal-block metric (`barthYMat`), its symmetric square-root scaling
matrix (`barthScaling`), the entropy-scaled primitive and conservative right eigenvector matrices
(`scaledPrimRightEigX`, `scaledPrimRightEigY`, `scaledConsRightEigX`, `scaledConsRightEigY`),
Barth's factorization identity $\tilde{R}^d (\tilde{R}^d)^\top =
\partial\mathbf{U}/\partial\mathbf{V}$ and eigenvector properties (`cas-sc-main.tex:1576-1852`) for
Singh, Kumar, Bhoriya, and Balsara (`arXiv:2602.20757v2`), under standard Lean axioms. (The
Appendix C.2 printed matrix errata are formalized separately in `BarthScalingErrata.lean`.)
-/

public section

namespace Papers.arxiv_2602_20757

open scoped Matrix

private lemma fin10_val_3 : ((3 : Fin 10) : ℕ) = 3 := rfl
private lemma fin10_val_4 : ((4 : Fin 10) : ℕ) = 4 := rfl
private lemma fin10_val_5 : ((5 : Fin 10) : ℕ) = 5 := rfl
private lemma fin10_val_6 : ((6 : Fin 10) : ℕ) = 6 := rfl
private lemma fin10_val_7 : ((7 : Fin 10) : ℕ) = 7 := rfl
private lemma fin10_val_8 : ((8 : Fin 10) : ℕ) = 8 := rfl
private lemma fin10_val_9 : ((9 : Fin 10) : ℕ) = 9 := rfl

private lemma matrix_eq_of_mulVec {A B : Matrix (Fin 10) (Fin 10) ℝ}
    (h : ∀ v : Fin 10 → ℝ, A *ᵥ v = B *ᵥ v) : A = B := by
  ext i j
  have hij := congrArg (fun f ↦ f i) (h (Pi.single j 1))
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hij

section BarthMetricAndScaling

/-- Barth diagonal-block matrix $\mathcal{Y}^x = \mathcal{Y}^y$ in the eigenvector scaling. -/
noncomputable def barthYMat (U : Fin 10 → ℝ) : Matrix (Fin 10) (Fin 10) ℝ := Matrix.of fun i j ↦
  let rho_ := U 0; let pq := U 4; let pp := pPerp U
  match i.1, j.1 with
  | 0, 0 => 1 / (8 * rho_) | 1, 1 => 1 / (8 * rho_) | 2, 2 => pp / (4 * rho_)
  | 3, 3 => pp / (4 * rho_ ^ 2) | 4, 4 => rho_ / 4 | 4, 5 => pq / 4 | 5, 4 => pq / 4
  | 5, 5 => 5 * pq ^ 2 / (4 * rho_) | 6, 6 => pp / (4 * rho_ ^ 2)
  | 7, 7 => pp / (4 * rho_) | 8, 8 => 1 / (8 * rho_) | 9, 9 => 1 / (8 * rho_) | _, _ => 0

/-- Definitional characterization of `barthYMat`. -/
theorem barthYMat_def (U : Fin 10 → ℝ) :
    barthYMat U = Matrix.of fun i j ↦
      let rho_ := U 0; let pq := U 4; let pp := pPerp U
      match i.1, j.1 with
      | 0, 0 => 1 / (8 * rho_) | 1, 1 => 1 / (8 * rho_) | 2, 2 => pp / (4 * rho_)
      | 3, 3 => pp / (4 * rho_ ^ 2) | 4, 4 => rho_ / 4 | 4, 5 => pq / 4 | 5, 4 => pq / 4
      | 5, 5 => 5 * pq ^ 2 / (4 * rho_) | 6, 6 => pp / (4 * rho_ ^ 2)
      | 7, 7 => pp / (4 * rho_) | 8, 8 => 1 / (8 * rho_) | 9, 9 => 1 / (8 * rho_) | _, _ => 0 :=
  by rfl

/-- Entrywise characterization of `barthYMat`. -/
@[simp] theorem barthYMat_apply (U : Fin 10 → ℝ) (i j : Fin 10) :
    barthYMat U i j =
      let rho_ := U 0; let pq := U 4; let pp := pPerp U
      match i.1, j.1 with
      | 0, 0 => 1 / (8 * rho_) | 1, 1 => 1 / (8 * rho_) | 2, 2 => pp / (4 * rho_)
      | 3, 3 => pp / (4 * rho_ ^ 2) | 4, 4 => rho_ / 4 | 4, 5 => pq / 4 | 5, 4 => pq / 4
      | 5, 5 => 5 * pq ^ 2 / (4 * rho_) | 6, 6 => pp / (4 * rho_ ^ 2)
      | 7, 7 => pp / (4 * rho_) | 8, 8 => 1 / (8 * rho_) | 9, 9 => 1 / (8 * rho_) | _, _ => 0 :=
  by rfl

private lemma barthYMat_mulVec (U x : Fin 10 → ℝ) :
    barthYMat U *ᵥ x = fun i ↦
      match i.1 with
      | 0 => 1 / (8 * U 0) * x 0 | 1 => 1 / (8 * U 0) * x 1
      | 2 => pPerp U / (4 * U 0) * x 2 | 3 => pPerp U / (4 * U 0 ^ 2) * x 3
      | 4 => U 0 / 4 * x 4 + U 4 / 4 * x 5
      | 5 => U 4 / 4 * x 4 + 5 * U 4 ^ 2 / (4 * U 0) * x 5
      | 6 => pPerp U / (4 * U 0 ^ 2) * x 6 | 7 => pPerp U / (4 * U 0) * x 7
      | 8 => 1 / (8 * U 0) * x 8 | _ => 1 / (8 * U 0) * x 9 := by
  ext i; fin_cases i <;>
    simp only [Fin.isValue, Matrix.mulVec, dotProduct, sum_fin10, barthYMat_apply,
      Fin.val_zero, Fin.val_one, Fin.val_two, fin10_val_3, fin10_val_4, fin10_val_5,
      fin10_val_6, fin10_val_7, fin10_val_8, fin10_val_9] <;> norm_num

/-- Symmetry of `barthYMat`. -/
theorem barthYMat_isSymm (U : Fin 10 → ℝ) : (barthYMat U).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, barthYMat_apply]
  fin_cases i <;> fin_cases j <;> simp

/-- Invertibility of `barthYMat` on positive states `IsPositiveState U`. -/
theorem isUnit_barthYMat {U : Fin 10 → ℝ} (hpos : IsPositiveState U) :
    IsUnit (barthYMat U) := by
  obtain ⟨hρ, hp4, hpp⟩ := isPositiveState_iff.mp hpos
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro x y hxy
  have hsub : barthYMat U *ᵥ (x - y) = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
  rw [barthYMat_mulVec] at hsub
  set d := x - y
  have h4 : U 0 / 4 * d 4 + U 4 / 4 * d 5 = 0 := congrFun hsub 4
  have h5 : U 4 / 4 * d 4 + 5 * U 4 ^ 2 / (4 * U 0) * d 5 = 0 := congrFun hsub 5
  have hd4_mul : (U 4 ^ 2 / 4) * d 4 = 0 := by
    have hid :
        (5 * U 4 ^ 2 / (4 * U 0)) * (U 0 / 4 * d 4 + U 4 / 4 * d 5) -
          (U 4 / 4) * (U 4 / 4 * d 4 + 5 * U 4 ^ 2 / (4 * U 0) * d 5) =
          (U 4 ^ 2 / 4) * d 4 := by field_simp [hρ.ne']; ring
    rw [h4, h5] at hid; linarith
  have hd4 : d 4 = 0 := (mul_eq_zero.mp hd4_mul).resolve_left (by positivity)
  apply sub_eq_zero.mp; ext i
  have hi := congrFun hsub i
  fin_cases i <;> simp only [Fin.isValue, Pi.zero_apply] at hi ⊢ <;>
    try exact (mul_eq_zero.mp hi).resolve_left (by positivity)
  · exact hd4
  · rw [hd4, mul_zero, zero_add] at h4
    exact (mul_eq_zero.mp h4).resolve_left (by positivity)

/-- Symmetric square-root Barth scaling matrix $T^x = T^y$. -/
noncomputable def barthScaling (U : Fin 10 → ℝ) : Matrix (Fin 10) (Fin 10) ℝ :=
  Matrix.of fun i j ↦
    let rho_ := U 0; let pq := U 4; let pp := pPerp U
    let q := 5 * pq ^ 2 + 4 * pq * rho_ + rho_ ^ 2
    match i.1, j.1 with
    | 0, 0 => 1 / (2 * Real.sqrt (2 * rho_)) | 1, 1 => 1 / (2 * Real.sqrt (2 * rho_))
    | 2, 2 => Real.sqrt pp / (2 * Real.sqrt rho_) | 3, 3 => Real.sqrt pp / (2 * rho_)
    | 4, 4 => Real.sqrt rho_ * (2 * pq + rho_) / (2 * Real.sqrt q)
    | 4, 5 => pq * Real.sqrt rho_ / (2 * Real.sqrt q)
    | 5, 4 => pq * Real.sqrt rho_ / (2 * Real.sqrt q)
    | 5, 5 => pq * (5 * pq + 2 * rho_) / (2 * Real.sqrt (rho_ * q))
    | 6, 6 => Real.sqrt pp / (2 * rho_) | 7, 7 => Real.sqrt pp / (2 * Real.sqrt rho_)
    | 8, 8 => 1 / (2 * Real.sqrt (2 * rho_)) | 9, 9 => 1 / (2 * Real.sqrt (2 * rho_))
    | _, _ => 0

/-- Definitional characterization of `barthScaling`. -/
theorem barthScaling_def (U : Fin 10 → ℝ) :
    barthScaling U = Matrix.of fun i j ↦
      let rho_ := U 0; let pq := U 4; let pp := pPerp U
      let q := 5 * pq ^ 2 + 4 * pq * rho_ + rho_ ^ 2
      match i.1, j.1 with
      | 0, 0 => 1 / (2 * Real.sqrt (2 * rho_)) | 1, 1 => 1 / (2 * Real.sqrt (2 * rho_))
      | 2, 2 => Real.sqrt pp / (2 * Real.sqrt rho_) | 3, 3 => Real.sqrt pp / (2 * rho_)
      | 4, 4 => Real.sqrt rho_ * (2 * pq + rho_) / (2 * Real.sqrt q)
      | 4, 5 => pq * Real.sqrt rho_ / (2 * Real.sqrt q)
      | 5, 4 => pq * Real.sqrt rho_ / (2 * Real.sqrt q)
      | 5, 5 => pq * (5 * pq + 2 * rho_) / (2 * Real.sqrt (rho_ * q))
      | 6, 6 => Real.sqrt pp / (2 * rho_) | 7, 7 => Real.sqrt pp / (2 * Real.sqrt rho_)
      | 8, 8 => 1 / (2 * Real.sqrt (2 * rho_)) | 9, 9 => 1 / (2 * Real.sqrt (2 * rho_))
      | _, _ => 0 := by rfl

/-- Entrywise characterization of `barthScaling`. -/
@[simp] theorem barthScaling_apply (U : Fin 10 → ℝ) (i j : Fin 10) :
    barthScaling U i j =
      let rho_ := U 0; let pq := U 4; let pp := pPerp U
      let q := 5 * pq ^ 2 + 4 * pq * rho_ + rho_ ^ 2
      match i.1, j.1 with
      | 0, 0 => 1 / (2 * Real.sqrt (2 * rho_)) | 1, 1 => 1 / (2 * Real.sqrt (2 * rho_))
      | 2, 2 => Real.sqrt pp / (2 * Real.sqrt rho_) | 3, 3 => Real.sqrt pp / (2 * rho_)
      | 4, 4 => Real.sqrt rho_ * (2 * pq + rho_) / (2 * Real.sqrt q)
      | 4, 5 => pq * Real.sqrt rho_ / (2 * Real.sqrt q)
      | 5, 4 => pq * Real.sqrt rho_ / (2 * Real.sqrt q)
      | 5, 5 => pq * (5 * pq + 2 * rho_) / (2 * Real.sqrt (rho_ * q))
      | 6, 6 => Real.sqrt pp / (2 * rho_) | 7, 7 => Real.sqrt pp / (2 * Real.sqrt rho_)
      | 8, 8 => 1 / (2 * Real.sqrt (2 * rho_)) | 9, 9 => 1 / (2 * Real.sqrt (2 * rho_))
      | _, _ => 0 := by rfl

private lemma barthScaling_mulVec (U x : Fin 10 → ℝ) :
    barthScaling U *ᵥ x = fun i ↦
      let rho_ := U 0; let pq := U 4; let pp := pPerp U
      let q := 5 * pq ^ 2 + 4 * pq * rho_ + rho_ ^ 2
      match i.1 with
      | 0 => 1 / (2 * Real.sqrt (2 * rho_)) * x 0
      | 1 => 1 / (2 * Real.sqrt (2 * rho_)) * x 1
      | 2 => Real.sqrt pp / (2 * Real.sqrt rho_) * x 2
      | 3 => Real.sqrt pp / (2 * rho_) * x 3
      | 4 => Real.sqrt rho_ * (2 * pq + rho_) / (2 * Real.sqrt q) * x 4 +
          pq * Real.sqrt rho_ / (2 * Real.sqrt q) * x 5
      | 5 => pq * Real.sqrt rho_ / (2 * Real.sqrt q) * x 4 +
          pq * (5 * pq + 2 * rho_) / (2 * Real.sqrt (rho_ * q)) * x 5
      | 6 => Real.sqrt pp / (2 * rho_) * x 6 | 7 => Real.sqrt pp / (2 * Real.sqrt rho_) * x 7
      | 8 => 1 / (2 * Real.sqrt (2 * rho_)) * x 8
      | _ => 1 / (2 * Real.sqrt (2 * rho_)) * x 9 := by
  ext i; fin_cases i <;>
    simp only [Fin.isValue, Matrix.mulVec, dotProduct, sum_fin10, barthScaling_apply,
      Fin.val_zero, Fin.val_one, Fin.val_two, fin10_val_3, fin10_val_4, fin10_val_5,
      fin10_val_6, fin10_val_7, fin10_val_8, fin10_val_9] <;> norm_num

/-- Symmetry of `barthScaling`. -/
theorem barthScaling_isSymm (U : Fin 10 → ℝ) : (barthScaling U).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, barthScaling_apply]
  fin_cases i <;> fin_cases j <;> simp

/-- Square-root identity `barthScaling U * barthScaling U = barthYMat U` on `IsPositiveState U`. -/
theorem barthScaling_sq_eq_barthYMat {U : Fin 10 → ℝ} (hpos : IsPositiveState U) :
    barthScaling U * barthScaling U = barthYMat U := by
  obtain ⟨hρ, _, hpp⟩ := isPositiveState_iff.mp hpos
  have hq : 0 < 5 * U 4 ^ 2 + 4 * U 4 * U 0 + U 0 ^ 2 := by positivity
  have hsρ : Real.sqrt (U 0) ^ 2 = U 0 := Real.sq_sqrt hρ.le
  have hs2ρ : Real.sqrt (2 * U 0) ^ 2 = 2 * U 0 := Real.sq_sqrt (by linarith)
  have hspp : Real.sqrt (pPerp U) ^ 2 = pPerp U := Real.sq_sqrt hpp.le
  have hsrq : Real.sqrt (U 0 * (5 * U 4 ^ 2 + 4 * U 4 * U 0 + U 0 ^ 2)) =
      Real.sqrt (U 0) * Real.sqrt (5 * U 4 ^ 2 + 4 * U 4 * U 0 + U 0 ^ 2) :=
    Real.sqrt_mul hρ.le _
  have hneρ : Real.sqrt (U 0) ≠ 0 := Real.sqrt_ne_zero'.mpr hρ
  have hne2ρ : Real.sqrt (2 * U 0) ≠ 0 := Real.sqrt_ne_zero'.mpr (by linarith)
  have hneq : Real.sqrt (5 * U 4 ^ 2 + 4 * U 4 * U 0 + U 0 ^ 2) ≠ 0 := Real.sqrt_ne_zero'.mpr hq
  refine matrix_eq_of_mulVec fun x ↦ ?_
  rw [← Matrix.mulVec_mulVec, barthScaling_mulVec, barthScaling_mulVec, barthYMat_mulVec]
  ext i; fin_cases i <;>
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, fin10_val_3, fin10_val_4,
      fin10_val_5, fin10_val_6, fin10_val_7, fin10_val_8, fin10_val_9] <;>
    try (field_simp [hρ.ne', hne2ρ]; rw [hs2ρ]; ring)
  · field_simp [hρ.ne', hneρ]; rw [hspp, hsρ]; ring
  · field_simp [hρ.ne']; rw [hspp]; ring
  · rw [hsrq]; field_simp [hρ.ne', hq.ne', hneρ, hneq]
    rw [hsρ, Real.sq_sqrt (by positivity)]; ring
  · rw [hsrq]; field_simp [hρ.ne', hq.ne', hneρ, hneq]
    rw [show Real.sqrt (U 0) ^ 4 = (Real.sqrt (U 0) ^ 2) ^ 2 by ring, hsρ,
      Real.sq_sqrt (by positivity)]; ring
  · field_simp [hρ.ne']; rw [hspp]; ring
  · field_simp [hρ.ne', hneρ]; rw [hspp, hsρ]; ring

/-- Invertibility of `barthScaling U` on `IsPositiveState U`. -/
theorem isUnit_barthScaling {U : Fin 10 → ℝ} (hpos : IsPositiveState U) :
    IsUnit (barthScaling U) := by
  have hy : IsUnit (barthYMat U).det := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_barthYMat hpos)
  have hsq : (barthScaling U).det * (barthScaling U).det = (barthYMat U).det := by
    rw [← Matrix.det_mul, barthScaling_sq_eq_barthYMat hpos]
  exact (Matrix.isUnit_iff_isUnit_det _).mpr <|
    isUnit_iff_ne_zero.mpr fun h0 ↦ hy.ne_zero (by rw [← hsq, h0, mul_zero])

end BarthMetricAndScaling

section ScaledEigenvectors

/-- Scaled primitive right eigenvector matrix $\tilde{R}_{\mathbf{w}}^x$ in the $x$-direction,
including the $\mathrm{sgn}(B_x)$ factors required to match $R_{\mathbf{w}}^x T^x$. -/
noncomputable def scaledPrimRightEigX (U : Fin 10 → ℝ) : Matrix (Fin 10) (Fin 10) ℝ :=
  Matrix.of fun i j ↦
    let af := alphaFX U; let as_ := alphaSX U; let by_ := betaTransYX U
    let bz_ := betaTransZX U; let sg := sgnNonneg (U 6); let sr := Real.sqrt (U 0)
    let a2 := perpSoundSq U; let a := Real.sqrt a2; let cf := Real.sqrt (symFastSq U (U 6))
    let cs := Real.sqrt (symSlowSq U (U 6)); let q := 5 * U 4 ^ 2 + 4 * U 4 * U 0 + U 0 ^ 2
    let rq := 2 * Real.sqrt q; let c2 := 2 * Real.sqrt 2
    let sp := Real.sqrt (pPerp U / U 0); let rp := Real.sqrt (pPerp U) / U 0
    match j.1, i.1 with
    | 0, 0 => af * sr / c2 | 0, 1 => -(af * cf / sr) / c2 | 0, 4 => af * (U 4 / sr) / c2
    | 0, 2 => as_ * cs * by_ * sg / sr / c2 | 0, 3 => as_ * cs * bz_ * sg / sr / c2
    | 0, 5 => af * sr * a2 / c2 | 0, 7 => as_ * a * by_ / c2 | 0, 8 => as_ * a * bz_ / c2
    | 1, 0 => as_ * sr / c2 | 1, 1 => -(as_ * cs / sr) / c2 | 1, 4 => as_ * (U 4 / sr) / c2
    | 1, 2 => -(af * cf * by_ * sg / sr) / c2 | 1, 3 => -(af * cf * bz_ * sg / sr) / c2
    | 1, 5 => as_ * sr * a2 / c2 | 1, 7 => -(af * a * by_) / c2 | 1, 8 => -(af * a * bz_) / c2
    | 2, 6 => -(sp / 2) | 2, 9 => sp / 2 | 7, 6 => sp / 2 | 7, 9 => sp / 2
    | 3, 2 => -(rp * bz_) / 2 | 3, 3 => rp * by_ / 2
    | 3, 7 => -(sp * bz_ * sg) / 2 | 3, 8 => sp * by_ * sg / 2
    | 4, 0 => sr * (2 * U 4 + U 0) / rq | 4, 4 => U 4 * sr / rq | 5, 0 => U 4 * sr / rq
    | 5, 4 => U 4 * (5 * U 4 + 2 * U 0) / (2 * Real.sqrt (U 0 * q))
    | 6, 2 => rp * bz_ / 2 | 6, 3 => -(rp * by_) / 2
    | 6, 7 => -(sp * bz_ * sg) / 2 | 6, 8 => sp * by_ * sg / 2
    | 8, 0 => as_ * sr / c2 | 8, 1 => as_ * cs / sr / c2 | 8, 4 => as_ * (U 4 / sr) / c2
    | 8, 2 => af * cf * by_ * sg / sr / c2 | 8, 3 => af * cf * bz_ * sg / sr / c2
    | 8, 5 => as_ * sr * a2 / c2 | 8, 7 => -(af * a * by_) / c2 | 8, 8 => -(af * a * bz_) / c2
    | 9, 0 => af * sr / c2 | 9, 1 => af * cf / sr / c2 | 9, 4 => af * (U 4 / sr) / c2
    | 9, 2 => -(as_ * cs * by_ * sg / sr) / c2 | 9, 3 => -(as_ * cs * bz_ * sg / sr) / c2
    | 9, 5 => af * sr * a2 / c2 | 9, 7 => as_ * a * by_ / c2 | 9, 8 => as_ * a * bz_ / c2
    | _, _ => 0

/-- Definitional characterization of `scaledPrimRightEigX`. -/
theorem scaledPrimRightEigX_def (U : Fin 10 → ℝ) :
    scaledPrimRightEigX U = Matrix.of fun i j ↦
      let af := alphaFX U; let as_ := alphaSX U; let by_ := betaTransYX U
      let bz_ := betaTransZX U; let sg := sgnNonneg (U 6); let sr := Real.sqrt (U 0)
      let a2 := perpSoundSq U; let a := Real.sqrt a2; let cf := Real.sqrt (symFastSq U (U 6))
      let cs := Real.sqrt (symSlowSq U (U 6)); let q := 5 * U 4 ^ 2 + 4 * U 4 * U 0 + U 0 ^ 2
      let rq := 2 * Real.sqrt q; let c2 := 2 * Real.sqrt 2
      let sp := Real.sqrt (pPerp U / U 0); let rp := Real.sqrt (pPerp U) / U 0
      match j.1, i.1 with
      | 0, 0 => af * sr / c2 | 0, 1 => -(af * cf / sr) / c2 | 0, 4 => af * (U 4 / sr) / c2
      | 0, 2 => as_ * cs * by_ * sg / sr / c2 | 0, 3 => as_ * cs * bz_ * sg / sr / c2
      | 0, 5 => af * sr * a2 / c2 | 0, 7 => as_ * a * by_ / c2 | 0, 8 => as_ * a * bz_ / c2
      | 1, 0 => as_ * sr / c2 | 1, 1 => -(as_ * cs / sr) / c2 | 1, 4 => as_ * (U 4 / sr) / c2
      | 1, 2 => -(af * cf * by_ * sg / sr) / c2 | 1, 3 => -(af * cf * bz_ * sg / sr) / c2
      | 1, 5 => as_ * sr * a2 / c2 | 1, 7 => -(af * a * by_) / c2 | 1, 8 => -(af * a * bz_) / c2
      | 2, 6 => -(sp / 2) | 2, 9 => sp / 2 | 7, 6 => sp / 2 | 7, 9 => sp / 2
      | 3, 2 => -(rp * bz_) / 2 | 3, 3 => rp * by_ / 2
      | 3, 7 => -(sp * bz_ * sg) / 2 | 3, 8 => sp * by_ * sg / 2
      | 4, 0 => sr * (2 * U 4 + U 0) / rq | 4, 4 => U 4 * sr / rq | 5, 0 => U 4 * sr / rq
      | 5, 4 => U 4 * (5 * U 4 + 2 * U 0) / (2 * Real.sqrt (U 0 * q))
      | 6, 2 => rp * bz_ / 2 | 6, 3 => -(rp * by_) / 2
      | 6, 7 => -(sp * bz_ * sg) / 2 | 6, 8 => sp * by_ * sg / 2
      | 8, 0 => as_ * sr / c2 | 8, 1 => as_ * cs / sr / c2 | 8, 4 => as_ * (U 4 / sr) / c2
      | 8, 2 => af * cf * by_ * sg / sr / c2 | 8, 3 => af * cf * bz_ * sg / sr / c2
      | 8, 5 => as_ * sr * a2 / c2 | 8, 7 => -(af * a * by_) / c2 | 8, 8 => -(af * a * bz_) / c2
      | 9, 0 => af * sr / c2 | 9, 1 => af * cf / sr / c2 | 9, 4 => af * (U 4 / sr) / c2
      | 9, 2 => -(as_ * cs * by_ * sg / sr) / c2 | 9, 3 => -(as_ * cs * bz_ * sg / sr) / c2
      | 9, 5 => af * sr * a2 / c2 | 9, 7 => as_ * a * by_ / c2 | 9, 8 => as_ * a * bz_ / c2
      | _, _ => 0 := by rfl

/-- Entrywise characterization of `scaledPrimRightEigX`. -/
@[simp] theorem scaledPrimRightEigX_apply (U : Fin 10 → ℝ) (i j : Fin 10) :
    scaledPrimRightEigX U i j =
      let af := alphaFX U; let as_ := alphaSX U; let by_ := betaTransYX U
      let bz_ := betaTransZX U; let sg := sgnNonneg (U 6); let sr := Real.sqrt (U 0)
      let a2 := perpSoundSq U; let a := Real.sqrt a2; let cf := Real.sqrt (symFastSq U (U 6))
      let cs := Real.sqrt (symSlowSq U (U 6)); let q := 5 * U 4 ^ 2 + 4 * U 4 * U 0 + U 0 ^ 2
      let rq := 2 * Real.sqrt q; let c2 := 2 * Real.sqrt 2
      let sp := Real.sqrt (pPerp U / U 0); let rp := Real.sqrt (pPerp U) / U 0
      match j.1, i.1 with
      | 0, 0 => af * sr / c2 | 0, 1 => -(af * cf / sr) / c2 | 0, 4 => af * (U 4 / sr) / c2
      | 0, 2 => as_ * cs * by_ * sg / sr / c2 | 0, 3 => as_ * cs * bz_ * sg / sr / c2
      | 0, 5 => af * sr * a2 / c2 | 0, 7 => as_ * a * by_ / c2 | 0, 8 => as_ * a * bz_ / c2
      | 1, 0 => as_ * sr / c2 | 1, 1 => -(as_ * cs / sr) / c2 | 1, 4 => as_ * (U 4 / sr) / c2
      | 1, 2 => -(af * cf * by_ * sg / sr) / c2 | 1, 3 => -(af * cf * bz_ * sg / sr) / c2
      | 1, 5 => as_ * sr * a2 / c2 | 1, 7 => -(af * a * by_) / c2 | 1, 8 => -(af * a * bz_) / c2
      | 2, 6 => -(sp / 2) | 2, 9 => sp / 2 | 7, 6 => sp / 2 | 7, 9 => sp / 2
      | 3, 2 => -(rp * bz_) / 2 | 3, 3 => rp * by_ / 2
      | 3, 7 => -(sp * bz_ * sg) / 2 | 3, 8 => sp * by_ * sg / 2
      | 4, 0 => sr * (2 * U 4 + U 0) / rq | 4, 4 => U 4 * sr / rq | 5, 0 => U 4 * sr / rq
      | 5, 4 => U 4 * (5 * U 4 + 2 * U 0) / (2 * Real.sqrt (U 0 * q))
      | 6, 2 => rp * bz_ / 2 | 6, 3 => -(rp * by_) / 2
      | 6, 7 => -(sp * bz_ * sg) / 2 | 6, 8 => sp * by_ * sg / 2
      | 8, 0 => as_ * sr / c2 | 8, 1 => as_ * cs / sr / c2 | 8, 4 => as_ * (U 4 / sr) / c2
      | 8, 2 => af * cf * by_ * sg / sr / c2 | 8, 3 => af * cf * bz_ * sg / sr / c2
      | 8, 5 => as_ * sr * a2 / c2 | 8, 7 => -(af * a * by_) / c2 | 8, 8 => -(af * a * bz_) / c2
      | 9, 0 => af * sr / c2 | 9, 1 => af * cf / sr / c2 | 9, 4 => af * (U 4 / sr) / c2
      | 9, 2 => -(as_ * cs * by_ * sg / sr) / c2 | 9, 3 => -(as_ * cs * bz_ * sg / sr) / c2
      | 9, 5 => af * sr * a2 / c2 | 9, 7 => as_ * a * by_ / c2 | 9, 8 => as_ * a * bz_ / c2
      | _, _ => 0 := by rfl

/-- Scaled primitive right eigenvector matrix $\tilde{R}_{\mathbf{w}}^y$ in the $y$-direction,
restoring the `1/2` factor, `sgnNonneg (U 7)`, and slow-wave label on columns `1, 8`. -/
noncomputable def scaledPrimRightEigY (U : Fin 10 → ℝ) : Matrix (Fin 10) (Fin 10) ℝ :=
  Matrix.of fun i j ↦
    let af := alphaFY U; let as_ := alphaSY U; let bx_ := betaTransXY U
    let bz_ := betaTransZY U; let sg := sgnNonneg (U 7); let sr := Real.sqrt (U 0)
    let a2 := perpSoundSq U; let a := Real.sqrt a2; let cf := Real.sqrt (symFastSq U (U 7))
    let cs := Real.sqrt (symSlowSq U (U 7)); let q := 5 * U 4 ^ 2 + 4 * U 4 * U 0 + U 0 ^ 2
    let rq := 2 * Real.sqrt q; let c2 := 2 * Real.sqrt 2
    let sp := Real.sqrt (pPerp U / U 0); let rp := Real.sqrt (pPerp U) / U 0
    match j.1, i.1 with
    | 0, 0 => af * sr / c2 | 0, 2 => -(af * cf / sr) / c2 | 0, 4 => af * (U 4 / sr) / c2
    | 0, 1 => as_ * cs * bx_ * sg / sr / c2 | 0, 3 => as_ * cs * bz_ * sg / sr / c2
    | 0, 5 => af * sr * a2 / c2 | 0, 6 => as_ * a * bx_ / c2 | 0, 8 => as_ * a * bz_ / c2
    | 1, 0 => as_ * sr / c2 | 1, 2 => -(as_ * cs / sr) / c2 | 1, 4 => as_ * (U 4 / sr) / c2
    | 1, 1 => -(af * cf * bx_ * sg / sr) / c2 | 1, 3 => -(af * cf * bz_ * sg / sr) / c2
    | 1, 5 => as_ * sr * a2 / c2 | 1, 6 => -(af * a * bx_) / c2 | 1, 8 => -(af * a * bz_) / c2
    | 2, 7 => -(sp / 2) | 2, 9 => sp / 2 | 7, 7 => sp / 2 | 7, 9 => sp / 2
    | 3, 1 => -(rp * bz_) / 2 | 3, 3 => rp * bx_ / 2
    | 3, 6 => -(sp * bz_ * sg) / 2 | 3, 8 => sp * bx_ * sg / 2
    | 4, 0 => sr * (2 * U 4 + U 0) / rq | 4, 4 => U 4 * sr / rq | 5, 0 => U 4 * sr / rq
    | 5, 4 => U 4 * (5 * U 4 + 2 * U 0) / (2 * Real.sqrt (U 0 * q))
    | 6, 1 => rp * bz_ / 2 | 6, 3 => -(rp * bx_) / 2
    | 6, 6 => -(sp * bz_ * sg) / 2 | 6, 8 => sp * bx_ * sg / 2
    | 8, 0 => as_ * sr / c2 | 8, 2 => as_ * cs / sr / c2 | 8, 4 => as_ * (U 4 / sr) / c2
    | 8, 1 => af * cf * bx_ * sg / sr / c2 | 8, 3 => af * cf * bz_ * sg / sr / c2
    | 8, 5 => as_ * sr * a2 / c2 | 8, 6 => -(af * a * bx_) / c2 | 8, 8 => -(af * a * bz_) / c2
    | 9, 0 => af * sr / c2 | 9, 2 => af * cf / sr / c2 | 9, 4 => af * (U 4 / sr) / c2
    | 9, 1 => -(as_ * cs * bx_ * sg / sr) / c2 | 9, 3 => -(as_ * cs * bz_ * sg / sr) / c2
    | 9, 5 => af * sr * a2 / c2 | 9, 6 => as_ * a * bx_ / c2 | 9, 8 => as_ * a * bz_ / c2
    | _, _ => 0

/-- Definitional characterization of `scaledPrimRightEigY`. -/
theorem scaledPrimRightEigY_def (U : Fin 10 → ℝ) :
    scaledPrimRightEigY U = Matrix.of fun i j ↦
      let af := alphaFY U; let as_ := alphaSY U; let bx_ := betaTransXY U
      let bz_ := betaTransZY U; let sg := sgnNonneg (U 7); let sr := Real.sqrt (U 0)
      let a2 := perpSoundSq U; let a := Real.sqrt a2; let cf := Real.sqrt (symFastSq U (U 7))
      let cs := Real.sqrt (symSlowSq U (U 7)); let q := 5 * U 4 ^ 2 + 4 * U 4 * U 0 + U 0 ^ 2
      let rq := 2 * Real.sqrt q; let c2 := 2 * Real.sqrt 2
      let sp := Real.sqrt (pPerp U / U 0); let rp := Real.sqrt (pPerp U) / U 0
      match j.1, i.1 with
      | 0, 0 => af * sr / c2 | 0, 2 => -(af * cf / sr) / c2 | 0, 4 => af * (U 4 / sr) / c2
      | 0, 1 => as_ * cs * bx_ * sg / sr / c2 | 0, 3 => as_ * cs * bz_ * sg / sr / c2
      | 0, 5 => af * sr * a2 / c2 | 0, 6 => as_ * a * bx_ / c2 | 0, 8 => as_ * a * bz_ / c2
      | 1, 0 => as_ * sr / c2 | 1, 2 => -(as_ * cs / sr) / c2 | 1, 4 => as_ * (U 4 / sr) / c2
      | 1, 1 => -(af * cf * bx_ * sg / sr) / c2 | 1, 3 => -(af * cf * bz_ * sg / sr) / c2
      | 1, 5 => as_ * sr * a2 / c2 | 1, 6 => -(af * a * bx_) / c2 | 1, 8 => -(af * a * bz_) / c2
      | 2, 7 => -(sp / 2) | 2, 9 => sp / 2 | 7, 7 => sp / 2 | 7, 9 => sp / 2
      | 3, 1 => -(rp * bz_) / 2 | 3, 3 => rp * bx_ / 2
      | 3, 6 => -(sp * bz_ * sg) / 2 | 3, 8 => sp * bx_ * sg / 2
      | 4, 0 => sr * (2 * U 4 + U 0) / rq | 4, 4 => U 4 * sr / rq | 5, 0 => U 4 * sr / rq
      | 5, 4 => U 4 * (5 * U 4 + 2 * U 0) / (2 * Real.sqrt (U 0 * q))
      | 6, 1 => rp * bz_ / 2 | 6, 3 => -(rp * bx_) / 2
      | 6, 6 => -(sp * bz_ * sg) / 2 | 6, 8 => sp * bx_ * sg / 2
      | 8, 0 => as_ * sr / c2 | 8, 2 => as_ * cs / sr / c2 | 8, 4 => as_ * (U 4 / sr) / c2
      | 8, 1 => af * cf * bx_ * sg / sr / c2 | 8, 3 => af * cf * bz_ * sg / sr / c2
      | 8, 5 => as_ * sr * a2 / c2 | 8, 6 => -(af * a * bx_) / c2 | 8, 8 => -(af * a * bz_) / c2
      | 9, 0 => af * sr / c2 | 9, 2 => af * cf / sr / c2 | 9, 4 => af * (U 4 / sr) / c2
      | 9, 1 => -(as_ * cs * bx_ * sg / sr) / c2 | 9, 3 => -(as_ * cs * bz_ * sg / sr) / c2
      | 9, 5 => af * sr * a2 / c2 | 9, 6 => as_ * a * bx_ / c2 | 9, 8 => as_ * a * bz_ / c2
      | _, _ => 0 := by rfl

/-- Entrywise characterization of `scaledPrimRightEigY`. -/
@[simp] theorem scaledPrimRightEigY_apply (U : Fin 10 → ℝ) (i j : Fin 10) :
    scaledPrimRightEigY U i j =
      let af := alphaFY U; let as_ := alphaSY U; let bx_ := betaTransXY U
      let bz_ := betaTransZY U; let sg := sgnNonneg (U 7); let sr := Real.sqrt (U 0)
      let a2 := perpSoundSq U; let a := Real.sqrt a2; let cf := Real.sqrt (symFastSq U (U 7))
      let cs := Real.sqrt (symSlowSq U (U 7)); let q := 5 * U 4 ^ 2 + 4 * U 4 * U 0 + U 0 ^ 2
      let rq := 2 * Real.sqrt q; let c2 := 2 * Real.sqrt 2
      let sp := Real.sqrt (pPerp U / U 0); let rp := Real.sqrt (pPerp U) / U 0
      match j.1, i.1 with
      | 0, 0 => af * sr / c2 | 0, 2 => -(af * cf / sr) / c2 | 0, 4 => af * (U 4 / sr) / c2
      | 0, 1 => as_ * cs * bx_ * sg / sr / c2 | 0, 3 => as_ * cs * bz_ * sg / sr / c2
      | 0, 5 => af * sr * a2 / c2 | 0, 6 => as_ * a * bx_ / c2 | 0, 8 => as_ * a * bz_ / c2
      | 1, 0 => as_ * sr / c2 | 1, 2 => -(as_ * cs / sr) / c2 | 1, 4 => as_ * (U 4 / sr) / c2
      | 1, 1 => -(af * cf * bx_ * sg / sr) / c2 | 1, 3 => -(af * cf * bz_ * sg / sr) / c2
      | 1, 5 => as_ * sr * a2 / c2 | 1, 6 => -(af * a * bx_) / c2 | 1, 8 => -(af * a * bz_) / c2
      | 2, 7 => -(sp / 2) | 2, 9 => sp / 2 | 7, 7 => sp / 2 | 7, 9 => sp / 2
      | 3, 1 => -(rp * bz_) / 2 | 3, 3 => rp * bx_ / 2
      | 3, 6 => -(sp * bz_ * sg) / 2 | 3, 8 => sp * bx_ * sg / 2
      | 4, 0 => sr * (2 * U 4 + U 0) / rq | 4, 4 => U 4 * sr / rq | 5, 0 => U 4 * sr / rq
      | 5, 4 => U 4 * (5 * U 4 + 2 * U 0) / (2 * Real.sqrt (U 0 * q))
      | 6, 1 => rp * bz_ / 2 | 6, 3 => -(rp * bx_) / 2
      | 6, 6 => -(sp * bz_ * sg) / 2 | 6, 8 => sp * bx_ * sg / 2
      | 8, 0 => as_ * sr / c2 | 8, 2 => as_ * cs / sr / c2 | 8, 4 => as_ * (U 4 / sr) / c2
      | 8, 1 => af * cf * bx_ * sg / sr / c2 | 8, 3 => af * cf * bz_ * sg / sr / c2
      | 8, 5 => as_ * sr * a2 / c2 | 8, 6 => -(af * a * bx_) / c2 | 8, 8 => -(af * a * bz_) / c2
      | 9, 0 => af * sr / c2 | 9, 2 => af * cf / sr / c2 | 9, 4 => af * (U 4 / sr) / c2
      | 9, 1 => -(as_ * cs * bx_ * sg / sr) / c2 | 9, 3 => -(as_ * cs * bz_ * sg / sr) / c2
      | 9, 5 => af * sr * a2 / c2 | 9, 6 => as_ * a * bx_ / c2 | 9, 8 => as_ * a * bz_ / c2
      | _, _ => 0 := by rfl

/-- Entropy-scaled conservative right eigenvector matrix $\tilde{R}^x$ in the $x$-direction. -/
noncomputable def scaledConsRightEigX (U : Fin 10 → ℝ) : Matrix (Fin 10) (Fin 10) ℝ :=
  dUdW U * scaledPrimRightEigX U

/-- Definitional characterization of `scaledConsRightEigX`. -/
theorem scaledConsRightEigX_def (U : Fin 10 → ℝ) :
    scaledConsRightEigX U = dUdW U * scaledPrimRightEigX U := by rfl

/-- Entrywise characterization of `scaledConsRightEigX`. -/
@[simp] theorem scaledConsRightEigX_apply (U : Fin 10 → ℝ) (i j : Fin 10) :
    scaledConsRightEigX U i j = (dUdW U * scaledPrimRightEigX U) i j := by rfl

/-- Entropy-scaled conservative right eigenvector matrix $\tilde{R}^y$ in the $y$-direction. -/
noncomputable def scaledConsRightEigY (U : Fin 10 → ℝ) : Matrix (Fin 10) (Fin 10) ℝ :=
  dUdW U * scaledPrimRightEigY U

/-- Definitional characterization of `scaledConsRightEigY`. -/
theorem scaledConsRightEigY_def (U : Fin 10 → ℝ) :
    scaledConsRightEigY U = dUdW U * scaledPrimRightEigY U := by rfl

/-- Entrywise characterization of `scaledConsRightEigY`. -/
@[simp] theorem scaledConsRightEigY_apply (U : Fin 10 → ℝ) (i j : Fin 10) :
    scaledConsRightEigY U i j = (dUdW U * scaledPrimRightEigY U) i j := by rfl

private noncomputable def primRightEigX_mulVec_rhs (U x : Fin 10 → ℝ) (i : Fin 10) : ℝ :=
  let af := alphaFX U; let as_ := alphaSX U; let by_ := betaTransYX U
  let bz_ := betaTransZX U; let sg := sgnNonneg (U 6); let sr := Real.sqrt (U 0)
  let a2 := perpSoundSq U; let a := Real.sqrt a2
  let cf := Real.sqrt (symFastSq U (U 6)); let cs := Real.sqrt (symSlowSq U (U 6))
  match i.1 with
  | 0 => U 0 * (af * (x 0 + x 9) + as_ * (x 1 + x 8)) + x 4
  | 1 => -(af * cf * (x 0 - x 9) + as_ * cs * (x 1 - x 8))
  | 2 => by_ * (as_ * cs * sg * (x 0 - x 9) - af * cf * sg * (x 1 - x 8)) + bz_ * (x 6 - x 3)
  | 3 => bz_ * (as_ * cs * sg * (x 0 - x 9) - af * cf * sg * (x 1 - x 8)) - by_ * (x 6 - x 3)
  | 4 => U 4 * (af * (x 0 + x 9) + as_ * (x 1 + x 8)) + x 5
  | 5 => U 0 * a2 * (af * (x 0 + x 9) + as_ * (x 1 + x 8))
  | 6 => -x 2 + x 7
  | 7 => by_ * (a * sr * (as_ * (x 0 + x 9) - af * (x 1 + x 8))) + bz_ * (-(sg * sr * (x 3 + x 6)))
  | 8 => bz_ * (a * sr * (as_ * (x 0 + x 9) - af * (x 1 + x 8))) - by_ * (-(sg * sr * (x 3 + x 6)))
  | _ => x 2 + x 7

private lemma primRightEigX_mulVec_part1 (U x : Fin 10 → ℝ) {i : Fin 10} (hi : i.1 < 5) :
    (primRightEigX U *ᵥ x) i = primRightEigX_mulVec_rhs U x i := by
  fin_cases i <;> first | exact absurd hi (by decide) |
    (simp only [Fin.isValue, Matrix.mulVec, dotProduct, sum_fin10, primRightEigX_apply,
      primRightEigX_mulVec_rhs, Fin.val_zero, Fin.val_one, Fin.val_two, fin10_val_3, fin10_val_4,
      fin10_val_5, fin10_val_6, fin10_val_7, fin10_val_8, fin10_val_9]; ring)

private lemma primRightEigX_mulVec_part2 (U x : Fin 10 → ℝ) {i : Fin 10} (hi : 5 ≤ i.1) :
    (primRightEigX U *ᵥ x) i = primRightEigX_mulVec_rhs U x i := by
  fin_cases i <;> first | exact absurd hi (by decide) |
    (simp only [Fin.isValue, Matrix.mulVec, dotProduct, sum_fin10, primRightEigX_apply,
      primRightEigX_mulVec_rhs, Fin.val_zero, Fin.val_one, Fin.val_two, fin10_val_3, fin10_val_4,
      fin10_val_5, fin10_val_6, fin10_val_7, fin10_val_8, fin10_val_9]; ring)

private lemma primRightEigX_mulVec (U x : Fin 10 → ℝ) :
    primRightEigX U *ᵥ x = primRightEigX_mulVec_rhs U x := by
  ext i; by_cases h : i.1 < 5
  · exact primRightEigX_mulVec_part1 U x h
  · exact primRightEigX_mulVec_part2 U x (by omega)

private noncomputable def scaledPrimRightEigX_mulVec_rhs (U x : Fin 10 → ℝ) (i : Fin 10) : ℝ :=
  let af := alphaFX U; let as_ := alphaSX U; let by_ := betaTransYX U
  let bz_ := betaTransZX U; let sg := sgnNonneg (U 6); let sr := Real.sqrt (U 0)
  let a2 := perpSoundSq U; let a := Real.sqrt a2; let cf := Real.sqrt (symFastSq U (U 6))
  let cs := Real.sqrt (symSlowSq U (U 6)); let q := 5 * U 4 ^ 2 + 4 * U 4 * U 0 + U 0 ^ 2
  let rq := 2 * Real.sqrt q; let c2 := 2 * Real.sqrt 2
  let sp := Real.sqrt (pPerp U / U 0); let rp := Real.sqrt (pPerp U) / U 0
  match i.1 with
  | 0 => af * sr / c2 * (x 0 + x 9) + as_ * sr / c2 * (x 1 + x 8) +
      sr * (2 * U 4 + U 0) / rq * x 4 + U 4 * sr / rq * x 5
  | 1 => -(af * cf / sr) / c2 * (x 0 - x 9) - as_ * cs / sr / c2 * (x 1 - x 8)
  | 2 => as_ * cs * by_ * sg / sr / c2 * (x 0 - x 9) -
      af * cf * by_ * sg / sr / c2 * (x 1 - x 8) + rp * bz_ / 2 * (x 6 - x 3)
  | 3 => as_ * cs * bz_ * sg / sr / c2 * (x 0 - x 9) -
      af * cf * bz_ * sg / sr / c2 * (x 1 - x 8) - rp * by_ / 2 * (x 6 - x 3)
  | 4 => af * (U 4 / sr) / c2 * (x 0 + x 9) + as_ * (U 4 / sr) / c2 * (x 1 + x 8) +
      U 4 * sr / rq * x 4 + U 4 * (5 * U 4 + 2 * U 0) / (2 * Real.sqrt (U 0 * q)) * x 5
  | 5 => af * sr * a2 / c2 * (x 0 + x 9) + as_ * sr * a2 / c2 * (x 1 + x 8)
  | 6 => sp / 2 * (-x 2 + x 7)
  | 7 => as_ * a * by_ / c2 * (x 0 + x 9) - af * a * by_ / c2 * (x 1 + x 8) -
      sp * bz_ * sg / 2 * (x 3 + x 6)
  | 8 => as_ * a * bz_ / c2 * (x 0 + x 9) - af * a * bz_ / c2 * (x 1 + x 8) +
      sp * by_ * sg / 2 * (x 3 + x 6)
  | _ => sp / 2 * (x 2 + x 7)

private lemma scaledPrimRightEigX_mulVec_part1 (U x : Fin 10 → ℝ) {i : Fin 10} (hi : i.1 < 3) :
    (scaledPrimRightEigX U *ᵥ x) i = scaledPrimRightEigX_mulVec_rhs U x i := by
  fin_cases i <;> first | exact absurd hi (by decide) |
    (simp only [Fin.isValue, Matrix.mulVec, dotProduct, sum_fin10, scaledPrimRightEigX_apply,
      scaledPrimRightEigX_mulVec_rhs, Fin.val_zero, Fin.val_one, Fin.val_two, fin10_val_3,
      fin10_val_4, fin10_val_5, fin10_val_6, fin10_val_7, fin10_val_8, fin10_val_9]; ring)

private lemma scaledPrimRightEigX_mulVec_part2 (U x : Fin 10 → ℝ) {i : Fin 10}
    (hi1 : 3 ≤ i.1) (hi2 : i.1 < 6) :
    (scaledPrimRightEigX U *ᵥ x) i = scaledPrimRightEigX_mulVec_rhs U x i := by
  fin_cases i <;> first | exact absurd hi1 (by decide) | exact absurd hi2 (by decide) |
    (simp only [Fin.isValue, Matrix.mulVec, dotProduct, sum_fin10, scaledPrimRightEigX_apply,
      scaledPrimRightEigX_mulVec_rhs, Fin.val_zero, Fin.val_one, Fin.val_two, fin10_val_3,
      fin10_val_4, fin10_val_5, fin10_val_6, fin10_val_7, fin10_val_8, fin10_val_9]; ring)

private lemma scaledPrimRightEigX_mulVec_part3 (U x : Fin 10 → ℝ) {i : Fin 10} (hi : 6 ≤ i.1) :
    (scaledPrimRightEigX U *ᵥ x) i = scaledPrimRightEigX_mulVec_rhs U x i := by
  fin_cases i <;> first | exact absurd hi (by decide) |
    (simp only [Fin.isValue, Matrix.mulVec, dotProduct, sum_fin10, scaledPrimRightEigX_apply,
      scaledPrimRightEigX_mulVec_rhs, Fin.val_zero, Fin.val_one, Fin.val_two, fin10_val_3,
      fin10_val_4, fin10_val_5, fin10_val_6, fin10_val_7, fin10_val_8, fin10_val_9]; ring)

private lemma scaledPrimRightEigX_mulVec (U x : Fin 10 → ℝ) :
    scaledPrimRightEigX U *ᵥ x = scaledPrimRightEigX_mulVec_rhs U x := by
  ext i; by_cases h1 : i.1 < 3
  · exact scaledPrimRightEigX_mulVec_part1 U x h1
  · by_cases h2 : i.1 < 6
    · exact scaledPrimRightEigX_mulVec_part2 U x (by omega) h2
    · exact scaledPrimRightEigX_mulVec_part3 U x (by omega)

/-- Factorization $\tilde{R}_{\mathbf{w}}^x = R_{\mathbf{w}}^x T^x$ on `IsPositiveState U`. -/
theorem scaledPrimRightEigX_eq_mul {U : Fin 10 → ℝ} (hpos : IsPositiveState U) :
    scaledPrimRightEigX U = primRightEigX U * barthScaling U := by
  obtain ⟨hρ, _, hpp⟩ := isPositiveState_iff.mp hpos
  have hsρ : Real.sqrt (U 0) ^ 2 = U 0 := Real.sq_sqrt hρ.le
  have hs2 : Real.sqrt (2 * U 0) = Real.sqrt 2 * Real.sqrt (U 0) :=
    Real.sqrt_mul (by norm_num) _
  have hdiv : Real.sqrt (pPerp U / U 0) = Real.sqrt (pPerp U) / Real.sqrt (U 0) :=
    Real.sqrt_div hpp.le _
  have hneρ : Real.sqrt (U 0) ≠ 0 := Real.sqrt_ne_zero'.mpr hρ
  have hne2 : Real.sqrt 2 ≠ 0 := by positivity
  have hu0_sr : U 0 / (Real.sqrt 2 * Real.sqrt (U 0)) = Real.sqrt (U 0) / Real.sqrt 2 := by
    field_simp [hneρ, hne2]; rw [hsρ]
  have hsr_sr : Real.sqrt (U 0) / (Real.sqrt 2 * Real.sqrt (U 0)) = 1 / Real.sqrt 2 := by
    field_simp [hneρ, hne2]
  have hpp_sr : Real.sqrt (U 0) * Real.sqrt (pPerp U) / U 0 =
      Real.sqrt (pPerp U) / Real.sqrt (U 0) := by
    field_simp [hρ.ne', hneρ]; rw [hsρ]
  refine matrix_eq_of_mulVec fun x ↦ ?_
  rw [← Matrix.mulVec_mulVec, barthScaling_mulVec, primRightEigX_mulVec, scaledPrimRightEigX_mulVec]
  ext i
  fin_cases i <;>
    simp only [Fin.isValue, scaledPrimRightEigX_mulVec_rhs, primRightEigX_mulVec_rhs,
      Fin.val_zero, Fin.val_one, Fin.val_two, fin10_val_3, fin10_val_4, fin10_val_5, fin10_val_6,
      fin10_val_7, fin10_val_8, fin10_val_9]
  · rw [hs2]; linear_combination -alphaFX U * (x 0 + x 9) / 2 * hu0_sr -
      alphaSX U * (x 1 + x 8) / 2 * hu0_sr
  · rw [hs2]; ring
  · rw [hs2]; ring
  · rw [hs2]; ring
  · rw [hs2]; ring
  · rw [hs2]; linear_combination -perpSoundSq U * alphaFX U * (x 0 + x 9) / 2 * hu0_sr -
      perpSoundSq U * alphaSX U * (x 1 + x 8) / 2 * hu0_sr
  · rw [hdiv]; ring
  · rw [hs2, hdiv]
    linear_combination -Real.sqrt (perpSoundSq U) * betaTransYX U * alphaSX U *
        (x 0 + x 9) / 2 * hsr_sr +
      Real.sqrt (perpSoundSq U) * betaTransYX U * alphaFX U * (x 1 + x 8) / 2 * hsr_sr +
      sgnNonneg (U 6) * betaTransZX U * (x 3 + x 6) / 2 * hpp_sr
  · rw [hs2, hdiv]
    linear_combination -Real.sqrt (perpSoundSq U) * betaTransZX U * alphaSX U *
        (x 0 + x 9) / 2 * hsr_sr +
      Real.sqrt (perpSoundSq U) * betaTransZX U * alphaFX U * (x 1 + x 8) / 2 * hsr_sr -
      sgnNonneg (U 6) * betaTransYX U * (x 3 + x 6) / 2 * hpp_sr
  · rw [hdiv]; ring

private def swapIdx (i : Fin 10) : Fin 10 :=
  match i.1 with | 1 => 2 | 2 => 1 | 6 => 7 | 7 => 6 | _ => i

private lemma swapIdx_invol (i : Fin 10) : swapIdx (swapIdx i) = i := by
  fin_cases i <;> rfl

private def swapXY (v : Fin 10 → ℝ) : Fin 10 → ℝ := fun i ↦ v (swapIdx i)

private lemma pPerp_swapXY (U : Fin 10 → ℝ) : pPerp (swapXY U) = pPerp U := by
  rw [pPerp_def, pPerp_def, velSq_apply, velSq_apply, magSq_apply, magSq_apply]
  simp only [swapXY, swapIdx]; norm_num; ring

private lemma isPositiveState_swapXY {U : Fin 10 → ℝ} (hpos : IsPositiveState U) :
    IsPositiveState (swapXY U) := by
  rw [isPositiveState_iff] at hpos ⊢; rw [pPerp_swapXY]; exact hpos

private lemma perpSoundSq_swapXY (U : Fin 10 → ℝ) : perpSoundSq (swapXY U) = perpSoundSq U := by
  simp only [perpSoundSq_apply, pPerp_swapXY]; rfl

private lemma symFastSq_swapXY (U : Fin 10 → ℝ) :
    symFastSq (swapXY U) ((swapXY U) 6) = symFastSq U (U 7) := by
  have h1 : totalAlfvenSq (swapXY U) = totalAlfvenSq U := by
    simp only [totalAlfvenSq_apply, magSq_apply, swapXY, swapIdx]; norm_num; ring
  have h2 : dirAlfvenSq (swapXY U) ((swapXY U) 6) = dirAlfvenSq U (U 7) := by
    simp only [dirAlfvenSq_apply, swapXY, swapIdx, fin10_val_6]
  simp only [symFastSq_apply, h1, perpSoundSq_swapXY, h2]

private lemma symSlowSq_swapXY (U : Fin 10 → ℝ) :
    symSlowSq (swapXY U) ((swapXY U) 6) = symSlowSq U (U 7) := by
  have h1 : totalAlfvenSq (swapXY U) = totalAlfvenSq U := by
    simp only [totalAlfvenSq_apply, magSq_apply, swapXY, swapIdx]; norm_num; ring
  have h2 : dirAlfvenSq (swapXY U) ((swapXY U) 6) = dirAlfvenSq U (U 7) := by
    simp only [dirAlfvenSq_apply, swapXY, swapIdx, fin10_val_6]
  simp only [symSlowSq_apply, h1, perpSoundSq_swapXY, h2]

private def swapMat : Matrix (Fin 10) (Fin 10) ℝ :=
  Matrix.of fun i j ↦ if swapIdx i = j then 1 else 0

private lemma swapMat_mul (A : Matrix (Fin 10) (Fin 10) ℝ) (i j : Fin 10) :
    (swapMat * A) i j = A (swapIdx i) j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (swapIdx i)]
  · simp [swapMat]
  · intro k _ hk; simp [swapMat, hk.symm]
  · intro hk; exact absurd (Finset.mem_univ _) hk

private lemma mul_swapMat_transpose (A : Matrix (Fin 10) (Fin 10) ℝ) (i j : Fin 10) :
    (A * swapMatᵀ) i j = A i (swapIdx j) := by
  have hsym : swapMat.IsSymm := by
    ext a b; simp only [Matrix.transpose_apply, swapMat, Matrix.of_apply]
    fin_cases a <;> fin_cases b <;> simp [swapIdx]
  rw [hsym.eq, Matrix.mul_apply, Finset.sum_eq_single (swapIdx j)]
  · simp [swapMat, swapIdx_invol]
  · intro k _ hk; simp [swapMat, show swapIdx k ≠ j from fun h ↦ hk (by rw [← h, swapIdx_invol])]
  · intro hk; exact absurd (Finset.mem_univ _) hk

private lemma primRightEigY_eq_swapMat (U : Fin 10 → ℝ) :
    primRightEigY U = swapMat * primRightEigX (swapXY U) := by
  have haf : alphaFX (swapXY U) = alphaFY U := by
    simp only [alphaFX_apply, alphaFY_apply, alphaF_apply, perpSoundSq_swapXY,
      symFastSq_swapXY, symSlowSq_swapXY]
  have has_ : alphaSX (swapXY U) = alphaSY U := by
    simp only [alphaSX_apply, alphaSY_apply, alphaS_apply, perpSoundSq_swapXY,
      symFastSq_swapXY, symSlowSq_swapXY]
  have hb1 : betaTransYX (swapXY U) = betaTransXY U := by
    simp only [betaTransYX_apply, betaTransXY_apply, swapXY, swapIdx]; rfl
  have hb2 : betaTransZX (swapXY U) = betaTransZY U := by
    simp only [betaTransZX_apply, betaTransZY_apply, swapXY, swapIdx]; rfl
  ext i j
  rw [swapMat_mul, primRightEigY_apply, primRightEigX_apply]
  simp only [haf, has_, hb1, hb2, show sgnNonneg ((swapXY U) 6) = sgnNonneg (U 7) from rfl,
    show (swapXY U) 0 = U 0 from rfl, show (swapXY U) 4 = U 4 from rfl,
    perpSoundSq_swapXY, symFastSq_swapXY, symSlowSq_swapXY]
  fin_cases j <;> fin_cases i <;> rfl

/-- Factorization $\tilde{R}_{\mathbf{w}}^y = R_{\mathbf{w}}^y T^y$ on `IsPositiveState U`. -/
theorem scaledPrimRightEigY_eq_mul {U : Fin 10 → ℝ} (hpos : IsPositiveState U) :
    scaledPrimRightEigY U = primRightEigY U * barthScaling U := by
  have haf : alphaFX (swapXY U) = alphaFY U := by
    simp only [alphaFX_apply, alphaFY_apply, alphaF_apply, perpSoundSq_swapXY,
      symFastSq_swapXY, symSlowSq_swapXY]
  have has_ : alphaSX (swapXY U) = alphaSY U := by
    simp only [alphaSX_apply, alphaSY_apply, alphaS_apply, perpSoundSq_swapXY,
      symFastSq_swapXY, symSlowSq_swapXY]
  have hb1 : betaTransYX (swapXY U) = betaTransXY U := by
    simp only [betaTransYX_apply, betaTransXY_apply, swapXY, swapIdx]; rfl
  have hb2 : betaTransZX (swapXY U) = betaTransZY U := by
    simp only [betaTransZX_apply, betaTransZY_apply, swapXY, swapIdx]; rfl
  have hswap : scaledPrimRightEigY U = swapMat * scaledPrimRightEigX (swapXY U) := by
    ext i j
    rw [swapMat_mul, scaledPrimRightEigY_apply, scaledPrimRightEigX_apply]
    simp only [haf, has_, hb1, hb2, show sgnNonneg ((swapXY U) 6) = sgnNonneg (U 7) from rfl,
      show (swapXY U) 0 = U 0 from rfl, show (swapXY U) 4 = U 4 from rfl,
      pPerp_swapXY, perpSoundSq_swapXY, symFastSq_swapXY, symSlowSq_swapXY]
    fin_cases j <;> fin_cases i <;> rfl
  have hsc : barthScaling (swapXY U) = barthScaling U := by
    ext i j; simp only [barthScaling_apply, pPerp_swapXY]; rfl
  rw [hswap, scaledPrimRightEigX_eq_mul (isPositiveState_swapXY hpos), ← Matrix.mul_assoc,
    ← primRightEigY_eq_swapMat, hsc]

/-- Factorization $\tilde{R}^x = R^x T^x$ on `IsPositiveState U`. -/
theorem scaledConsRightEigX_eq_mul {U : Fin 10 → ℝ} (hpos : IsPositiveState U) :
    scaledConsRightEigX U = consRightEigX U * barthScaling U := by
  rw [scaledConsRightEigX_def, scaledPrimRightEigX_eq_mul hpos, ← Matrix.mul_assoc,
    ← consRightEigX_def]

/-- Factorization $\tilde{R}^y = R^y T^y$ on `IsPositiveState U`. -/
theorem scaledConsRightEigY_eq_mul {U : Fin 10 → ℝ} (hpos : IsPositiveState U) :
    scaledConsRightEigY U = consRightEigY U * barthScaling U := by
  rw [scaledConsRightEigY_def, scaledPrimRightEigY_eq_mul hpos, ← Matrix.mul_assoc,
    ← consRightEigY_def]

/-- Invertibility of `scaledPrimRightEigX U` on `IsPositiveState U`. -/
theorem isUnit_scaledPrimRightEigX {U : Fin 10 → ℝ} (hpos : IsPositiveState U) :
    IsUnit (scaledPrimRightEigX U) := by
  rw [scaledPrimRightEigX_eq_mul hpos]
  exact (isUnit_primRightEigX hpos).mul (isUnit_barthScaling hpos)

/-- Invertibility of `scaledPrimRightEigY U` on `IsPositiveState U`. -/
theorem isUnit_scaledPrimRightEigY {U : Fin 10 → ℝ} (hpos : IsPositiveState U) :
    IsUnit (scaledPrimRightEigY U) := by
  rw [scaledPrimRightEigY_eq_mul hpos]
  exact (isUnit_primRightEigY hpos).mul (isUnit_barthScaling hpos)

/-- Invertibility of `scaledConsRightEigX U` on `IsPositiveState U`. -/
theorem isUnit_scaledConsRightEigX {U : Fin 10 → ℝ} (hpos : IsPositiveState U) :
    IsUnit (scaledConsRightEigX U) := by
  rw [scaledConsRightEigX_eq_mul hpos]
  exact (isUnit_consRightEigX hpos).mul (isUnit_barthScaling hpos)

/-- Invertibility of `scaledConsRightEigY U` on `IsPositiveState U`. -/
theorem isUnit_scaledConsRightEigY {U : Fin 10 → ℝ} (hpos : IsPositiveState U) :
    IsUnit (scaledConsRightEigY U) := by
  rw [scaledConsRightEigY_eq_mul hpos]
  exact (isUnit_consRightEigY hpos).mul (isUnit_barthScaling hpos)

end ScaledEigenvectors

section BarthFactorizationAndEigenvectors

private noncomputable def primRightEigX_transpose_mulVec_rhs (U v : Fin 10 → ℝ) (k : Fin 10) : ℝ :=
  let af := alphaFX U; let as_ := alphaSX U; let by_ := betaTransYX U
  let bz_ := betaTransZX U; let sg := sgnNonneg (U 6); let sr := Real.sqrt (U 0)
  let a2 := perpSoundSq U; let a := Real.sqrt a2
  let cf := Real.sqrt (symFastSq U (U 6)); let cs := Real.sqrt (symSlowSq U (U 6))
  let se := U 0 * v 0 + U 4 * v 4 + U 0 * a2 * v 5
  let sb := a * sr * (by_ * v 7 + bz_ * v 8); let st := by_ * v 2 + bz_ * v 3
  match k.1 with
  | 0 => af * se + as_ * sb - af * cf * v 1 + as_ * cs * sg * st
  | 1 => as_ * se - af * sb - as_ * cs * v 1 - af * cf * sg * st
  | 2 => -v 6 + v 9 | 3 => -bz_ * v 2 + by_ * v 3 - sg * sr * (bz_ * v 7 - by_ * v 8)
  | 4 => v 0 | 5 => v 4 | 6 => bz_ * v 2 - by_ * v 3 - sg * sr * (bz_ * v 7 - by_ * v 8)
  | 7 => v 6 + v 9 | 8 => as_ * se - af * sb + as_ * cs * v 1 + af * cf * sg * st
  | _ => af * se + as_ * sb + af * cf * v 1 - as_ * cs * sg * st

private lemma primRightEigX_transpose_mulVec_part1 (U v : Fin 10 → ℝ) {k : Fin 10}
    (hk : k.1 < 5) :
    ((primRightEigX U)ᵀ *ᵥ v) k = primRightEigX_transpose_mulVec_rhs U v k := by
  fin_cases k <;> first | exact absurd hk (by decide) |
    (simp only [Fin.isValue, Matrix.mulVec, Matrix.transpose_apply, dotProduct, sum_fin10,
      primRightEigX_apply, primRightEigX_transpose_mulVec_rhs, Fin.val_zero, Fin.val_one,
      Fin.val_two, fin10_val_3, fin10_val_4, fin10_val_5, fin10_val_6, fin10_val_7, fin10_val_8,
      fin10_val_9]; ring)

private lemma primRightEigX_transpose_mulVec_part2 (U v : Fin 10 → ℝ) {k : Fin 10}
    (hk : 5 ≤ k.1) :
    ((primRightEigX U)ᵀ *ᵥ v) k = primRightEigX_transpose_mulVec_rhs U v k := by
  fin_cases k <;> first | exact absurd hk (by decide) |
    (simp only [Fin.isValue, Matrix.mulVec, Matrix.transpose_apply, dotProduct, sum_fin10,
      primRightEigX_apply, primRightEigX_transpose_mulVec_rhs, Fin.val_zero, Fin.val_one,
      Fin.val_two, fin10_val_3, fin10_val_4, fin10_val_5, fin10_val_6, fin10_val_7, fin10_val_8,
      fin10_val_9]; ring)

private lemma primRightEigX_transpose_mulVec (U v : Fin 10 → ℝ) :
    (primRightEigX U)ᵀ *ᵥ v = primRightEigX_transpose_mulVec_rhs U v := by
  ext k; by_cases h : k.1 < 5
  · exact primRightEigX_transpose_mulVec_part1 U v h
  · exact primRightEigX_transpose_mulVec_part2 U v (by omega)

/-- Barth's primitive factorization $R_{\mathbf{w}}^x \mathcal{Y}^x (R_{\mathbf{w}}^x)^\top = M$
in the $x$-direction on `IsPositiveState U`. -/
theorem primRightEigX_mul_barthYMat_mul_transpose {U : Fin 10 → ℝ} (hpos : IsPositiveState U) :
    primRightEigX U * barthYMat U * (primRightEigX U)ᵀ = primSymmMetric U := by
  obtain ⟨hρ, _, hpp⟩ := isPositiveState_iff.mp hpos
  have hBd : U 6 ^ 2 ≤ magSq U := by rw [magSq_apply]; linarith [sq_nonneg (U 7), sq_nonneg (U 8)]
  have hord := symSlowSq_le_perpSoundSq_le_symFastSq hρ hpp.le hBd
  have ha2_pos : 0 < perpSoundSq U := by rw [perpSoundSq_apply]; positivity
  have hsρ : Real.sqrt (U 0) ^ 2 = U 0 := Real.sq_sqrt hρ.le
  have ha_sq : Real.sqrt (perpSoundSq U) ^ 2 = perpSoundSq U := Real.sq_sqrt ha2_pos.le
  have hcf_sq : Real.sqrt (symFastSq U (U 6)) ^ 2 = symFastSq U (U 6) :=
    Real.sq_sqrt (le_trans ha2_pos.le hord.2)
  have hcs_sq : Real.sqrt (symSlowSq U (U 6)) ^ 2 = symSlowSq U (U 6) :=
    Real.sq_sqrt (symSlowSq_nonneg hρ hpp.le)
  have hafas : alphaFX U ^ 2 + alphaSX U ^ 2 = 1 := alphaFX_sq_add_alphaSX_sq hρ hpp.le
  have hcomb : alphaFX U ^ 2 * symFastSq U (U 6) + alphaSX U ^ 2 * symSlowSq U (U 6) =
      perpSoundSq U := by
    rw [alphaFX_def, alphaSX_def]; exact alphaF_sq_cf_add_alphaS_sq_cs hρ hpp.le hBd
  have hbyz : betaTransYX U ^ 2 + betaTransZX U ^ 2 = 1 := betaTransYX_sq_add_betaTransZX_sq U
  have hsgn2 : sgnNonneg (U 6) ^ 2 = 1 := sgnNonneg_sq (U 6)
  have ha2_eq : perpSoundSq U = 2 * pPerp U / U 0 := perpSoundSq_apply U
  have hs_prod :
      Real.sqrt (perpSoundSq U) * Real.sqrt (U 0) *
        (Real.sqrt (perpSoundSq U) * Real.sqrt (U 0)) = 2 * pPerp U := by
    rw [show Real.sqrt (perpSoundSq U) * Real.sqrt (U 0) *
        (Real.sqrt (perpSoundSq U) * Real.sqrt (U 0)) =
        Real.sqrt (perpSoundSq U) ^ 2 * Real.sqrt (U 0) ^ 2 by ring,
      ha_sq, hsρ, ha2_eq, div_mul_cancel₀ _ hρ.ne']
  refine matrix_eq_of_mulVec fun v ↦ ?_
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    primRightEigX_transpose_mulVec, barthYMat_mulVec, primRightEigX_mulVec, primSymmMetric_mulVec]
  set y := primRightEigX_transpose_mulVec_rhs U v
  set x : Fin 10 → ℝ := fun i ↦ match i.1 with
    | 0 => 1 / (8 * U 0) * y 0 | 1 => 1 / (8 * U 0) * y 1
    | 2 => pPerp U / (4 * U 0) * y 2 | 3 => pPerp U / (4 * U 0 ^ 2) * y 3
    | 4 => U 0 / 4 * y 4 + U 4 / 4 * y 5 | 5 => U 4 / 4 * y 4 + 5 * U 4 ^ 2 / (4 * U 0) * y 5
    | 6 => pPerp U / (4 * U 0 ^ 2) * y 6 | 7 => pPerp U / (4 * U 0) * y 7
    | 8 => 1 / (8 * U 0) * y 8 | _ => 1 / (8 * U 0) * y 9
  have hxp09 : x 0 + x 9 =
      (alphaFX U * (U 0 * v 0 + U 4 * v 4 + U 0 * perpSoundSq U * v 5) +
        alphaSX U * (Real.sqrt (perpSoundSq U) * Real.sqrt (U 0) *
          (betaTransYX U * v 7 + betaTransZX U * v 8))) / (4 * U 0) := by
    simp only [x, y, primRightEigX_transpose_mulVec_rhs, Fin.val_zero, fin10_val_9]; ring
  have hxm09 : x 0 - x 9 =
      (-(alphaFX U * Real.sqrt (symFastSq U (U 6)) * v 1) +
        alphaSX U * Real.sqrt (symSlowSq U (U 6)) * sgnNonneg (U 6) *
          (betaTransYX U * v 2 + betaTransZX U * v 3)) / (4 * U 0) := by
    simp only [x, y, primRightEigX_transpose_mulVec_rhs, Fin.val_zero, fin10_val_9]; ring
  have hxp18 : x 1 + x 8 =
      (alphaSX U * (U 0 * v 0 + U 4 * v 4 + U 0 * perpSoundSq U * v 5) -
        alphaFX U * (Real.sqrt (perpSoundSq U) * Real.sqrt (U 0) *
          (betaTransYX U * v 7 + betaTransZX U * v 8))) / (4 * U 0) := by
    simp only [x, y, primRightEigX_transpose_mulVec_rhs, Fin.val_one, fin10_val_8]; ring
  have hxm18 : x 1 - x 8 =
      (-(alphaSX U * Real.sqrt (symSlowSq U (U 6)) * v 1) -
        alphaFX U * Real.sqrt (symFastSq U (U 6)) * sgnNonneg (U 6) *
          (betaTransYX U * v 2 + betaTransZX U * v 3)) / (4 * U 0) := by
    simp only [x, y, primRightEigX_transpose_mulVec_rhs, Fin.val_one, fin10_val_8]; ring
  have hx_even : alphaFX U * (x 0 + x 9) + alphaSX U * (x 1 + x 8) =
      (U 0 * v 0 + U 4 * v 4 + 2 * pPerp U * v 5) / (4 * U 0) := by
    rw [hxp09, hxp18, ha2_eq]; field_simp [hρ.ne']
    linear_combination (U 0 * v 0 + U 4 * v 4 + 2 * pPerp U * v 5) * hafas
  have hx_mag2 : Real.sqrt (perpSoundSq U) * Real.sqrt (U 0) *
      (alphaSX U * (x 0 + x 9) - alphaFX U * (x 1 + x 8)) =
      pPerp U / (2 * U 0) * (betaTransYX U * v 7 + betaTransZX U * v 8) := by
    have hme : alphaSX U * (x 0 + x 9) - alphaFX U * (x 1 + x 8) =
        Real.sqrt (perpSoundSq U) * Real.sqrt (U 0) *
          (betaTransYX U * v 7 + betaTransZX U * v 8) / (4 * U 0) := by
      rw [hxp09, hxp18]; field_simp [hρ.ne']
      linear_combination (Real.sqrt (perpSoundSq U) * Real.sqrt (U 0) *
        (betaTransYX U * v 7 + betaTransZX U * v 8)) * hafas
    rw [hme, show Real.sqrt (perpSoundSq U) * Real.sqrt (U 0) *
        (Real.sqrt (perpSoundSq U) * Real.sqrt (U 0) *
          (betaTransYX U * v 7 + betaTransZX U * v 8) / (4 * U 0)) =
        (Real.sqrt (perpSoundSq U) * Real.sqrt (U 0) *
          (Real.sqrt (perpSoundSq U) * Real.sqrt (U 0))) *
          (betaTransYX U * v 7 + betaTransZX U * v 8) / (4 * U 0) by ring, hs_prod]; ring
  have hsq2 : (alphaFX U ^ 2 * Real.sqrt (symFastSq U (U 6)) ^ 2 +
      alphaSX U ^ 2 * Real.sqrt (symSlowSq U (U 6)) ^ 2) * U 0 = 2 * pPerp U := by
    rw [hcf_sq, hcs_sq, hcomb, ha2_eq, div_mul_cancel₀ _ hρ.ne']
  have hx_v1 : -(alphaFX U * Real.sqrt (symFastSq U (U 6)) * (x 0 - x 9) +
      alphaSX U * Real.sqrt (symSlowSq U (U 6)) * (x 1 - x 8)) = pPerp U / (2 * U 0 ^ 2) * v 1 := by
    rw [hxm09, hxm18]; field_simp [hρ.ne']; linear_combination 2 * v 1 * hsq2
  have hx_trans :
      alphaSX U * Real.sqrt (symSlowSq U (U 6)) * sgnNonneg (U 6) * (x 0 - x 9) -
          alphaFX U * Real.sqrt (symFastSq U (U 6)) * sgnNonneg (U 6) * (x 1 - x 8) =
        pPerp U / (2 * U 0 ^ 2) * (betaTransYX U * v 2 + betaTransZX U * v 3) := by
    rw [hxm09, hxm18]
    calc
      _ = (alphaFX U ^ 2 * Real.sqrt (symFastSq U (U 6)) ^ 2 +
            alphaSX U ^ 2 * Real.sqrt (symSlowSq U (U 6)) ^ 2) * U 0 *
            sgnNonneg (U 6) ^ 2 * (betaTransYX U * v 2 + betaTransZX U * v 3) /
            (4 * U 0 ^ 2) := by field_simp [hρ.ne']; ring
      _ = pPerp U / (2 * U 0 ^ 2) * (betaTransYX U * v 2 + betaTransZX U * v 3) := by
        rw [hsq2, hsgn2]; ring
  have hx_36_diff : x 6 - x 3 =
      pPerp U / (2 * U 0 ^ 2) * (betaTransZX U * v 2 - betaTransYX U * v 3) := by
    simp only [x, y, primRightEigX_transpose_mulVec_rhs, fin10_val_3, fin10_val_6]; ring
  have hx_36_sum : -(sgnNonneg (U 6) * Real.sqrt (U 0) * (x 3 + x 6)) =
      pPerp U / (2 * U 0) * (betaTransZX U * v 7 - betaTransYX U * v 8) := by
    have hsum : x 3 + x 6 = -(pPerp U / (2 * U 0 ^ 2) * sgnNonneg (U 6) * Real.sqrt (U 0) *
        (betaTransZX U * v 7 - betaTransYX U * v 8)) := by
      simp only [x, y, primRightEigX_transpose_mulVec_rhs, fin10_val_3, fin10_val_6]; ring
    rw [hsum, show -(sgnNonneg (U 6) * Real.sqrt (U 0) *
        -(pPerp U / (2 * U 0 ^ 2) * sgnNonneg (U 6) * Real.sqrt (U 0) *
          (betaTransZX U * v 7 - betaTransYX U * v 8))) =
        pPerp U / (2 * U 0 ^ 2) * (sgnNonneg (U 6) ^ 2 * Real.sqrt (U 0) ^ 2) *
          (betaTransZX U * v 7 - betaTransYX U * v 8) by ring, hsgn2, hsρ]
    field_simp [hρ.ne']
  have hx_27_diff : -x 2 + x 7 = pPerp U / (2 * U 0) * v 6 := by
    simp only [x, y, primRightEigX_transpose_mulVec_rhs, Fin.val_two, fin10_val_7]; ring
  have hx_27_sum : x 2 + x 7 = pPerp U / (2 * U 0) * v 9 := by
    simp only [x, y, primRightEigX_transpose_mulVec_rhs, Fin.val_two, fin10_val_7]; ring
  have hx4 : x 4 = U 0 / 4 * v 0 + U 4 / 4 * v 4 := by
    simp only [x, y, primRightEigX_transpose_mulVec_rhs, fin10_val_4, fin10_val_5]
  have hx5 : x 5 = U 4 / 4 * v 0 + 5 * U 4 ^ 2 / (4 * U 0) * v 4 := by
    simp only [x, y, primRightEigX_transpose_mulVec_rhs, fin10_val_4, fin10_val_5]
  ext i; fin_cases i <;> simp only [Fin.isValue, primRightEigX_mulVec_rhs]
  · rw [hx_even, hx4]; field_simp [hρ.ne']; ring
  · exact hx_v1
  · rw [hx_trans, hx_36_diff]; linear_combination (pPerp U / (2 * U 0 ^ 2) * v 2) * hbyz
  · rw [hx_trans, hx_36_diff]; linear_combination (pPerp U / (2 * U 0 ^ 2) * v 3) * hbyz
  · rw [hx_even, hx5]; field_simp [hρ.ne']; ring
  · rw [hx_even, ha2_eq]; field_simp [hρ.ne']; ring
  · exact hx_27_diff
  · rw [hx_mag2, hx_36_sum]; linear_combination (pPerp U / (2 * U 0) * v 7) * hbyz
  · rw [hx_mag2, hx_36_sum]; linear_combination (pPerp U / (2 * U 0) * v 8) * hbyz
  · exact hx_27_sum

/-- Barth's primitive factorization $R_{\mathbf{w}}^y \mathcal{Y}^y (R_{\mathbf{w}}^y)^\top = M$
in the $y$-direction on `IsPositiveState U`. -/
theorem primRightEigY_mul_barthYMat_mul_transpose {U : Fin 10 → ℝ} (hpos : IsPositiveState U) :
    primRightEigY U * barthYMat U * (primRightEigY U)ᵀ = primSymmMetric U := by
  have hmid := primRightEigX_mul_barthYMat_mul_transpose (isPositiveState_swapXY hpos)
  have hswapM : swapMat * primSymmMetric (swapXY U) * swapMatᵀ = primSymmMetric U := by
    ext i j; rw [Matrix.mul_assoc, swapMat_mul, mul_swapMat_transpose]
    simp only [primSymmMetric_apply, pPerp_swapXY]; fin_cases i <;> fin_cases j <;> rfl
  have hy : barthYMat (swapXY U) = barthYMat U := by
    ext i j; simp only [barthYMat_apply, pPerp_swapXY]; rfl
  calc
    primRightEigY U * barthYMat U * (primRightEigY U)ᵀ
        = (swapMat * primRightEigX (swapXY U)) * barthYMat (swapXY U) *
            (swapMat * primRightEigX (swapXY U))ᵀ := by rw [primRightEigY_eq_swapMat, hy]
    _ = swapMat * (primRightEigX (swapXY U) * barthYMat (swapXY U) *
          (primRightEigX (swapXY U))ᵀ) * swapMatᵀ := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    _ = swapMat * primSymmMetric (swapXY U) * swapMatᵀ := by rw [hmid]
    _ = primSymmMetric U := hswapM

private lemma inv_conj_eq_of_isUnit {R M Y : Matrix (Fin 10) (Fin 10) ℝ} (hR : IsUnit R)
    (h : R * Y * Rᵀ = M) : Y = R⁻¹ * M * (Rᵀ)⁻¹ := by
  have hdet : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det _).mp hR
  have hdetT : IsUnit Rᵀ.det := by simpa [Matrix.det_transpose] using hdet
  rw [← h]
  calc
    Y = (R⁻¹ * R) * Y * (Rᵀ * (Rᵀ)⁻¹) := by
          rw [Matrix.nonsing_inv_mul _ hdet, Matrix.mul_nonsing_inv _ hdetT,
            Matrix.one_mul, Matrix.mul_one]
    _ = R⁻¹ * (R * Y * Rᵀ) * (Rᵀ)⁻¹ := by simp only [Matrix.mul_assoc]

/-- Inversion form $\mathcal{Y}^x = (R_{\mathbf{w}}^x)^{-1} M (R_{\mathbf{w}}^x)^{-\top}$ on
`IsPositiveState U`. -/
theorem barthYMat_eq_inv_primSymmMetricX {U : Fin 10 → ℝ} (hpos : IsPositiveState U) :
    barthYMat U = (primRightEigX U)⁻¹ * primSymmMetric U * ((primRightEigX U)ᵀ)⁻¹ :=
  inv_conj_eq_of_isUnit (isUnit_primRightEigX hpos) (primRightEigX_mul_barthYMat_mul_transpose hpos)

/-- Inversion form $\mathcal{Y}^y = (R_{\mathbf{w}}^y)^{-1} M (R_{\mathbf{w}}^y)^{-\top}$ on
`IsPositiveState U`. -/
theorem barthYMat_eq_inv_primSymmMetricY {U : Fin 10 → ℝ} (hpos : IsPositiveState U) :
    barthYMat U = (primRightEigY U)⁻¹ * primSymmMetric U * ((primRightEigY U)ᵀ)⁻¹ :=
  inv_conj_eq_of_isUnit (isUnit_primRightEigY hpos) (primRightEigY_mul_barthYMat_mul_transpose hpos)

private lemma scaled_mul_transpose_of_prim {R S : Matrix (Fin 10) (Fin 10) ℝ} {U : Fin 10 → ℝ}
    (hpos : IsPositiveState U) (hS : S = R * barthScaling U)
    (hR : R * barthYMat U * Rᵀ = primSymmMetric U) : S * Sᵀ = primSymmMetric U := by
  rw [hS, Matrix.transpose_mul, (barthScaling_isSymm U).eq]
  calc
    R * barthScaling U * (barthScaling U * Rᵀ) = R * (barthScaling U * barthScaling U) * Rᵀ := by
          simp only [Matrix.mul_assoc]
    _ = R * barthYMat U * Rᵀ := by rw [barthScaling_sq_eq_barthYMat hpos]
    _ = primSymmMetric U := hR

/-- Primitive Barth identity $\tilde{R}_{\mathbf{w}}^x (\tilde{R}_{\mathbf{w}}^x)^\top = M$ on
`IsPositiveState U`. -/
theorem scaledPrimRightEigX_mul_transpose {U : Fin 10 → ℝ} (hpos : IsPositiveState U) :
    scaledPrimRightEigX U * (scaledPrimRightEigX U)ᵀ = primSymmMetric U :=
  scaled_mul_transpose_of_prim hpos (scaledPrimRightEigX_eq_mul hpos)
    (primRightEigX_mul_barthYMat_mul_transpose hpos)

/-- Primitive Barth identity $\tilde{R}_{\mathbf{w}}^y (\tilde{R}_{\mathbf{w}}^y)^\top = M$ on
`IsPositiveState U`. -/
theorem scaledPrimRightEigY_mul_transpose {U : Fin 10 → ℝ} (hpos : IsPositiveState U) :
    scaledPrimRightEigY U * (scaledPrimRightEigY U)ᵀ = primSymmMetric U :=
  scaled_mul_transpose_of_prim hpos (scaledPrimRightEigY_eq_mul hpos)
    (primRightEigY_mul_barthYMat_mul_transpose hpos)

/-- Barth's entropy-scaling identity in the $x$-direction:
$\tilde{R}^x (\tilde{R}^x)^\top = \partial\mathbf{U}/\partial\mathbf{V}$. -/
theorem scaledConsRightEigX_barths_id {U : Fin 10 → ℝ} (hpos : IsPositiveState U) :
    scaledConsRightEigX U * (scaledConsRightEigX U)ᵀ = dUdV U := by
  rw [scaledConsRightEigX_def, Matrix.transpose_mul, dUdV_def, ← Matrix.mul_assoc,
    Matrix.mul_assoc (dUdW U), scaledPrimRightEigX_mul_transpose hpos]

/-- Barth's entropy-scaling identity in the $y$-direction:
$\tilde{R}^y (\tilde{R}^y)^\top = \partial\mathbf{U}/\partial\mathbf{V}$. -/
theorem scaledConsRightEigY_barths_id {U : Fin 10 → ℝ} (hpos : IsPositiveState U) :
    scaledConsRightEigY U * (scaledConsRightEigY U)ᵀ = dUdV U := by
  rw [scaledConsRightEigY_def, Matrix.transpose_mul, dUdV_def, ← Matrix.mul_assoc,
    Matrix.mul_assoc (dUdW U), scaledPrimRightEigY_mul_transpose hpos]

private lemma barthScaling_nonzero_same_block (U : Fin 10 → ℝ) (m k : Fin 10) :
    barthScaling U m k = 0 ∨ m = k ∨ (m.1 = 4 ∧ k.1 = 5) ∨ (m.1 = 5 ∧ k.1 = 4) := by
  by_cases hmk : m = k
  · right; left; exact hmk
  · by_cases h45 : m.1 = 4 ∧ k.1 = 5
    · right; right; left; exact h45
    · by_cases h54 : m.1 = 5 ∧ k.1 = 4
      · right; right; right; exact h54
      · left
        fin_cases m <;> fin_cases k <;>
          first
          | exact absurd rfl hmk
          | exact absurd ⟨rfl, rfl⟩ h45
          | exact absurd ⟨rfl, rfl⟩ h54
          | exact rfl

private lemma scaled_col_eig_aux {A R T : Matrix (Fin 10) (Fin 10) ℝ} {eig : Fin 10 → ℝ}
    (heig : ∀ k : Fin 10, A *ᵥ (fun i ↦ R i k) = eig k • (fun i ↦ R i k))
    (hsame : ∀ m k : Fin 10, T m k = 0 ∨ eig m = eig k) (k : Fin 10) :
    A *ᵥ (fun i ↦ (R * T) i k) = eig k • (fun i ↦ (R * T) i k) := by
  have hcol : (fun i ↦ (R * T) i k) = ∑ m : Fin 10, T m k • (fun i ↦ R i m) := by
    ext i; simp [Matrix.mul_apply, Finset.sum_apply, mul_comm]
  rw [hcol, Matrix.mulVec_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Matrix.mulVec_smul, heig m, smul_comm]
  rcases hsame m k with h0 | hm
  · simp [h0]
  · rw [hm]

/-- Every column of `scaledPrimRightEigX U` is a right eigenvector of `primJacX ch U` with
eigenvalue `symEigX ch U k` on `IsPositiveState U`. -/
theorem scaledPrimRightEigX_col_eig {ch : ℝ} {U : Fin 10 → ℝ} (hpos : IsPositiveState U)
    (k : Fin 10) :
    primJacX ch U *ᵥ (fun i ↦ scaledPrimRightEigX U i k) =
      symEigX ch U k • (fun i ↦ scaledPrimRightEigX U i k) := by
  rw [scaledPrimRightEigX_eq_mul hpos]
  refine scaled_col_eig_aux (primRightEigX_col_eig hpos) (fun m k ↦ ?_) k
  rcases barthScaling_nonzero_same_block U m k with h | h | ⟨hm, hk⟩ | ⟨hm, hk⟩
  · exact Or.inl h
  · exact Or.inr (by rw [h])
  · exact Or.inr (by simp [symEigX_apply, hm, hk])
  · exact Or.inr (by simp [symEigX_apply, hm, hk])

/-- Every column of `scaledPrimRightEigY U` is a right eigenvector of `primJacY ch U` with
eigenvalue `symEigY ch U k` on `IsPositiveState U`. -/
theorem scaledPrimRightEigY_col_eig {ch : ℝ} {U : Fin 10 → ℝ} (hpos : IsPositiveState U)
    (k : Fin 10) :
    primJacY ch U *ᵥ (fun i ↦ scaledPrimRightEigY U i k) =
      symEigY ch U k • (fun i ↦ scaledPrimRightEigY U i k) := by
  rw [scaledPrimRightEigY_eq_mul hpos]
  refine scaled_col_eig_aux (primRightEigY_col_eig hpos) (fun m k ↦ ?_) k
  rcases barthScaling_nonzero_same_block U m k with h | h | ⟨hm, hk⟩ | ⟨hm, hk⟩
  · exact Or.inl h
  · exact Or.inr (by rw [h])
  · exact Or.inr (by simp [symEigY_apply, hm, hk])
  · exact Or.inr (by simp [symEigY_apply, hm, hk])

private lemma symJac_col_eig_of_prim {A B C : Matrix (Fin 10) (Fin 10) ℝ}
    {v : Fin 10 → ℝ} {lam : ℝ} (hinv : C * B = 1) (hv : A *ᵥ v = lam • v) :
    (B * A * C) *ᵥ (B *ᵥ v) = lam • (B *ᵥ v) := by
  have hL : (B * A * C) *ᵥ (B *ᵥ v) = (B * A) *ᵥ v := by
    calc
      (B * A * C) *ᵥ (B *ᵥ v) = ((B * A * C) * B) *ᵥ v := by simp only [Matrix.mulVec_mulVec]
      _ = (B * A * (C * B)) *ᵥ v := by simp only [Matrix.mul_assoc]
      _ = (B * A) *ᵥ v := by rw [hinv, Matrix.mul_one]
  calc
    (B * A * C) *ᵥ (B *ᵥ v) = (B * A) *ᵥ v := hL
    _ = B *ᵥ (A *ᵥ v) := by rw [← Matrix.mulVec_mulVec]
    _ = lam • (B *ᵥ v) := by rw [hv, Matrix.mulVec_smul]

/-- Every column of `scaledConsRightEigX U` is a right eigenvector of `symJacX ch U` with
eigenvalue `symEigX ch U k` on `IsPositiveState U`. -/
theorem scaledConsRightEigX_col_eig {ch : ℝ} {U : Fin 10 → ℝ} (hpos : IsPositiveState U)
    (k : Fin 10) :
    symJacX ch U *ᵥ (fun i ↦ scaledConsRightEigX U i k) =
      symEigX ch U k • (fun i ↦ scaledConsRightEigX U i k) := by
  have hcol :
      (fun i ↦ scaledConsRightEigX U i k) = dUdW U *ᵥ (fun i ↦ scaledPrimRightEigX U i k) := by
    ext i; simp only [scaledConsRightEigX_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [hcol, symJacX_def]
  exact symJac_col_eig_of_prim (dWdU_mul_dUdW (isPositiveState_iff.mp hpos).1.ne')
    (scaledPrimRightEigX_col_eig hpos k)

/-- Every column of `scaledConsRightEigY U` is a right eigenvector of `symJacY ch U` with
eigenvalue `symEigY ch U k` on `IsPositiveState U`. -/
theorem scaledConsRightEigY_col_eig {ch : ℝ} {U : Fin 10 → ℝ} (hpos : IsPositiveState U)
    (k : Fin 10) :
    symJacY ch U *ᵥ (fun i ↦ scaledConsRightEigY U i k) =
      symEigY ch U k • (fun i ↦ scaledConsRightEigY U i k) := by
  have hcol :
      (fun i ↦ scaledConsRightEigY U i k) = dUdW U *ᵥ (fun i ↦ scaledPrimRightEigY U i k) := by
    ext i; simp only [scaledConsRightEigY_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [hcol, symJacY_def]
  exact symJac_col_eig_of_prim (dWdU_mul_dUdW (isPositiveState_iff.mp hpos).1.ne')
    (scaledPrimRightEigY_col_eig hpos k)

end BarthFactorizationAndEigenvectors

end Papers.arxiv_2602_20757
