module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zefeng Chen, Riccardo Demattè, Walter
   Boscheri, Stephen Millmore, "A Structure- and Pressure-Positivity-Preserving Semi-implicit
   IMEX Finite Volume Scheme for Ideal MHD at All Acoustic Mach and Alfvén Mach Numbers with
   Generic Equation of State", arXiv:2608.15837, https://arxiv.org/abs/2608.15837. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_15837.EOSAndWaves
public import Papers.arxiv_2608_15837.FluxSplitting
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-!
# Spectral Analysis of Ideal MHD Sub-Systems (§2.3)

Formalization of the exact characteristic polynomials, eigenvalue characterizations, and
eigenvector-space dimensions (geometric multiplicities) for the advective, pressure, and magnetic
sub-systems (`§2.3`) from `arXiv:2608.15837`:

1. Sub-system characteristic polynomials and root characterizations (`charpoly_jacobianAdvective`,
   `charpoly_jacobianPressure`, `charpoly_jacobianMagnetic`, and their `isRoot` characterizations).
2. Exact kernel dimensions (`Module.finrank ℝ (LinearMap.ker ...)`) repairing two minor
   eigenvector-count inaccuracies in §2.3: `J^c` misses 1 eigenvector at `λ^c = u` (nullity 3 vs
   algebraic multiplicity 4) rather than at `λ^c = 0` (nullity 4), and `J^B` misses 1 eigenvector
   at `λ^B = 0` rather than 2 (`finrank_ker_jacobianMagnetic_of_Bx_ne_zero`,
   `finrank_ker_jacobianMagnetic_of_Bx_eq_zero`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
inside `namespace Papers.arxiv_2608_15837`.
-/

public section

namespace Papers.arxiv_2608_15837

open Matrix Polynomial

/-! ## 1. Sub-System Characteristic Polynomials and Wave Speeds (§2.3) -/

section SubsystemCharpoly

private theorem charpoly_finTwo (a b c d : ℝ) :
    (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℝ).charpoly =
      X ^ 2 - C (a + d) * X + C (a * d - b * c) := by
  rw [Matrix.charpoly, Matrix.det_fin_two]
  simp only [Matrix.charmatrix_apply, Matrix.diagonal_apply, Fin.isValue, Matrix.of_apply,
    cons_val', cons_val_zero, cons_val_fin_one, cons_val_one, ite_true, ite_false,
    zero_ne_one, one_ne_zero, zero_sub]
  simp only [map_add, map_sub, map_mul]
  ring

/-- Characteristic polynomial `X^4 (X - u)^4` of the advective Jacobian `J^c`. -/
theorem charpoly_jacobianAdvective (u v w : ℝ) :
    (jacobianAdvective u v w).charpoly = X ^ 4 * (X - C u) ^ 4 := by
  let e : Fin 4 ⊕ Fin 4 ≃ Fin 8 :=
    { toFun := Sum.elim ![0, 1, 2, 3] ![4, 5, 6, 7]
      invFun := ![Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3,
                  Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3]
      left_inv := by intro x; rcases x with x | x <;> fin_cases x <;> rfl
      right_inv := by intro i; fin_cases i <;> rfl }
  have hreindex : (jacobianAdvective u v w).charpoly =
      (Matrix.reindex e.symm e.symm (jacobianAdvective u v w)).charpoly :=
    (Matrix.charpoly_reindex e.symm (jacobianAdvective u v w)).symm
  let A : Matrix (Fin 4) (Fin 4) ℝ :=
    !![0, 1, 0, 0;
       -(u ^ 2), 2 * u, 0, 0;
       -(u * v), v, u, 0;
       -(u * w), w, 0, u]
  let Cmat : Matrix (Fin 4) (Fin 4) ℝ :=
    !![-(u * (u ^ 2 + v ^ 2 + w ^ 2)),
         u ^ 2 + (1 / 2 : ℝ) * (u ^ 2 + v ^ 2 + w ^ 2), u * v, u * w;
       0, 0, 0, 0;
       0, 0, 0, 0;
       0, 0, 0, 0]
  have hblocks : Matrix.reindex e.symm e.symm (jacobianAdvective u v w) =
      Matrix.fromBlocks A 0 Cmat (0 : Matrix (Fin 4) (Fin 4) ℝ) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      fin_cases i <;> fin_cases j <;>
      simp [e, A, Cmat, jacobianAdvective_apply]
  rw [hreindex, hblocks, Matrix.charpoly_fromBlocks_zero₁₂, Matrix.charpoly_zero, Fintype.card_fin]
  let e2 : Fin 2 ⊕ Fin 2 ≃ Fin 4 :=
    { toFun := Sum.elim ![0, 1] ![2, 3]
      invFun := ![Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1]
      left_inv := by intro x; rcases x with x | x <;> fin_cases x <;> rfl
      right_inv := by intro i; fin_cases i <;> rfl }
  have hA_reindex : A.charpoly = (Matrix.reindex e2.symm e2.symm A).charpoly :=
    (Matrix.charpoly_reindex e2.symm A).symm
  let A11 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -(u ^ 2), 2 * u]
  let A21 : Matrix (Fin 2) (Fin 2) ℝ := !![-(u * v), v; -(u * w), w]
  let A22 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal (fun _ : Fin 2 ↦ u)
  have hA_blocks : Matrix.reindex e2.symm e2.symm A = Matrix.fromBlocks A11 0 A21 A22 := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      fin_cases i <;> fin_cases j <;>
      simp [e2, A, A11, A21, A22]
  rw [hA_reindex, hA_blocks, Matrix.charpoly_fromBlocks_zero₁₂,
    Matrix.charpoly_diagonal, Fin.prod_univ_two]
  have hA11 : A11.charpoly = (X - C u) ^ 2 := by
    dsimp [A11]
    rw [charpoly_finTwo]
    simp only [zero_add, zero_mul, one_mul, mul_neg, sub_neg_eq_add, map_mul, map_ofNat, map_pow]
    ring
  rw [hA11]
  ring

/-- Eigenvalues of `J^c` are `{0, u}` (`main.tex`, lines 621–624). -/
theorem isRoot_charpoly_jacobianAdvective_iff (u v w lam : ℝ) :
    (jacobianAdvective u v w).charpoly.IsRoot lam ↔ lam = 0 ∨ lam = u := by
  rw [charpoly_jacobianAdvective, Polynomial.IsRoot.def, eval_mul, eval_pow, eval_pow,
    eval_X, eval_sub, eval_X, eval_C, mul_eq_zero, pow_eq_zero_iff (by norm_num),
    pow_eq_zero_iff (by norm_num), sub_eq_zero]

/-- Characteristic polynomial `X^6 (X^2 - u X - h ∂p/∂e / ρ)` of the pressure Jacobian `J^p`. -/
theorem charpoly_jacobianPressure (ρ u v w p e Bx By Bz dp_dρ dp_de : ℝ) :
    (jacobianPressure ρ u v w p e Bx By Bz dp_dρ dp_de).charpoly =
      X ^ 6 * (X ^ 2 - C u * X - C ((e + p / ρ) * dp_de / ρ)) := by
  let J := jacobianPressure ρ u v w p e Bx By Bz dp_dρ dp_de
  let L : Matrix (Fin 8) (Fin 2) ℝ := Matrix.of fun i k ↦
    if (i = 1 ∧ k = 0) ∨ (i = 4 ∧ k = 1) then 1 else 0
  let R : Matrix (Fin 2) (Fin 8) ℝ := Matrix.of fun k j ↦
    if k = 0 then J 1 j else J 4 j
  have hLR : J = L * R := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [J, L, R, Matrix.mul_apply, Fin.sum_univ_two, jacobianPressure_apply]
  change J.charpoly = _
  rw [hLR, Matrix.charpoly_mul_comm_of_le L R (by decide)]
  have hcard : Fintype.card (Fin 8) - Fintype.card (Fin 2) = 6 := by decide
  rw [hcard]
  congr 1
  have hRL : R * L = !![J 1 1, J 1 4; J 4 1, J 4 4] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [L, R, Matrix.mul_apply]
  rw [hRL, charpoly_finTwo]
  have htr : J 1 1 + J 4 4 = u := by
    simp only [J, jacobianPressure_apply, Matrix.of_apply, Matrix.cons_val]
    ring
  have hdet : J 1 1 * J 4 4 - J 1 4 * J 4 1 = -((e + p / ρ) * dp_de / ρ) := by
    simp only [J, jacobianPressure_apply, Matrix.of_apply, Matrix.cons_val]
    by_cases hρ : ρ = 0
    · simp [hρ]
    · field_simp [hρ]
      ring
  rw [htr, hdet, map_neg]
  ring

/-- Eigenvalues of `J^p` (`main.tex`, lines 639–643). -/
theorem isRoot_charpoly_jacobianPressure_iff (ρ u v w p e Bx By Bz dp_dρ dp_de lam : ℝ)
    (hdisc : 0 ≤ u ^ 2 + 4 * ((e + p / ρ) * dp_de / ρ)) :
    (jacobianPressure ρ u v w p e Bx By Bz dp_dρ dp_de).charpoly.IsRoot lam ↔
      lam = 0 ∨
      lam = (u + Real.sqrt (u ^ 2 + 4 * ((e + p / ρ) * dp_de / ρ))) / 2 ∨
      lam = (u - Real.sqrt (u ^ 2 + 4 * ((e + p / ρ) * dp_de / ρ))) / 2 := by
  let c2 := (e + p / ρ) * dp_de / ρ
  have hsqrt : Real.sqrt (u ^ 2 + 4 * c2) ^ 2 = u ^ 2 + 4 * c2 := Real.sq_sqrt hdisc
  rw [charpoly_jacobianPressure, Polynomial.IsRoot.def]
  simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C]
  rw [mul_eq_zero, pow_eq_zero_iff (by norm_num)]
  have hquad : lam ^ 2 - u * lam - c2 = 0 ↔
      lam = (u + Real.sqrt (u ^ 2 + 4 * c2)) / 2 ∨
      lam = (u - Real.sqrt (u ^ 2 + 4 * c2)) / 2 := by
    have hfac : lam ^ 2 - u * lam - c2 =
        (lam - (u + Real.sqrt (u ^ 2 + 4 * c2)) / 2) *
        (lam - (u - Real.sqrt (u ^ 2 + 4 * c2)) / 2) := by
      symm
      calc
        (lam - (u + Real.sqrt (u ^ 2 + 4 * c2)) / 2) *
            (lam - (u - Real.sqrt (u ^ 2 + 4 * c2)) / 2)
          = lam ^ 2 - u * lam + (u ^ 2 - Real.sqrt (u ^ 2 + 4 * c2) ^ 2) / 4 := by ring
        _ = lam ^ 2 - u * lam - c2 := by rw [hsqrt]; ring
    rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  change lam = 0 ∨ lam ^ 2 - u * lam - c2 = 0 ↔ _
  rw [hquad]

/-- For an ideal gas `p = (γ - 1) ρ e`, the pressure-wave speed `(e + p/ρ) ∂p/∂e / ρ` equals
the squared acoustic sound speed `a^2 = γ p / ρ` (`main.tex`, line 640). -/
theorem idealPressure_waveSpeedSq {γ ρ e p : ℝ} (hρ : ρ ≠ 0)
    (hp : p = idealPressureOfEnergy γ ρ e) :
    (e + p / ρ) * ((γ - 1) * ρ) / ρ = γ * p / ρ ∧
      (e + p / ρ) * ((γ - 1) * ρ) / ρ = soundSpeedSq ((γ - 1) * e) ((γ - 1) * ρ) ρ p := by
  rw [idealSoundSpeedSq hρ hp]
  refine ⟨?_, ?_⟩
  · simp [hp, idealPressureOfEnergy_apply]
    field_simp
    ring
  · simp [hp, idealPressureOfEnergy_apply]
    field_simp
    ring

/-- Counterexample showing that for a generic smooth non-ideal EOS (`0 < ρ, e, p, dp_dρ, dp_de`),
the pressure sub-system wave speed `(e + p/ρ) * dp_de / ρ` appearing in `charpoly_jacobianPressure`
need not equal the thermodynamic squared sound speed `a^2 = dp_dρ + (p / ρ^2) * dp_de`, so the
ideal-gas formula `(u ± √(u^2 + 4 * a^2)) / 2` printed at `main.tex:641` is generally not an
eigenvalue of `J^p`. -/
theorem pressureSub_soundSpeed_nonIdeal_counterexample :
    ∃ (pEOS : ℝ → ℝ → ℝ) (ρ u v w e p Bx By Bz dp_dρ dp_de : ℝ),
      0 < ρ ∧ 0 < e ∧ 0 < p ∧ 0 < dp_dρ ∧ 0 < dp_de ∧
      p = pEOS ρ e ∧
      HasDerivAt (fun r ↦ pEOS r e) dp_dρ ρ ∧
      HasDerivAt (fun eps ↦ pEOS ρ eps) dp_de e ∧
      (e + p / ρ) * dp_de / ρ ≠ soundSpeedSq dp_dρ dp_de ρ p ∧
      ¬ (jacobianPressure ρ u v w p e Bx By Bz dp_dρ dp_de).charpoly.IsRoot
          ((u + Real.sqrt (u ^ 2 + 4 * soundSpeedSq dp_dρ dp_de ρ p)) / 2) ∧
      ¬ (jacobianPressure ρ u v w p e Bx By Bz dp_dρ dp_de).charpoly.IsRoot
          ((u - Real.sqrt (u ^ 2 + 4 * soundSpeedSq dp_dρ dp_de ρ p)) / 2) := by
  let pEOS : ℝ → ℝ → ℝ := fun r eps ↦ r ^ 2 + eps
  have h16 : (0 : ℝ) ^ 2 + 4 * soundSpeedSq 2 1 1 2 = 4 ^ 2 := by
    norm_num [soundSpeedSq_apply]
  have hsqrt : Real.sqrt ((0 : ℝ) ^ 2 + 4 * soundSpeedSq 2 1 1 2) = 4 := by
    rw [h16, Real.sqrt_sq (by norm_num)]
  refine ⟨pEOS, 1, 0, 0, 0, 1, 2, 0, 0, 0, 2, 1, one_pos, one_pos, by norm_num, by norm_num,
    one_pos, by norm_num [pEOS], ?_, ?_, ?_, ?_, ?_⟩
  · have hr :=
        ((hasDerivAt_id (1 : ℝ)).mul (hasDerivAt_id (1 : ℝ))).add (hasDerivAt_const 1 (1 : ℝ))
    have hfun : (id * id + fun _ : ℝ ↦ (1 : ℝ)) = fun r : ℝ ↦ pEOS r 1 := by
      ext r; simp [pEOS, pow_two]
    rw [hfun] at hr
    exact hr.congr_deriv (by norm_num)
  · have he := (hasDerivAt_const (1 : ℝ) ((1 : ℝ) ^ 2)).add (hasDerivAt_id (1 : ℝ))
    have hfun2 : ((fun _ : ℝ ↦ (1 : ℝ) ^ 2) + id) = fun eps : ℝ ↦ pEOS 1 eps := by
      ext eps; simp [pEOS]
    rw [hfun2] at he
    exact he.congr_deriv (by norm_num)
  · norm_num [soundSpeedSq_apply]
  · rw [Polynomial.IsRoot.def, charpoly_jacobianPressure]
    simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C, hsqrt]
    norm_num
  · rw [Polynomial.IsRoot.def, charpoly_jacobianPressure]
    simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C, hsqrt]
    norm_num

private lemma magneticCB_det (ρ u Bx By Bz : ℝ) :
    let Bmat : Matrix (Fin 3) (Fin 2) ℝ := !![By, Bz; -Bx, 0; 0, -Bx]
    let Cmat : Matrix (Fin 2) (Fin 3) ℝ := !![By / ρ, -(Bx / ρ), 0; Bz / ρ, 0, -(Bx / ρ)]
    let toPoly : ℝ → ℝ[X] := fun r ↦ Polynomial.C r
    ((X * (X - C u)) • (1 : Matrix (Fin 2) (Fin 2) ℝ[X]) - (Cmat * Bmat).map toPoly).det =
      (X ^ 2 - C u * X - C (alfvenSpeedSq ρ Bx)) *
        (X ^ 2 - C u * X - C (magSpeedSq ρ Bx By Bz)) := by
  intro Bmat Cmat toPoly
  have hCBmat : Cmat * Bmat =
      !![(Bx ^ 2 + By ^ 2) / ρ, By * Bz / ρ;
         By * Bz / ρ, (Bx ^ 2 + Bz ^ 2) / ρ] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      (simp [Cmat, Bmat, Matrix.mul_apply, Fin.sum_univ_three]; ring)
  rw [hCBmat, Matrix.det_fin_two]
  simp only [toPoly, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.map_apply,
    smul_eq_mul, mul_one, mul_zero, Fin.isValue, one_ne_zero, zero_ne_one, ↓reduceIte,
    zero_sub, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, alfvenSpeedSq_apply, magSpeedSq_apply]
  have hs : (Bx ^ 2 + By ^ 2) / ρ + (Bx ^ 2 + Bz ^ 2) / ρ =
      Bx ^ 2 / ρ + (Bx ^ 2 + By ^ 2 + Bz ^ 2) / ρ := by ring
  have hp : ((Bx ^ 2 + By ^ 2) / ρ) * ((Bx ^ 2 + Bz ^ 2) / ρ) -
      ((By * Bz) / ρ) * ((By * Bz) / ρ) =
      (Bx ^ 2 / ρ) * ((Bx ^ 2 + By ^ 2 + Bz ^ 2) / ρ) := by ring
  calc
    (X * (X - C u) - C ((Bx ^ 2 + By ^ 2) / ρ)) *
        (X * (X - C u) - C ((Bx ^ 2 + Bz ^ 2) / ρ)) -
        -(C (By * Bz / ρ)) * -(C (By * Bz / ρ))
      = (X * (X - C u)) ^ 2 -
          C ((Bx ^ 2 + By ^ 2) / ρ + (Bx ^ 2 + Bz ^ 2) / ρ) * (X * (X - C u)) +
          C (((Bx ^ 2 + By ^ 2) / ρ) * ((Bx ^ 2 + Bz ^ 2) / ρ) -
            (By * Bz / ρ) * (By * Bz / ρ)) := by
          simp only [map_add, map_sub, map_mul]
          ring
    _ = (X * (X - C u)) ^ 2 -
          C (Bx ^ 2 / ρ + (Bx ^ 2 + By ^ 2 + Bz ^ 2) / ρ) * (X * (X - C u)) +
          C ((Bx ^ 2 / ρ) * ((Bx ^ 2 + By ^ 2 + Bz ^ 2) / ρ)) := by
          rw [hs, hp]
    _ = (X ^ 2 - C u * X - C (Bx ^ 2 / ρ)) *
          (X ^ 2 - C u * X - C ((Bx ^ 2 + By ^ 2 + Bz ^ 2) / ρ)) := by
          simp only [map_add, map_mul]
          ring

private lemma magneticM5b_charpoly (ρ u Bx By Bz : ℝ) :
    let Bmat : Matrix (Fin 3) (Fin 2) ℝ := !![By, Bz; -Bx, 0; 0, -Bx]
    let Cmat : Matrix (Fin 2) (Fin 3) ℝ := !![By / ρ, -(Bx / ρ), 0; Bz / ρ, 0, -(Bx / ρ)]
    let M5b := Matrix.fromBlocks (0 : Matrix (Fin 3) (Fin 3) ℝ) Bmat Cmat
      (u • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    M5b.charpoly =
      X * (X ^ 2 - C u * X - C (alfvenSpeedSq ρ Bx)) *
        (X ^ 2 - C u * X - C (magSpeedSq ρ Bx By Bz)) := by
  intro Bmat Cmat M5b
  let toPoly : ℝ → ℝ[X] := fun r ↦ Polynomial.C r
  let N1 : Matrix (Fin 3 ⊕ Fin 2) (Fin 3 ⊕ Fin 2) ℝ[X] :=
    Matrix.fromBlocks (1 : Matrix (Fin 3) (Fin 3) ℝ[X]) (0 : Matrix (Fin 3) (Fin 2) ℝ[X])
      (Cmat.map toPoly) ((X : ℝ[X]) • (1 : Matrix (Fin 2) (Fin 2) ℝ[X]))
  let N2 : Matrix (Fin 3 ⊕ Fin 2) (Fin 3 ⊕ Fin 2) ℝ[X] := M5b.charmatrix
  have hN2 : N2 = Matrix.fromBlocks ((X : ℝ[X]) • (1 : Matrix (Fin 3) (Fin 3) ℝ[X]))
      (-Bmat.map toPoly) (-Cmat.map toPoly)
      ((X - C u) • (1 : Matrix (Fin 2) (Fin 2) ℝ[X])) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · by_cases hij : i = j <;> simp [N2, M5b, toPoly, hij]
    · simp [N2, M5b, toPoly]
    · simp [N2, M5b, toPoly]
    · by_cases hij : i = j <;>
        simp [N2, M5b, toPoly, hij, Matrix.smul_apply, smul_eq_mul]
  have hprod : N1 * N2 = Matrix.fromBlocks
      ((X : ℝ[X]) • (1 : Matrix (Fin 3) (Fin 3) ℝ[X])) (-Bmat.map toPoly) 0
      ((X * (X - C u)) • (1 : Matrix (Fin 2) (Fin 2) ℝ[X]) - (Cmat * Bmat).map toPoly) := by
    rw [hN2, Matrix.fromBlocks_multiply]
    congr 1
    · simp
    · simp
    · rw [Matrix.mul_smul, Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul,
        ← smul_neg, ← smul_add, add_neg_cancel, smul_zero]
    · have hCBmul : Cmat.map toPoly * Bmat.map toPoly = (Cmat * Bmat).map toPoly := by
        ext i j; simp [Matrix.mul_apply, toPoly]
      rw [Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_one,
        hCBmul, add_comm, ← sub_eq_add_neg]
  have hdet1 : N1.det = X ^ 2 := by
    rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul, Matrix.det_smul,
      Matrix.det_one, mul_one, Fintype.card_fin]
  have hdet_prod : (N1 * N2).det =
      X ^ 3 * ((X * (X - C u)) • (1 : Matrix (Fin 2) (Fin 2) ℝ[X]) -
        (Cmat * Bmat).map toPoly).det := by
    rw [hprod, Matrix.det_fromBlocks_zero₂₁, Matrix.det_smul, Matrix.det_one, mul_one,
      Fintype.card_fin]
  have hCB := magneticCB_det ρ u Bx By Bz
  have hmul : X ^ 2 * M5b.charpoly =
      X ^ 2 * (X * (X ^ 2 - C u * X - C (alfvenSpeedSq ρ Bx)) *
        (X ^ 2 - C u * X - C (magSpeedSq ρ Bx By Bz))) := by
    have hdet_eq : (N1 * N2).det = N1.det * N2.det := Matrix.det_mul N1 N2
    rw [hdet1, hdet_prod, hCB] at hdet_eq
    have hN2d : N2.det = M5b.charpoly := rfl
    rw [hN2d] at hdet_eq
    calc
      (X : ℝ[X]) ^ 2 * M5b.charpoly
          = (X : ℝ[X]) ^ 3 * ((X ^ 2 - C u * X - C (alfvenSpeedSq ρ Bx)) *
              (X ^ 2 - C u * X - C (magSpeedSq ρ Bx By Bz))) := hdet_eq.symm
      _ = _ := by ring
  exact (isRegular_X_pow 2).left.eq_iff.mp hmul

/-- Characteristic polynomial `X^4 (X^2 - u X - c_a^2) (X^2 - u X - c_B^2)` of `J^B`. -/
theorem charpoly_jacobianMagnetic (ρ u v w Bx By Bz : ℝ) :
    (jacobianMagnetic ρ u v w Bx By Bz).charpoly =
      X ^ 4 * (X ^ 2 - C u * X - C (alfvenSpeedSq ρ Bx)) *
        (X ^ 2 - C u * X - C (magSpeedSq ρ Bx By Bz)) := by
  let J := jacobianMagnetic ρ u v w Bx By Bz
  let perm1 : Fin 2 ⊕ Fin 6 ≃ Fin 8 :=
    { toFun := Sum.elim ![0, 5] ![1, 2, 3, 4, 6, 7]
      invFun := ![Sum.inl 0, Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3,
                  Sum.inl 1, Sum.inr 4, Sum.inr 5]
      left_inv := by intro x; rcases x with x | x <;> fin_cases x <;> rfl
      right_inv := by intro i; fin_cases i <;> rfl }
  have h1 : J.charpoly = (Matrix.reindex perm1.symm perm1.symm J).charpoly :=
    (Matrix.charpoly_reindex perm1.symm J).symm
  let M6 : Matrix (Fin 6) (Fin 6) ℝ :=
    Matrix.of fun i j ↦ J (perm1 (Sum.inr i)) (perm1 (Sum.inr j))
  have hb1 : Matrix.reindex perm1.symm perm1.symm J =
      Matrix.fromBlocks (0 : Matrix (Fin 2) (Fin 2) ℝ) 0
        (Matrix.of fun i j ↦ J (perm1 (Sum.inr i)) (perm1 (Sum.inl j))) M6 := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · fin_cases i <;> fin_cases j <;> simp [J, perm1, jacobianMagnetic_apply]
    · fin_cases i <;> fin_cases j <;> simp [J, perm1, jacobianMagnetic_apply]
    · rfl
    · rfl
  change J.charpoly = _
  rw [h1, hb1, Matrix.charpoly_fromBlocks_zero₁₂, Matrix.charpoly_zero, Fintype.card_fin]
  let perm2 : Fin 5 ⊕ Fin 1 ≃ Fin 6 :=
    { toFun := Sum.elim ![0, 1, 2, 4, 5] ![3]
      invFun := ![Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 0, Sum.inl 3, Sum.inl 4]
      left_inv := by intro x; rcases x with x | x <;> fin_cases x <;> rfl
      right_inv := by intro i; fin_cases i <;> rfl }
  have h2 : M6.charpoly = (Matrix.reindex perm2.symm perm2.symm M6).charpoly :=
    (Matrix.charpoly_reindex perm2.symm M6).symm
  let M5 : Matrix (Fin 5) (Fin 5) ℝ :=
    Matrix.of fun i j ↦ M6 (perm2 (Sum.inl i)) (perm2 (Sum.inl j))
  have hb2 : Matrix.reindex perm2.symm perm2.symm M6 =
      Matrix.fromBlocks M5 0
        (Matrix.of fun i j ↦ M6 (perm2 (Sum.inr i)) (perm2 (Sum.inl j)))
        (0 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · rfl
    · fin_cases i <;> fin_cases j <;> simp [M6, J, perm1, perm2, jacobianMagnetic_apply]
    · rfl
    · fin_cases i; fin_cases j; simp [M6, J, perm1, perm2, jacobianMagnetic_apply]
  rw [h2, hb2, Matrix.charpoly_fromBlocks_zero₁₂, Matrix.charpoly_zero, Fintype.card_fin]
  let Bmat : Matrix (Fin 3) (Fin 2) ℝ := !![By, Bz; -Bx, 0; 0, -Bx]
  let Cmat : Matrix (Fin 2) (Fin 3) ℝ := !![By / ρ, -(Bx / ρ), 0; Bz / ρ, 0, -(Bx / ρ)]
  let e5 : Fin 3 ⊕ Fin 2 ≃ Fin 5 :=
    { toFun := Sum.elim ![0, 1, 2] ![3, 4]
      invFun := ![Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 0, Sum.inr 1]
      left_inv := by intro x; rcases x with x | x <;> fin_cases x <;> rfl
      right_inv := by intro i; fin_cases i <;> rfl }
  have hM5 : M5.charpoly = (Matrix.reindex e5.symm e5.symm M5).charpoly :=
    (Matrix.charpoly_reindex e5.symm M5).symm
  have hb5 : Matrix.reindex e5.symm e5.symm M5 =
      Matrix.fromBlocks 0 Bmat Cmat (u • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      fin_cases i <;> fin_cases j <;>
      simp [M5, M6, J, perm1, perm2, e5, Bmat, Cmat, jacobianMagnetic_apply]
  rw [hM5, hb5, magneticM5b_charpoly ρ u Bx By Bz]
  ring

/-- Eigenvalues of `J^B` (`main.tex`, lines 659–662). -/
theorem isRoot_charpoly_jacobianMagnetic_iff {ρ : ℝ} (hρ : 0 ≤ ρ) (u v w Bx By Bz lam : ℝ) :
    (jacobianMagnetic ρ u v w Bx By Bz).charpoly.IsRoot lam ↔
      lam = 0 ∨
      lam = (u + Real.sqrt (u ^ 2 + 4 * alfvenSpeedSq ρ Bx)) / 2 ∨
      lam = (u - Real.sqrt (u ^ 2 + 4 * alfvenSpeedSq ρ Bx)) / 2 ∨
      lam = (u + Real.sqrt (u ^ 2 + 4 * magSpeedSq ρ Bx By Bz)) / 2 ∨
      lam = (u - Real.sqrt (u ^ 2 + 4 * magSpeedSq ρ Bx By Bz)) / 2 := by
  have hca : 0 ≤ u ^ 2 + 4 * alfvenSpeedSq ρ Bx := by
    have := alfvenSpeedSq_nonneg hρ Bx
    linarith [sq_nonneg u]
  have hcb : 0 ≤ u ^ 2 + 4 * magSpeedSq ρ Bx By Bz := by
    have := magSpeedSq_nonneg hρ Bx By Bz
    linarith [sq_nonneg u]
  have hsq_ca : Real.sqrt (u ^ 2 + 4 * alfvenSpeedSq ρ Bx) ^ 2 =
      u ^ 2 + 4 * alfvenSpeedSq ρ Bx :=
    Real.sq_sqrt hca
  have hsq_cb : Real.sqrt (u ^ 2 + 4 * magSpeedSq ρ Bx By Bz) ^ 2 =
      u ^ 2 + 4 * magSpeedSq ρ Bx By Bz :=
    Real.sq_sqrt hcb
  rw [charpoly_jacobianMagnetic, Polynomial.IsRoot.def]
  simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C]
  have hfac1 : lam ^ 2 - u * lam - alfvenSpeedSq ρ Bx =
      (lam - (u + Real.sqrt (u ^ 2 + 4 * alfvenSpeedSq ρ Bx)) / 2) *
      (lam - (u - Real.sqrt (u ^ 2 + 4 * alfvenSpeedSq ρ Bx)) / 2) := by
    symm
    calc
      (lam - (u + Real.sqrt (u ^ 2 + 4 * alfvenSpeedSq ρ Bx)) / 2) *
          (lam - (u - Real.sqrt (u ^ 2 + 4 * alfvenSpeedSq ρ Bx)) / 2)
        = lam ^ 2 - u * lam +
            (u ^ 2 - Real.sqrt (u ^ 2 + 4 * alfvenSpeedSq ρ Bx) ^ 2) / 4 := by ring
      _ = lam ^ 2 - u * lam - alfvenSpeedSq ρ Bx := by rw [hsq_ca]; ring
  have hfac2 : lam ^ 2 - u * lam - magSpeedSq ρ Bx By Bz =
      (lam - (u + Real.sqrt (u ^ 2 + 4 * magSpeedSq ρ Bx By Bz)) / 2) *
      (lam - (u - Real.sqrt (u ^ 2 + 4 * magSpeedSq ρ Bx By Bz)) / 2) := by
    symm
    calc
      (lam - (u + Real.sqrt (u ^ 2 + 4 * magSpeedSq ρ Bx By Bz)) / 2) *
          (lam - (u - Real.sqrt (u ^ 2 + 4 * magSpeedSq ρ Bx By Bz)) / 2)
        = lam ^ 2 - u * lam +
            (u ^ 2 - Real.sqrt (u ^ 2 + 4 * magSpeedSq ρ Bx By Bz) ^ 2) / 4 := by ring
      _ = lam ^ 2 - u * lam - magSpeedSq ρ Bx By Bz := by rw [hsq_cb]; ring
  rw [hfac1, hfac2, mul_eq_zero, mul_eq_zero, pow_eq_zero_iff (by norm_num),
    mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero, sub_eq_zero, sub_eq_zero]
  tauto

end SubsystemCharpoly

/-! ## 2. Sub-System Eigenspace Dimensions (Geometric Multiplicities, §2.3) -/

section SubsystemEigenspaces

private theorem jacobianAdvective_mulVec (u v w : ℝ) (x : Fin 8 → ℝ) :
    jacobianAdvective u v w *ᵥ x =
      ![x 1,
        -(u ^ 2) * x 0 + 2 * u * x 1,
        -(u * v) * x 0 + v * x 1 + u * x 2,
        -(u * w) * x 0 + w * x 1 + u * x 3,
        -(u * (u ^ 2 + v ^ 2 + w ^ 2)) * x 0 +
          (u ^ 2 + (1 / 2 : ℝ) * (u ^ 2 + v ^ 2 + w ^ 2)) * x 1 +
          u * v * x 2 + u * w * x 3,
        0, 0, 0] := by
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_eight, jacobianAdvective_apply]

private theorem jacobianPressure_mulVec (ρ u v w p e Bx By Bz dp_dρ dp_de : ℝ)
    (x : Fin 8 → ℝ) :
    jacobianPressure ρ u v w p e Bx By Bz dp_dρ dp_de *ᵥ x =
      let κ := (1 / 2 : ℝ) * (u ^ 2 + v ^ 2 + w ^ 2)
      let dpU0 := dp_dρ + dp_de * (κ - e) / ρ
      let h := e + p / ρ
      let c := 1 + dp_de / ρ
      ![0,
        dpU0 * x 0 - (dp_de * u / ρ) * x 1 - (dp_de * v / ρ) * x 2 -
          (dp_de * w / ρ) * x 3 + (dp_de / ρ) * x 4 - (dp_de * Bx / ρ) * x 5 -
          (dp_de * By / ρ) * x 6 - (dp_de * Bz / ρ) * x 7,
        0,
        0,
        u * (κ - h + dpU0) * x 0 + (h - u ^ 2 * c) * x 1 - (u * v * c) * x 2 -
          (u * w * c) * x 3 + (u * c) * x 4 - (u * Bx * c) * x 5 -
          (u * By * c) * x 6 - (u * Bz * c) * x 7,
        0, 0, 0] := by
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_eight, jacobianPressure_apply] <;>
    ring

private theorem jacobianMagnetic_mulVec (ρ u v w Bx By Bz : ℝ) (x : Fin 8 → ℝ) :
    jacobianMagnetic ρ u v w Bx By Bz *ᵥ x =
      ![0,
        -Bx * x 5 + By * x 6 + Bz * x 7,
        -By * x 5 - Bx * x 6,
        -Bz * x 5 - Bx * x 7,
        -(((By ^ 2 + Bz ^ 2) * u - Bx * By * v - Bx * Bz * w) / ρ) * x 0 +
          ((By ^ 2 + Bz ^ 2) / ρ) * x 1 - (Bx * By / ρ) * x 2 - (Bx * Bz / ρ) * x 3 -
          (By * v + Bz * w) * x 5 + (2 * By * u - Bx * v) * x 6 + (2 * Bz * u - Bx * w) * x 7,
        0,
        -((u * By - v * Bx) / ρ) * x 0 + (By / ρ) * x 1 - (Bx / ρ) * x 2 - v * x 5 + u * x 6,
        -((u * Bz - w * Bx) / ρ) * x 0 + (Bz / ρ) * x 1 - (Bx / ρ) * x 3 - w * x 5 +
          u * x 7] := by
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_eight, jacobianMagnetic_apply] <;>
    ring

/-- When `u ≠ 0`, `λ^c = 0` for `J^c` has full geometric multiplicity `4` (matching algebraic
multiplicity `4` in `charpoly_jacobianAdvective`, repairing the claim at `main.tex:625-626`
that `λ^c = 0` is defective). -/
theorem finrank_ker_jacobianAdvective {u : ℝ} (hu : u ≠ 0) (v w : ℝ) :
    Module.finrank ℝ (LinearMap.ker (jacobianAdvective u v w).mulVecLin) = 4 := by
  let e : LinearMap.ker (jacobianAdvective u v w).mulVecLin ≃ₗ[ℝ] (ℝ × ℝ × ℝ × ℝ) :=
    { toFun := fun x ↦ (x.1 4, x.1 5, x.1 6, x.1 7)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun y ↦ ⟨![0, 0, 0, 0, y.1, y.2.1, y.2.2.1, y.2.2.2], by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, jacobianAdvective_mulVec]
        ext i
        fin_cases i <;> simp⟩
      left_inv := by
        intro x
        have hx := x.2
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, jacobianAdvective_mulVec] at hx
        have hx0 : x.1 1 = 0 := congrFun hx 0
        have hx1 : -(u ^ 2) * x.1 0 + 2 * u * x.1 1 = 0 := congrFun hx 1
        have hx2 : -(u * v) * x.1 0 + v * x.1 1 + u * x.1 2 = 0 := congrFun hx 2
        have hx3 : -(u * w) * x.1 0 + w * x.1 1 + u * x.1 3 = 0 := congrFun hx 3
        have h1 : x.1 1 = 0 := hx0
        have h0 : x.1 0 = 0 := by
          have hx1' : u ^ 2 * x.1 0 = 0 := by rw [h1] at hx1; linear_combination -hx1
          exact (mul_eq_zero.mp hx1').resolve_left (pow_ne_zero 2 hu)
        have h2 : x.1 2 = 0 := by
          rw [h0, h1] at hx2
          simp only [mul_zero, add_zero, zero_add] at hx2
          exact (mul_eq_zero.mp hx2).resolve_left hu
        have h3 : x.1 3 = 0 := by
          rw [h0, h1] at hx3
          simp only [mul_zero, add_zero, zero_add] at hx3
          exact (mul_eq_zero.mp hx3).resolve_left hu
        apply Subtype.ext
        ext i
        fin_cases i <;> simp [h0, h1, h2, h3]
      right_inv := fun _ ↦ rfl }
  rw [LinearEquiv.finrank_eq e]
  norm_num [Module.finrank_prod, Module.finrank_self]

/-- When `u ≠ 0`, `λ^c = u` for `J^c` has geometric multiplicity `3 < 4`, making `J^c` defective
(weakly hyperbolic, repairing the eigenvalue label in `main.tex:625-626`). -/
theorem finrank_ker_jacobianAdvective_sub_u {u : ℝ} (hu : u ≠ 0) (v w : ℝ) :
    Module.finrank ℝ
      (LinearMap.ker (jacobianAdvective u v w - u • (1 : Matrix (Fin 8) (Fin 8) ℝ)).mulVecLin) =
      3 := by
  let J := jacobianAdvective u v w - u • (1 : Matrix (Fin 8) (Fin 8) ℝ)
  have hmulVec : ∀ x : Fin 8 → ℝ, J *ᵥ x =
      ![x 1 - u * x 0,
        -(u ^ 2) * x 0 + u * x 1,
        -(u * v) * x 0 + v * x 1,
        -(u * w) * x 0 + w * x 1,
        -(u * (u ^ 2 + v ^ 2 + w ^ 2)) * x 0 +
          (u ^ 2 + (1 / 2 : ℝ) * (u ^ 2 + v ^ 2 + w ^ 2)) * x 1 +
          u * v * x 2 + u * w * x 3 - u * x 4,
        -(u * x 5), -(u * x 6), -(u * x 7)] := by
    intro x
    simp only [J, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      jacobianAdvective_mulVec]
    ext i
    fin_cases i <;> (simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.reduceFinMk,
      Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; first | done | ring)
  let e : LinearMap.ker J.mulVecLin ≃ₗ[ℝ] (ℝ × ℝ × ℝ) :=
    { toFun := fun x ↦ (x.1 0, x.1 2, x.1 3)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun y ↦ ⟨![y.1, u * y.1, y.2.1, y.2.2,
          (1 / 2 : ℝ) * (u ^ 2 - v ^ 2 - w ^ 2) * y.1 + v * y.2.1 + w * y.2.2, 0, 0, 0], by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hmulVec]
        ext i
        fin_cases i <;> simp <;> ring⟩
      left_inv := by
        intro x
        have hx := x.2
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hmulVec] at hx
        have hr0 : x.1 1 - u * x.1 0 = 0 := congrFun hx 0
        have hr4 :
            -(u * (u ^ 2 + v ^ 2 + w ^ 2)) * x.1 0 +
              (u ^ 2 + (1 / 2 : ℝ) * (u ^ 2 + v ^ 2 + w ^ 2)) * x.1 1 +
              u * v * x.1 2 + u * w * x.1 3 - u * x.1 4 = 0 := congrFun hx 4
        have hr5 : -(u * x.1 5) = 0 := congrFun hx 5
        have hr6 : -(u * x.1 6) = 0 := congrFun hx 6
        have hr7 : -(u * x.1 7) = 0 := congrFun hx 7
        have h1 : x.1 1 = u * x.1 0 := by linarith
        have h5 : x.1 5 = 0 := (mul_eq_zero.mp (neg_eq_zero.mp hr5)).resolve_left hu
        have h6 : x.1 6 = 0 := (mul_eq_zero.mp (neg_eq_zero.mp hr6)).resolve_left hu
        have h7 : x.1 7 = 0 := (mul_eq_zero.mp (neg_eq_zero.mp hr7)).resolve_left hu
        have h4 : x.1 4 = (1 / 2 : ℝ) * (u ^ 2 - v ^ 2 - w ^ 2) * x.1 0 +
            v * x.1 2 + w * x.1 3 := by
          have hmul : u * (x.1 4 - ((1 / 2 : ℝ) * (u ^ 2 - v ^ 2 - w ^ 2) * x.1 0 +
              v * x.1 2 + w * x.1 3)) = 0 := by
            rw [h1] at hr4
            linear_combination -hr4
          have hdiff := (mul_eq_zero.mp hmul).resolve_left hu
          linarith
        apply Subtype.ext
        ext i
        fin_cases i <;> simp [h1, h4, h5, h6, h7]
      right_inv := fun _ ↦ rfl }
  rw [LinearEquiv.finrank_eq e]
  norm_num [Module.finrank_prod, Module.finrank_self]

/-- When `u = 0`, `λ^c = 0` has algebraic multiplicity `8` but geometric multiplicity `7`, so
`J^c` remains defective for all velocity vectors `(u, v, w)`. -/
theorem finrank_ker_jacobianAdvective_zero (v w : ℝ) :
    Module.finrank ℝ (LinearMap.ker (jacobianAdvective 0 v w).mulVecLin) = 7 := by
  let e : LinearMap.ker (jacobianAdvective 0 v w).mulVecLin ≃ₗ[ℝ] (Fin 7 → ℝ) :=
    { toFun := fun x ↦ ![x.1 0, x.1 2, x.1 3, x.1 4, x.1 5, x.1 6, x.1 7]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> rfl
      invFun := fun y ↦ ⟨![y 0, 0, y 1, y 2, y 3, y 4, y 5, y 6], by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, jacobianAdvective_mulVec]
        ext i
        fin_cases i <;> simp⟩
      left_inv := by
        intro x
        have hx := x.2
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, jacobianAdvective_mulVec] at hx
        have hr0 : x.1 1 = 0 := congrFun hx 0
        apply Subtype.ext
        ext i
        fin_cases i <;> simp [hr0]
      right_inv := fun y ↦ by ext i; fin_cases i <;> rfl }
  rw [LinearEquiv.finrank_eq e, Module.finrank_fin_fun]

/-- When `ρ ≠ 0` and `(e + p / ρ) * dp_de ≠ 0`, `λ^p = 0` for `J^p` has full geometric
multiplicity `6` (`main.tex`, lines 644–646). -/
theorem finrank_ker_jacobianPressure {ρ u v w p e Bx By Bz dp_dρ dp_de : ℝ}
    (hρ : ρ ≠ 0) (hh : (e + p / ρ) * dp_de ≠ 0) :
    Module.finrank ℝ
      (LinearMap.ker (jacobianPressure ρ u v w p e Bx By Bz dp_dρ dp_de).mulVecLin) = 6 := by
  let J := jacobianPressure ρ u v w p e Bx By Bz dp_dρ dp_de
  have hh0 : e + p / ρ ≠ 0 := left_ne_zero_of_mul hh
  have hde0 : dp_de ≠ 0 := right_ne_zero_of_mul hh
  have her : e * ρ + p ≠ 0 := by
    intro h
    apply hh0
    have heq : e + p / ρ = (e * ρ + p) / ρ := by field_simp
    rw [h, zero_div] at heq
    exact heq
  have hre : ρ * e + p ≠ 0 := by simpa [mul_comm] using her
  let κ := (1 / 2 : ℝ) * (u ^ 2 + v ^ 2 + w ^ 2)
  let dpU0 := dp_dρ + dp_de * (κ - e) / ρ
  let α := (p / ρ + ρ * dp_dρ / dp_de) / (e + p / ρ)
  let x1Fn (x0 : ℝ) := α * u * x0
  let x4Fn (x0 x2 x3 x5 x6 x7 : ℝ) :=
    -(ρ / dp_de) * dpU0 * x0 + u * x1Fn x0 + v * x2 + w * x3 + Bx * x5 + By * x6 + Bz * x7
  let e' : LinearMap.ker J.mulVecLin ≃ₗ[ℝ] ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :=
    { toFun := fun x ↦ ((x.1 0, x.1 2, x.1 3), (x.1 5, x.1 6, x.1 7))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun y ↦
        ⟨![y.1.1, x1Fn y.1.1, y.1.2.1, y.1.2.2,
          x4Fn y.1.1 y.1.2.1 y.1.2.2 y.2.1 y.2.2.1 y.2.2.2,
          y.2.1, y.2.2.1, y.2.2.2], by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, jacobianPressure_mulVec]
        ext i
        fin_cases i <;> simp
        · dsimp [x4Fn, x1Fn, dpU0, κ]; field_simp [hρ, hde0]; ring
        · dsimp [x4Fn, x1Fn, α, dpU0, κ]; field_simp [hρ, hde0, hre]; ring⟩
      left_inv := by
        intro x
        have hx := x.2
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, jacobianPressure_mulVec] at hx
        let h := e + p / ρ
        let c := 1 + dp_de / ρ
        have hr1 :
            dpU0 * x.1 0 - (dp_de * u / ρ) * x.1 1 - (dp_de * v / ρ) * x.1 2 -
              (dp_de * w / ρ) * x.1 3 + (dp_de / ρ) * x.1 4 - (dp_de * Bx / ρ) * x.1 5 -
              (dp_de * By / ρ) * x.1 6 - (dp_de * Bz / ρ) * x.1 7 = 0 := congrFun hx 1
        have hr4 :
            u * (κ - h + dpU0) * x.1 0 + (h - u ^ 2 * c) * x.1 1 - (u * v * c) * x.1 2 -
              (u * w * c) * x.1 3 + (u * c) * x.1 4 - (u * Bx * c) * x.1 5 -
              (u * By * c) * x.1 6 - (u * Bz * c) * x.1 7 = 0 := congrFun hx 4
        have hx1 : x.1 1 = x1Fn (x.1 0) := by
          have hlin : (dp_de / ρ) * (e + p / ρ) * (x.1 1 - x1Fn (x.1 0)) =
              (dp_de / ρ) * (u * (κ - h + dpU0) * x.1 0 + (h - u ^ 2 * c) * x.1 1 -
                (u * v * c) * x.1 2 - (u * w * c) * x.1 3 + (u * c) * x.1 4 -
                (u * Bx * c) * x.1 5 - (u * By * c) * x.1 6 - (u * Bz * c) * x.1 7) -
              (u * (1 + dp_de / ρ)) * (dpU0 * x.1 0 - (dp_de * u / ρ) * x.1 1 -
                (dp_de * v / ρ) * x.1 2 - (dp_de * w / ρ) * x.1 3 + (dp_de / ρ) * x.1 4 -
                (dp_de * Bx / ρ) * x.1 5 - (dp_de * By / ρ) * x.1 6 -
                (dp_de * Bz / ρ) * x.1 7) := by
            dsimp [x1Fn, α, dpU0, κ, h, c]
            field_simp [hρ, hde0, her]
            ring
          rw [hr4, hr1, mul_zero, mul_zero, sub_zero] at hlin
          have hsub := (mul_eq_zero.mp hlin).resolve_left
            (mul_ne_zero (div_ne_zero hde0 hρ) hh0)
          linarith
        have hx4 : x.1 4 = x4Fn (x.1 0) (x.1 2) (x.1 3) (x.1 5) (x.1 6) (x.1 7) := by
          have hcomb : (dp_de / ρ) *
              (x.1 4 - x4Fn (x.1 0) (x.1 2) (x.1 3) (x.1 5) (x.1 6) (x.1 7)) = 0 := by
            dsimp [x4Fn, dpU0, κ] at hr1 ⊢
            rw [← hx1]
            field_simp [hρ, hde0] at hr1 ⊢
            linear_combination hr1
          have hdp : dp_de / ρ ≠ 0 := div_ne_zero hde0 hρ
          have hsub := (mul_eq_zero.mp hcomb).resolve_left hdp
          linarith
        apply Subtype.ext
        ext i
        fin_cases i <;> simp [hx1, hx4]
      right_inv := fun _ ↦ rfl }
  rw [LinearEquiv.finrank_eq e']
  norm_num [Module.finrank_prod, Module.finrank_self]

/-- When `ρ ≠ 0` and `Bx ≠ 0`, `λ^B = 0` for `J^B` has geometric multiplicity `3` versus
algebraic multiplicity `4`, so only `1` eigenvector is missing (repairing the claim of `2`
missing eigenvectors at `main.tex:663-664`). -/
theorem finrank_ker_jacobianMagnetic_of_Bx_ne_zero {ρ : ℝ} (hρ : ρ ≠ 0) (u v w : ℝ)
    {Bx : ℝ} (hBx : Bx ≠ 0) (By Bz : ℝ) :
    Module.finrank ℝ (LinearMap.ker (jacobianMagnetic ρ u v w Bx By Bz).mulVecLin) = 3 := by
  let J := jacobianMagnetic ρ u v w Bx By Bz
  let e : LinearMap.ker J.mulVecLin ≃ₗ[ℝ] (ℝ × ℝ × ℝ) :=
    { toFun := fun x ↦ (x.1 0, (x.1 1 - u * x.1 0) / Bx, x.1 4)
      map_add' := fun x y ↦ by
        refine Prod.ext (by simp) (Prod.ext ?_ (by simp))
        simp [Pi.add_apply]; ring
      map_smul' := fun c x ↦ by
        refine Prod.ext (by simp) (Prod.ext ?_ (by simp))
        simp [Pi.smul_apply, smul_eq_mul]; ring
      invFun := fun y ↦ ⟨![y.1, u * y.1 + Bx * y.2.1, v * y.1 + By * y.2.1,
          w * y.1 + Bz * y.2.1, y.2.2, 0, 0, 0], by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, jacobianMagnetic_mulVec]
        ext i
        fin_cases i <;>
          (simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.reduceFinMk, Matrix.cons_val,
            Pi.zero_apply, mul_zero, sub_zero];
           first | done | ring)⟩
      left_inv := by
        intro x
        have hx := x.2
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, jacobianMagnetic_mulVec] at hx
        have hr1 : -Bx * x.1 5 + By * x.1 6 + Bz * x.1 7 = 0 := congrFun hx 1
        have hr2 : -By * x.1 5 - Bx * x.1 6 = 0 := congrFun hx 2
        have hr3 : -Bz * x.1 5 - Bx * x.1 7 = 0 := congrFun hx 3
        have hr6 : -((u * By - v * Bx) / ρ) * x.1 0 + (By / ρ) * x.1 1 - (Bx / ρ) * x.1 2 -
            v * x.1 5 + u * x.1 6 = 0 := congrFun hx 6
        have hr7 : -((u * Bz - w * Bx) / ρ) * x.1 0 + (Bz / ρ) * x.1 1 - (Bx / ρ) * x.1 3 -
            w * x.1 5 + u * x.1 7 = 0 := congrFun hx 7
        have hBsq_pos : 0 < Bx ^ 2 + By ^ 2 + Bz ^ 2 := by
          nlinarith [sq_pos_of_ne_zero hBx, sq_nonneg By, sq_nonneg Bz]
        have h5 : x.1 5 = 0 := by
          have hmul : (Bx ^ 2 + By ^ 2 + Bz ^ 2) * x.1 5 = 0 := by
            linear_combination -Bx * hr1 - By * hr2 - Bz * hr3
          exact (mul_eq_zero.mp hmul).resolve_left hBsq_pos.ne'
        have h6 : x.1 6 = 0 := by
          rw [h5] at hr2
          have : -(Bx * x.1 6) = 0 := by linarith
          exact (mul_eq_zero.mp (neg_eq_zero.mp this)).resolve_left hBx
        have h7 : x.1 7 = 0 := by
          rw [h5] at hr3
          have : -(Bx * x.1 7) = 0 := by linarith
          exact (mul_eq_zero.mp (neg_eq_zero.mp this)).resolve_left hBx
        have h1 : u * x.1 0 + Bx * ((x.1 1 - u * x.1 0) / Bx) = x.1 1 := by
          field_simp; ring
        have h2 : v * x.1 0 + By * ((x.1 1 - u * x.1 0) / Bx) = x.1 2 := by
          rw [h5, h6] at hr6
          have hdiff : x.1 2 - (v * x.1 0 + By * ((x.1 1 - u * x.1 0) / Bx)) = 0 := by
            field_simp [hρ, hBx] at hr6 ⊢
            linear_combination -hr6
          linarith
        have h3 : w * x.1 0 + Bz * ((x.1 1 - u * x.1 0) / Bx) = x.1 3 := by
          rw [h5, h7] at hr7
          have hdiff : x.1 3 - (w * x.1 0 + Bz * ((x.1 1 - u * x.1 0) / Bx)) = 0 := by
            field_simp [hρ, hBx] at hr7 ⊢
            linear_combination -hr7
          linarith
        apply Subtype.ext
        ext i
        fin_cases i <;> simp [h1, h2, h3, h5, h6, h7]
      right_inv := by
        intro y
        refine Prod.ext rfl (Prod.ext ?_ rfl)
        dsimp; field_simp; ring }
  rw [LinearEquiv.finrank_eq e]
  norm_num [Module.finrank_prod, Module.finrank_self]

/-- When `ρ ≠ 0`, `Bx = 0`, `u ≠ 0`, and `(By, Bz) ≠ (0, 0)`, `λ^B = 0` for `J^B` has geometric
multiplicity `4` versus algebraic multiplicity `5` — again missing only `1` eigenvector (further
confirming the §2.3 repair). -/
theorem finrank_ker_jacobianMagnetic_of_Bx_eq_zero {ρ u : ℝ} (hρ : ρ ≠ 0) (hu : u ≠ 0)
    (v w : ℝ) {By Bz : ℝ} (hBT : By ≠ 0 ∨ Bz ≠ 0) :
    Module.finrank ℝ (LinearMap.ker (jacobianMagnetic ρ u v w 0 By Bz).mulVecLin) = 4 := by
  let J := jacobianMagnetic ρ u v w 0 By Bz
  let e : LinearMap.ker J.mulVecLin ≃ₗ[ℝ] (ℝ × ℝ × ℝ × ℝ) :=
    { toFun := fun x ↦ (x.1 0, x.1 2, x.1 3, x.1 4)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun y ↦ ⟨![y.1, u * y.1, y.2.1, y.2.2.1, y.2.2.2, 0, 0, 0], by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, jacobianMagnetic_mulVec]
        ext i
        fin_cases i <;>
          (simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.reduceFinMk, Matrix.cons_val,
            Pi.zero_apply, mul_zero, zero_mul, neg_zero, sub_zero, add_zero];
           first | done | ring)⟩
      left_inv := by
        intro x
        have hx := x.2
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, jacobianMagnetic_mulVec] at hx
        have hr1 : -(0 : ℝ) * x.1 5 + By * x.1 6 + Bz * x.1 7 = 0 := congrFun hx 1
        have hr2 : -By * x.1 5 - 0 * x.1 6 = 0 := congrFun hx 2
        have hr3 : -Bz * x.1 5 - 0 * x.1 7 = 0 := congrFun hx 3
        have hr6 : -((u * By - v * 0) / ρ) * x.1 0 + (By / ρ) * x.1 1 - (0 / ρ) * x.1 2 -
            v * x.1 5 + u * x.1 6 = 0 := congrFun hx 6
        have hr7 : -((u * Bz - w * 0) / ρ) * x.1 0 + (Bz / ρ) * x.1 1 - (0 / ρ) * x.1 3 -
            w * x.1 5 + u * x.1 7 = 0 := congrFun hx 7
        have hBTsq : 0 < By ^ 2 + Bz ^ 2 := by
          rcases hBT with hBy | hBz
          · nlinarith [sq_pos_of_ne_zero hBy, sq_nonneg Bz]
          · nlinarith [sq_pos_of_ne_zero hBz, sq_nonneg By]
        have h5 : x.1 5 = 0 := by
          rcases hBT with hBy | hBz
          · have hmul : By * x.1 5 = 0 := by linear_combination -hr2
            exact (mul_eq_zero.mp hmul).resolve_left hBy
          · have hmul : Bz * x.1 5 = 0 := by linear_combination -hr3
            exact (mul_eq_zero.mp hmul).resolve_left hBz
        have h1 : x.1 1 = u * x.1 0 := by
          have hmul : (By ^ 2 + Bz ^ 2) * (x.1 1 - u * x.1 0) = 0 := by
            rw [h5] at hr6 hr7
            field_simp [hρ] at hr6 hr7 ⊢
            linear_combination By * hr6 + Bz * hr7 - u * ρ * hr1
          have hdiff := (mul_eq_zero.mp hmul).resolve_left hBTsq.ne'
          linarith
        have h6 : x.1 6 = 0 := by
          rw [h1, h5] at hr6
          have hmul : (u * ρ) * x.1 6 = 0 := by
            field_simp [hρ] at hr6 ⊢
            linear_combination hr6
          exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hu hρ)
        have h7 : x.1 7 = 0 := by
          rw [h1, h5] at hr7
          have hmul : (u * ρ) * x.1 7 = 0 := by
            field_simp [hρ] at hr7 ⊢
            linear_combination hr7
          exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hu hρ)
        apply Subtype.ext
        ext i
        fin_cases i <;> simp [h1, h5, h6, h7]
      right_inv := fun _ ↦ rfl }
  rw [LinearEquiv.finrank_eq e]
  norm_num [Module.finrank_prod, Module.finrank_self]

/-- Explicit `§2.3` counterexample (`main.tex:625-626`): when `u ≠ 0`, `λ^c = 0` has full
geometric multiplicity `4` (no missing eigenvector at `0`), whereas `λ^c = u` misses `1`
eigenvector (`finrank = 3 < 4`). -/
theorem advectiveSub_eigenspace_at_zero_counterexample :
    ∃ (u v w : ℝ), u ≠ 0 ∧
      (jacobianAdvective u v w).charpoly = X ^ 4 * (X - C u) ^ 4 ∧
      Module.finrank ℝ (LinearMap.ker (jacobianAdvective u v w).mulVecLin) = 4 ∧
      Module.finrank ℝ
        (LinearMap.ker (jacobianAdvective u v w - u • (1 : Matrix (Fin 8) (Fin 8) ℝ)).mulVecLin) =
        3 :=
  ⟨1, 0, 0, one_ne_zero, charpoly_jacobianAdvective 1 0 0,
    finrank_ker_jacobianAdvective one_ne_zero 0 0,
    finrank_ker_jacobianAdvective_sub_u one_ne_zero 0 0⟩

/-- Explicit `§2.3` counterexample (`main.tex:663-664`): on a physical state `0 < ρ, Bx ≠ 0`,
`λ^B = 0` has geometric multiplicity `3` vs algebraic multiplicity `4`, missing `1` eigenvector
rather than `2`. -/
theorem magneticSub_eigenspace_at_zero_counterexample :
    ∃ (ρ u v w Bx By Bz : ℝ), 0 < ρ ∧ Bx ≠ 0 ∧
      Module.finrank ℝ (LinearMap.ker (jacobianMagnetic ρ u v w Bx By Bz).mulVecLin) = 3 :=
  ⟨1, 1, 0, 0, 1, 0, 0, one_pos, one_ne_zero,
    finrank_ker_jacobianMagnetic_of_Bx_ne_zero one_ne_zero 1 0 0 one_ne_zero 0 0⟩

end SubsystemEigenspaces

end Papers.arxiv_2608_15837
