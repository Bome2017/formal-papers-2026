module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saikat Panja, Ayon Roy, Anupam Singh,
   "Lifting solutions of polynomial equations on matrices over field to complete local principal
   ideal rings", arXiv:2602.04576v1, https://arxiv.org/abs/2602.04576v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_04576.MultivariateLifting
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Data.ZMod.Basic

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Worked Examples and Non-Lifting Counterexample (`arXiv:2602.04576`)

This module formalizes the worked lifting examples and non-lifting counterexample from Sections 1
and 2 of `arXiv:2602.04576`:

- `example_padic_five_lift` and `example_padic_five_concrete_lift`: the Section 2 multivariable
  lifting example over $\widehat{\mathscr{O}} = \mathbb{Z}_5$ with
  $A = \mathrm{diag}(0, 9) \in \mathrm{M}_2(\mathbb{Z}_5)$,
  $F(x, y) = xy + y^2 \in \mathbb{Z}_5[x, y]$, residue solution
  $\widetilde{B}_1 = \mathrm{diag}(4, 0)$, $\widetilde{B}_2 = \mathrm{diag}(1, 2)$, and lifted
  commuting solution $B_1 = \mathrm{diag}(-1, 2^{-1} \cdot 5)$, $B_2 = \mathrm{diag}(1, 2)$.
- `example_padic_five_univariate_lift`: a concrete non-vacuity witness for the univariate lifting
  theorem `theorem_lift_univariate` over $\mathbb{Z}_5$ with $A = \mathrm{diag}(0, 9)$,
  $F(x) = x^3 + 3x^2 + 3x + 3$, and $\widetilde{B} = \mathrm{diag}(1, 2)$.
- `example_zmod9_no_square_root`: the Section 1 non-lifting example over
  $\mathscr{R} = \mathbb{Z}/9\mathbb{Z}$ showing that
  $\widetilde{B} = \bigl(\begin{smallmatrix} 0 & 1 \\ 2 & 0 \end{smallmatrix}\bigr)
  \in \mathrm{M}_2(\mathbb{F}_3)$ squares to $\overline{A}$ for
  $A = \bigl(\begin{smallmatrix} 5 & 0 \\ 0 & 2 \end{smallmatrix}\bigr)
  \in \mathrm{M}_2(\mathbb{Z}/9\mathbb{Z})$, yet no
  $B \in \mathrm{M}_2(\mathbb{Z}/9\mathbb{Z})$ satisfies $B^2 = A$.

## Source correspondence

- `sec-intro.tex` (Section 1, lines 13–29): non-lifting square-root
  example over $\mathbb{Z}/9\mathbb{Z}$.
- `sec-res.tex` (Section 2, lines 320–345): $5$-adic multivariable
  lifting example.
-/

@[expose] public section

namespace Papers.arxiv_2602_04576

open Polynomial MvPolynomial IsLocalRing

section DiagMatrixHelpers

private theorem diag_mul_diag {R : Type*} [CommRing R] (a b c d : R) :
    (!![a, 0; 0, b] : Matrix (Fin 2) (Fin 2) R) * !![c, 0; 0, d] = !![a * c, 0; 0, b * d] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private theorem diag_add_diag {R : Type*} [CommRing R] (a b c d : R) :
    (!![a, 0; 0, b] : Matrix (Fin 2) (Fin 2) R) + !![c, 0; 0, d] = !![a + c, 0; 0, b + d] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private theorem smul_diag {R : Type*} [CommRing R] (r a b : R) :
    r • (!![a, 0; 0, b] : Matrix (Fin 2) (Fin 2) R) = !![r * a, 0; 0, r * b] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private theorem algebraMap_diag {R : Type*} [CommRing R] (r : R) :
    algebraMap R (Matrix (Fin 2) (Fin 2) R) r = !![r, 0; 0, r] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.algebraMap_eq_diagonal]

private theorem diag_sq {R : Type*} [CommRing R] (a b : R) :
    (!![a, 0; 0, b] : Matrix (Fin 2) (Fin 2) R) ^ 2 = !![a ^ 2, 0; 0, b ^ 2] := by
  rw [sq, diag_mul_diag, sq, sq]

private theorem diag_cube {R : Type*} [CommRing R] (a b : R) :
    (!![a, 0; 0, b] : Matrix (Fin 2) (Fin 2) R) ^ 3 = !![a ^ 3, 0; 0, b ^ 3] := by
  rw [pow_succ, diag_sq, diag_mul_diag, ← pow_succ, ← pow_succ]

private theorem residueMatrix_diag {O : Type*} [CommRing O] [IsLocalRing O] (a b : O) :
    residueMatrix O 2 !![a, 0; 0, b] = !![residue O a, 0; 0, residue O b] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [residueMatrix_apply]

end DiagMatrixHelpers

section PadicFiveExamples

local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

private theorem padicFive_not_mem_maximalIdeal_of_toZModOne_ne {x : ℤ_[5]}
    (hx : PadicInt.toZModPow 1 x ≠ 0) : IsUnit x := by
  rw [← IsLocalRing.notMem_maximalIdeal, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton]
  rintro ⟨z, hz⟩
  have hz1 := congr_arg (PadicInt.toZModPow 1) hz
  have h5 : PadicInt.toZModPow 1 ((5 : ℕ) : ℤ_[5]) = 0 := by
    rw [map_natCast]
    rfl
  rw [map_mul, h5, zero_mul] at hz1
  exact hx hz1

private theorem residue_padicFive_five : residue ℤ_[5] (5 : ℤ_[5]) = 0 := by
  change Ideal.Quotient.mk (maximalIdeal ℤ_[5]) (5 : ℤ_[5]) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem, PadicInt.maximalIdeal_eq_span_p]
  exact Ideal.subset_span rfl

private theorem ringChar_residueField_padicFive_ne_two :
    ringChar (ResidueField ℤ_[5]) ≠ 2 := by
  have h5_cast : ((5 : ℕ) : ResidueField ℤ_[5]) = 0 := by
    rw [Nat.cast_ofNat]
    exact residue_padicFive_five
  have hdvd : ringChar (ResidueField ℤ_[5]) ∣ 5 :=
    (CharP.cast_eq_zero_iff (ResidueField ℤ_[5]) (ringChar (ResidueField ℤ_[5])) 5).mp h5_cast
  intro h2
  rw [h2] at hdvd
  omega

private theorem isCyclicMatrix_padicFive_diag_zero_nine :
    IsCyclicMatrix (!![0, 0; 0, 9] : Matrix (Fin 2) (Fin 2) ℤ_[5]) := by
  rw [isCyclicMatrix_iff_exists_isUnit_krylov]
  refine ⟨![1, 1], ?_⟩
  rw [Matrix.isUnit_iff_isUnit_det]
  have hdet : (krylovMatrix (!![0, 0; 0, 9] : Matrix (Fin 2) (Fin 2) ℤ_[5]) ![1, 1]).det = 9 := by
    simp [krylovMatrix_def, Matrix.det_fin_two, Matrix.mulVec, dotProduct]
  rw [hdet]
  exact padicFive_not_mem_maximalIdeal_of_toZModOne_ne (by
    change PadicInt.toZModPow 1 ((9 : ℕ) : ℤ_[5]) ≠ 0
    rw [map_natCast]; decide)

private theorem residue_padicFive_two :
    residue ℤ_[5] (2 : ℤ_[5]) = (2 : ResidueField ℤ_[5]) := by
  rw [show (2 : ℤ_[5]) = ((2 : ℕ) : ℤ_[5]) by norm_num, map_natCast]
  norm_num

private theorem residue_padicFive_three :
    residue ℤ_[5] (3 : ℤ_[5]) = (3 : ResidueField ℤ_[5]) := by
  rw [show (3 : ℤ_[5]) = ((3 : ℕ) : ℤ_[5]) by norm_num, map_natCast]
  norm_num

private theorem residue_padicFive_four :
    residue ℤ_[5] (4 : ℤ_[5]) = (4 : ResidueField ℤ_[5]) := by
  rw [show (4 : ℤ_[5]) = ((4 : ℕ) : ℤ_[5]) by norm_num, map_natCast]
  norm_num

private theorem residue_padicFive_neg_one :
    residue ℤ_[5] (-1 : ℤ_[5]) = (4 : ResidueField ℤ_[5]) := by
  have h5 := residue_padicFive_five
  rw [show (5 : ℤ_[5]) = 1 + 4 by norm_num, map_add, map_one, residue_padicFive_four] at h5
  rw [map_neg, map_one]
  exact neg_eq_of_add_eq_zero_right h5

private theorem residue_padicFive_nine :
    residue ℤ_[5] (9 : ℤ_[5]) = (4 : ResidueField ℤ_[5]) := by
  have h5 := residue_padicFive_five
  rw [show (9 : ℤ_[5]) = 5 + 4 by norm_num, map_add, h5, zero_add, residue_padicFive_four]

/-- **Section 2 Example (`arXiv:2602.04576`)**: Over $\widehat{\mathscr{O}} = \mathbb{Z}_5$,
taking $A = \mathrm{diag}(0, 9) \in \mathrm{M}_2(\mathbb{Z}_5)$ (whose residue matrix
$\overline{A} = \mathrm{diag}(0, 4) \in \mathrm{M}_2(k)$ is cyclic) and
$F(x, y) = xy + y^2 \in \mathbb{Z}_5[x, y]$, the commuting residue solution
$\widetilde{B}_1 = \mathrm{diag}(4, 0)$, $\widetilde{B}_2 = \mathrm{diag}(1, 2)$
satisfies all hypotheses of Theorem `thm:n-var` (with $r = 2$) and lifts to the commuting pair
$B_1 = \mathrm{diag}(-1, 2^{-1} \cdot 5)$, $B_2 = \mathrm{diag}(1, 2) \in
\mathrm{M}_2(\mathbb{Z}_5)$ solving $B_1 B_2 + B_2^2 = A$. -/
theorem example_padic_five_lift :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℤ_[5]) (F : MvPolynomial (Fin 2) ℤ_[5])
      (B_tilde : Fin 2 → Matrix (Fin 2) (Fin 2) (ResidueField ℤ_[5]))
      (B : Fin 2 → Matrix (Fin 2) (Fin 2) ℤ_[5]),
      ringChar (ResidueField ℤ_[5]) ≠ 2 ∧
      IsCyclicMatrix A ∧
      (∀ i j : Fin 2, Commute (B_tilde i) (B_tilde j)) ∧
      evalMvMatrix B_tilde (residueMvPoly ℤ_[5] 2 F) = residueMatrix ℤ_[5] 2 A ∧
      (∀ i : Fin 2, i.1 < 2 →
        IsUnit (evalMvMatrix B_tilde (MvPolynomial.pderiv i (residueMvPoly ℤ_[5] 2 F)))) ∧
      (∀ i : Fin 2, residueMatrix ℤ_[5] 2 (B i) = B_tilde i) ∧
      (∀ i j : Fin 2, Commute (B i) (B j)) ∧
      evalMvMatrix B F = A := by
  let A : Matrix (Fin 2) (Fin 2) ℤ_[5] := !![0, 0; 0, 9]
  let F : MvPolynomial (Fin 2) ℤ_[5] := MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 1 ^ 2
  have h2_unit : IsUnit (2 : ℤ_[5]) :=
    padicFive_not_mem_maximalIdeal_of_toZModOne_ne (by
      change PadicInt.toZModPow 1 ((2 : ℕ) : ℤ_[5]) ≠ 0
      rw [map_natCast]; decide)
  obtain ⟨u₂, hu₂⟩ := h2_unit
  let B₁ : Matrix (Fin 2) (Fin 2) ℤ_[5] := !![-1, 0; 0, (u₂⁻¹ : ℤ_[5]ˣ).1 * 5]
  let B₂ : Matrix (Fin 2) (Fin 2) ℤ_[5] := !![1, 0; 0, 2]
  let B : Fin 2 → Matrix (Fin 2) (Fin 2) ℤ_[5] := ![B₁, B₂]
  let B_tilde : Fin 2 → Matrix (Fin 2) (Fin 2) (ResidueField ℤ_[5]) :=
    fun i ↦ residueMatrix ℤ_[5] 2 (B i)
  have hchar : ringChar (ResidueField ℤ_[5]) ≠ 2 := ringChar_residueField_padicFive_ne_two
  have hA_cyc : IsCyclicMatrix A := isCyclicMatrix_padicFive_diag_zero_nine
  have hcomm_B : ∀ i j : Fin 2, Commute (B i) (B j) := by
    intro i j
    fin_cases i <;> fin_cases j <;> ext u v <;> fin_cases u <;> fin_cases v <;>
      simp [B, B₁, B₂, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hcomm_tilde : ∀ i j : Fin 2, Commute (B_tilde i) (B_tilde j) := by
    intro i j
    dsimp only [B_tilde]
    exact (hcomm_B i j).map (residueMatrix ℤ_[5] 2)
  have heval_B : evalMvMatrix B F = A := by
    have hF_eval : evalMvMatrix B F = B₁ * B₂ + B₂ * B₂ := by
      dsimp only [F]
      rw [evalMvMatrix_add, evalMvMatrix_mul_of_commute hcomm_B, evalMvMatrix_X, evalMvMatrix_X,
        sq, evalMvMatrix_mul_of_commute hcomm_B, evalMvMatrix_X]
      rfl
    rw [hF_eval]
    refine Matrix.ext fun u v ↦ ?_
    fin_cases u <;> fin_cases v
    · dsimp [B₁, B₂, A]
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    · dsimp [B₁, B₂, A]
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    · dsimp [B₁, B₂, A]
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    · dsimp [B₁, B₂, A]
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      calc (0 : ℤ_[5]) * 0 + (u₂⁻¹ : ℤ_[5]ˣ).1 * 5 * 2 + (0 * 0 + 2 * 2)
          = ((u₂⁻¹ : ℤ_[5]ˣ).1 * (2 : ℤ_[5])) * 5 + 4 := by ring
        _ = ((u₂⁻¹ : ℤ_[5]ˣ).1 * (u₂ : ℤ_[5])) * 5 + 4 := by rw [hu₂]
        _ = 1 * 5 + 4 := by rw [Units.inv_mul]
        _ = 9 := by norm_num
  have heval_tilde : evalMvMatrix B_tilde (residueMvPoly ℤ_[5] 2 F) = residueMatrix ℤ_[5] 2 A := by
    rw [← residueMvPoly_eval, heval_B]
  have hunit_tilde : ∀ i : Fin 2, i.1 < 2 →
      IsUnit (evalMvMatrix B_tilde (MvPolynomial.pderiv i (residueMvPoly ℤ_[5] 2 F))) := by
    intro i _
    change IsUnit
      (evalMvMatrix B_tilde (MvPolynomial.pderiv i (MvPolynomial.map (residue ℤ_[5]) F)))
    rw [pderiv_map]
    change IsUnit
      (evalMvMatrix (fun j ↦ residueMatrix ℤ_[5] 2 (B j))
        (residueMvPoly ℤ_[5] 2 (MvPolynomial.pderiv i F)))
    rw [← residueMvPoly_eval]
    have hunit_B : IsUnit (evalMvMatrix B (MvPolynomial.pderiv i F)) := by
      fin_cases i
      · have hp0 : MvPolynomial.pderiv (0 : Fin 2) F = MvPolynomial.X 1 := by
          dsimp only [F]
          rw [map_add, Derivation.leibniz, MvPolynomial.pderiv_X_self,
            MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),
            sq, Derivation.leibniz]
          simp
        change IsUnit (evalMvMatrix B (MvPolynomial.pderiv (0 : Fin 2) F))
        rw [hp0, evalMvMatrix_X, Matrix.isUnit_iff_isUnit_det]
        have hdet : (B 1).det = 2 := by
          simp [B, B₂, Matrix.det_fin_two]
        rw [hdet]
        exact ⟨u₂, hu₂⟩
      · have hp1 : MvPolynomial.pderiv (1 : Fin 2) F =
            MvPolynomial.X 0 + MvPolynomial.C 2 * MvPolynomial.X 1 := by
          change MvPolynomial.pderiv (1 : Fin 2) F =
            MvPolynomial.X 0 + MvPolynomial.C ((2 : ℕ) : ℤ_[5]) * MvPolynomial.X 1
          rw [map_natCast]
          simp [F, sq, Derivation.leibniz,
            MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]
          ring
        change IsUnit (evalMvMatrix B (MvPolynomial.pderiv (1 : Fin 2) F))
        rw [hp1, evalMvMatrix_add, evalMvMatrix_X, evalMvMatrix_mul_of_commute hcomm_B,
          evalMvMatrix_C, evalMvMatrix_X, Algebra.algebraMap_eq_smul_one,
          smul_mul_assoc, one_mul, Matrix.isUnit_iff_isUnit_det]
        have hdet : (B 0 + (2 : ℤ_[5]) • B 1).det =
            (1 : ℤ_[5]) * ((u₂⁻¹ : ℤ_[5]ˣ).1 * 5 + 4) := by
          dsimp only [B, B₁, B₂]
          simp only [Matrix.det_fin_two, Matrix.add_apply, Matrix.smul_apply,
            Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
          ring
        rw [hdet, one_mul]
        refine padicFive_not_mem_maximalIdeal_of_toZModOne_ne ?_
        rw [map_add, map_mul]
        have h5 : PadicInt.toZModPow 1 (5 : ℤ_[5]) = 0 := by
          change PadicInt.toZModPow 1 ((5 : ℕ) : ℤ_[5]) = 0
          rw [map_natCast]; rfl
        have h4 : PadicInt.toZModPow 1 (4 : ℤ_[5]) = 4 := by
          change PadicInt.toZModPow 1 ((4 : ℕ) : ℤ_[5]) = 4
          rw [map_natCast]; rfl
        rw [h5, mul_zero, zero_add, h4]
        decide
    exact hunit_B.map (residueMatrix ℤ_[5] 2).toMonoidHom
  exact ⟨A, F, B_tilde, B, hchar, hA_cyc, hcomm_tilde, heval_tilde, hunit_tilde,
    fun _ ↦ rfl, hcomm_B, heval_B⟩

/-- **Section 2 Concrete Example (`arXiv:2602.04576`, lines 320–345)**: Explicit verification of
the concrete matrices $A = \mathrm{diag}(0, 9)$, $\widetilde{B}_1 = \mathrm{diag}(4, 0)$,
$\widetilde{B}_2 = \mathrm{diag}(1, 2)$, polynomial $F(x, y) = xy + y^2$, partial derivative
identities $\frac{\partial \overline{F}}{\partial x}(\widetilde{\mathbf{B}}) = \widetilde{B}_2$
and $\frac{\partial \overline{F}}{\partial y}(\widetilde{\mathbf{B}}) = \widetilde{B}_2^2$, and
lifted matrices $B_1 = \mathrm{diag}(-1, 2^{-1} \cdot 5)$, $B_2 = \mathrm{diag}(1, 2)$. -/
theorem example_padic_five_concrete_lift :
    let A : Matrix (Fin 2) (Fin 2) ℤ_[5] := !![0, 0; 0, 9]
    let F : MvPolynomial (Fin 2) ℤ_[5] :=
      MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 1 ^ 2
    let B_tilde : Fin 2 → Matrix (Fin 2) (Fin 2) (ResidueField ℤ_[5]) :=
      ![!![4, 0; 0, 0], !![1, 0; 0, 2]]
    ringChar (ResidueField ℤ_[5]) ≠ 2 ∧
    IsCyclicMatrix A ∧
    (∀ i j : Fin 2, Commute (B_tilde i) (B_tilde j)) ∧
    evalMvMatrix B_tilde (residueMvPoly ℤ_[5] 2 F) = residueMatrix ℤ_[5] 2 A ∧
    evalMvMatrix B_tilde (MvPolynomial.pderiv 0 (residueMvPoly ℤ_[5] 2 F)) = B_tilde 1 ∧
    evalMvMatrix B_tilde (MvPolynomial.pderiv 1 (residueMvPoly ℤ_[5] 2 F)) = B_tilde 1 ^ 2 ∧
    (∀ i : Fin 2,
      IsUnit (evalMvMatrix B_tilde (MvPolynomial.pderiv i (residueMvPoly ℤ_[5] 2 F)))) ∧
    ∃ B : Fin 2 → Matrix (Fin 2) (Fin 2) ℤ_[5],
      B 0 0 0 = -1 ∧ B 0 0 1 = 0 ∧ B 0 1 0 = 0 ∧ 2 * B 0 1 1 = 5 ∧
      B 1 = !![1, 0; 0, 2] ∧
      (∀ i : Fin 2, residueMatrix ℤ_[5] 2 (B i) = B_tilde i) ∧
      (∀ i j : Fin 2, Commute (B i) (B j)) ∧
      evalMvMatrix B F = A := by
  dsimp only
  have h2_unit : IsUnit (2 : ℤ_[5]) :=
    padicFive_not_mem_maximalIdeal_of_toZModOne_ne (by
      change PadicInt.toZModPow 1 ((2 : ℕ) : ℤ_[5]) ≠ 0
      rw [map_natCast]; decide)
  obtain ⟨u₂, hu₂⟩ := h2_unit
  let A : Matrix (Fin 2) (Fin 2) ℤ_[5] := !![0, 0; 0, 9]
  let F : MvPolynomial (Fin 2) ℤ_[5] := MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 1 ^ 2
  let B_tilde : Fin 2 → Matrix (Fin 2) (Fin 2) (ResidueField ℤ_[5]) :=
    ![!![4, 0; 0, 0], !![1, 0; 0, 2]]
  let B₁ : Matrix (Fin 2) (Fin 2) ℤ_[5] := !![-1, 0; 0, (u₂⁻¹ : ℤ_[5]ˣ).1 * 5]
  let B₂ : Matrix (Fin 2) (Fin 2) ℤ_[5] := !![1, 0; 0, 2]
  let B : Fin 2 → Matrix (Fin 2) (Fin 2) ℤ_[5] := ![B₁, B₂]
  have hres_B : ∀ i : Fin 2, residueMatrix ℤ_[5] 2 (B i) = B_tilde i := by
    intro i
    match i with
    | ⟨0, _⟩ =>
      change residueMatrix ℤ_[5] 2 !![-1, 0; 0, (u₂⁻¹ : ℤ_[5]ˣ).1 * 5] = !![4, 0; 0, 0]
      rw [residueMatrix_diag, residue_padicFive_neg_one, map_mul, residue_padicFive_five, mul_zero]
    | ⟨1, _⟩ =>
      change residueMatrix ℤ_[5] 2 !![1, 0; 0, 2] = !![1, 0; 0, 2]
      rw [residueMatrix_diag, map_one, residue_padicFive_two]
  have hcomm_B : ∀ i j : Fin 2, Commute (B i) (B j) := by
    intro i j
    fin_cases i <;> fin_cases j <;> ext u v <;> fin_cases u <;> fin_cases v <;>
      simp [B, B₁, B₂, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hcomm_tilde : ∀ i j : Fin 2, Commute (B_tilde i) (B_tilde j) := by
    intro i j
    rw [← hres_B i, ← hres_B j]
    exact (hcomm_B i j).map (residueMatrix ℤ_[5] 2)
  have heval_B : evalMvMatrix B F = A := by
    have hF_eval : evalMvMatrix B F = B₁ * B₂ + B₂ * B₂ := by
      dsimp only [F]
      rw [evalMvMatrix_add, evalMvMatrix_mul_of_commute hcomm_B, evalMvMatrix_X, evalMvMatrix_X,
        sq, evalMvMatrix_mul_of_commute hcomm_B, evalMvMatrix_X]
      rfl
    rw [hF_eval]
    dsimp only [B₁, B₂, A]
    rw [diag_mul_diag, diag_mul_diag, diag_add_diag]
    have h44 : (u₂⁻¹ : ℤ_[5]ˣ).1 * 5 * 2 + 2 * 2 = 9 := by
      calc (u₂⁻¹ : ℤ_[5]ˣ).1 * 5 * 2 + 2 * 2
          = ((u₂⁻¹ : ℤ_[5]ˣ).1 * (2 : ℤ_[5])) * 5 + 4 := by ring
        _ = ((u₂⁻¹ : ℤ_[5]ˣ).1 * (u₂ : ℤ_[5])) * 5 + 4 := by rw [hu₂]
        _ = 1 * 5 + 4 := by rw [Units.inv_mul]
        _ = 9 := by norm_num
    rw [h44]
    norm_num
  have heval_tilde : evalMvMatrix B_tilde (residueMvPoly ℤ_[5] 2 F) = residueMatrix ℤ_[5] 2 A := by
    have hB_fn : B_tilde = fun i ↦ residueMatrix ℤ_[5] 2 (B i) := funext fun i ↦ (hres_B i).symm
    rw [hB_fn, ← residueMvPoly_eval, heval_B]
  have hF_bar : residueMvPoly ℤ_[5] 2 F =
      MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 1 ^ 2 := by
    dsimp only [F]
    rw [residueMvPoly_def, map_add, map_mul, map_pow, MvPolynomial.map_X, MvPolynomial.map_X]
  have hp0 : evalMvMatrix B_tilde (MvPolynomial.pderiv 0 (residueMvPoly ℤ_[5] 2 F)) =
      B_tilde 1 := by
    have hder0 : MvPolynomial.pderiv (0 : Fin 2) (residueMvPoly ℤ_[5] 2 F) = MvPolynomial.X 1 := by
      rw [hF_bar, map_add, Derivation.leibniz, MvPolynomial.pderiv_X_self,
        MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), sq, Derivation.leibniz]
      simp
    rw [hder0, evalMvMatrix_X]
  have hp1 : evalMvMatrix B_tilde (MvPolynomial.pderiv 1 (residueMvPoly ℤ_[5] 2 F)) =
      B_tilde 1 ^ 2 := by
    have hder1 : MvPolynomial.pderiv (1 : Fin 2) (residueMvPoly ℤ_[5] 2 F) =
        MvPolynomial.X 0 + MvPolynomial.C 2 * MvPolynomial.X 1 := by
      rw [hF_bar]
      change MvPolynomial.pderiv (1 : Fin 2)
        (MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 1 ^ 2) =
        MvPolynomial.X 0 +
          MvPolynomial.C ((2 : ℕ) : ResidueField ℤ_[5]) * MvPolynomial.X 1
      rw [map_natCast]
      simp [sq, Derivation.leibniz,
        MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]
      ring
    rw [hder1, evalMvMatrix_add, evalMvMatrix_X, evalMvMatrix_mul_of_commute hcomm_tilde,
      evalMvMatrix_C, evalMvMatrix_X, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    change (!![4, 0; 0, 0] : Matrix (Fin 2) (Fin 2) (ResidueField ℤ_[5])) +
      (2 : ResidueField ℤ_[5]) • !![1, 0; 0, 2] = !![1, 0; 0, 2] ^ 2
    rw [smul_diag, diag_add_diag, diag_sq]
    have h5 : ((5 : ℕ) : ResidueField ℤ_[5]) = 0 := by
      rw [Nat.cast_ofNat]
      exact residue_padicFive_five
    have h00 : (4 : ResidueField ℤ_[5]) + 2 * 1 = 1 ^ 2 := by
      calc (4 : ResidueField ℤ_[5]) + 2 * 1
          = ((5 : ℕ) : ResidueField ℤ_[5]) + 1 := by norm_num
        _ = 1 ^ 2 := by rw [h5, zero_add, one_pow]
    have h11 : (0 : ResidueField ℤ_[5]) + 2 * 2 = 2 ^ 2 := by ring
    rw [h00, h11]
  have hunit_B2 : IsUnit (B_tilde 1) := by
    rw [← hres_B 1]
    have huB2 : IsUnit (B 1) := by
      rw [Matrix.isUnit_iff_isUnit_det]
      have hdet : (B 1).det = 2 := by simp [B, B₂, Matrix.det_fin_two]
      rw [hdet]
      exact ⟨u₂, hu₂⟩
    exact huB2.map (residueMatrix ℤ_[5] 2).toMonoidHom
  have hunit_tilde : ∀ i : Fin 2,
      IsUnit (evalMvMatrix B_tilde (MvPolynomial.pderiv i (residueMvPoly ℤ_[5] 2 F))) := by
    intro i
    match i with
    | ⟨0, _⟩ =>
      change IsUnit (evalMvMatrix B_tilde (MvPolynomial.pderiv 0 (residueMvPoly ℤ_[5] 2 F)))
      rw [hp0]
      exact hunit_B2
    | ⟨1, _⟩ =>
      change IsUnit (evalMvMatrix B_tilde (MvPolynomial.pderiv 1 (residueMvPoly ℤ_[5] 2 F)))
      rw [hp1]
      exact hunit_B2.pow 2
  have hB011 : 2 * B 0 1 1 = 5 := by
    change 2 * ((u₂⁻¹ : ℤ_[5]ˣ).1 * 5) = 5
    calc 2 * ((u₂⁻¹ : ℤ_[5]ˣ).1 * 5)
        = ((u₂ : ℤ_[5]) * (u₂⁻¹ : ℤ_[5]ˣ).1) * 5 := by rw [← hu₂]; ring
      _ = 1 * 5 := by rw [Units.mul_inv]
      _ = 5 := one_mul 5
  exact ⟨ringChar_residueField_padicFive_ne_two, isCyclicMatrix_padicFive_diag_zero_nine,
    hcomm_tilde, heval_tilde, hp0, hp1, hunit_tilde,
    ⟨B, rfl, rfl, rfl, hB011, rfl, hres_B, hcomm_B, heval_B⟩⟩

/-- **Concrete Non-Vacuity Witness for `theorem_lift_univariate` (`arXiv:2602.04576`, Section 2)**:
Over $\widehat{\mathscr{O}} = \mathbb{Z}_5$ with cyclic $A = \mathrm{diag}(0, 9)$, monic
$F(t) = t^3 + 3t^2 + 3t + 3 \in \mathbb{Z}_5[t]$, and residue solution
$\widetilde{B} = \mathrm{diag}(1, 2) \in \mathrm{M}_2(k)$, all hypotheses of
`theorem_lift_univariate` hold and yield a lift $B \in \mathrm{M}_2(\mathbb{Z}_5)$ with
$\overline{B} = \widetilde{B}$ and $F(B) = A$. -/
theorem example_padic_five_univariate_lift :
    let A : Matrix (Fin 2) (Fin 2) ℤ_[5] := !![0, 0; 0, 9]
    let F : Polynomial ℤ_[5] :=
      Polynomial.X ^ 3 + Polynomial.C 3 * Polynomial.X ^ 2 + Polynomial.C 3 * Polynomial.X +
        Polynomial.C 3
    let B_tilde : Matrix (Fin 2) (Fin 2) (ResidueField ℤ_[5]) := !![1, 0; 0, 2]
    ringChar (ResidueField ℤ_[5]) ≠ 2 ∧
    IsCyclicMatrix A ∧
    F.Monic ∧
    Polynomial.aeval B_tilde (residuePoly ℤ_[5] F) = residueMatrix ℤ_[5] 2 A ∧
    IsUnit (Polynomial.aeval B_tilde (Polynomial.derivative (residuePoly ℤ_[5] F))) ∧
    ∃ B : Matrix (Fin 2) (Fin 2) ℤ_[5],
      residueMatrix ℤ_[5] 2 B = B_tilde ∧ Polynomial.aeval B F = A := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 2) ℤ_[5] := !![0, 0; 0, 9]
  let F : Polynomial ℤ_[5] :=
    Polynomial.X ^ 3 + Polynomial.C 3 * Polynomial.X ^ 2 + Polynomial.C 3 * Polynomial.X +
      Polynomial.C 3
  let B_tilde : Matrix (Fin 2) (Fin 2) (ResidueField ℤ_[5]) := !![1, 0; 0, 2]
  have hchar : ringChar (ResidueField ℤ_[5]) ≠ 2 := ringChar_residueField_padicFive_ne_two
  have hA_cyc : IsCyclicMatrix A := isCyclicMatrix_padicFive_diag_zero_nine
  have hF_monic : F.Monic := by
    have hdeg_lt : (Polynomial.C (3 : ℤ_[5]) * Polynomial.X ^ 2 + Polynomial.C 3 * Polynomial.X +
        Polynomial.C 3).degree < (Polynomial.X ^ 3 : Polynomial ℤ_[5]).degree := by
      compute_degree!
    rw [show F = Polynomial.X ^ 3 + (Polynomial.C 3 * Polynomial.X ^ 2 +
      Polynomial.C 3 * Polynomial.X + Polynomial.C 3) by dsimp [F]; ring]
    exact (Polynomial.monic_X_pow 3).add_of_left hdeg_lt
  have h5 : ((5 : ℕ) : ResidueField ℤ_[5]) = 0 := by
    rw [Nat.cast_ofNat]
    exact residue_padicFive_five
  have hF_res : residuePoly ℤ_[5] F =
      Polynomial.X ^ 3 + Polynomial.C 3 * Polynomial.X ^ 2 + Polynomial.C 3 * Polynomial.X +
        Polynomial.C 3 := by
    dsimp only [F]
    rw [residuePoly_def, map_add, map_add, map_add, map_pow, map_mul, map_pow, map_mul,
      Polynomial.coe_mapRingHom, Polynomial.map_X, Polynomial.map_C, residue_padicFive_three]
  have hB_eq : Polynomial.aeval B_tilde (residuePoly ℤ_[5] F) = residueMatrix ℤ_[5] 2 A := by
    rw [hF_res]
    simp only [map_add, map_pow, map_mul, Polynomial.aeval_X, Polynomial.aeval_C]
    dsimp only [B_tilde, A]
    rw [residueMatrix_diag, map_zero, residue_padicFive_nine,
      diag_cube, diag_sq, algebraMap_diag,
      diag_mul_diag, diag_mul_diag, diag_add_diag, diag_add_diag, diag_add_diag]
    have h00 : (1 : ResidueField ℤ_[5]) ^ 3 + 3 * 1 ^ 2 + 3 * 1 + 3 = 0 := by
      calc (1 : ResidueField ℤ_[5]) ^ 3 + 3 * 1 ^ 2 + 3 * 1 + 3
          = ((5 : ℕ) : ResidueField ℤ_[5]) * 2 := by norm_num
        _ = 0 := by rw [h5, zero_mul]
    have h11 : (2 : ResidueField ℤ_[5]) ^ 3 + 3 * 2 ^ 2 + 3 * 2 + 3 = 4 := by
      calc (2 : ResidueField ℤ_[5]) ^ 3 + 3 * 2 ^ 2 + 3 * 2 + 3
          = ((5 : ℕ) : ResidueField ℤ_[5]) * 5 + 4 := by norm_num
        _ = 4 := by rw [h5, zero_mul, zero_add]
    rw [h00, h11]
  have hB_unit :
      IsUnit (Polynomial.aeval B_tilde (Polynomial.derivative (residuePoly ℤ_[5] F))) := by
    have hder : Polynomial.derivative (residuePoly ℤ_[5] F) =
        Polynomial.C 3 * Polynomial.X ^ 2 + Polynomial.C 6 * Polynomial.X + Polynomial.C 3 := by
      rw [hF_res]
      simp only [Polynomial.derivative_add, Polynomial.derivative_X_pow, Nat.cast_ofNat,
        Polynomial.derivative_C_mul, Polynomial.derivative_X, mul_one, Polynomial.derivative_C,
        add_zero]
      have h6 : Polynomial.C (3 : ResidueField ℤ_[5]) *
          (Polynomial.C (2 : ResidueField ℤ_[5]) * Polynomial.X ^ 1) =
          Polynomial.C 6 * Polynomial.X := by
        rw [pow_one, ← mul_assoc, ← map_mul]
        norm_num
      norm_num at h6 ⊢
      rw [h6]
    rw [hder]
    simp only [map_add, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
    have heval_der :
        algebraMap (ResidueField ℤ_[5]) (Matrix (Fin 2) (Fin 2) (ResidueField ℤ_[5])) 3 *
            B_tilde ^ 2 +
          algebraMap (ResidueField ℤ_[5]) (Matrix (Fin 2) (Fin 2) (ResidueField ℤ_[5])) 6 *
            B_tilde +
          algebraMap (ResidueField ℤ_[5]) (Matrix (Fin 2) (Fin 2) (ResidueField ℤ_[5])) 3 =
        !![2, 0; 0, 2] := by
      dsimp only [B_tilde]
      rw [diag_sq, algebraMap_diag, algebraMap_diag,
        diag_mul_diag, diag_mul_diag, diag_add_diag, diag_add_diag]
      have h00 : (3 : ResidueField ℤ_[5]) * 1 ^ 2 + 6 * 1 + 3 = 2 := by
        calc (3 : ResidueField ℤ_[5]) * 1 ^ 2 + 6 * 1 + 3
            = ((5 : ℕ) : ResidueField ℤ_[5]) * 2 + 2 := by norm_num
          _ = 2 := by rw [h5, zero_mul, zero_add]
      have h11 : (3 : ResidueField ℤ_[5]) * 2 ^ 2 + 6 * 2 + 3 = 2 := by
        calc (3 : ResidueField ℤ_[5]) * 2 ^ 2 + 6 * 2 + 3
            = ((5 : ℕ) : ResidueField ℤ_[5]) * 5 + 2 := by norm_num
          _ = 2 := by rw [h5, zero_mul, zero_add]
      rw [h00, h11]
    rw [heval_der, Matrix.isUnit_iff_isUnit_det]
    have hdet : (!![(2 : ResidueField ℤ_[5]), 0; 0, 2]).det = 4 := by
      simp [Matrix.det_fin_two]
      norm_num
    rw [hdet]
    have h4_inv : (4 : ResidueField ℤ_[5]) * 4 = 1 := by
      calc (4 : ResidueField ℤ_[5]) * 4
          = ((5 : ℕ) : ResidueField ℤ_[5]) * 3 + 1 := by norm_num
        _ = 1 := by rw [h5, zero_mul, zero_add]
    exact ⟨⟨4, 4, h4_inv, h4_inv⟩, rfl⟩
  exact ⟨hchar, hA_cyc, hF_monic, hB_eq, hB_unit,
    theorem_lift_univariate ℤ_[5] hchar A hA_cyc F hF_monic B_tilde hB_eq hB_unit⟩

end PadicFiveExamples

section ZModNineCounterexample

private theorem zmodNine_sq_ne_five : ∀ a : ZMod 9, a * a ≠ 5 := by
  decide

private theorem zmodNine_mul_eq_zero_of_mul_right :
    ∀ (b c s : ZMod 9), s ≠ 0 → b * s = 0 → c * s = 0 → b * c = 0 := by
  decide

/-- **Section 1 Non-Lifting Example (`arXiv:2602.04576`, lines 13–29)**: Over
$\mathscr{R} = \mathbb{Z}/9\mathbb{Z}$ with residue field $k = \mathbb{F}_3$, the matrix
$A = \bigl(\begin{smallmatrix} 5 & 0 \\ 0 & 2 \end{smallmatrix}\bigr) \in
\mathrm{M}_2(\mathbb{Z}/9\mathbb{Z})$ admits the square root
$\widetilde{B} = \bigl(\begin{smallmatrix} 0 & 1 \\ 2 & 0 \end{smallmatrix}\bigr) \in
\mathrm{M}_2(\mathbb{F}_3)$ modulo $3$, yet has no square root $B \in
\mathrm{M}_2(\mathbb{Z}/9\mathbb{Z})$ with $B^2 = A$. -/
theorem example_zmod9_no_square_root :
    let A : Matrix (Fin 2) (Fin 2) (ZMod 9) := !![5, 0; 0, 2]
    let B_tilde : Matrix (Fin 2) (Fin 2) (ZMod 3) := !![0, 1; 2, 0]
    B_tilde ^ 2 = (ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3)).mapMatrix A ∧
    ¬ ∃ B : Matrix (Fin 2) (Fin 2) (ZMod 9), B ^ 2 = A := by
  dsimp only
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> decide
  · rintro ⟨B, hB⟩
    have h00 : B 0 0 * B 0 0 + B 0 1 * B 1 0 = 5 := by
      have h := congr_fun (congr_fun hB 0) 0
      simpa [sq, Matrix.mul_apply, Fin.sum_univ_two] using h
    have h01 : B 0 1 * (B 0 0 + B 1 1) = 0 := by
      have h := congr_fun (congr_fun hB 0) 1
      have h' : B 0 0 * B 0 1 + B 0 1 * B 1 1 = 0 := by
        simpa [sq, Matrix.mul_apply, Fin.sum_univ_two] using h
      linear_combination h'
    have h10 : B 1 0 * (B 0 0 + B 1 1) = 0 := by
      have h := congr_fun (congr_fun hB 1) 0
      have h' : B 1 0 * B 0 0 + B 1 1 * B 1 0 = 0 := by
        simpa [sq, Matrix.mul_apply, Fin.sum_univ_two] using h
      linear_combination h'
    have h11 : B 1 0 * B 0 1 + B 1 1 * B 1 1 = 2 := by
      have h := congr_fun (congr_fun hB 1) 1
      simpa [sq, Matrix.mul_apply, Fin.sum_univ_two] using h
    have hs_ne : B 0 0 + B 1 1 ≠ 0 := by
      intro hs
      have hdiff : (B 0 0 - B 1 1) * (B 0 0 + B 1 1) = 3 := by
        linear_combination h00 - h11
      rw [hs, mul_zero] at hdiff
      exact absurd hdiff (by decide)
    have hbc : B 0 1 * B 1 0 = 0 :=
      zmodNine_mul_eq_zero_of_mul_right (B 0 1) (B 1 0) (B 0 0 + B 1 1) hs_ne h01 h10
    rw [hbc, add_zero] at h00
    exact zmodNine_sq_ne_five (B 0 0) h00

end ZModNineCounterexample

end Papers.arxiv_2602_04576
