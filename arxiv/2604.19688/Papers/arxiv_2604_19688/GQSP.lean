module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xabier Gutiérrez, Lorenzo Laneve, Mikel
   Sanz, "Quantum Eigenvalue Transformations for Arbitrary Matrices", arXiv:2604.19688,
   https://arxiv.org/abs/2604.19688. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2604_19688.BlockEncoding
public import Papers.arxiv_2604_19688.FejerRiesz
public import TauCeti.RepresentationTheory.SU2.Basic
import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Generalized Quantum Signal Processing (GQSP) and Lifted Unitary Circuits

This module proves the Generalized Quantum Signal Processing (GQSP) theorem (`main.tex:384-389`),
its two-Pauli-rotation normal form (`main.tex:390`), and the lifted matrix GQSP construction
implementing a `(1, 0)`-block-encoding of `P(U)` from controlled applications `C(U) = diag(I, U)`
(`main.tex:394-398`).

## Main definitions

* `signalOp`: the scalar GQSP signal operator `w̃(z) = diag(1, z)` (`main.tex:382`).
* `gqspProduct`: the alternating single-qubit product `R₀ w̃(z) R₁ w̃(z) ⋯ w̃(z) Rₙ`
  (`main.tex:387`).
* `pauliRotX` and `pauliRotZ`: `SU(2)` Pauli `X` and `Z` rotation gates (`main.tex:390`).
* `controlledUnitary`, `singleQubitOnFirst`, `gqspUnitary`: lifted unitary operators
  implementing `C(U) = diag(I, U)` and the matrix GQSP protocol (`main.tex:394-398`).
* `gqspComposedUnitary`: composition of `gqspUnitary` with an `a`-ancilla unitary `U`.

## Main results

* `gqsp_theorem`: Theorem (GQSP theorem, `main.tex:384-389`).
* `gqsp_theorem_two_pauli_rotations`: two-Pauli-rotation normal form (`main.tex:390`).
* `gqspUnitary_isBlockEncoding`: `gqspUnitary R U` is a `(1, 0)`-block-encoding of `P(U)`
  (`main.tex:394-398`).
* `gqspComposedUnitary_isBlockEncoding_of_isNRegular`: applying GQSP to an `n`-regular
  `(a, ε)`-block-encoding of `A` yields a unitary `(1 + a, √(n(n+1)(2n+1)/6) * ε)`-block-encoding
  of `P(A)`.
-/

public section

namespace Papers.arxiv_2604_19688

open scoped Matrix.Norms.L2Operator BigOperators

private lemma mul_conj_eq_ofReal_sq (z : ℂ) :
    z * starRingEnd ℂ z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.ofReal_pow, Complex.mul_conj']

private lemma conj_mul_eq_ofReal_sq (z : ℂ) :
    starRingEnd ℂ z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, mul_conj_eq_ofReal_sq]

/-- The scalar GQSP signal operator `w̃(z) = diag(1, z)` (`main.tex:382`). -/
def signalOp (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![1, z]

@[simp]
theorem signalOp_apply_zero_zero (z : ℂ) : signalOp z 0 0 = 1 := by
  simp [signalOp]

@[simp]
theorem signalOp_apply_one_one (z : ℂ) : signalOp z 1 1 = z := by
  simp [signalOp]

@[simp]
theorem signalOp_apply_zero_one (z : ℂ) : signalOp z 0 1 = 0 := by
  simp [signalOp]

@[simp]
theorem signalOp_apply_one_zero (z : ℂ) : signalOp z 1 0 = 0 := by
  simp [signalOp]

/-- The GQSP matrix product `R₀ w̃(z) R₁ w̃(z) ⋯ w̃(z) Rₙ` for `R : Fin (n + 1) → SU(2)`
(`main.tex:387`). -/
def gqspProduct : ∀ {n : ℕ}, (Fin (n + 1) → TauCeti.SU2) → ℂ → Matrix (Fin 2) (Fin 2) ℂ
  | 0, R, _ => (R 0 : Matrix (Fin 2) (Fin 2) ℂ)
  | _ + 1, R, z =>
      (R 0 : Matrix (Fin 2) (Fin 2) ℂ) * signalOp z * gqspProduct (fun i ↦ R i.succ) z

@[simp]
theorem gqspProduct_zero (R : Fin 1 → TauCeti.SU2) (z : ℂ) :
    gqspProduct R z = (R 0 : Matrix (Fin 2) (Fin 2) ℂ) := by rfl

@[simp]
theorem gqspProduct_succ {n : ℕ} (R : Fin (n + 2) → TauCeti.SU2) (z : ℂ) :
    gqspProduct R z =
      (R 0 : Matrix (Fin 2) (Fin 2) ℂ) * signalOp z * gqspProduct (fun i ↦ R i.succ) z := by rfl

private lemma mk_su2_of_norm_sq_eq_one {a b : ℂ} (h : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) :
    Matrix.of ![![a, -starRingEnd ℂ b], ![b, starRingEnd ℂ a]] ∈
      Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  have ha : starRingEnd ℂ a * a = ((‖a‖ ^ 2 : ℝ) : ℂ) := conj_mul_eq_ofReal_sq a
  have hb : starRingEnd ℂ b * b = ((‖b‖ ^ 2 : ℝ) : ℂ) := conj_mul_eq_ofReal_sq b
  have hab : ((‖a‖ ^ 2 : ℝ) : ℂ) + ((‖b‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_add, h, Complex.ofReal_one]
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff']
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Matrix.star_apply, Complex.star_def, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply, Fin.sum_univ_two,
        Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceEq, ↓reduceIte, map_neg,
        Complex.conj_conj]
    · rw [ha, hb, hab]
    · ring
    · ring
    · calc
        _ = starRingEnd ℂ b * b + starRingEnd ℂ a * a := by ring
        _ = 1 := by rw [ha, hb, add_comm, hab]
  · rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
    rw [mul_comm a, ha, neg_mul, sub_neg_eq_add, hb, hab]

private lemma exists_su2_step {a b c d : ℂ}
    (horth : c * starRingEnd ℂ a + d * starRingEnd ℂ b = 0) :
    ∃ R₀ : TauCeti.SU2,
      (star (R₀ : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * a +
          star (R₀ : Matrix (Fin 2) (Fin 2) ℂ) 0 1 * b = 0) ∧
      (star (R₀ : Matrix (Fin 2) (Fin 2) ℂ) 1 0 * c +
          star (R₀ : Matrix (Fin 2) (Fin 2) ℂ) 1 1 * d = 0) := by
  by_cases hab : a ≠ 0 ∨ b ≠ 0
  · have hpos : 0 < ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
      rcases hab with ha | hb
      · linarith [sq_pos_of_pos (norm_pos_iff.mpr ha), sq_nonneg ‖b‖]
      · linarith [sq_pos_of_pos (norm_pos_iff.mpr hb), sq_nonneg ‖a‖]
    let r : ℝ := Real.sqrt (‖a‖ ^ 2 + ‖b‖ ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos
    have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
    let α : ℂ := starRingEnd ℂ b / (r : ℂ)
    let β : ℂ := -starRingEnd ℂ a / (r : ℂ)
    have hnorm : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1 := by
      simp only [α, β, norm_div, norm_neg, Complex.norm_conj, Complex.norm_real,
        Real.norm_of_nonneg hr_pos.le, div_pow, ← add_div, r, Real.sq_sqrt hpos.le, add_comm]
      exact div_self hpos.ne'
    let R₀ : TauCeti.SU2 := ⟨Matrix.of ![![α, -starRingEnd ℂ β], ![β, starRingEnd ℂ α]],
      mk_su2_of_norm_sq_eq_one hnorm⟩
    refine ⟨R₀, ?_, ?_⟩
    · simp only [R₀, Matrix.star_apply, Complex.star_def, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Fin.isValue, α, β, map_div₀, map_neg, Complex.conj_conj,
        Complex.conj_ofReal]
      field_simp [hr_ne]
      ring
    · simp only [R₀, Matrix.star_apply, Complex.star_def, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Fin.isValue, α, β, map_div₀, map_neg, Complex.conj_conj,
        Complex.conj_ofReal]
      calc
        -(-starRingEnd ℂ a / (r : ℂ)) * c + starRingEnd ℂ b / (r : ℂ) * d
          = (c * starRingEnd ℂ a + d * starRingEnd ℂ b) / (r : ℂ) := by ring
        _ = 0 := by rw [horth, zero_div]
  · push Not at hab
    rcases hab with ⟨rfl, rfl⟩
    by_cases hcd : c ≠ 0 ∨ d ≠ 0
    · have hpos : 0 < ‖c‖ ^ 2 + ‖d‖ ^ 2 := by
        rcases hcd with hc | hd
        · linarith [sq_pos_of_pos (norm_pos_iff.mpr hc), sq_nonneg ‖d‖]
        · linarith [sq_pos_of_pos (norm_pos_iff.mpr hd), sq_nonneg ‖c‖]
      let r : ℝ := Real.sqrt (‖c‖ ^ 2 + ‖d‖ ^ 2)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos
      have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
      let α : ℂ := c / (r : ℂ)
      let β : ℂ := d / (r : ℂ)
      have hnorm : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1 := by
        simp only [α, β, norm_div, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
          div_pow, ← add_div, r, Real.sq_sqrt hpos.le]
        exact div_self hpos.ne'
      let R₀ : TauCeti.SU2 := ⟨Matrix.of ![![α, -starRingEnd ℂ β], ![β, starRingEnd ℂ α]],
        mk_su2_of_norm_sq_eq_one hnorm⟩
      refine ⟨R₀, by simp, ?_⟩
      simp only [R₀, Matrix.star_apply, Complex.star_def, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Fin.isValue, α, β, map_div₀, map_neg, Complex.conj_conj,
        Complex.conj_ofReal]
      field_simp [hr_ne]
      ring
    · push Not at hcd
      rcases hcd with ⟨rfl, rfl⟩
      exact ⟨1, by simp, by simp⟩

private lemma exists_su2_gqsp_of_pair : ∀ (n : ℕ) (P Q : Polynomial ℂ),
    P.natDegree ≤ n → Q.natDegree ≤ n →
    (∀ z : ℂ, ‖z‖ = 1 → ‖P.eval z‖ ^ 2 + ‖Q.eval z‖ ^ 2 = 1) →
    ∃ R : Fin (n + 1) → TauCeti.SU2, ∀ z : ℂ,
      gqspProduct R z 0 0 = P.eval z ∧ gqspProduct R z 1 0 = Q.eval z
  | 0, P, Q, hPdeg, hQdeg, hPQ => by
    have hPeq : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (by omega)
    have hQeq : Q = Polynomial.C (Q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (by omega)
    have hnorm : ‖P.coeff 0‖ ^ 2 + ‖Q.coeff 0‖ ^ 2 = 1 := by
      have h1 := hPQ 1 (by simp)
      rw [hPeq, hQeq] at h1
      simpa using h1
    let R₀ : TauCeti.SU2 :=
      ⟨Matrix.of ![![P.coeff 0, -starRingEnd ℂ (Q.coeff 0)],
          ![Q.coeff 0, starRingEnd ℂ (P.coeff 0)]],
        mk_su2_of_norm_sq_eq_one hnorm⟩
    refine ⟨fun _ ↦ R₀, fun z ↦ ?_⟩
    rw [hPeq, hQeq]
    simp [R₀]
  | n + 1, P, Q, hPdeg, hQdeg, hPQ => by
    have hH : P * recipConjPoly (n + 1) P + Q * recipConjPoly (n + 1) Q =
        Polynomial.X ^ (n + 1) := by
      refine poly_eq_of_eq_on_unit_circle fun z hz ↦ ?_
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
        recipConjPoly_eval_of_norm_eq_one hPdeg hz, recipConjPoly_eval_of_norm_eq_one hQdeg hz]
      have h1 : P.eval z * (z ^ (n + 1) * starRingEnd ℂ (P.eval z)) +
          Q.eval z * (z ^ (n + 1) * starRingEnd ℂ (Q.eval z)) =
          z ^ (n + 1) * (((‖P.eval z‖ ^ 2 + ‖Q.eval z‖ ^ 2 : ℝ) : ℂ)) := by
        rw [Complex.ofReal_add, ← mul_conj_eq_ofReal_sq, ← mul_conj_eq_ofReal_sq]
        ring
      rw [h1, hPQ z hz, Complex.ofReal_one, mul_one]
    have horth : P.coeff 0 * starRingEnd ℂ (P.coeff (n + 1)) +
        Q.coeff 0 * starRingEnd ℂ (Q.coeff (n + 1)) = 0 := by
      have hc := congrArg (fun q ↦ q.coeff 0) hH
      have hne : n + 1 ≠ 0 := Nat.succ_ne_zero n
      simp only [Polynomial.coeff_add, Polynomial.mul_coeff_zero, recipConjPoly_coeff,
        Nat.zero_le, ↓reduceIte, Nat.sub_zero, Polynomial.coeff_X_pow, hne.symm] at hc
      exact hc
    obtain ⟨R₀, htop, hbot⟩ := exists_su2_step horth
    let M : Matrix (Fin 2) (Fin 2) ℂ := star (R₀ : Matrix (Fin 2) (Fin 2) ℂ)
    let P₁ : Polynomial ℂ := Polynomial.C (M 0 0) * P + Polynomial.C (M 0 1) * Q
    let Qtilde : Polynomial ℂ := Polynomial.C (M 1 0) * P + Polynomial.C (M 1 1) * Q
    let Q₁ : Polynomial ℂ := Qtilde.divX
    have hP₁_deg : P₁.natDegree ≤ n := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
      simp only [P₁, Polynomial.coeff_add, Polynomial.coeff_C_mul]
      by_cases hkn : k = n + 1
      · subst hkn; exact htop
      · have hPk : P.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        have hQk : Q.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        rw [hPk, hQk, mul_zero, mul_zero, add_zero]
    have hQtilde_zero : Qtilde.coeff 0 = 0 := by simpa [Qtilde, M] using hbot
    have hQtilde_eq : Polynomial.X * Q₁ = Qtilde := by
      have h := Polynomial.X_mul_divX_add Qtilde
      rw [hQtilde_zero, map_zero, add_zero] at h
      exact h
    have hQtilde_deg : Qtilde.natDegree ≤ n + 1 :=
      (Polynomial.natDegree_add_le _ _).trans <| max_le
        ((Polynomial.natDegree_C_mul_le _ _).trans hPdeg)
        ((Polynomial.natDegree_C_mul_le _ _).trans hQdeg)
    have hQ₁_deg : Q₁.natDegree ≤ n := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
      rw [Polynomial.coeff_divX]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hR₀_unit : (R₀ : Matrix (Fin 2) (Fin 2) ℂ) ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
      Matrix.specialUnitaryGroup_le_unitaryGroup R₀.property
    have hR₀_mul_M : (R₀ : Matrix (Fin 2) (Fin 2) ℂ) * M = 1 :=
      (Matrix.mem_unitaryGroup_iff).mp hR₀_unit
    have hM_unit : M ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff']
      simpa [M] using hR₀_mul_M
    have hP₁Q₁_norm : ∀ z : ℂ, ‖z‖ = 1 → ‖P₁.eval z‖ ^ 2 + ‖Q₁.eval z‖ ^ 2 = 1 := by
      intro z hz
      have hQeval : Qtilde.eval z = z * Q₁.eval z := by
        have h := congrArg (fun q ↦ q.eval z) hQtilde_eq
        simpa [Polynomial.eval_mul, Polynomial.eval_X] using h.symm
      have hnormQ : ‖Q₁.eval z‖ = ‖Qtilde.eval z‖ := by rw [hQeval, norm_mul, hz, one_mul]
      rw [hnormQ]
      have hvec : Matrix.mulVec M ![P.eval z, Q.eval z] = ![P₁.eval z, Qtilde.eval z] := by
        ext i
        fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, P₁, Qtilde]
      have hiso := (Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM M).mp hM_unit
        (WithLp.toLp 2 ![P.eval z, Q.eval z])
      have hsq := congrArg (fun x : ℝ ↦ x ^ 2) hiso
      simp only [EuclideanSpace.norm_sq_eq, Matrix.toEuclideanCLM_toLp,
        hvec, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hsq
      exact hsq.trans (hPQ z hz)
    obtain ⟨R', hR'⟩ := exists_su2_gqsp_of_pair n P₁ Q₁ hP₁_deg hQ₁_deg hP₁Q₁_norm
    let Rfull : Fin (n + 2) → TauCeti.SU2 := Fin.cons (α := fun _ ↦ TauCeti.SU2) R₀ R'
    refine ⟨Rfull, fun z ↦ ?_⟩
    have hsucc : (fun i : Fin (n + 1) ↦ Rfull i.succ) = R' := by
      ext i; simp [Rfull]
    have hmul0 : ∀ i : Fin 2,
        gqspProduct Rfull z i 0 =
          (R₀ : Matrix (Fin 2) (Fin 2) ℂ) i 0 * P₁.eval z +
            (R₀ : Matrix (Fin 2) (Fin 2) ℂ) i 1 * (z * Q₁.eval z) := by
      intro i
      rw [gqspProduct_succ, hsucc, Matrix.mul_assoc, Matrix.mul_apply, Fin.sum_univ_two]
      simp only [Rfull, Fin.cons_zero, Matrix.mul_apply, Fin.sum_univ_two,
        signalOp_apply_zero_zero, signalOp_apply_zero_one, signalOp_apply_one_zero,
        signalOp_apply_one_one, one_mul, zero_mul, add_zero, zero_add, (hR' z).1, (hR' z).2]
    have hQeval : z * Q₁.eval z = Qtilde.eval z := by
      have h := congrArg (fun q ↦ q.eval z) hQtilde_eq
      simpa [Polynomial.eval_mul, Polynomial.eval_X] using h
    have hrec : ∀ i : Fin 2,
        (R₀ : Matrix (Fin 2) (Fin 2) ℂ) i 0 * P₁.eval z +
          (R₀ : Matrix (Fin 2) (Fin 2) ℂ) i 1 * Qtilde.eval z =
        if i = 0 then P.eval z else Q.eval z := by
      intro i
      have h00 := congrFun (congrFun hR₀_mul_M i) 0
      have h01 := congrFun (congrFun hR₀_mul_M i) 1
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] at h00 h01
      simp only [P₁, Qtilde, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
      calc
        (R₀ : Matrix (Fin 2) (Fin 2) ℂ) i 0 * (M 0 0 * P.eval z + M 0 1 * Q.eval z) +
            (R₀ : Matrix (Fin 2) (Fin 2) ℂ) i 1 * (M 1 0 * P.eval z + M 1 1 * Q.eval z)
          = ((R₀ : Matrix (Fin 2) (Fin 2) ℂ) i 0 * M 0 0 +
              (R₀ : Matrix (Fin 2) (Fin 2) ℂ) i 1 * M 1 0) * P.eval z +
            ((R₀ : Matrix (Fin 2) (Fin 2) ℂ) i 0 * M 0 1 +
              (R₀ : Matrix (Fin 2) (Fin 2) ℂ) i 1 * M 1 1) * Q.eval z := by ring
        _ = (if i = 0 then (1 : ℂ) else 0) * P.eval z +
            (if i = 1 then (1 : ℂ) else 0) * Q.eval z := by rw [h00, h01]
        _ = if i = 0 then P.eval z else Q.eval z := by fin_cases i <;> simp
    constructor
    · rw [hmul0 0, hQeval]; simpa using hrec 0
    · rw [hmul0 1, hQeval]; simpa using hrec 1

/-- **GQSP Theorem** (`main.tex:384-389`, adapted from Motlagh–Wiebe 2024): for every complex
polynomial `P(z)` of degree at most `n` satisfying `|P(z)| ≤ 1` on `𝕋`, there exist single-qubit
operations `R₀, R₁, …, Rₙ ∈ SU(2)` such that `⟨0| R₀ w̃(z) R₁ w̃(z) ⋯ w̃(z) Rₙ |0⟩ = P(z)` for
all `z ∈ ℂ`. -/
theorem gqsp_theorem {n : ℕ} {P : Polynomial ℂ}
    (hdeg : P.natDegree ≤ n) (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖P.eval z‖ ≤ 1) :
    ∃ R : Fin (n + 1) → TauCeti.SU2, ∀ z : ℂ, gqspProduct R z 0 0 = P.eval z := by
  obtain ⟨Q, hQdeg, hPQ⟩ := exists_fejerRiesz_complement hdeg hP
  obtain ⟨R, hR⟩ := exists_su2_gqsp_of_pair n P Q hdeg hQdeg hPQ
  exact ⟨R, fun z ↦ (hR z).1⟩

/-! ### Two-Pauli-Rotation Normal Form (`main.tex:390`) -/

/-- Pauli-`X` rotation `exp(i θ X)` in `SU(2)`. -/
noncomputable def pauliRotX (θ : ℝ) : TauCeti.SU2 :=
  ⟨Matrix.of ![![(Real.cos θ : ℂ), (Real.sin θ : ℂ) * Complex.I],
      ![(Real.sin θ : ℂ) * Complex.I, (Real.cos θ : ℂ)]], by
    have hnorm : ‖(Real.cos θ : ℂ)‖ ^ 2 + ‖(Real.sin θ : ℂ) * Complex.I‖ ^ 2 = 1 := by
      simp only [Complex.norm_real, norm_mul, Complex.norm_I, mul_one, Real.norm_eq_abs, sq_abs]
      exact Real.cos_sq_add_sin_sq θ
    have h := mk_su2_of_norm_sq_eq_one hnorm
    convert h using 1
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
        Fin.zero_eta, Fin.mk_one, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg,
        neg_neg]⟩

/-- Pauli-`Z` rotation `exp(i φ Z) = diag(e^{iφ}, e^{-iφ})` in `SU(2)`, reusing
`TauCeti.SU2.torusExp`. -/
noncomputable def pauliRotZ (φ : ℝ) : TauCeti.SU2 :=
  TauCeti.SU2.torusExp φ

private lemma su2_euler_ZXZ (U : TauCeti.SU2) :
    ∃ α θ β : ℝ, U = pauliRotZ α * pauliRotX θ * pauliRotZ β := by
  have hU_unit : (U : Matrix (Fin 2) (Fin 2) ℂ) ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
    Matrix.specialUnitaryGroup_le_unitaryGroup U.property
  have hdet : (U : Matrix (Fin 2) (Fin 2) ℂ).det = 1 :=
    (Matrix.mem_specialUnitaryGroup_iff.mp U.property).2
  have hstar_mul : star (U : Matrix (Fin 2) (Fin 2) ℂ) * (U : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
    (Matrix.mem_unitaryGroup_iff').mp hU_unit
  set a := (U : Matrix (Fin 2) (Fin 2) ℂ) 0 0
  set b := (U : Matrix (Fin 2) (Fin 2) ℂ) 0 1
  set c := (U : Matrix (Fin 2) (Fin 2) ℂ) 1 0
  set d := (U : Matrix (Fin 2) (Fin 2) ℂ) 1 1
  have hcol0 : ‖a‖ ^ 2 + ‖c‖ ^ 2 = 1 := by
    have h00 := congrFun (congrFun hstar_mul 0) 0
    simp only [Matrix.mul_apply, Matrix.star_apply, Complex.star_def, Fin.sum_univ_two,
      Matrix.one_apply_eq] at h00
    have hC : ((‖a‖ ^ 2 + ‖c‖ ^ 2 : ℝ) : ℂ) = 1 := by
      rw [Complex.ofReal_add, ← conj_mul_eq_ofReal_sq a, ← conj_mul_eq_ofReal_sq c]
      exact h00
    exact Complex.ofReal_injective (by simpa using hC)
  have hU_eq : b = -starRingEnd ℂ c ∧ d = starRingEnd ℂ a := by
    have hadj : (U : Matrix (Fin 2) (Fin 2) ℂ).adjugate =
        star (U : Matrix (Fin 2) (Fin 2) ℂ) := by
      have h1 := Matrix.mul_adjugate (U : Matrix (Fin 2) (Fin 2) ℂ)
      rw [hdet, one_smul] at h1
      calc
        (U : Matrix (Fin 2) (Fin 2) ℂ).adjugate
          = (star (U : Matrix (Fin 2) (Fin 2) ℂ) * (U : Matrix (Fin 2) (Fin 2) ℂ)) *
              (U : Matrix (Fin 2) (Fin 2) ℂ).adjugate := by rw [hstar_mul, one_mul]
        _ = star (U : Matrix (Fin 2) (Fin 2) ℂ) := by rw [Matrix.mul_assoc, h1, mul_one]
    have h01 := congrFun (congrFun hadj 0) 1
    have h11 := congrFun (congrFun hadj 1) 1
    simp only [Matrix.adjugate_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.star_apply, Complex.star_def] at h01 h11
    constructor
    · have := congrArg Neg.neg h01
      simpa [b, c] using this
    · have := congrArg (starRingEnd ℂ) h11
      simpa [a, d] using this.symm
  have ha_le : ‖a‖ ≤ 1 := by nlinarith [norm_nonneg a, sq_nonneg ‖c‖]
  let θ : ℝ := Real.arccos ‖a‖
  have hcos : Real.cos θ = ‖a‖ := Real.cos_arccos (by linarith [norm_nonneg a]) ha_le
  have hsin : Real.sin θ = ‖c‖ := by
    rw [Real.sin_arccos]
    have hsq : 1 - ‖a‖ ^ 2 = ‖c‖ ^ 2 := by linarith
    rw [hsq, Real.sqrt_sq (norm_nonneg c)]
  let φ₁ : ℝ := Complex.arg a
  let φ₂ : ℝ := Complex.arg (-c * Complex.I)
  let α : ℝ := (φ₁ - φ₂) / 2
  let β : ℝ := (φ₁ + φ₂) / 2
  refine ⟨α, θ, β, Subtype.ext ?_⟩
  have hZ : ∀ t : ℝ, (pauliRotZ t : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.diagonal ![Complex.exp ((t : ℂ) * Complex.I),
        Complex.exp (-((t : ℂ) * Complex.I))] := fun t ↦ TauCeti.SU2.coe_torusExp t
  have ha_polar : a = (‖a‖ : ℂ) * Complex.exp ((φ₁ : ℂ) * Complex.I) :=
    (Complex.norm_mul_exp_arg_mul_I a).symm
  have hc_polar : c = (‖c‖ : ℂ) * Complex.I * Complex.exp ((φ₂ : ℂ) * Complex.I) := by
    have h := Complex.norm_mul_exp_arg_mul_I (-c * Complex.I)
    have hnorm : ‖-c * Complex.I‖ = ‖c‖ := by simp
    rw [hnorm] at h
    have hmul : (‖c‖ : ℂ) * Complex.exp ((φ₂ : ℂ) * Complex.I) * Complex.I = c := by
      calc
        (‖c‖ : ℂ) * Complex.exp ((φ₂ : ℂ) * Complex.I) * Complex.I
          = (-c * Complex.I) * Complex.I := by rw [h]
        _ = -c * (Complex.I * Complex.I) := by ring
        _ = c := by rw [Complex.I_mul_I]; ring
    calc
      c = (‖c‖ : ℂ) * Complex.exp ((φ₂ : ℂ) * Complex.I) * Complex.I := hmul.symm
      _ = (‖c‖ : ℂ) * Complex.I * Complex.exp ((φ₂ : ℂ) * Complex.I) := by ring
  have hexp_add : Complex.exp ((α : ℂ) * Complex.I) * Complex.exp ((β : ℂ) * Complex.I) =
      Complex.exp ((φ₁ : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; simp only [α, β]; push_cast; ring
  have hexp_sub : Complex.exp (-((α : ℂ) * Complex.I)) * Complex.exp ((β : ℂ) * Complex.I) =
      Complex.exp ((φ₂ : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; simp only [α, β]; push_cast; ring
  have hexp_sub' : Complex.exp ((α : ℂ) * Complex.I) * Complex.exp (-((β : ℂ) * Complex.I)) =
      Complex.exp (-((φ₂ : ℂ) * Complex.I)) := by
    rw [← Complex.exp_add]; congr 1; simp only [α, β]; push_cast; ring
  have hexp_add' : Complex.exp (-((α : ℂ) * Complex.I)) * Complex.exp (-((β : ℂ) * Complex.I)) =
      Complex.exp (-((φ₁ : ℂ) * Complex.I)) := by
    rw [← Complex.exp_add]; congr 1; simp only [α, β]; push_cast; ring
  have hprod :
      ((pauliRotZ α * pauliRotX θ * pauliRotZ β : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.of fun i j ↦
        (![Complex.exp ((α : ℂ) * Complex.I), Complex.exp (-((α : ℂ) * Complex.I))] i) *
          (pauliRotX θ : Matrix (Fin 2) (Fin 2) ℂ) i j *
          (![Complex.exp ((β : ℂ) * Complex.I), Complex.exp (-((β : ℂ) * Complex.I))] j) := by
    simp only [Submonoid.coe_mul, hZ]
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    rfl
  rw [hprod]
  ext i j
  fin_cases i <;> fin_cases j
  · change a = Complex.exp ((α : ℂ) * Complex.I) * (Real.cos θ : ℂ) *
        Complex.exp ((β : ℂ) * Complex.I)
    rw [hcos]
    calc
      a = (‖a‖ : ℂ) * Complex.exp ((φ₁ : ℂ) * Complex.I) := ha_polar
      _ = (‖a‖ : ℂ) * (Complex.exp ((α : ℂ) * Complex.I) *
            Complex.exp ((β : ℂ) * Complex.I)) := by rw [hexp_add]
      _ = Complex.exp ((α : ℂ) * Complex.I) * (‖a‖ : ℂ) *
            Complex.exp ((β : ℂ) * Complex.I) := by ring
  · change b = Complex.exp ((α : ℂ) * Complex.I) * ((Real.sin θ : ℂ) * Complex.I) *
        Complex.exp (-((β : ℂ) * Complex.I))
    rw [hsin, hU_eq.1]
    calc
      -starRingEnd ℂ c
        = -starRingEnd ℂ ((‖c‖ : ℂ) * Complex.I * Complex.exp ((φ₂ : ℂ) * Complex.I)) :=
            congrArg (fun x ↦ -starRingEnd ℂ x) hc_polar
      _ = (‖c‖ : ℂ) * Complex.I * Complex.exp (-((φ₂ : ℂ) * Complex.I)) := by
            rw [map_mul, map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_conj]
            simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
            ring_nf
      _ = (‖c‖ : ℂ) * Complex.I *
            (Complex.exp ((α : ℂ) * Complex.I) * Complex.exp (-((β : ℂ) * Complex.I))) := by
            rw [hexp_sub']
      _ = Complex.exp ((α : ℂ) * Complex.I) * ((‖c‖ : ℂ) * Complex.I) *
            Complex.exp (-((β : ℂ) * Complex.I)) := by ring
  · change c = Complex.exp (-((α : ℂ) * Complex.I)) * ((Real.sin θ : ℂ) * Complex.I) *
        Complex.exp ((β : ℂ) * Complex.I)
    rw [hsin]
    calc
      c = (‖c‖ : ℂ) * Complex.I * Complex.exp ((φ₂ : ℂ) * Complex.I) := hc_polar
      _ = (‖c‖ : ℂ) * Complex.I *
            (Complex.exp (-((α : ℂ) * Complex.I)) * Complex.exp ((β : ℂ) * Complex.I)) := by
            rw [hexp_sub]
      _ = Complex.exp (-((α : ℂ) * Complex.I)) * ((‖c‖ : ℂ) * Complex.I) *
            Complex.exp ((β : ℂ) * Complex.I) := by ring
  · change d = Complex.exp (-((α : ℂ) * Complex.I)) * (Real.cos θ : ℂ) *
        Complex.exp (-((β : ℂ) * Complex.I))
    rw [hcos, hU_eq.2]
    calc
      starRingEnd ℂ a
        = starRingEnd ℂ ((‖a‖ : ℂ) * Complex.exp ((φ₁ : ℂ) * Complex.I)) :=
            congrArg (starRingEnd ℂ) ha_polar
      _ = (‖a‖ : ℂ) * Complex.exp (-((φ₁ : ℂ) * Complex.I)) := by
            rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
            simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
            ring_nf
      _ = (‖a‖ : ℂ) *
            (Complex.exp (-((α : ℂ) * Complex.I)) * Complex.exp (-((β : ℂ) * Complex.I))) := by
            rw [hexp_add']
      _ = Complex.exp (-((α : ℂ) * Complex.I)) * (‖a‖ : ℂ) *
            Complex.exp (-((β : ℂ) * Complex.I)) := by ring

private lemma signalOp_mul_pauliRotZ (z : ℂ) (α : ℝ) :
    signalOp z * (pauliRotZ α : Matrix (Fin 2) (Fin 2) ℂ) =
      (pauliRotZ α : Matrix (Fin 2) (Fin 2) ℂ) * signalOp z := by
  ext i j
  simp only [pauliRotZ, TauCeti.SU2.coe_torusExp, signalOp, Matrix.diagonal_mul_diagonal]
  fin_cases i <;> fin_cases j <;> simp [mul_comm]

/-- Two-Pauli-rotation normal form of the GQSP theorem (`main.tex:390`): the operations
`R₁, …, Rₙ` can be chosen as products `pauliRotX θₖ * pauliRotZ βₖ` of only two Pauli rotations
(`X` and `Z`). -/
theorem gqsp_theorem_two_pauli_rotations {n : ℕ} {P : Polynomial ℂ}
    (hdeg : P.natDegree ≤ n) (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖P.eval z‖ ≤ 1) :
    ∃ (R₀ : TauCeti.SU2) (θ β : Fin n → ℝ),
      ∀ z : ℂ, gqspProduct
        (Fin.cons (α := fun _ ↦ TauCeti.SU2) R₀ (fun i ↦ pauliRotX (θ i) * pauliRotZ (β i)))
        z 0 0 = P.eval z := by
  obtain ⟨R, hR⟩ := gqsp_theorem hdeg hP
  suffices hnorm : ∀ (m : ℕ) (S : Fin (m + 1) → TauCeti.SU2),
      ∃ (S₀ : TauCeti.SU2) (θ β : Fin m → ℝ),
        ∀ z : ℂ, gqspProduct
          (Fin.cons (α := fun _ ↦ TauCeti.SU2) S₀ (fun i ↦ pauliRotX (θ i) * pauliRotZ (β i)))
          z = gqspProduct S z by
    obtain ⟨R₀, θ, β, hEq⟩ := hnorm n R
    exact ⟨R₀, θ, β, fun z ↦ by rw [hEq z, hR z]⟩
  intro m
  induction m with
  | zero =>
    intro S
    refine ⟨S 0, Fin.elim0, Fin.elim0, fun z ↦ ?_⟩
    simp
  | succ m ih =>
    intro S
    obtain ⟨T₀, θ', β', hT⟩ := ih (fun i ↦ S i.succ)
    obtain ⟨α, θ₀, β₀, hT₀⟩ := su2_euler_ZXZ T₀
    let θall : Fin (m + 1) → ℝ := Fin.cons (α := fun _ ↦ ℝ) θ₀ θ'
    let βall : Fin (m + 1) → ℝ := Fin.cons (α := fun _ ↦ ℝ) β₀ β'
    refine ⟨S 0 * pauliRotZ α, θall, βall, fun z ↦ ?_⟩
    have hsucc : (fun i : Fin (m + 1) ↦
        Fin.cons (α := fun _ ↦ TauCeti.SU2) (S 0 * pauliRotZ α)
          (fun j : Fin (m + 1) ↦ pauliRotX (θall j) * pauliRotZ (βall j)) i.succ) =
        Fin.cons (α := fun _ ↦ TauCeti.SU2) (pauliRotX θ₀ * pauliRotZ β₀)
          (fun j : Fin m ↦ pauliRotX (θ' j) * pauliRotZ (β' j)) := by
      ext i
      cases i using Fin.cases <;> simp [θall, βall]
    rw [gqspProduct_succ, Fin.cons_zero, hsucc, gqspProduct_succ]
    cases m with
    | zero =>
      simp only [gqspProduct_zero, Submonoid.coe_mul, Fin.cons_zero]
      have hT' := hT z
      simp only [gqspProduct_zero, Fin.cons_zero, hT₀, Submonoid.coe_mul] at hT'
      rw [← hT']
      calc
        (S 0 : Matrix (Fin 2) (Fin 2) ℂ) * (pauliRotZ α : Matrix (Fin 2) (Fin 2) ℂ) *
            signalOp z * ((pauliRotX θ₀ : Matrix (Fin 2) (Fin 2) ℂ) *
              (pauliRotZ β₀ : Matrix (Fin 2) (Fin 2) ℂ))
          = (S 0 : Matrix (Fin 2) (Fin 2) ℂ) *
              ((pauliRotZ α : Matrix (Fin 2) (Fin 2) ℂ) * signalOp z) *
              ((pauliRotX θ₀ : Matrix (Fin 2) (Fin 2) ℂ) *
                (pauliRotZ β₀ : Matrix (Fin 2) (Fin 2) ℂ)) := by simp [Matrix.mul_assoc]
        _ = (S 0 : Matrix (Fin 2) (Fin 2) ℂ) * signalOp z *
              ((pauliRotZ α : Matrix (Fin 2) (Fin 2) ℂ) *
                (pauliRotX θ₀ : Matrix (Fin 2) (Fin 2) ℂ) *
                (pauliRotZ β₀ : Matrix (Fin 2) (Fin 2) ℂ)) := by
              rw [← signalOp_mul_pauliRotZ]
              simp [Matrix.mul_assoc]
    | succ m' =>
      have hT' := hT z
      simp only [gqspProduct_succ, Fin.cons_zero, Fin.cons_succ, hT₀, Submonoid.coe_mul] at hT' ⊢
      rw [← hT']
      calc
        (S 0 : Matrix (Fin 2) (Fin 2) ℂ) * (pauliRotZ α : Matrix (Fin 2) (Fin 2) ℂ) *
            signalOp z *
            (((pauliRotX θ₀ : Matrix (Fin 2) (Fin 2) ℂ) *
                (pauliRotZ β₀ : Matrix (Fin 2) (Fin 2) ℂ)) * signalOp z *
              gqspProduct (fun i ↦ pauliRotX (θ' i) * pauliRotZ (β' i)) z)
          = (S 0 : Matrix (Fin 2) (Fin 2) ℂ) *
              ((pauliRotZ α : Matrix (Fin 2) (Fin 2) ℂ) * signalOp z) *
              (((pauliRotX θ₀ : Matrix (Fin 2) (Fin 2) ℂ) *
                  (pauliRotZ β₀ : Matrix (Fin 2) (Fin 2) ℂ)) * signalOp z *
                gqspProduct (fun i ↦ pauliRotX (θ' i) * pauliRotZ (β' i)) z) := by
              simp [Matrix.mul_assoc]
        _ = (S 0 : Matrix (Fin 2) (Fin 2) ℂ) * signalOp z *
              ((pauliRotZ α : Matrix (Fin 2) (Fin 2) ℂ) *
                (pauliRotX θ₀ : Matrix (Fin 2) (Fin 2) ℂ) *
                (pauliRotZ β₀ : Matrix (Fin 2) (Fin 2) ℂ) * signalOp z *
                gqspProduct (fun i ↦ pauliRotX (θ' i) * pauliRotZ (β' i)) z) := by
              rw [← signalOp_mul_pauliRotZ]
              simp [Matrix.mul_assoc]

/-! ### Lifted Matrix GQSP Unitary (`main.tex:394-398`) -/

private def bitToFin2 (b : Fin 1 → Bool) : Fin 2 :=
  if b 0 then 1 else 0

private lemma bitToFin2_ancZero : bitToFin2 (ancZero 1) = 0 := by
  simp [bitToFin2, ancZero_apply]

/-- The controlled unitary `C(U) = diag(I, U)` acting on 1 control qubit and `ι`
(`main.tex:396`). -/
def controlledUnitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) : Matrix.unitaryGroup ((Fin 1 → Bool) × ι) ℂ :=
  ⟨Matrix.of fun p q ↦
      if p.1 = q.1 then (if p.1 0 then U.1 p.2 q.2 else if p.2 = q.2 then 1 else 0)
      else 0, by
    rw [Matrix.mem_unitaryGroup_iff']
    ext ⟨b₁, i⟩ ⟨b₂, j⟩
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.of_apply, Matrix.one_apply,
      Fintype.sum_prod_type]
    by_cases hb : b₁ = b₂
    · subst hb
      rw [Finset.sum_eq_single b₁]
      · simp only [↓reduceIte, Prod.mk.injEq, true_and]
        by_cases h0 : b₁ 0 = true
        · simp only [h0, ↓reduceIte]
          have hU := congrFun (congrFun (Matrix.UnitaryGroup.star_mul_self U) i) j
          simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] using hU
        · simp only [h0, Bool.false_eq_true, ↓reduceIte]
          rw [Finset.sum_eq_single i]
          · simp
          · intro k _ hki
            simp [hki]
          · intro h
            exact absurd (Finset.mem_univ i) h
      · intro b _ hbb₁
        exact Finset.sum_eq_zero fun k _ ↦ by simp [hbb₁]
      · intro h
        exact absurd (Finset.mem_univ b₁) h
    · simp only [Prod.mk.injEq, hb, false_and, ↓reduceIte]
      refine Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases h1 : b = b₁
      · subst h1; simp [hb]
      · simp [h1]⟩

/-- The single-qubit `SU(2)` operator `R ⊗ I` acting on the first qubit of `(Fin 1 → Bool) × ι`. -/
def singleQubitOnFirst {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : TauCeti.SU2) : Matrix.unitaryGroup ((Fin 1 → Bool) × ι) ℂ :=
  ⟨Matrix.of fun p q ↦
      if p.2 = q.2 then (R : Matrix (Fin 2) (Fin 2) ℂ) (bitToFin2 p.1) (bitToFin2 q.1) else 0, by
    rw [Matrix.mem_unitaryGroup_iff']
    ext ⟨b₁, i⟩ ⟨b₂, j⟩
    have hR : star (R : Matrix (Fin 2) (Fin 2) ℂ) * (R : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
      (Matrix.mem_unitaryGroup_iff').mp (Matrix.specialUnitaryGroup_le_unitaryGroup R.property)
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.of_apply, Matrix.one_apply,
      Fintype.sum_prod_type]
    by_cases hij : i = j
    · subst hij
      trans ∑ b : Fin 1 → Bool,
          star ((R : Matrix (Fin 2) (Fin 2) ℂ) (bitToFin2 b) (bitToFin2 b₁)) *
            (R : Matrix (Fin 2) (Fin 2) ℂ) (bitToFin2 b) (bitToFin2 b₂)
      · refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hki; simp [hki]
        · intro h; exact absurd (Finset.mem_univ i) h
      · have heq_sum :
            (∑ b : Fin 1 → Bool,
              star ((R : Matrix (Fin 2) (Fin 2) ℂ) (bitToFin2 b) (bitToFin2 b₁)) *
                (R : Matrix (Fin 2) (Fin 2) ℂ) (bitToFin2 b) (bitToFin2 b₂)) =
            ∑ c : Fin 2,
              star ((R : Matrix (Fin 2) (Fin 2) ℂ) c (bitToFin2 b₁)) *
                (R : Matrix (Fin 2) (Fin 2) ℂ) c (bitToFin2 b₂) := by
          refine Fintype.sum_equiv
            { toFun := bitToFin2
              invFun := fun c _ ↦ decide (c = 1)
              left_inv := fun b ↦ by
                ext k; fin_cases k
                change decide ((if b 0 = true then (1 : Fin 2) else 0) = 1) = b 0
                cases b 0 <;> rfl
              right_inv := fun c ↦ by fin_cases c <;> rfl }
            _ _ fun _ ↦ rfl
        rw [heq_sum]
        have hRij := congrFun (congrFun hR (bitToFin2 b₁)) (bitToFin2 b₂)
        simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] at hRij
        rw [hRij]
        have hiff : bitToFin2 b₁ = bitToFin2 b₂ ↔ b₁ = b₂ := by
          constructor
          · intro h
            ext k; fin_cases k
            simp only [bitToFin2] at h
            cases h1 : b₁ 0 <;> cases h2 : b₂ 0 <;> simp_all
          · intro h; rw [h]
        simp [hiff]
    · simp only [Prod.mk.injEq, hij, and_false, ↓reduceIte]
      refine Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hki : k = i
      · subst hki; simp [hij]
      · simp [hki]⟩

/-- The lifted GQSP unitary circuit `(R₀ ⊗ I) C(U) (R₁ ⊗ I) C(U) ⋯ C(U) (Rₙ ⊗ I)`
(`main.tex:394-398`). -/
def gqspUnitary : ∀ {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι],
    (Fin (n + 1) → TauCeti.SU2) → Matrix.unitaryGroup ι ℂ →
      Matrix.unitaryGroup ((Fin 1 → Bool) × ι) ℂ
  | 0, _, _, _, R, _ => singleQubitOnFirst (R 0)
  | _ + 1, _, _, _, R, U =>
      singleQubitOnFirst (R 0) * controlledUnitary U * gqspUnitary (fun i ↦ R i.succ) U

private noncomputable def gqspPolyMatrix :
    ∀ {n : ℕ}, (Fin (n + 1) → TauCeti.SU2) → Matrix (Fin 2) (Fin 2) (Polynomial ℂ)
  | 0, R => (R 0 : Matrix (Fin 2) (Fin 2) ℂ).map Polynomial.C
  | _ + 1, R =>
      (R 0 : Matrix (Fin 2) (Fin 2) ℂ).map Polynomial.C *
        Matrix.diagonal ![1, Polynomial.X] *
        gqspPolyMatrix (fun i ↦ R i.succ)

private lemma gqspPolyMatrix_eval : ∀ {n : ℕ} (R : Fin (n + 1) → TauCeti.SU2)
    (z : ℂ) (a b : Fin 2),
    (gqspPolyMatrix R a b).eval z = gqspProduct R z a b
  | 0, R, z, a, b => by simp [gqspPolyMatrix, gqspProduct]
  | n + 1, R, z, a, b => by
    have hstep : ∀ (A B : Matrix (Fin 2) (Fin 2) (Polynomial ℂ)) (i j : Fin 2),
        ((A * B) i j).eval z =
          (A.map (Polynomial.eval z) * B.map (Polynomial.eval z)) i j := by
      intro A B i j
      simp only [Matrix.mul_apply, Matrix.map_apply]
      change (Polynomial.evalRingHom z) (∑ k : Fin 2, A i k * B k j) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by simp
    have hdiag : (Matrix.diagonal ![1, Polynomial.X]).map (Polynomial.eval z) = signalOp z := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [signalOp]
    have hC : ((R 0 : Matrix (Fin 2) (Fin 2) ℂ).map Polynomial.C).map (Polynomial.eval z) =
        (R 0 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext i j; simp
    have hrec : (gqspPolyMatrix (fun i ↦ R i.succ)).map (Polynomial.eval z) =
        gqspProduct (fun i ↦ R i.succ) z := by
      ext i j
      exact gqspPolyMatrix_eval (fun i ↦ R i.succ) z i j
    simp only [gqspPolyMatrix, gqspProduct]
    rw [hstep]
    have hinner : ((R 0 : Matrix (Fin 2) (Fin 2) ℂ).map Polynomial.C *
        Matrix.diagonal ![1, Polynomial.X]).map (Polynomial.eval z) =
        (R 0 : Matrix (Fin 2) (Fin 2) ℂ) * signalOp z := by
      ext i j
      rw [Matrix.map_apply, hstep, hC, hdiag]
    rw [hinner, hrec]

private lemma gqspUnitary_block_eq_aeval : ∀ {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : Fin (n + 1) → TauCeti.SU2) (U : Matrix.unitaryGroup ι ℂ)
    (b₁ b₂ : Fin 1 → Bool) (i j : ι),
    (gqspUnitary R U).1 (b₁, i) (b₂, j) =
      Polynomial.aeval U.1 (gqspPolyMatrix R (bitToFin2 b₁) (bitToFin2 b₂)) i j
  | 0, ι, _, _, R, U, b₁, b₂, i, j => by
    simp only [gqspUnitary, gqspPolyMatrix, singleQubitOnFirst, Matrix.of_apply,
      Matrix.map_apply, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  | n + 1, ι, _, _, R, U, b₁, b₂, i, j => by
    have ih := gqspUnitary_block_eq_aeval (fun k ↦ R k.succ) U
    have hmul : (gqspUnitary R U).1 (b₁, i) (b₂, j) =
        ∑ p : (Fin 1 → Bool) × ι,
          ((singleQubitOnFirst (R 0) * controlledUnitary U).1 (b₁, i) p) *
            (gqspUnitary (fun k ↦ R k.succ) U).1 p (b₂, j) := by
      simp only [gqspUnitary, Matrix.UnitaryGroup.mul_val, Matrix.mul_apply]
    rw [hmul, Fintype.sum_prod_type]
    have hstep1 : ∀ (b b' : Fin 1 → Bool) (k l : ι),
        (singleQubitOnFirst (R 0) * controlledUnitary U).1 (b, k) (b', l) =
        (R 0 : Matrix (Fin 2) (Fin 2) ℂ) (bitToFin2 b) (bitToFin2 b') *
          (if b' 0 then U.1 k l else if k = l then 1 else 0) := by
      intro b b' k l
      rw [Matrix.UnitaryGroup.mul_val, Matrix.mul_apply, Fintype.sum_prod_type]
      simp only [singleQubitOnFirst, controlledUnitary, Matrix.of_apply]
      rw [Finset.sum_eq_single b']
      · rw [Finset.sum_eq_single k]
        · simp
        · intro m _ hmk; simp [Ne.symm hmk]
        · intro h; exact absurd (Finset.mem_univ k) h
      · intro c _ hcb'
        exact Finset.sum_eq_zero fun m _ ↦ by simp [hcb']
      · intro h; exact absurd (Finset.mem_univ b') h
    simp_rw [hstep1, ih]
    let hequiv : (Fin 1 → Bool) ≃ Fin 2 :=
      { toFun := bitToFin2
        invFun := fun c _ ↦ decide (c = 1)
        left_inv := fun b ↦ by
          ext k; fin_cases k
          change decide ((if b 0 = true then (1 : Fin 2) else 0) = 1) = b 0
          cases b 0 <;> rfl
        right_inv := fun c ↦ by fin_cases c <;> rfl }
    rw [Fintype.sum_equiv hequiv _
      (fun c : Fin 2 ↦ ∑ k : ι,
        (R 0 : Matrix (Fin 2) (Fin 2) ℂ) (bitToFin2 b₁) c *
          (if c = 1 then U.1 i k else if i = k then 1 else 0) *
          Polynomial.aeval U.1 (gqspPolyMatrix (fun m ↦ R m.succ) c (bitToFin2 b₂)) k j)
      (fun b ↦ by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hcond : (b 0 = true) ↔ (bitToFin2 b = 1) := by
          simp only [bitToFin2]
          cases b 0 <;> simp
        simp [hequiv, hcond])]
    simp only [gqspPolyMatrix, Matrix.mul_apply, Fin.sum_univ_two, map_add, map_mul,
      Matrix.add_apply, Matrix.map_apply, Polynomial.aeval_C, Matrix.diagonal_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      mul_zero, add_zero, zero_add, mul_one, Polynomial.aeval_X,
      Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply,
      smul_eq_mul]
    congr 1
    · rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [Ne.symm hki]
      · intro h; exact absurd (Finset.mem_univ i) h
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring

/-- Lifting a scalar GQSP protocol for `P` to `C(U) = diag(I, U)` yields an exact
`(1, 0)`-block-encoding of `P(U)` (`main.tex:394-398`). -/
theorem gqspUnitary_topLeftBlock {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Polynomial ℂ} {R : Fin (n + 1) → TauCeti.SU2}
    (hR : ∀ z : ℂ, gqspProduct R z 0 0 = P.eval z)
    (U : Matrix.unitaryGroup ι ℂ) :
    topLeftBlock 1 (gqspUnitary R U).1 = Polynomial.aeval U.1 P := by
  have hPeq : gqspPolyMatrix R 0 0 = P := by
    refine poly_eq_of_eq_on_unit_circle fun z _ ↦ ?_
    rw [gqspPolyMatrix_eval, hR z]
  ext i j
  rw [topLeftBlock_apply, gqspUnitary_block_eq_aeval, bitToFin2_ancZero, hPeq]

/-- The lifted GQSP unitary `(1, 0)`-block-encodes `P(U)` (`main.tex:394-398`). -/
theorem gqspUnitary_isBlockEncoding {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Polynomial ℂ} {R : Fin (n + 1) → TauCeti.SU2}
    (hR : ∀ z : ℂ, gqspProduct R z 0 0 = P.eval z)
    (U : Matrix.unitaryGroup ι ℂ) :
    IsBlockEncoding 1 0 (gqspUnitary R U) (Polynomial.aeval U.1 P) := by
  rw [isBlockEncoding_iff, gqspUnitary_topLeftBlock hR U, sub_self, norm_zero]

/-- Reindexing equivalence splitting `1 + a` ancilla qubits into `1` signal qubit and `a`
ancillas. -/
def splitFirstAncilla (a : ℕ) : (Fin (1 + a) → Bool) ≃ (Fin 1 → Bool) × (Fin a → Bool) where
  toFun f := (fun _ ↦ f ⟨0, by omega⟩, fun i ↦ f ⟨i.1 + 1, by omega⟩)
  invFun p i := if h : i.1 = 0 then p.1 0 else p.2 ⟨i.1 - 1, by omega⟩
  left_inv f := by
    ext ⟨k, hk⟩
    by_cases h0 : k = 0
    · subst h0; rfl
    · simp [h0, Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)]
  right_inv := by
    rintro ⟨g, h⟩
    ext k
    · fin_cases k; rfl
    · simp

private lemma splitFirstAncilla_ancZero (a : ℕ) :
    splitFirstAncilla a (ancZero (1 + a)) = (ancZero 1, ancZero a) := by
  ext k
  · simp [splitFirstAncilla, ancZero_apply]
  · simp [splitFirstAncilla, ancZero_apply]

/-- Composing a GQSP circuit with a unitary `U` acting on `(Fin a → Bool) × ι`, viewed as a
`(1 + a)`-ancilla unitary on `(Fin (1 + a) → Bool) × ι`. -/
def gqspComposedUnitary {n a : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : Fin (n + 1) → TauCeti.SU2)
    (U : Matrix.unitaryGroup ((Fin a → Bool) × ι) ℂ) :
    Matrix.unitaryGroup ((Fin (1 + a) → Bool) × ι) ℂ :=
  let e : (Fin (1 + a) → Bool) × ι ≃ (Fin 1 → Bool) × ((Fin a → Bool) × ι) :=
    (Equiv.prodCongr (splitFirstAncilla a) (Equiv.refl ι)).trans (Equiv.prodAssoc _ _ _)
  ⟨Matrix.reindex e.symm e.symm (gqspUnitary R U).1, by
    rw [Matrix.mem_unitaryGroup_iff']
    have hU := Matrix.UnitaryGroup.star_mul_self (gqspUnitary R U)
    calc
      star (Matrix.reindex e.symm e.symm (gqspUnitary R U).1) *
          Matrix.reindex e.symm e.symm (gqspUnitary R U).1
        = Matrix.reindex e.symm e.symm (star (gqspUnitary R U).1 * (gqspUnitary R U).1) := by
            ext p q
            simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
              Matrix.star_apply, Equiv.symm_symm]
            exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
      _ = 1 := by
            rw [hU]
            ext p q
            simp [Matrix.one_apply]⟩

/-- The top-left block of `gqspComposedUnitary R U` equals the top-left block of `P(U)`. -/
theorem gqspComposedUnitary_topLeftBlock {n a : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Polynomial ℂ} {R : Fin (n + 1) → TauCeti.SU2}
    (hR : ∀ z : ℂ, gqspProduct R z 0 0 = P.eval z)
    (U : Matrix.unitaryGroup ((Fin a → Bool) × ι) ℂ) :
    topLeftBlock (1 + a) (gqspComposedUnitary R U).1 =
      topLeftBlock a (Polynomial.aeval U.1 P) := by
  have h1 := gqspUnitary_topLeftBlock hR U
  ext i j
  have h2 := congrFun (congrFun h1 (ancZero a, i)) (ancZero a, j)
  simpa [gqspComposedUnitary, splitFirstAncilla_ancZero, topLeftBlock_apply] using h2

/-- Applying GQSP to an `n`-regular `(a, ε)`-block-encoding of `A` produces a genuine unitary
`(1 + a, √(n(n+1)(2n+1)/6) * ε)`-block-encoding of `P(A)`. -/
theorem gqspComposedUnitary_isBlockEncoding_of_isNRegular {n a : ℕ} {ε : ℝ}
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix.unitaryGroup ((Fin a → Bool) × ι) ℂ} {A : Matrix ι ι ℂ}
    {P : Polynomial ℂ} {R : Fin (n + 1) → TauCeti.SU2}
    (hdeg : P.natDegree ≤ n) (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖P.eval z‖ ≤ 1)
    (hR : ∀ z : ℂ, gqspProduct R z 0 0 = P.eval z)
    (hreg : IsNRegularBlockEncoding a ε n U A) :
    IsBlockEncoding (1 + a) (Real.sqrt ((n * (n + 1) * (2 * n + 1) : ℝ) / 6) * ε)
      (gqspComposedUnitary R U) (Polynomial.aeval A P) := by
  rw [isBlockEncoding_iff, gqspComposedUnitary_topLeftBlock hR U]
  exact eigenvalue_transformation_robustness hdeg
    ((poly_norm_le_one_on_disk_iff_circle P).mpr hP) hreg

/-- Exact specialization (`ε = 0`) of `gqspComposedUnitary_isBlockEncoding_of_isNRegular`. -/
theorem gqspComposedUnitary_isBlockEncoding_exact {n a : ℕ}
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix.unitaryGroup ((Fin a → Bool) × ι) ℂ} {A : Matrix ι ι ℂ}
    {P : Polynomial ℂ} {R : Fin (n + 1) → TauCeti.SU2}
    (hdeg : P.natDegree ≤ n) (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖P.eval z‖ ≤ 1)
    (hR : ∀ z : ℂ, gqspProduct R z 0 0 = P.eval z)
    (hreg : IsNRegularBlockEncoding a 0 n U A) :
    IsBlockEncoding (1 + a) 0 (gqspComposedUnitary R U) (Polynomial.aeval A P) := by
  simpa using gqspComposedUnitary_isBlockEncoding_of_isNRegular hdeg hP hR hreg

end Papers.arxiv_2604_19688
