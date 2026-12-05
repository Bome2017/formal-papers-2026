module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emile Anand, Elia Gorokhovsky, Jennifer
   Hritz, Jingtong Sun, "Good Stabilizer Codes from Shallow Clifford Circuits with Random
   Matchings", arXiv:2608.18536 (v1), https://arxiv.org/abs/2608.18536v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_18536.CliffordGroup

import Mathlib.Tactic.Positivity

/-!
# $2\times 2$ Skolem–Noether Theorem and Entangling Clifford Characterization

This module establishes an elementary $2\times 2$ Skolem–Noether theorem
(`skolem_noether_fin_two`), the tensor-factorization lemma for two-qubit Clifford gates
(`exists_piKronecker_of_cliffordConjIndex_zero_left`), and the complete equivalence
`IsEntanglingGate2 U ↔ IsEntanglingClifford2 U` used in Lemma 2.2 of
Emile Anand, Elia Gorokhovsky, Jennifer Hritz, and Jingtong Sun, *Good Stabilizer Codes from
Shallow Clifford Circuits with Random Matchings* (`arXiv:2608.18536v1`).

## Main declarations

* `Papers.arxiv_2608_18536.skolem_noether_fin_two`: every unital $*$-endomorphism of
  $M_2(\mathbb{C})$ is conjugation by a $2\times 2$ unitary matrix.
* `Papers.arxiv_2608_18536.exists_piKronecker_of_cliffordConjIndex_zero_left`,
  `Papers.arxiv_2608_18536.isEntanglingGate2_iff_isEntanglingClifford2`: Lemma 2.2
  characterization of entangling two-qubit Clifford gates.

## Source correspondence

* `arxiv_ver.tex`:
  - Section 2.2, Lemma 2.2 (`\label{lem:K'-reversible}`, lines 493–503):
    `skolem_noether_fin_two`, `exists_piKronecker_of_cliffordConjIndex_zero_left`,
    `isEntanglingGate2_iff_isEntanglingClifford2`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open Matrix

namespace Papers.arxiv_2608_18536

/-! ### 1. Elementary $2\times 2$ Skolem–Noether Theorem -/

private def stdE (r s : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = r ∧ j = s then 1 else 0

private lemma stdE_mul (r s t u : Fin 2) :
    stdE r s * stdE t u = if s = t then stdE r u else 0 := by
  ext i j; fin_cases r <;> fin_cases s <;> fin_cases t <;> fin_cases u <;>
    fin_cases i <;> fin_cases j <;> simp [stdE, Matrix.mul_apply]

private lemma stdE_conjTranspose (r s : Fin 2) : (stdE r s)ᴴ = stdE s r := by
  ext i j; fin_cases r <;> fin_cases s <;> fin_cases i <;> fin_cases j <;> simp [stdE]

private lemma stdE_diag_add : stdE 0 0 + stdE 1 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [stdE]

private lemma matrix_fin_two_eq_sum_stdE (A : Matrix (Fin 2) (Fin 2) ℂ) :
    A = ∑ r : Fin 2, ∑ s : Fin 2, A r s • stdE r s := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [stdE, Fin.sum_univ_two]

/-- **Elementary $2\times 2$ Skolem–Noether theorem (`arxiv_ver.tex` line 499)**: every unital
$*$-endomorphism of $M_2(\mathbb{C})$ is conjugation by a $2\times 2$ unitary matrix $V$. -/
theorem skolem_noether_fin_two (Φ : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ)
    (hadd : ∀ A B, Φ (A + B) = Φ A + Φ B)
    (hsmul : ∀ (c : ℂ) A, Φ (c • A) = c • Φ A)
    (hmul : ∀ A B, Φ (A * B) = Φ A * Φ B)
    (hstar : ∀ A, Φ Aᴴ = (Φ A)ᴴ)
    (hone : Φ 1 = 1) :
    ∃ V ∈ Matrix.unitaryGroup (Fin 2) ℂ, ∀ A, Φ A = V * A * Vᴴ := by
  have hΦ0 : Φ 0 = 0 := calc
    Φ 0 = Φ ((0 : ℂ) • 0) := by simp
    _ = (0 : ℂ) • Φ 0 := hsmul 0 0
    _ = 0 := zero_smul ℂ _
  let P : Matrix (Fin 2) (Fin 2) ℂ := Φ (stdE 0 0)
  have hP_herm : Pᴴ = P := by rw [← hstar, stdE_conjTranspose]
  have hP_idem : P * P = P := by rw [← hmul, stdE_mul]; simp [P]
  have hP_ne : P ≠ 0 := by
    intro h0
    have h01 : Φ (stdE 0 1) = 0 := by
      have h := hmul (stdE 0 0) (stdE 0 1); rw [stdE_mul] at h
      simpa [P, h0] using h
    have h11 : Φ (stdE 1 1) = 0 := by
      have h := hmul (stdE 1 0) (stdE 0 1); rw [stdE_mul] at h
      simpa [h01] using h
    have h1 : (1 : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
      rw [← hone, ← stdE_diag_add, hadd]; simp [P, h0, h11]
    exact one_ne_zero (congr_fun₂ h1 0 0)
  have hcol_ne : ∃ k₀ : Fin 2, ∃ i₀ : Fin 2, P i₀ k₀ ≠ 0 := by
    by_contra h0; push Not at h0; apply hP_ne; ext i k; exact h0 k i
  obtain ⟨k₀, i₀, hi₀⟩ := hcol_ne
  let u₀ : Fin 2 → ℂ := fun i ↦ P i k₀
  let S : ℝ := ∑ i : Fin 2, ‖u₀ i‖ ^ 2
  have hS_pos : 0 < S :=
    lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hi₀))
      (Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖u₀ i‖) (Finset.mem_univ i₀))
  let r : ℝ := Real.sqrt S
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hS_pos
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
  have hS_eq : (∑ i : Fin 2, star (u₀ i) * u₀ i) = (r : ℂ) ^ 2 := by
    have hterm (i : Fin 2) : star (u₀ i) * u₀ i = ((‖u₀ i‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp_rw [hterm, ← Complex.ofReal_sum, ← Complex.ofReal_pow]
    congr 1; exact (Real.sq_sqrt hS_pos.le).symm
  let v₀ : Fin 2 → ℂ := fun i ↦ (r : ℂ)⁻¹ * u₀ i
  let v₁ : Fin 2 → ℂ := Φ (stdE 1 0) *ᵥ v₀
  let V : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if j = 0 then v₀ i else v₁ i
  have hv₀_norm : (∑ i : Fin 2, star (v₀ i) * v₀ i) = 1 := by
    have hmul_sum : (∑ i : Fin 2, star (v₀ i) * v₀ i) =
        (star (r : ℂ)⁻¹ * (r : ℂ)⁻¹) * ∑ i : Fin 2, star (u₀ i) * u₀ i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [v₀]; ring
    rw [hmul_sum, hS_eq, Complex.star_def, Complex.conj_inv, Complex.conj_ofReal]
    field_simp [hr_ne]
  have hPv₀ : P *ᵥ v₀ = v₀ := by
    ext i; simp only [Matrix.mulVec, dotProduct, v₀, u₀]
    calc
      ∑ j : Fin 2, P i j * ((r : ℂ)⁻¹ * P j k₀)
        = (r : ℂ)⁻¹ * ∑ j : Fin 2, P i j * P j k₀ := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = (r : ℂ)⁻¹ * (P * P) i k₀ := by simp [Matrix.mul_apply]
      _ = (r : ℂ)⁻¹ * P i k₀ := by rw [hP_idem]
  have hv₀_v₁ : (∑ i : Fin 2, star (v₀ i) * v₁ i) = 0 := by
    have h1 : (∑ i : Fin 2, star (v₀ i) * v₁ i) =
        ∑ i : Fin 2, star ((P *ᵥ v₀) i) * (Φ (stdE 1 0) *ᵥ v₀) i := by
      dsimp [v₁]; simp_rw [hPv₀]
    rw [h1]
    have h00 : P * Φ (stdE 1 0) = 0 := by
      rw [← hmul, stdE_mul]; simp [show (0 : Fin 2) ≠ 1 by decide, hΦ0]
    have hzero_vec : (P * Φ (stdE 1 0)) *ᵥ v₀ = 0 := by rw [h00, Matrix.zero_mulVec]
    have hassoc : ∑ i : Fin 2, star (v₀ i) * ((P * Φ (stdE 1 0)) *ᵥ v₀) i =
        ∑ i : Fin 2, star ((P *ᵥ v₀) i) * (Φ (stdE 1 0) *ᵥ v₀) i := by
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two, star_add,
        star_mul']
      have hP00 : star (P 0 0) = P 0 0 := by simpa using congr_fun₂ hP_herm 0 0
      have hP01 : star (P 1 0) = P 0 1 := by simpa using congr_fun₂ hP_herm 0 1
      have hP10 : star (P 0 1) = P 1 0 := by simpa using congr_fun₂ hP_herm 1 0
      have hP11 : star (P 1 1) = P 1 1 := by simpa using congr_fun₂ hP_herm 1 1
      rw [hP00, hP01, hP10, hP11]; ring
    rw [← hassoc, hzero_vec]; simp
  have hv₁_norm : (∑ i : Fin 2, star (v₁ i) * v₁ i) = 1 := by
    have hprod : (Φ (stdE 1 0))ᴴ * Φ (stdE 1 0) = P := by
      rw [← hstar, ← hmul, stdE_conjTranspose, stdE_mul]; simp [P]
    have hassoc : ∑ i : Fin 2, star ((Φ (stdE 1 0) *ᵥ v₀) i) * (Φ (stdE 1 0) *ᵥ v₀) i =
        ∑ i : Fin 2, star (v₀ i) * (((Φ (stdE 1 0))ᴴ * Φ (stdE 1 0)) *ᵥ v₀) i := by
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_two,
        star_add, star_mul']
      ring
    change ∑ i : Fin 2, star ((Φ (stdE 1 0) *ᵥ v₀) i) * (Φ (stdE 1 0) *ᵥ v₀) i = 1
    rw [hassoc, hprod, hPv₀, hv₀_norm]
  have hV_unit : V ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    ext a b; fin_cases a <;> fin_cases b
    · simpa [V, Matrix.mul_apply] using hv₀_norm
    · simpa [V, Matrix.mul_apply] using hv₀_v₁
    · have hconj := congrArg star hv₀_v₁
      simp only [star_sum, star_mul', star_star, star_zero] at hconj
      simpa [V, Matrix.mul_apply, mul_comm] using hconj
    · simpa [V, Matrix.mul_apply] using hv₁_norm
  have hV_mul_conj : V * Vᴴ = 1 := by
    simpa [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] using hV_unit
  refine ⟨V, hV_unit, fun A ↦ ?_⟩
  have hΦ_stdE (a b : Fin 2) : Φ (stdE a b) = V * stdE a b * Vᴴ := by
    have hmulV : Φ (stdE a b) * V = V * stdE a b := by
      ext i j; fin_cases j <;> dsimp
      · have hcol0 : Φ (stdE a b) *ᵥ v₀ = if b = 0 then (if a = 0 then v₀ else v₁) else 0 := by
          by_cases hb : b = 0
          · subst hb; have heq : Φ (stdE a 0) *ᵥ v₀ = Φ (stdE a 0) *ᵥ (P *ᵥ v₀) := by rw [hPv₀]
            rw [heq, Matrix.mulVec_mulVec, ← hmul, stdE_mul]
            simp only [Fin.isValue, ↓reduceIte]
            fin_cases a <;> [exact hPv₀; rfl]
          · have hb1 : b = 1 := by omega
            subst hb1
            have heq : Φ (stdE a 1) *ᵥ v₀ = Φ (stdE a 1) *ᵥ (P *ᵥ v₀) := by rw [hPv₀]
            rw [heq, Matrix.mulVec_mulVec, ← hmul, stdE_mul]; simp [hΦ0]
        have hlhs : (Φ (stdE a b) * V) i 0 = (Φ (stdE a b) *ᵥ v₀) i := by
          simp [V, Matrix.mul_apply, Matrix.mulVec, dotProduct]
        have hrhs : (V * stdE a b) i 0 = (if b = 0 then (if a = 0 then v₀ else v₁) else 0) i := by
          fin_cases a <;> fin_cases b <;> simp [V, Matrix.mul_apply, stdE]
        rw [hlhs, hrhs, congrFun hcol0 i]
      · have hcol1 : Φ (stdE a b) *ᵥ v₁ = if b = 1 then (if a = 0 then v₀ else v₁) else 0 := by
          have heq : Φ (stdE a b) *ᵥ v₁ = (Φ (stdE a b) * Φ (stdE 1 0)) *ᵥ v₀ := by
            simp [v₁, Matrix.mulVec_mulVec]
          rw [heq, ← hmul, stdE_mul]
          by_cases hb : b = 1
          · subst hb; simp only [Fin.isValue, ↓reduceIte]; fin_cases a <;> [exact hPv₀; rfl]
          · simp [hb, hΦ0]
        have hlhs : (Φ (stdE a b) * V) i 1 = (Φ (stdE a b) *ᵥ v₁) i := by
          simp [V, Matrix.mul_apply, Matrix.mulVec, dotProduct]
        have hrhs : (V * stdE a b) i 1 = (if b = 1 then (if a = 0 then v₀ else v₁) else 0) i := by
          fin_cases a <;> fin_cases b <;> simp [V, Matrix.mul_apply, stdE]
        rw [hlhs, hrhs, congrFun hcol1 i]
    calc
      Φ (stdE a b) = (Φ (stdE a b) * V) * Vᴴ := by
        rw [Matrix.mul_assoc, hV_mul_conj, Matrix.mul_one]
      _ = V * stdE a b * Vᴴ := by rw [hmulV]
  rw [matrix_fin_two_eq_sum_stdE A]
  have hΦ_sum : Φ (∑ r : Fin 2, ∑ s : Fin 2, A r s • stdE r s) =
      ∑ r : Fin 2, ∑ s : Fin 2, A r s • Φ (stdE r s) := by
    simp only [Fin.sum_univ_two, hadd, hsmul]
  rw [hΦ_sum]
  simp only [hΦ_stdE, Fin.sum_univ_two, Matrix.mul_add, Matrix.add_mul,
    smul_mul_assoc, mul_smul_comm]

/-! ### 2. Tensor Factorization and Entangling Clifford Characterization (Lemma 2.2) -/

private def singlePauliSpanCoeff (A : Matrix (Fin 2) (Fin 2) ℂ) : Fin 4 → ℂ
  | 0 => (2 : ℂ)⁻¹ * (A 0 0 + A 1 1)
  | 1 => (2 : ℂ)⁻¹ * (A 0 1 + A 1 0)
  | 2 => (2 : ℂ)⁻¹ * (Complex.I * (A 0 1 - A 1 0))
  | 3 => (2 : ℂ)⁻¹ * (A 0 0 - A 1 1)

private lemma matrix_fin_two_eq_sum_singlePauli (A : Matrix (Fin 2) (Fin 2) ℂ) :
    A = ∑ a : Fin 4, singlePauliSpanCoeff A a • singlePauli a := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_four, singlePauliSpanCoeff, singlePauli_def] <;> ring_nf <;>
    simp [Complex.I_sq] <;> ring

private lemma piKronecker_pair_one_add (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.piKronecker ![1, A + B] =
      Matrix.piKronecker ![1, A] + Matrix.piKronecker ![1, B] := by
  ext x y; simp [Matrix.piKronecker_apply, Fin.prod_univ_two, mul_add]

private lemma piKronecker_pair_one_smul (z : ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.piKronecker ![1, z • A] = z • Matrix.piKronecker ![1, A] := by
  ext x y; simp [Matrix.piKronecker_apply, Fin.prod_univ_two, mul_left_comm]

private lemma piKronecker_pair_mul (A₁ A₂ B₁ B₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.piKronecker ![A₁, B₁] * Matrix.piKronecker ![A₂, B₂] =
      Matrix.piKronecker ![A₁ * A₂, B₁ * B₂] := by
  rw [Matrix.piKronecker_mul]; congr 1; funext i; fin_cases i <;> rfl

private lemma piKronecker_pair_conjTranspose (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    (Matrix.piKronecker ![A, B])ᴴ = Matrix.piKronecker ![Aᴴ, Bᴴ] := by
  rw [Matrix.piKronecker_conjTranspose]; congr 1; funext i; fin_cases i <;> rfl

private lemma piKronecker_pair_one_one :
    Matrix.piKronecker ![(1 : Matrix (Fin 2) (Fin 2) ℂ), 1] = 1 := by
  ext x y; by_cases h0 : x 0 = y 0 <;> by_cases h1 : x 1 = y 1 <;>
    simp [Matrix.piKronecker_apply, Fin.prod_univ_two, Matrix.one_apply, h0, h1, funext_iff,
      Fin.forall_fin_two]

/-- If a two-qubit Clifford gate $U$ satisfies `∀ a ≠ 0, cliffordConjIndex U ![0, a] 0 = 0`, then
$U$ factors as $W \otimes V$ for single-qubit unitaries $W, V \in U(2)$. -/
theorem exists_piKronecker_of_cliffordConjIndex_zero_left
    {U : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ} (hU : IsClifford U)
    (h0 : ∀ a : Fin 4, a ≠ 0 → cliffordConjIndex U ![0, a] 0 = 0) :
    ∃ W V : Matrix (Fin 2) (Fin 2) ℂ,
      W ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧ V ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
        U = Matrix.piKronecker ![W, V] := by
  let Φ : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ :=
    fun A x y ↦ (U * Matrix.piKronecker ![1, A] * Uᴴ) ![0, x] ![0, y]
  have hsub (a : Fin 4) : ∃ c : Matrix (Fin 2) (Fin 2) ℂ,
      U * Matrix.piKronecker ![1, singlePauli a] * Uᴴ = Matrix.piKronecker ![1, c] := by
    have ha0 : cliffordConjIndex U ![0, a] 0 = 0 := by
      by_cases h : a = 0
      · subst h; have hzz : (![0, 0] : Fin 2 → Fin 4) = 0 := by ext i; fin_cases i <;> rfl
        rw [hzz, cliffordConjIndex_zero hU]; rfl
      · exact h0 a h
    have hconj := hU.conj_pauliString ![0, a]
    have hpauli : pauliString ![0, a] = Matrix.piKronecker ![1, singlePauli a] := by
      rw [pauliString_def]; congr 1; funext i; fin_cases i <;> simp
    rw [hpauli] at hconj
    refine ⟨(if cliffordConjSign U ![0, a] then (-1 : ℂ) else 1) •
      singlePauli (cliffordConjIndex U ![0, a] 1), ?_⟩
    rw [hconj, pauliString_def]; ext x y
    simp only [Matrix.smul_apply, Matrix.piKronecker_apply, Fin.prod_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, ha0, singlePauli_zero, Matrix.one_apply, smul_eq_mul]
    by_cases hxy : x 0 = y 0 <;> simp [hxy]
  choose c hc using hsub
  have hPhi_eq {A C : Matrix (Fin 2) (Fin 2) ℂ}
      (h : U * Matrix.piKronecker ![1, A] * Uᴴ = Matrix.piKronecker ![1, C]) : Φ A = C := by
    ext x y; change (U * Matrix.piKronecker ![1, A] * Uᴴ) ![0, x] ![0, y] = C x y
    rw [h]; simp [Matrix.piKronecker_apply, Fin.prod_univ_two]
  have hconj_eq (A : Matrix (Fin 2) (Fin 2) ℂ) :
      U * Matrix.piKronecker ![1, A] * Uᴴ = Matrix.piKronecker ![1, Φ A] := by
    have hA : Matrix.piKronecker ![1, A] =
        ∑ a : Fin 4, singlePauliSpanCoeff A a • Matrix.piKronecker ![1, singlePauli a] := by
      conv_lhs => rw [matrix_fin_two_eq_sum_singlePauli A]
      ext x y
      simp only [Matrix.piKronecker_apply, Fin.prod_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_; ring
    have hfull : U * Matrix.piKronecker ![1, A] * Uᴴ =
        Matrix.piKronecker ![1, ∑ a : Fin 4, singlePauliSpanCoeff A a • c a] := by
      calc
        U * Matrix.piKronecker ![1, A] * Uᴴ
          = ∑ a : Fin 4, singlePauliSpanCoeff A a •
              (U * Matrix.piKronecker ![1, singlePauli a] * Uᴴ) := by
            rw [hA, Matrix.mul_sum, Matrix.sum_mul]
            refine Finset.sum_congr rfl fun a _ ↦ by
              rw [Matrix.mul_smul, Matrix.smul_mul]
        _ = ∑ a : Fin 4, singlePauliSpanCoeff A a • Matrix.piKronecker ![1, c a] := by
            refine Finset.sum_congr rfl fun a _ ↦ by rw [hc a]
        _ = Matrix.piKronecker ![1, ∑ a : Fin 4, singlePauliSpanCoeff A a • c a] := by
            ext x y
            simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.piKronecker_apply,
              Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
              Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ ↦ ?_; ring
    have hC := hPhi_eq hfull
    rwa [← hC] at hfull
  obtain ⟨V, hV_unit, hPhiV⟩ := skolem_noether_fin_two Φ
    (fun A B ↦ hPhi_eq (by
      rw [piKronecker_pair_one_add, Matrix.mul_add, Matrix.add_mul,
        hconj_eq A, hconj_eq B, piKronecker_pair_one_add]))
    (fun z A ↦ hPhi_eq (by
      rw [piKronecker_pair_one_smul, Matrix.mul_smul, Matrix.smul_mul,
        hconj_eq A, piKronecker_pair_one_smul]))
    (fun A B ↦ hPhi_eq (by
      calc
        U * Matrix.piKronecker ![1, A * B] * Uᴴ
          = U * (Matrix.piKronecker ![1, A] * Matrix.piKronecker ![1, B]) * Uᴴ := by
            rw [piKronecker_pair_mul, Matrix.mul_one]
        _ = U * Matrix.piKronecker ![1, A] * 1 * Matrix.piKronecker ![1, B] * Uᴴ := by
            simp only [Matrix.mul_assoc, Matrix.mul_one]
        _ = U * Matrix.piKronecker ![1, A] * (Uᴴ * U) * Matrix.piKronecker ![1, B] * Uᴴ := by
            rw [hU.conjTranspose_mul]
        _ = (U * Matrix.piKronecker ![1, A] * Uᴴ) * (U * Matrix.piKronecker ![1, B] * Uᴴ) := by
            simp [Matrix.mul_assoc]
        _ = Matrix.piKronecker ![1, Φ A * Φ B] := by
            rw [hconj_eq A, hconj_eq B, piKronecker_pair_mul, Matrix.mul_one]))
    (fun A ↦ hPhi_eq (by
      calc
        U * Matrix.piKronecker ![1, Aᴴ] * Uᴴ
          = U * (Matrix.piKronecker ![1, A])ᴴ * Uᴴ := by
            rw [piKronecker_pair_conjTranspose, conjTranspose_one]
        _ = (U * Matrix.piKronecker ![1, A] * Uᴴ)ᴴ := by
            simp [Matrix.mul_assoc]
        _ = Matrix.piKronecker ![1, (Φ A)ᴴ] := by
            rw [hconj_eq A, piKronecker_pair_conjTranspose, conjTranspose_one]))
    (hPhi_eq (by rw [piKronecker_pair_one_one, Matrix.mul_one, hU.mul_conjTranspose]))
  have hV_mul : V * Vᴴ = 1 := by
    simpa [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] using hV_unit
  have hV_conj_mul : Vᴴ * V = 1 := by
    simpa [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] using hV_unit
  let IV := Matrix.piKronecker ![(1 : Matrix (Fin 2) (Fin 2) ℂ), V]
  have hIV_mul_conj : IV * IVᴴ = 1 := by
    dsimp [IV]; rw [piKronecker_pair_conjTranspose, piKronecker_pair_mul, conjTranspose_one,
      Matrix.mul_one, hV_mul, piKronecker_pair_one_one]
  have hIV_conj_mul : IVᴴ * IV = 1 := by
    dsimp [IV]; rw [piKronecker_pair_conjTranspose, piKronecker_pair_mul, conjTranspose_one,
      Matrix.mul_one, hV_conj_mul, piKronecker_pair_one_one]
  let M : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ := IVᴴ * U
  have hcomm (A : Matrix (Fin 2) (Fin 2) ℂ) :
      M * Matrix.piKronecker ![1, A] = Matrix.piKronecker ![1, A] * M := by
    have h1 : U * Matrix.piKronecker ![1, A] * Uᴴ = IV * Matrix.piKronecker ![1, A] * IVᴴ := by
      rw [hconj_eq A, hPhiV A]
      dsimp [IV]; rw [piKronecker_pair_conjTranspose, piKronecker_pair_mul, piKronecker_pair_mul]
      simp [conjTranspose_one]
    calc
      M * Matrix.piKronecker ![1, A]
        = IVᴴ * (U * Matrix.piKronecker ![1, A]) := by dsimp [M]; rw [Matrix.mul_assoc]
      _ = IVᴴ * (U * (Matrix.piKronecker ![1, A] * (Uᴴ * U))) := by
          rw [hU.conjTranspose_mul, Matrix.mul_one]
      _ = IVᴴ * ((U * Matrix.piKronecker ![1, A] * Uᴴ) * U) := by simp [Matrix.mul_assoc]
      _ = IVᴴ * (IV * Matrix.piKronecker ![1, A] * IVᴴ * U) := by rw [h1]
      _ = (IVᴴ * IV) * Matrix.piKronecker ![1, A] * (IVᴴ * U) := by simp [Matrix.mul_assoc]
      _ = Matrix.piKronecker ![1, A] * M := by rw [hIV_conj_mul, Matrix.one_mul]
  have hE01 (i j : Fin 2) :
      M ![i, 1] ![j, 0] = 0 ∧ M ![i, 0] ![j, 0] = M ![i, 1] ![j, 1] := by
    have hc := hcomm (stdE 0 1)
    have ha := congr_fun₂ hc ![i, 1] ![j, 1]
    have hb := congr_fun₂ hc ![i, 0] ![j, 1]
    simp only [Matrix.mul_apply, Matrix.piKronecker_apply, Fin.prod_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, stdE, Matrix.of_apply, Matrix.one_apply] at ha hb
    have hsum_L (r : Fin 2) :
        (∑ x : Fin 2 → Fin 2, M ![i, r] x *
          ((if x 0 = j then (1 : ℂ) else 0) * if x 1 = 0 ∧ True then 1 else 0)) =
        M ![i, r] ![j, 0] := by
      rw [Finset.sum_eq_single ![j, 0]]
      · simp
      · intro x _ hx
        by_cases hx0 : x 0 = j
        · by_cases hx1 : x 1 = 0
          · exfalso; apply hx; ext k; fin_cases k <;> simp [hx0, hx1]
          · simp [hx0, hx1]
        · simp [hx0]
      · simp
    have hsum_R0 :
        (∑ x : Fin 2 → Fin 2,
          ((if i = x 0 then (1 : ℂ) else 0) * if True ∧ x 1 = 1 then 1 else 0) *
            M x ![j, 1]) = M ![i, 1] ![j, 1] := by
      rw [Finset.sum_eq_single ![i, 1]]
      · simp
      · intro x _ hx
        by_cases hx0 : i = x 0
        · by_cases hx1 : x 1 = 1
          · exfalso; apply hx; ext k; fin_cases k <;> simp [hx0, hx1]
          · simp [hx0, hx1]
        · simp [hx0]
      · simp
    have hsum_R1 :
        (∑ x : Fin 2 → Fin 2,
          ((if i = x 0 then (1 : ℂ) else 0) * if (1 : Fin 2) = 0 ∧ x 1 = 1 then 1 else 0) *
            M x ![j, 1]) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by simp
    rw [hsum_L 1, hsum_R1] at ha; rw [hsum_L 0, hsum_R0] at hb
    exact ⟨ha, hb⟩
  have hE10 (i j : Fin 2) : M ![i, 0] ![j, 1] = 0 := by
    have hc := hcomm (stdE 1 0)
    have ha := congr_fun₂ hc ![i, 0] ![j, 0]
    simp only [Matrix.mul_apply, Matrix.piKronecker_apply, Fin.prod_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, stdE, Matrix.of_apply, Matrix.one_apply] at ha
    have hsum_L :
        (∑ x : Fin 2 → Fin 2, M ![i, 0] x *
          ((if x 0 = j then (1 : ℂ) else 0) * if x 1 = 1 ∧ True then 1 else 0)) =
        M ![i, 0] ![j, 1] := by
      rw [Finset.sum_eq_single ![j, 1]]
      · simp
      · intro x _ hx
        by_cases hx0 : x 0 = j
        · by_cases hx1 : x 1 = 1
          · exfalso; apply hx; ext k; fin_cases k <;> simp [hx0, hx1]
          · simp [hx0, hx1]
        · simp [hx0]
      · simp
    have hsum_R :
        (∑ x : Fin 2 → Fin 2,
          ((if i = x 0 then (1 : ℂ) else 0) * if (0 : Fin 2) = 1 ∧ x 1 = 0 then 1 else 0) *
            M x ![j, 0]) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by simp
    rw [hsum_L, hsum_R] at ha; exact ha
  let W : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ M ![i, 0] ![j, 0]
  have hM_eq : M = Matrix.piKronecker ![W, 1] := by
    ext x y
    have hx : x = ![x 0, x 1] := by ext k; fin_cases k <;> rfl
    have hy : y = ![y 0, y 1] := by ext k; fin_cases k <;> rfl
    rw [hx, hy]
    simp only [Matrix.piKronecker_apply, Fin.prod_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, W, Matrix.of_apply, Matrix.one_apply]
    have hfin2 : ∀ c : Fin 2, c = 0 ∨ c = 1 := by decide
    rcases hfin2 (x 1) with hx1 | hx1 <;> rcases hfin2 (y 1) with hy1 | hy1 <;>
      simp only [hx1, hy1]
    · simp
    · simp [hE10 (x 0) (y 0)]
    · simp [(hE01 (x 0) (y 0)).1]
    · simp [(hE01 (x 0) (y 0)).2]
  have hM_mul : M * Mᴴ = 1 := by
    calc
      M * Mᴴ = IVᴴ * (U * Uᴴ) * IV := by
          simp [M, Matrix.mul_assoc, conjTranspose_conjTranspose]
      _ = 1 := by rw [hU.mul_conjTranspose, Matrix.mul_one, hIV_conj_mul]
  have hW_unit : W ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    ext i j
    have hij := congr_fun₂ hM_mul ![i, 0] ![j, 0]
    rw [hM_eq, piKronecker_pair_conjTranspose, piKronecker_pair_mul, conjTranspose_one,
      Matrix.mul_one] at hij
    simpa [Matrix.piKronecker_apply, Fin.prod_univ_two, Matrix.one_apply, funext_iff,
      Fin.forall_fin_two] using hij
  refine ⟨W, V, hW_unit, hV_unit, ?_⟩
  calc
    U = (IV * IVᴴ) * U := by rw [hIV_mul_conj, Matrix.one_mul]
    _ = IV * M := by simp [M, Matrix.mul_assoc]
    _ = Matrix.piKronecker ![W, V] := by
        dsimp [IV]; rw [hM_eq, piKronecker_pair_mul, Matrix.mul_one, Matrix.one_mul]

private lemma not_isEntanglingClifford2_of_piKronecker_unitary
    {W V : Matrix (Fin 2) (Fin 2) ℂ}
    (hW : W ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hV : V ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    ¬ IsEntanglingClifford2 (Matrix.piKronecker ![W, V]) := by
  rintro ⟨hU, ν, h1, h2⟩
  set μ := cliffordConjIndex (Matrix.piKronecker ![W, V]) ν
  have hμ_pair : μ = ![μ 0, μ 1] := by ext i; fin_cases i <;> rfl
  have hμ0 : μ 0 ≠ 0 := by
    intro h0; rw [hμ_pair, pauliWeight_pair] at h2
    by_cases h1' : μ 1 = 0 <;> simp [h0, h1'] at h2
  have hμ1 : μ 1 ≠ 0 := by
    intro h0; rw [hμ_pair, pauliWeight_pair] at h2
    by_cases h0' : μ 0 = 0 <;> simp [h0, h0'] at h2
  have hW_mul : W * Wᴴ = 1 := by
    simpa [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] using hW
  have hV_mul : V * Vᴴ = 1 := by
    simpa [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] using hV
  have htr_nonzero :
      (pauliString μ * (Matrix.piKronecker ![W, V] * pauliString ν *
        (Matrix.piKronecker ![W, V])ᴴ)).trace ≠ 0 := by
    rw [trace_pauliString_mul_conj_pauliString hU]
    cases cliffordConjSign (Matrix.piKronecker ![W, V]) ν <;> simp [μ]
  have htr_zero :
      (pauliString μ * (Matrix.piKronecker ![W, V] * pauliString ν *
        (Matrix.piKronecker ![W, V])ᴴ)).trace = 0 := by
    have hconj : Matrix.piKronecker ![W, V] * pauliString ν * (Matrix.piKronecker ![W, V])ᴴ =
        Matrix.piKronecker ![W * singlePauli (ν 0) * Wᴴ, V * singlePauli (ν 1) * Vᴴ] := by
      rw [pauliString_def, piKronecker_pair_conjTranspose]
      rw [show (fun i : Fin 2 ↦ singlePauli (ν i)) = ![singlePauli (ν 0), singlePauli (ν 1)] from
        funext fun i ↦ by fin_cases i <;> rfl]
      rw [piKronecker_pair_mul, piKronecker_pair_mul]
    have hνeq : ν 0 = 0 ∨ ν 1 = 0 := by
      have hνpair : ν = ![ν 0, ν 1] := by ext i; fin_cases i <;> rfl
      rw [hνpair, pauliWeight_pair] at h1
      by_contra hnot; push Not at hnot; simp [hnot.1, hnot.2] at h1
    rw [hconj, show pauliString μ = Matrix.piKronecker ![singlePauli (μ 0), singlePauli (μ 1)] from
      by rw [pauliString_def]; congr 1; funext i; fin_cases i <;> rfl]
    rw [piKronecker_pair_mul, Matrix.trace_piKronecker, Fin.prod_univ_two]
    rcases hνeq with hν0 | hν1
    · simp [hν0, hW_mul, hμ0]
    · simp [hν1, hV_mul, hμ1]
  exact htr_nonzero htr_zero

private lemma not_isEntanglingClifford2_of_swapMat_mul_piKronecker_unitary
    {W V : Matrix (Fin 2) (Fin 2) ℂ}
    (hW : W ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hV : V ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    ¬ IsEntanglingClifford2 (swapMat * Matrix.piKronecker ![W, V]) := by
  rintro ⟨hU, ν, h1, h2⟩
  have hUV : Matrix.piKronecker ![W, V] = swapMat * (swapMat * Matrix.piKronecker ![W, V]) := by
    rw [← Matrix.mul_assoc, swapMat_mul_self, Matrix.one_mul]
  have hWV_cliff : IsClifford (Matrix.piKronecker ![W, V]) := by
    rw [hUV]; exact isClifford_swapMat.mul hU
  apply not_isEntanglingClifford2_of_piKronecker_unitary hW hV
  refine ⟨hWV_cliff, ν, h1, ?_⟩
  rw [hUV, cliffordConjIndex_mul isClifford_swapMat hU, cliffordConjIndex_swapMat,
    pauliWeight_comp_swap, h2]

/-- **Lemma 2.2 characterization (`\label{lem:K'-reversible}`, lines 493–503)**: for any
two-qubit Clifford gate $U \in \mathcal{C}_2$, $U$ is entangling as a unitary gate
(`IsEntanglingGate2 U`, i.e., not factoring as $W \otimes V$ or $\mathrm{SWAP}(W \otimes V)$)
if and only if $U$ maps some weight-$1$ Pauli string to a weight-$2$ Pauli string
(`IsEntanglingClifford2 U`). -/
theorem isEntanglingGate2_iff_isEntanglingClifford2
    {U : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ} (hU : IsClifford U) :
    IsEntanglingGate2 U ↔ IsEntanglingClifford2 U := by
  refine ⟨fun hEnt ↦ ?_, fun hCl ↦ ⟨hU.1, fun ⟨W, V, hW, hV, hfac⟩ ↦ ?_⟩⟩
  · by_contra hNot
    rw [isEntanglingClifford2_iff_not_forall_weight_one hU, not_not] at hNot
    have hw : ∀ a : Fin 4, a ≠ 0 → pauliWeight (cliffordConjIndex U ![0, a]) = 1 :=
      fun a ha ↦ hNot ![0, a] (by rw [pauliWeight_pair]; simp [ha])
    rcases cliffordConjIndex_zero_left_dichotomy_of_weight_one hU hw with hL | hR
    · obtain ⟨W, V, hW, hV, hUV⟩ := exists_piKronecker_of_cliffordConjIndex_zero_left hU hL
      exact hEnt.2 ⟨W, V, hW, hV, Or.inl hUV⟩
    · have hSU := isClifford_swapMat.mul hU
      have h0 : ∀ a : Fin 4, a ≠ 0 → cliffordConjIndex (swapMat * U) ![0, a] 0 = 0 := fun a ha ↦ by
        rw [cliffordConjIndex_mul isClifford_swapMat hU, cliffordConjIndex_swapMat]
        exact hR a ha
      obtain ⟨W, V, hW, hV, hUV⟩ := exists_piKronecker_of_cliffordConjIndex_zero_left hSU h0
      refine hEnt.2 ⟨W, V, hW, hV, Or.inr ?_⟩
      calc
        U = (swapMat * swapMat) * U := by rw [swapMat_mul_self, Matrix.one_mul]
        _ = swapMat * (swapMat * U) := by rw [Matrix.mul_assoc]
        _ = swapMat * Matrix.piKronecker ![W, V] := by rw [hUV]
  · rcases hfac with rfl | rfl
    · exact not_isEntanglingClifford2_of_piKronecker_unitary hW hV hCl
    · exact not_isEntanglingClifford2_of_swapMat_mul_piKronecker_unitary hW hV hCl

end Papers.arxiv_2608_18536
