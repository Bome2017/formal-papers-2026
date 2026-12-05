module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinbiao Wang, Yuxuan Du, Dacheng Tao,
   "Learnable yet not simulable: a quantum resource theory of learning models",
   arXiv:2608.02325, https://arxiv.org/abs/2608.02325. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2608_02325.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Clifford, Tensor-Product, and $\mathbb{F}_2$-Linear Unitary Gadgets (`arXiv:2608.02325`)

This module provides explicit single-qubit Clifford gates (`hadamard1`, `phaseS1`, `rz1`),
tensor-product unitaries (`tensorUnitary`), computational-basis permutation unitaries
(`permUnitary`), $\mathbb{F}_2$-linear automorphisms $GL_N(\mathbb{F}_2)$ acting transitively on
nonzero pure-$Z$ Pauli strings (`exists_linearEquiv_zmod2_apply`), and prefix-rotation circuits
(`prefixRotCircuit`).
-/

public section

namespace Papers.arxiv_2608_02325

open Matrix Finset
open scoped BigOperators

private theorem inv_sqrt_two_mul_self :
    ((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) = (2 : ℂ)⁻¹ := by
  have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  rw [← mul_inv, h2]

private theorem sqrt_two_div_two_eq_inv :
    Real.sqrt 2 / 2 = (Real.sqrt 2)⁻¹ := by
  have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [hne]
  exact Real.sq_sqrt (by norm_num)

/-- Single-qubit Hadamard matrix $\frac{1}{\sqrt{2}} \begin{pmatrix} 1 & 1 \\ 1 & -1 \end{pmatrix}$
as an element of $\mathbb{U}(2)$. -/
noncomputable def hadamard1 : Matrix.unitaryGroup Bool ℂ :=
  ⟨Matrix.of fun b c =>
      ((Real.sqrt 2)⁻¹ : ℂ) * (if b && c then -1 else 1), by
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    have hconj : star ((Real.sqrt 2)⁻¹ : ℂ) = ((Real.sqrt 2)⁻¹ : ℂ) := by simp
    rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_bool]
    simp only [Matrix.star_apply, Matrix.of_apply, star_mul', hconj]
    cases y <;> cases x <;> simp only [Bool.false_and, Bool.true_and, Bool.false_eq_true,
      Bool.true_eq_false, ↓reduceIte, mul_one, mul_neg, star_one, star_neg]
    · rw [inv_sqrt_two_mul_self]; norm_num
    · ring
    · ring
    · rw [neg_mul, neg_neg, inv_sqrt_two_mul_self]; norm_num⟩

/-- Single-qubit phase gate $S = \mathrm{diag}(1, i)$ as an element of $\mathbb{U}(2)$. -/
noncomputable def phaseS1 : Matrix.unitaryGroup Bool ℂ :=
  ⟨Matrix.diagonal fun b => if b then Complex.I else 1, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_bool]
    simp only [Matrix.star_apply, Matrix.diagonal_apply]
    cases y <;> cases x <;> simp [Complex.I_mul_I]⟩

/-- Single-qubit $\mathrm{RZ}(\theta)$ gate on `Bool` as an element of $\mathbb{U}(2)$. -/
noncomputable def rz1 (θ : ℝ) : Matrix.unitaryGroup Bool ℂ :=
  ⟨Matrix.diagonal fun b =>
      if b then Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))
      else Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ)), by
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_bool]
    simp only [Matrix.star_apply, Matrix.diagonal_apply]
    have hhalf : (starRingEnd ℂ) ((θ / 2 : ℝ) : ℂ) = ((θ / 2 : ℝ) : ℂ) :=
      Complex.conj_ofReal _
    cases y <;> cases x <;> simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
      mul_zero, zero_mul, add_zero, zero_add, star_zero, Complex.star_def, ← Complex.exp_conj]
    · rw [← Complex.exp_add, map_mul, map_neg, Complex.conj_I, hhalf]; simp
    · rw [← Complex.exp_add, map_mul, Complex.conj_I, hhalf]; simp⟩

theorem rz1_apply (θ : ℝ) (y x : Bool) :
    (rz1 θ : Matrix Bool Bool ℂ) y x =
      if y = x then
        (if y then Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))
         else Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ)))
      else 0 := by
  simp [rz1, Matrix.diagonal_apply]

theorem hadamard1_conj_Z :
    (hadamard1 : Matrix Bool Bool ℂ)ᴴ * Cslib.Quantum.pauliZ *
      (hadamard1 : Matrix Bool Bool ℂ) = Cslib.Quantum.pauliX := by
  have hconj : star ((Real.sqrt 2)⁻¹ : ℂ) = ((Real.sqrt 2)⁻¹ : ℂ) := by simp
  have hsq : ((Real.sqrt 2)⁻¹ : ℂ) ^ 2 = 1 / 2 := by rw [sq, inv_sqrt_two_mul_self]; norm_num
  ext y x
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_bool, hadamard1,
    Matrix.of_apply, star_mul', hconj, Cslib.Quantum.pauliZ_apply, Cslib.Quantum.pauliX_apply]
  cases y <;> cases x <;> simp <;> ring_nf <;> simp [hsq]

theorem hadamard1_conj_X :
    (hadamard1 : Matrix Bool Bool ℂ)ᴴ * Cslib.Quantum.pauliX *
      (hadamard1 : Matrix Bool Bool ℂ) = Cslib.Quantum.pauliZ := by
  have hconj : star ((Real.sqrt 2)⁻¹ : ℂ) = ((Real.sqrt 2)⁻¹ : ℂ) := by simp
  have hsq : ((Real.sqrt 2)⁻¹ : ℂ) ^ 2 = 1 / 2 := by rw [sq, inv_sqrt_two_mul_self]; norm_num
  ext y x
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_bool, hadamard1,
    Matrix.of_apply, star_mul', hconj, Cslib.Quantum.pauliZ_apply, Cslib.Quantum.pauliX_apply]
  cases y <;> cases x <;> simp <;> ring_nf <;> simp [hsq]

theorem phaseS1_conj_Y :
    (phaseS1 : Matrix Bool Bool ℂ)ᴴ * pauliY * (phaseS1 : Matrix Bool Bool ℂ) =
      Cslib.Quantum.pauliX := by
  ext y x
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_bool, phaseS1,
    Matrix.diagonal_apply, pauliY_apply, Cslib.Quantum.pauliX_apply]
  cases y <;> cases x <;> simp [Complex.I_mul_I]

/-- Single-qubit Clifford unitary mapping a single-qubit Pauli to `Z` (for `X, Y, Z`) or `I`. -/
noncomputable def cliffordToZ1 : Pauli1 → Matrix.unitaryGroup Bool ℂ
  | .I => 1
  | .Z => 1
  | .X => hadamard1
  | .Y => phaseS1 * hadamard1

theorem cliffordToZ1_conj (p : Pauli1) :
    (cliffordToZ1 p : Matrix Bool Bool ℂ)ᴴ * pauli1Matrix p *
      (cliffordToZ1 p : Matrix Bool Bool ℂ) =
      if p = .I then 1 else Cslib.Quantum.pauliZ := by
  cases p
  · simp [cliffordToZ1]
  · simp [cliffordToZ1, hadamard1_conj_X]
  · simp only [cliffordToZ1, pauli1Matrix_Y, Submonoid.coe_mul, Matrix.conjTranspose_mul,
      reduceCtorEq, ↓reduceIte]
    calc
      (hadamard1 : Matrix Bool Bool ℂ)ᴴ * (phaseS1 : Matrix Bool Bool ℂ)ᴴ * pauliY *
          ((phaseS1 : Matrix Bool Bool ℂ) * (hadamard1 : Matrix Bool Bool ℂ))
        = (hadamard1 : Matrix Bool Bool ℂ)ᴴ *
            ((phaseS1 : Matrix Bool Bool ℂ)ᴴ * pauliY * (phaseS1 : Matrix Bool Bool ℂ)) *
            (hadamard1 : Matrix Bool Bool ℂ) := by simp [Matrix.mul_assoc]
      _ = (hadamard1 : Matrix Bool Bool ℂ)ᴴ * Cslib.Quantum.pauliX *
            (hadamard1 : Matrix Bool Bool ℂ) := by rw [phaseS1_conj_Y]
      _ = Cslib.Quantum.pauliZ := hadamard1_conj_X
  · simp [cliffordToZ1]

/-- The single-qubit operator $\frac{X - Y}{\sqrt{2}}$ resulting from $\mathrm{RZ}(\pi/4)^\dagger
X \mathrm{RZ}(\pi/4)$. -/
noncomputable def rotatedX : Matrix Bool Bool ℂ :=
  ((Real.sqrt 2)⁻¹ : ℂ) • (Cslib.Quantum.pauliX - pauliY)

theorem rz1_pi_div_four_conj_X :
    (rz1 (Real.pi / 4) : Matrix Bool Bool ℂ)ᴴ * Cslib.Quantum.pauliX *
      (rz1 (Real.pi / 4) : Matrix Bool Bool ℂ) = rotatedX := by
  have hhalf : (starRingEnd ℂ) (((Real.pi / 4) / 2 : ℝ) : ℂ) = (((Real.pi / 4) / 2 : ℝ) : ℂ) :=
    Complex.conj_ofReal _
  have hexp_pos : Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) =
      ((Real.sqrt 2)⁻¹ : ℂ) * (1 + Complex.I) := by
    have h := Complex.exp_mul_I ((Real.pi / 4 : ℝ) : ℂ)
    rw [mul_comm] at h
    rw [h, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four,
      Real.sin_pi_div_four, sqrt_two_div_two_eq_inv]
    push_cast; ring
  have hexp_neg : Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) =
      ((Real.sqrt 2)⁻¹ : ℂ) * (1 - Complex.I) := by
    have h := Complex.exp_mul_I (-((Real.pi / 4 : ℝ) : ℂ))
    simp only [Complex.cos_neg, Complex.sin_neg] at h
    have heq : -((Real.pi / 4 : ℝ) : ℂ) * Complex.I = -Complex.I * ((Real.pi / 4 : ℝ) : ℂ) := by
      ring
    rw [heq] at h
    rw [h, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four,
      Real.sin_pi_div_four, sqrt_two_div_two_eq_inv]
    push_cast; ring
  ext y x
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_bool, rz1,
    Matrix.diagonal_apply, Cslib.Quantum.pauliX_apply, rotatedX, Matrix.smul_apply,
    Matrix.sub_apply, pauliY_apply, smul_eq_mul]
  cases y <;> cases x
  · simp
  · simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, Bool.not_true, Bool.not_false,
      and_self, mul_zero, add_zero, zero_add, mul_one, sub_neg_eq_add,
      Complex.star_def, ← Complex.exp_conj, map_mul, map_neg, Complex.conj_I, hhalf, neg_neg]
    rw [← Complex.exp_add]
    have hadd : Complex.I * ↑(Real.pi / 4 / 2) + Complex.I * ↑(Real.pi / 4 / 2) =
        Complex.I * ((Real.pi / 4 : ℝ) : ℂ) := by push_cast; ring
    rw [hadd, hexp_pos]
  · simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, Bool.not_true, Bool.not_false,
      and_self, mul_zero, add_zero, zero_add, mul_one,
      Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, hhalf]
    rw [← Complex.exp_add]
    have hadd : -Complex.I * ↑(Real.pi / 4 / 2) + -Complex.I * ↑(Real.pi / 4 / 2) =
        -Complex.I * ((Real.pi / 4 : ℝ) : ℂ) := by push_cast; ring
    rw [hadd, hexp_neg]
  · simp

theorem trace_pauli1_mul_rotatedX (p : Pauli1) :
    ((2 : ℂ)⁻¹ * (pauli1Matrix p * rotatedX).trace) =
      match p with
      | .X => ((Real.sqrt 2)⁻¹ : ℂ)
      | .Y => -((Real.sqrt 2)⁻¹ : ℂ)
      | _ => 0 := by
  have hlin : (pauli1Matrix p * rotatedX).trace =
      ((Real.sqrt 2)⁻¹ : ℂ) *
        ((pauli1Matrix p * pauli1Matrix .X).trace - (pauli1Matrix p * pauli1Matrix .Y).trace) := by
    rw [rotatedX, Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_sub, Matrix.trace_sub,
      smul_eq_mul, pauli1Matrix_X, pauli1Matrix_Y]
  rw [hlin, trace_pauli1Matrix_mul, trace_pauli1Matrix_mul]
  cases p <;> simp <;> ring

/-- Tensor product of $N$ single-qubit unitaries as an $N$-qubit unitary. -/
noncomputable def tensorUnitary {N : ℕ} (u : Fin N → Matrix.unitaryGroup Bool ℂ) :
    Matrix.unitaryGroup (Fin N → Bool) ℂ :=
  ⟨Matrix.of fun y x => ∏ j : Fin N, (u j : Matrix Bool Bool ℂ) (y j) (x j), by
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply, Matrix.of_apply, Complex.star_def, map_prod (starRingEnd ℂ),
      ← Finset.prod_mul_distrib]
    have hpf := (Fintype.prod_sum
      (fun (j : Fin N) (b : Bool) =>
        (u j : Matrix Bool Bool ℂ) (y j) b *
          (starRingEnd ℂ) ((u j : Matrix Bool Bool ℂ) (x j) b))).symm
    rw [hpf]
    have hunit : ∀ j : Fin N,
        ∑ b : Bool, (u j : Matrix Bool Bool ℂ) (y j) b *
          (starRingEnd ℂ) ((u j : Matrix Bool Bool ℂ) (x j) b) =
        if y j = x j then 1 else 0 := fun j => by
      have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp (u j).2) (y j)) (x j)
      simpa [Matrix.mul_apply, Matrix.one_apply, Matrix.star_apply, Complex.star_def] using h
    simp_rw [hunit]
    by_cases hyx : y = x
    · subst hyx; simp
    · rw [ite_eq_right_iff.mpr fun h => absurd h hyx]
      have hex : ∃ j : Fin N, y j ≠ x j := by
        by_contra hall; push Not at hall; exact hyx (funext hall)
      obtain ⟨j, hj⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])⟩

theorem tensorUnitary_apply {N : ℕ} (u : Fin N → Matrix.unitaryGroup Bool ℂ)
    (y x : Fin N → Bool) :
    (tensorUnitary u : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) y x =
      ∏ j : Fin N, (u j : Matrix Bool Bool ℂ) (y j) (x j) := by rfl

theorem tensorUnitary_mul {N : ℕ} (u v : Fin N → Matrix.unitaryGroup Bool ℂ) :
    tensorUnitary u * tensorUnitary v = tensorUnitary (fun j => u j * v j) := by
  apply Subtype.ext
  ext y x
  change ((tensorUnitary u : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) *
    (tensorUnitary v : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)) y x = _
  rw [Matrix.mul_apply]
  simp only [tensorUnitary_apply, Submonoid.coe_mul, ← Finset.prod_mul_distrib]
  rw [(Fintype.prod_sum
    (fun (j : Fin N) (b : Bool) =>
      (u j : Matrix Bool Bool ℂ) (y j) b * (v j : Matrix Bool Bool ℂ) b (x j))).symm]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Matrix.mul_apply]

theorem tensorUnitary_conj_prod {N : ℕ} (u : Fin N → Matrix.unitaryGroup Bool ℂ)
    (A : Fin N → Matrix Bool Bool ℂ) :
    (tensorUnitary u : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)ᴴ *
      (Matrix.of fun (a b : Fin N → Bool) => ∏ j : Fin N, A j (a j) (b j)) *
      (tensorUnitary u : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) =
    Matrix.of fun (y x : Fin N → Bool) => ∏ j : Fin N,
      ((u j : Matrix Bool Bool ℂ)ᴴ * A j * (u j : Matrix Bool Bool ℂ)) (y j) (x j) := by
  ext y x
  simp only [Matrix.of_apply]
  have hleft : ∀ a b : Fin N → Bool,
      ((tensorUnitary u : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)ᴴ *
        (Matrix.of fun (c d : Fin N → Bool) => ∏ j : Fin N, A j (c j) (d j))) a b =
      ∏ j : Fin N, ((u j : Matrix Bool Bool ℂ)ᴴ * A j) (a j) (b j) := fun a b => by
    rw [Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply, tensorUnitary_apply, Matrix.of_apply, Complex.star_def,
      map_prod (starRingEnd ℂ), ← Finset.prod_mul_distrib]
    rw [(Fintype.prod_sum
      (fun (j : Fin N) (c : Bool) =>
        (starRingEnd ℂ) ((u j : Matrix Bool Bool ℂ) c (a j)) * A j c (b j))).symm]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Matrix.conjTranspose_apply, Complex.star_def]
  rw [Matrix.mul_apply]
  simp_rw [hleft]
  simp only [tensorUnitary_apply, ← Finset.prod_mul_distrib]
  rw [(Fintype.prod_sum
    (fun (j : Fin N) (c : Bool) =>
      ((u j : Matrix Bool Bool ℂ)ᴴ * A j) (y j) c * (u j : Matrix Bool Bool ℂ) c (x j))).symm]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Matrix.mul_apply]

theorem pauliCoeff_tensorProd {N : ℕ} (A : Fin N → Matrix Bool Bool ℂ) (P : PauliString N) :
    pauliCoeff (Matrix.of fun (y x : Fin N → Bool) => ∏ j : Fin N, A j (y j) (x j)) P =
      ∏ j : Fin N, ((2 : ℂ)⁻¹ * (pauli1Matrix (P j) * A j).trace) := by
  rw [pauliCoeff_eq, Matrix.trace]
  have hmul : ∀ y x : Fin N → Bool,
      (pauliStringMatrix N P *
        Matrix.of fun (a b : Fin N → Bool) => ∏ j : Fin N, A j (a j) (b j)) y x =
        ∏ j : Fin N, (pauli1Matrix (P j) * A j) (y j) (x j) := fun y x => by
    rw [Matrix.mul_apply]
    simp only [pauliStringMatrix_apply, Matrix.of_apply, ← Finset.prod_mul_distrib]
    rw [(Fintype.prod_sum
      (fun (j : Fin N) (b : Bool) => pauli1Matrix (P j) (y j) b * A j b (x j))).symm]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Matrix.mul_apply]
  simp only [Matrix.diag_apply, hmul]
  rw [(Fintype.prod_sum
    (fun (j : Fin N) (b : Bool) => (pauli1Matrix (P j) * A j) b b)).symm]
  have hpow : ((2 : ℂ) ^ N)⁻¹ = ∏ _j : Fin N, (2 : ℂ)⁻¹ := by
    rw [Finset.prod_const, Finset.card_fin, inv_pow]
  rw [hpow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => rfl

/-- Unitary permutation matrix associated with a bijection $\sigma$ on computational basis states.
-/
noncomputable def permUnitary {N : ℕ} (σ : Equiv.Perm (Fin N → Bool)) :
    Matrix.unitaryGroup (Fin N → Bool) ℂ :=
  ⟨Matrix.of fun y x => if y = σ x then 1 else 0, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply, Matrix.of_apply]
    rw [Finset.sum_eq_single (σ.symm y)]
    · simp only [Equiv.apply_symm_apply, ↓reduceIte, one_mul]
      by_cases hyx : y = x
      · subst hyx; simp
      · simp [hyx, Ne.symm hyx]
    · intro z _ hzy
      have hne : y ≠ σ z := fun h => hzy (by rw [h, Equiv.symm_apply_apply])
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h⟩

theorem permUnitary_conj_diagonal {N : ℕ} (σ : Equiv.Perm (Fin N → Bool))
    (f : (Fin N → Bool) → ℂ) :
    (permUnitary σ : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)ᴴ * Matrix.diagonal f *
      (permUnitary σ : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) =
    Matrix.diagonal (f ∘ σ) := by
  ext y x
  rw [Matrix.mul_apply, Matrix.diagonal_apply]
  have hleft : ∀ a b : Fin N → Bool,
      ((permUnitary σ : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)ᴴ * Matrix.diagonal f) a b =
        if b = σ a then f b else 0 := fun a b => by
    rw [Matrix.mul_apply, Finset.sum_eq_single b]
    · simp [permUnitary, Matrix.conjTranspose_apply]
    · intro k _ hkb; simp [hkb]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hleft]
  simp only [permUnitary, Matrix.of_apply]
  rw [Finset.sum_eq_single (σ x)]
  · simp only [↓reduceIte, mul_one, Function.comp_apply]
    by_cases hyx : y = x
    · subst hyx; simp
    · have hne : σ x ≠ σ y := fun h => hyx (σ.injective h.symm)
      simp [hyx, hne]
  · intro k _ hkx; simp [hkx]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Pure-$Z$ Pauli string indexed by a bit vector `u : Fin N → Bool`. -/
def pauliZString {N : ℕ} (u : Fin N → Bool) : PauliString N :=
  fun j => if u j then .Z else .I

@[simp]
theorem pauliZString_apply {N : ℕ} (u : Fin N → Bool) (j : Fin N) :
    pauliZString u j = if u j then .Z else .I := by rfl

private theorem zmod2_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z
  · left; rfl
  · right; rfl

/-- Conversion between `Fin N → Bool` and the $\mathbb{F}_2$-vector space `Fin N → ZMod 2`. -/
def boolVecEquivZMod2 (N : ℕ) : (Fin N → Bool) ≃ (Fin N → ZMod 2) where
  toFun u j := if u j then 1 else 0
  invFun v j := decide (v j ≠ 0)
  left_inv u := by
    funext j
    cases h : u j <;> simp [h]
  right_inv v := by
    funext j
    rcases zmod2_eq_zero_or_one (v j) with hz | hz <;> simp [hz]

@[simp]
theorem boolVecEquivZMod2_apply (N : ℕ) (u : Fin N → Bool) (j : Fin N) :
    boolVecEquivZMod2 N u j = if u j then 1 else 0 := by rfl

@[simp]
theorem boolVecEquivZMod2_symm_apply (N : ℕ) (v : Fin N → ZMod 2) (j : Fin N) :
    (boolVecEquivZMod2 N).symm v j = decide (v j ≠ 0) := by rfl

private theorem zmod2_sign_mul (b1 b2 : ZMod 2) :
    (if b1 = 0 then (1 : ℂ) else -1) * (if b2 = 0 then (1 : ℂ) else -1) =
      if b1 + b2 = 0 then 1 else -1 := by
  rcases zmod2_eq_zero_or_one b1 with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b2 with rfl | rfl
  · simp
  · simp
  · simp
  · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    simp [h11]

theorem pauliZString_eq_diagonal {N : ℕ} (u : Fin N → Bool) :
    pauliStringMatrix N (pauliZString u) =
      Matrix.diagonal (fun x : Fin N → Bool =>
        if (∑ j : Fin N, boolVecEquivZMod2 N u j * boolVecEquivZMod2 N x j) = 0 then (1 : ℂ)
        else -1) := by
  ext y x
  rw [pauliStringMatrix_apply, Matrix.diagonal_apply]
  by_cases hyx : y = x
  · subst hyx
    rw [ite_eq_left_iff.mpr fun h => absurd rfl h]
    have hprod : ∀ s : Finset (Fin N),
        (∏ j ∈ s, pauli1Matrix (pauliZString u j) (y j) (y j)) =
        if (∑ j ∈ s, boolVecEquivZMod2 N u j * boolVecEquivZMod2 N y j) = 0 then (1 : ℂ)
        else -1 := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        rw [Finset.prod_cons, Finset.sum_cons, ih]
        have hstep : pauli1Matrix (pauliZString u a) (y a) (y a) =
            if boolVecEquivZMod2 N u a * boolVecEquivZMod2 N y a = 0 then (1 : ℂ) else -1 := by
          cases hu : u a <;> cases hy : y a <;> simp [hu, hy]
        rw [hstep, zmod2_sign_mul]
    exact hprod Finset.univ
  · rw [ite_eq_right_iff.mpr fun h => absurd h hyx]
    have hex : ∃ j : Fin N, y j ≠ x j := by
      by_contra hall; push Not at hall; exact hyx (funext hall)
    obtain ⟨j, hj⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    cases hu : u j <;> simp [hu, hj]

/-- Adjoint (transpose) permutation on `Fin N → Bool` induced by an $\mathbb{F}_2$-linear
automorphism $A \in GL_N(\mathbb{F}_2)$, satisfying $\langle A u, x \rangle =
\langle u, \sigma x \rangle$. -/
def linearEquivAdjPerm {N : ℕ} (A : (Fin N → ZMod 2) ≃ₗ[ZMod 2] (Fin N → ZMod 2)) :
    Equiv.Perm (Fin N → Bool) :=
  let M : Matrix (Fin N) (Fin N) (ZMod 2) := LinearMap.toMatrix' A.toLinearMap
  let Minv : Matrix (Fin N) (Fin N) (ZMod 2) := LinearMap.toMatrix' A.symm.toLinearMap
  have hL : Mᵀ * Minvᵀ = 1 := by
    rw [← Matrix.transpose_mul, ← LinearMap.toMatrix'_comp]
    have hc : A.symm.toLinearMap.comp A.toLinearMap = LinearMap.id := by ext x; simp
    rw [hc, LinearMap.toMatrix'_id, Matrix.transpose_one]
  have hR : Minvᵀ * Mᵀ = 1 := by
    rw [← Matrix.transpose_mul, ← LinearMap.toMatrix'_comp]
    have hc : A.toLinearMap.comp A.symm.toLinearMap = LinearMap.id := by ext x; simp
    rw [hc, LinearMap.toMatrix'_id, Matrix.transpose_one]
  let eZ : Equiv.Perm (Fin N → ZMod 2) :=
    { toFun := fun x => Mᵀ *ᵥ x
      invFun := fun x => Minvᵀ *ᵥ x
      left_inv := fun x => by dsimp only; rw [Matrix.mulVec_mulVec, hR, Matrix.one_mulVec]
      right_inv := fun x => by dsimp only; rw [Matrix.mulVec_mulVec, hL, Matrix.one_mulVec] }
  (boolVecEquivZMod2 N).trans (eZ.trans (boolVecEquivZMod2 N).symm)

theorem permUnitary_linearEquivAdjPerm_conj_pauliZ {N : ℕ}
    (A : (Fin N → ZMod 2) ≃ₗ[ZMod 2] (Fin N → ZMod 2)) (u : Fin N → Bool) :
    (permUnitary (linearEquivAdjPerm A) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)ᴴ *
      pauliStringMatrix N (pauliZString u) *
      (permUnitary (linearEquivAdjPerm A) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) =
    pauliStringMatrix N
      (pauliZString ((boolVecEquivZMod2 N).symm (A (boolVecEquivZMod2 N u)))) := by
  rw [pauliZString_eq_diagonal, permUnitary_conj_diagonal, pauliZString_eq_diagonal]
  congr 1
  funext x
  simp only [Function.comp_apply, Equiv.apply_symm_apply]
  have hdot :
      ∑ j : Fin N, boolVecEquivZMod2 N u j *
        boolVecEquivZMod2 N (linearEquivAdjPerm A x) j =
      ∑ j : Fin N, A (boolVecEquivZMod2 N u) j * boolVecEquivZMod2 N x j := by
    let M : Matrix (Fin N) (Fin N) (ZMod 2) := LinearMap.toMatrix' A.toLinearMap
    have hAx : boolVecEquivZMod2 N (linearEquivAdjPerm A x) = Mᵀ *ᵥ boolVecEquivZMod2 N x := by
      simp [linearEquivAdjPerm, M]
    have hAu : A (boolVecEquivZMod2 N u) = M *ᵥ boolVecEquivZMod2 N u := by
      simp [M]
    rw [hAx, hAu]
    change dotProduct (boolVecEquivZMod2 N u) (Mᵀ *ᵥ boolVecEquivZMod2 N x) =
      dotProduct (M *ᵥ boolVecEquivZMod2 N u) (boolVecEquivZMod2 N x)
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  rw [hdot]

private theorem zmod2_add_self (z : ZMod 2) : z + z = 0 := by
  fin_cases z <;> decide

private def elemShearZMod2 {N : ℕ} (i₀ : Fin N) (u : Fin N → ZMod 2) :
    (Fin N → ZMod 2) ≃ₗ[ZMod 2] (Fin N → ZMod 2) where
  toFun w j := if j = i₀ then w i₀ else w j + u j * w i₀
  invFun w j := if j = i₀ then w i₀ else w j + u j * w i₀
  map_add' w₁ w₂ := by
    funext j
    by_cases hj : j = i₀
    · simp [hj]
    · simp [hj]; ring
  map_smul' c w := by
    funext j
    by_cases hj : j = i₀
    · simp [hj]
    · simp [hj]; ring
  left_inv w := by
    funext j
    by_cases hj : j = i₀
    · simp [hj]
    · simp only [hj, ↓reduceIte, add_assoc, zmod2_add_self, add_zero]
  right_inv w := by
    funext j
    by_cases hj : j = i₀
    · simp [hj]
    · simp only [hj, ↓reduceIte, add_assoc, zmod2_add_self, add_zero]

/-- Transitivity of $GL_N(\mathbb{F}_2)$ on nonzero vectors of $\mathbb{F}_2^N$:
for any $u, v \in (\mathrm{Fin}\, N \to \mathbb{Z}/2\mathbb{Z}) \setminus \{0\}$, there exists an
$\mathbb{F}_2$-linear automorphism $A$ with $A u = v$. -/
theorem exists_linearEquiv_zmod2_apply {N : ℕ} {u v : Fin N → ZMod 2}
    (hu : u ≠ 0) (hv : v ≠ 0) :
    ∃ A : (Fin N → ZMod 2) ≃ₗ[ZMod 2] (Fin N → ZMod 2), A u = v := by
  have hexU : ∃ i₀ : Fin N, u i₀ = 1 := by
    by_contra hall; push Not at hall
    apply hu; funext j
    rcases zmod2_eq_zero_or_one (u j) with hz | hz
    · exact hz
    · exact absurd hz (hall j)
  have hexV : ∃ j₀ : Fin N, v j₀ = 1 := by
    by_contra hall; push Not at hall
    apply hv; funext j
    rcases zmod2_eq_zero_or_one (v j) with hz | hz
    · exact hz
    · exact absurd hz (hall j)
  obtain ⟨i₀, hi₀⟩ := hexU
  obtain ⟨j₀, hj₀⟩ := hexV
  let eU := elemShearZMod2 i₀ u
  let eV := elemShearZMod2 j₀ v
  let eSwap : (Fin N → ZMod 2) ≃ₗ[ZMod 2] (Fin N → ZMod 2) :=
    LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (Equiv.swap i₀ j₀)
  refine ⟨eU.symm.trans (eSwap.trans eV), ?_⟩
  have heU : eU (Pi.single i₀ 1) = u := by
    funext j
    by_cases hj : j = i₀
    · subst hj; simp [eU, elemShearZMod2, hi₀]
    · simp [eU, elemShearZMod2, hj]
  have heU_symm : eU.symm u = Pi.single i₀ 1 := by
    rw [← heU, LinearEquiv.symm_apply_apply]
  have heSwap : eSwap (Pi.single i₀ 1) = Pi.single j₀ 1 := by
    funext j
    simp only [eSwap, LinearEquiv.funCongrLeft_apply]
    by_cases hj : j = j₀
    · subst hj; simp
    · have hne : Equiv.swap i₀ j₀ j ≠ i₀ := by
        intro h
        have := congrArg (Equiv.swap i₀ j₀) h
        simp [hj] at this
      simp [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hne]
  have heV : eV (Pi.single j₀ 1) = v := by
    funext j
    by_cases hj : j = j₀
    · subst hj; simp [eV, elemShearZMod2, hj₀]
    · simp [eV, elemShearZMod2, hj]
  simp only [LinearEquiv.trans_apply, heU_symm, heSwap, heV]

/-- Tensor product of $\mathrm{RZ}(\theta)$ on the first $d$ wires and $I$ on the remaining
$N - d$ wires. -/
noncomputable def rzPrefixUnitary (N d : ℕ) (θ : ℝ) :
    Matrix.unitaryGroup (Fin N → Bool) ℂ :=
  tensorUnitary fun j : Fin N => if j.1 < d then rz1 θ else 1

theorem rzPrefixUnitary_eq (N d : ℕ) (θ : ℝ) :
    rzPrefixUnitary N d θ = tensorUnitary fun j : Fin N => if j.1 < d then rz1 θ else 1 := by
  rfl

private theorem rzMatrix_eq_tensorUnitary (N : ℕ) (q : Fin N) (θ : ℝ) :
    rzMatrix N q θ = tensorUnitary (fun j : Fin N => if j = q then rz1 θ else 1) := by
  apply Subtype.ext
  ext y x
  rw [rzMatrix_apply, tensorUnitary_apply]
  by_cases hyx : y = x
  · subst hyx
    rw [ite_eq_left_iff.mpr fun h => absurd rfl h, Finset.prod_eq_single q]
    · simp [rz1_apply]
    · intro j _ hjq; simp [hjq]
    · intro hq; exact absurd (Finset.mem_univ q) hq
  · rw [ite_eq_right_iff.mpr fun h => absurd h hyx]
    have hex : ∃ j : Fin N, y j ≠ x j := by
      by_contra hall; push Not at hall; exact hyx (funext hall)
    obtain ⟨j, hj⟩ := hex
    refine (Finset.prod_eq_zero (Finset.mem_univ j) ?_).symm
    by_cases hjq : j = q
    · subst hjq; simp [rz1_apply, hj]
    · simp [hjq, hj]

/-- A circuit in $\mathsf{Arc}(N, d)$ applying $\mathrm{RZ}_j(x_j)$ on the first $d$ wires
($0 \le j < d$) followed by a fixed output unitary `V_out`. -/
def prefixRotCircuit {N d : ℕ} (hd : d ≤ N)
    (V_out : Matrix.unitaryGroup (Fin N → Bool) ℂ) : ParamCircuit N d where
  wires j := ⟨j.1, lt_of_lt_of_le j.2 hd⟩
  blocks j := if j = Fin.last d then V_out else 1

private theorem eval_prefixRotCircuit_aux {N : ℕ} (V_out : Matrix.unitaryGroup (Fin N → Bool) ℂ)
    (θ : ℝ) : ∀ (k : ℕ) (offset : ℕ) (hk : offset + k ≤ N),
    let U : ParamCircuit N k :=
      { wires := fun j => ⟨offset + j.1, by omega⟩
        blocks := fun j => if j = Fin.last k then V_out else 1 }
    U.eval (fun _ => θ) =
      V_out * tensorUnitary (fun j : Fin N =>
        if offset ≤ j.1 ∧ j.1 < offset + k then rz1 θ else 1)
  | 0, offset, hk => by
    dsimp only
    rw [ParamCircuit.eval_zero]
    simp only [Fin.zero_eq_last_iff, ↓reduceIte]
    have hone : tensorUnitary (fun j : Fin N =>
        if offset ≤ j.1 ∧ j.1 < offset + 0 then rz1 θ else 1) = 1 := by
      apply Subtype.ext
      ext y x
      have hcond : ∀ j : Fin N, ¬(offset ≤ j.1 ∧ j.1 < offset + 0) := fun j => by omega
      simp only [tensorUnitary_apply, hcond, ↓reduceIte, OneMemClass.coe_one, Matrix.one_apply]
      by_cases hyx : y = x
      · subst hyx; simp
      · rw [ite_eq_right_iff.mpr fun h => absurd h hyx]
        have hex : ∃ j : Fin N, y j ≠ x j := by
          by_contra hall; push Not at hall; exact hyx (funext hall)
        obtain ⟨j, hj⟩ := hex
        exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
    rw [hone, mul_one]
  | k + 1, offset, hk => by
    dsimp only
    rw [ParamCircuit.eval_succ]
    have h0ne : (0 : Fin (k + 1 + 1)) ≠ Fin.last (k + 1) := by
      intro h; have := congrArg Fin.val h; simp at this
    have hblk0 :
        ({ wires := fun j : Fin (k + 1) => ⟨offset + j.1, by omega⟩
           blocks := fun j => if j = Fin.last (k + 1) then V_out else 1 } :
            ParamCircuit N (k + 1)).blocks 0 = 1 := by
      simp [h0ne]
    rw [hblk0, mul_one]
    have htail :
        ({ wires := fun j : Fin (k + 1) => ⟨offset + j.1, by omega⟩
           blocks := fun j => if j = Fin.last (k + 1) then V_out else 1 } :
            ParamCircuit N (k + 1)).tail =
        { wires := fun j : Fin k => ⟨(offset + 1) + j.1, by omega⟩
          blocks := fun j => if j = Fin.last k then V_out else 1 } := by
      ext j
      · rw [ParamCircuit.tail_wires]; dsimp; omega
      · rw [ParamCircuit.tail_blocks]
        have hs : j.succ = Fin.last (k + 1) ↔ j = Fin.last k := by simp [Fin.ext_iff]
        by_cases hj : j = Fin.last k
        · simp [hj]
        · simp [hj, mt hs.mp hj]
    rw [htail]
    have ih := eval_prefixRotCircuit_aux V_out θ k (offset + 1) (by omega)
    dsimp only at ih
    rw [ih, rzMatrix_eq_tensorUnitary, mul_assoc, tensorUnitary_mul]
    congr 2
    funext j
    by_cases hjeq : j = ⟨offset, by omega⟩
    · subst hjeq
      have hok : offset ≤ offset ∧ offset < offset + (k + 1) := by omega
      simp [hok]
    · have hjne : j.1 ≠ offset := fun h => hjeq (Fin.ext h)
      have hiff2 : (offset < j.1 ∧ j.1 < offset + 1 + k) ↔
          (offset ≤ j.1 ∧ j.1 < offset + (k + 1)) := by omega
      by_cases h : offset ≤ j.1 ∧ j.1 < offset + (k + 1)
      · simp [hjeq, h, hiff2.mpr h]
      · simp [hjeq, h, mt hiff2.mp h]

theorem eval_prefixRotCircuit {N d : ℕ} (hd : d ≤ N)
    (V_out : Matrix.unitaryGroup (Fin N → Bool) ℂ) (θ : ℝ) :
    (prefixRotCircuit hd V_out).eval (fun _ => θ) = V_out * rzPrefixUnitary N d θ := by
  have h := eval_prefixRotCircuit_aux V_out θ d 0 (by omega)
  dsimp only at h
  have hcirc : prefixRotCircuit hd V_out =
      { wires := fun j : Fin d => ⟨0 + j.1, by omega⟩
        blocks := fun j => if j = Fin.last d then V_out else 1 } := by
    ext j <;> simp [prefixRotCircuit]
  rw [hcirc, h, rzPrefixUnitary]
  congr 2
  funext j
  simp

/-- Hadamard tensor unitary $H^{\otimes d} \otimes I^{\otimes (N - d)}$. -/
noncomputable def hadamardPrefix (N d : ℕ) : Matrix.unitaryGroup (Fin N → Bool) ℂ :=
  tensorUnitary fun j : Fin N => if j.1 < d then hadamard1 else 1

theorem hadamardPrefix_eq (N d : ℕ) :
    hadamardPrefix N d = tensorUnitary fun j : Fin N => if j.1 < d then hadamard1 else 1 := by
  rfl

end Papers.arxiv_2608_02325
