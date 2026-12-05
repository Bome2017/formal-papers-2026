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

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Foundations.Quantum.Pauli

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# $N$-Qubit Pauli Basis and Tunable $\mathrm{RZ}$ Rotations (`arXiv:2608.02325`)

This module develops the $N$-qubit Pauli operator basis (reusing `Cslib.Quantum.pauliX` and
`Cslib.Quantum.pauliZ`) and the single-qubit Pauli-$Z$ rotation gate $\mathrm{RZ}(\theta)$ placed
on an $N$-qubit register (`Cslib.Quantum.place`).

## Main definitions

* `Pauli1`, `pauliY`, `pauli1Matrix`, `PauliString`, `pauliStringMatrix`: single-qubit and
  $N$-qubit Pauli strings and their matrices.
* `pauliCoeff`: Hilbert–Schmidt Pauli expansion coefficients $c_P(A) = 2^{-N}\mathrm{Tr}(P A)$.
* `rzGate`, `rzMatrix`: single-qubit and $N$-qubit tunable $\mathrm{RZ}(\theta)$ rotations.

## Main results

* `trace_pauliStringMatrix_mul`: Hilbert–Schmidt orthogonality of $N$-qubit Pauli strings.
* `pauliExpansion`, `pauli_parseval`, `pauli_parseval_unitary_conj`: completeness, Parseval's
  identity, and unitary invariance of Pauli weight sums.
* `rzMatrix_conj_eq`: exact three-term trigonometric decomposition of
  $\mathrm{RZ}_q(\theta)^\dagger A \mathrm{RZ}_q(\theta)$.
-/

public section

namespace Papers.arxiv_2608_02325

open Matrix Finset
open scoped BigOperators

/-- Single-qubit Pauli labels $\{I, X, Y, Z\}$. -/
inductive Pauli1 : Type
  | I : Pauli1
  | X : Pauli1
  | Y : Pauli1
  | Z : Pauli1
  deriving DecidableEq, Repr

instance instFintypePauli1 : Fintype Pauli1 where
  elems := {.I, .X, .Y, .Z}
  complete p := by cases p <;> simp

@[simp]
theorem card_pauli1 : Fintype.card Pauli1 = 4 := rfl

/-- Single-qubit Pauli-$Y$ matrix `[[0, -i], [i, 0]]` indexed by `Bool`. -/
noncomputable def pauliY : Matrix Bool Bool ℂ :=
  Matrix.of fun b c =>
    if b = false ∧ c = true then -Complex.I
    else if b = true ∧ c = false then Complex.I
    else 0

@[simp]
theorem pauliY_apply (b c : Bool) :
    pauliY b c =
      if b = false ∧ c = true then -Complex.I
      else if b = true ∧ c = false then Complex.I
      else 0 := by rfl

/-- Matrix representation of a single-qubit Pauli label, reusing `Cslib.Quantum.pauliX` and
`Cslib.Quantum.pauliZ`. -/
noncomputable def pauli1Matrix : Pauli1 → Matrix Bool Bool ℂ
  | .I => 1
  | .X => Cslib.Quantum.pauliX
  | .Y => pauliY
  | .Z => Cslib.Quantum.pauliZ

@[simp]
theorem pauli1Matrix_I : pauli1Matrix .I = 1 := by rfl

@[simp]
theorem pauli1Matrix_X : pauli1Matrix .X = Cslib.Quantum.pauliX := by rfl

@[simp]
theorem pauli1Matrix_Y : pauli1Matrix .Y = pauliY := by rfl

@[simp]
theorem pauli1Matrix_Z : pauli1Matrix .Z = Cslib.Quantum.pauliZ := by rfl

theorem pauliY_isHermitian : pauliY.IsHermitian := by
  ext b c; cases b <;> cases c <;> simp [Matrix.conjTranspose_apply]

theorem pauliY_mul_self : pauliY * pauliY = 1 := by
  ext b c; cases b <;> cases c <;> simp [Matrix.mul_apply]

theorem pauli1Matrix_isHermitian (p : Pauli1) : (pauli1Matrix p).IsHermitian := by
  cases p
  · exact Matrix.isHermitian_one
  · exact Cslib.Quantum.pauliX_isHermitian
  · exact pauliY_isHermitian
  · exact Cslib.Quantum.pauliZ_isHermitian

theorem pauli1Matrix_mul_self (p : Pauli1) : pauli1Matrix p * pauli1Matrix p = 1 := by
  cases p
  · simp
  · exact Cslib.Quantum.pauliX_mul_self
  · exact pauliY_mul_self
  · exact Cslib.Quantum.pauliZ_mul_self

theorem trace_pauli1Matrix_mul (p q : Pauli1) :
    (pauli1Matrix p * pauli1Matrix q).trace = if p = q then 2 else 0 := by
  cases p <;> cases q <;>
    simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.I_mul_I] <;> ring

theorem trace_pauli1Matrix (p : Pauli1) :
    (pauli1Matrix p).trace = if p = .I then 2 else 0 := by
  have h := trace_pauli1Matrix_mul .I p
  rw [pauli1Matrix_I, one_mul] at h
  by_cases hp : p = .I
  · subst hp; exact h
  · rw [ite_eq_right_iff.mpr fun hc => absurd hc (Ne.symm hp)] at h
    rw [ite_eq_right_iff.mpr fun hc => absurd hc hp]
    exact h

theorem sum_pauli1Matrix_mul_entry (a b c d : Bool) :
    ∑ p : Pauli1, pauli1Matrix p a b * pauli1Matrix p c d =
      if a = d ∧ b = c then 2 else 0 := by
  have hsum :
      (∑ p : Pauli1, pauli1Matrix p a b * pauli1Matrix p c d) =
        pauli1Matrix .I a b * pauli1Matrix .I c d +
        pauli1Matrix .X a b * pauli1Matrix .X c d +
        pauli1Matrix .Y a b * pauli1Matrix .Y c d +
        pauli1Matrix .Z a b * pauli1Matrix .Z c d := by
    change ∑ p ∈ ({Pauli1.I, .X, .Y, .Z} : Finset Pauli1), _ = _
    simp [add_assoc]
  rw [hsum]
  cases a <;> cases b <;> cases c <;> cases d <;> simp <;> ring

/-- An $N$-qubit Pauli string in $\{I, X, Y, Z\}^{\otimes N}$. -/
abbrev PauliString (N : ℕ) : Type := Fin N → Pauli1

/-- The identity $N$-qubit Pauli string $I^{\otimes N}$. -/
def pauliId (N : ℕ) : PauliString N := fun _ => .I

@[simp]
theorem pauliId_apply (N : ℕ) (j : Fin N) : pauliId N j = .I := by rfl

/-- Single-qubit Pauli-$Z$ string acting on wire `q`. -/
def singleZ {N : ℕ} (q : Fin N) : PauliString N :=
  fun j => if j = q then .Z else .I

@[simp]
theorem singleZ_apply {N : ℕ} (q j : Fin N) : singleZ q j = if j = q then .Z else .I := by rfl

/-- Single-qubit Pauli-$X$ string acting on wire `q`. -/
def singleX {N : ℕ} (q : Fin N) : PauliString N :=
  fun j => if j = q then .X else .I

@[simp]
theorem singleX_apply {N : ℕ} (q j : Fin N) : singleX q j = if j = q then .X else .I := by rfl

/-- Matrix of an $N$-qubit Pauli string as the tensor product of single-qubit Pauli matrices. -/
noncomputable def pauliStringMatrix (N : ℕ) (P : PauliString N) :
    Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  Matrix.of fun y x => ∏ j : Fin N, pauli1Matrix (P j) (y j) (x j)

@[simp]
theorem pauliStringMatrix_apply (N : ℕ) (P : PauliString N) (y x : Fin N → Bool) :
    pauliStringMatrix N P y x = ∏ j : Fin N, pauli1Matrix (P j) (y j) (x j) := by rfl

theorem pauliStringMatrix_eq_of (N : ℕ) (P : PauliString N) :
    pauliStringMatrix N P =
      Matrix.of fun y x => ∏ j : Fin N, pauli1Matrix (P j) (y j) (x j) := by rfl

theorem pauliStringMatrix_pauliId (N : ℕ) :
    pauliStringMatrix N (pauliId N) = 1 := by
  ext y x
  simp only [pauliStringMatrix_apply, pauliId, pauli1Matrix_I, Matrix.one_apply]
  by_cases h : y = x
  · subst h; simp
  · rw [ite_eq_right_iff.mpr fun hc => absurd hc h]
    have hex : ∃ j : Fin N, y j ≠ x j := by
      by_contra hall; push Not at hall; exact h (funext hall)
    obtain ⟨j, hj⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

theorem pauliStringMatrix_isHermitian (N : ℕ) (P : PauliString N) :
    (pauliStringMatrix N P).IsHermitian := by
  ext y x
  simp only [Matrix.conjTranspose_apply, pauliStringMatrix_apply, Complex.star_def,
    map_prod (starRingEnd ℂ)]
  refine Finset.prod_congr rfl fun j _ => ?_
  have h := congrFun (congrFun (pauli1Matrix_isHermitian (P j)) (y j)) (x j)
  simpa [Matrix.conjTranspose_apply, Complex.star_def] using h

theorem pauliStringMatrix_mul_apply (N : ℕ) (P Q : PauliString N) (y x : Fin N → Bool) :
    (pauliStringMatrix N P * pauliStringMatrix N Q) y x =
      ∏ j : Fin N, (pauli1Matrix (P j) * pauli1Matrix (Q j)) (y j) (x j) := by
  rw [Matrix.mul_apply]
  simp only [pauliStringMatrix_apply, ← Finset.prod_mul_distrib]
  have hpf := (Fintype.prod_sum
    (fun (j : Fin N) (b : Bool) => pauli1Matrix (P j) (y j) b * pauli1Matrix (Q j) b (x j))).symm
  rw [hpf]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Matrix.mul_apply]

theorem pauliStringMatrix_mul_self (N : ℕ) (P : PauliString N) :
    pauliStringMatrix N P * pauliStringMatrix N P = 1 := by
  ext y x
  rw [pauliStringMatrix_mul_apply]
  simp only [pauli1Matrix_mul_self, Matrix.one_apply]
  by_cases h : y = x
  · subst h; simp
  · rw [ite_eq_right_iff.mpr fun hc => absurd hc h]
    have hex : ∃ j : Fin N, y j ≠ x j := by
      by_contra hall; push Not at hall; exact h (funext hall)
    obtain ⟨j, hj⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

theorem pauliStringMatrix_mem_unitaryGroup (N : ℕ) (P : PauliString N) :
    pauliStringMatrix N P ∈ Matrix.unitaryGroup (Fin N → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  simpa [star_eq_conjTranspose, (pauliStringMatrix_isHermitian N P).eq] using
    pauliStringMatrix_mul_self N P

theorem trace_pauliStringMatrix_mul (N : ℕ) (P Q : PauliString N) :
    (pauliStringMatrix N P * pauliStringMatrix N Q).trace =
      if P = Q then (2 : ℂ) ^ N else 0 := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, pauliStringMatrix_mul_apply]
  have hpf := (Fintype.prod_sum
    (fun (j : Fin N) (b : Bool) => (pauli1Matrix (P j) * pauli1Matrix (Q j)) b b)).symm
  rw [hpf]
  have hprod :
      (∏ j : Fin N, ∑ b : Bool, (pauli1Matrix (P j) * pauli1Matrix (Q j)) b b) =
        ∏ j : Fin N, (if P j = Q j then (2 : ℂ) else 0) := by
    refine Finset.prod_congr rfl fun j _ => ?_
    simpa [Matrix.trace, Matrix.diag_apply] using trace_pauli1Matrix_mul (P j) (Q j)
  rw [hprod]
  by_cases h : P = Q
  · subst h; simp
  · rw [ite_eq_right_iff.mpr fun hc => absurd hc h]
    have hex : ∃ j : Fin N, P j ≠ Q j := by
      by_contra hall; push Not at hall; exact h (funext hall)
    obtain ⟨j, hj⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

theorem trace_pauliStringMatrix (N : ℕ) (P : PauliString N) :
    (pauliStringMatrix N P).trace = if P = pauliId N then (2 : ℂ) ^ N else 0 := by
  have h := trace_pauliStringMatrix_mul N (pauliId N) P
  rw [pauliStringMatrix_pauliId, one_mul] at h
  by_cases hP : P = pauliId N
  · subst hP; simp [h]
  · rw [ite_eq_right_iff.mpr fun hc => absurd hc (Ne.symm hP)] at h
    rw [ite_eq_right_iff.mpr fun hc => absurd hc hP]
    exact h

/-- Normalized Pauli coefficient $c_P(A) = 2^{-N} \mathrm{Tr}(P A)$ of an $N$-qubit operator. -/
noncomputable def pauliCoeff {N : ℕ}
    (A : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) (P : PauliString N) : ℂ :=
  ((2 : ℂ) ^ N)⁻¹ * (pauliStringMatrix N P * A).trace

theorem pauliCoeff_eq {N : ℕ}
    (A : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) (P : PauliString N) :
    pauliCoeff A P = ((2 : ℂ) ^ N)⁻¹ * (pauliStringMatrix N P * A).trace := by rfl

theorem pauliCoeff_zero {N : ℕ} (P : PauliString N) :
    pauliCoeff (0 : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) P = 0 := by
  simp [pauliCoeff]

theorem pauliCoeff_smul {N : ℕ} (c : ℂ)
    (A : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) (P : PauliString N) :
    pauliCoeff (c • A) P = c * pauliCoeff A P := by
  rw [pauliCoeff, pauliCoeff, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  ring

theorem pauliCoeff_sum {N : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (Fin N → Bool) (Fin N → Bool) ℂ) (P : PauliString N) :
    pauliCoeff (∑ i ∈ s, f i) P = ∑ i ∈ s, pauliCoeff (f i) P := by
  simp only [pauliCoeff, Finset.mul_sum, Matrix.trace_sum]

/-- Completeness of the $N$-qubit Pauli basis: every operator expands uniquely in Pauli strings. -/
theorem pauliExpansion {N : ℕ} (A : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :
    A = ∑ P : PauliString N, pauliCoeff A P • pauliStringMatrix N P := by
  ext y x
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, pauliCoeff, Matrix.trace,
    Matrix.diag_apply, Matrix.mul_apply]
  have h2N : ((2 : ℂ) ^ N) ≠ 0 := pow_ne_zero N (by norm_num)
  have hstep1 :
      ∑ a : Fin N → Bool, ∑ b : Fin N → Bool,
        (if a = x ∧ b = y then (2 : ℂ) ^ N else 0) * A b a = (2 : ℂ) ^ N * A y x := by
    rw [Finset.sum_eq_single x]
    · rw [Finset.sum_eq_single y]
      · simp
      · intro b _ hby; simp [hby]
      · intro hy; exact absurd (Finset.mem_univ y) hy
    · intro a _ hax
      refine Finset.sum_eq_zero fun b _ => ?_
      simp [hax]
    · intro hx; exact absurd (Finset.mem_univ x) hx
  have hstep2 : ∀ a b : Fin N → Bool,
      ∑ P : PauliString N, pauliStringMatrix N P a b * pauliStringMatrix N P y x =
        if a = x ∧ b = y then (2 : ℂ) ^ N else 0 := fun a b => by
    have hsumP :
        (∑ P : PauliString N, pauliStringMatrix N P a b * pauliStringMatrix N P y x) =
          ∏ j : Fin N, ∑ p : Pauli1,
            pauli1Matrix p (a j) (b j) * pauli1Matrix p (y j) (x j) := by
      simp only [pauliStringMatrix_apply, ← Finset.prod_mul_distrib]
      exact (Fintype.prod_sum
        (fun j p => pauli1Matrix p (a j) (b j) * pauli1Matrix p (y j) (x j))).symm
    rw [hsumP]
    simp_rw [sum_pauli1Matrix_mul_entry]
    by_cases h : a = x ∧ b = y
    · rcases h with ⟨rfl, rfl⟩; simp
    · rw [ite_eq_right_iff.mpr fun hc => absurd hc h]
      have hex : ∃ j : Fin N, ¬(a j = x j ∧ b j = y j) := by
        by_contra hall; push Not at hall
        exact h ⟨funext fun j => (hall j).1, funext fun j => (hall j).2⟩
      obtain ⟨j, hj⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
  calc
    A y x = ((2 : ℂ) ^ N)⁻¹ * ((2 : ℂ) ^ N * A y x) := by field_simp [h2N]
    _ = ((2 : ℂ) ^ N)⁻¹ * ∑ a : Fin N → Bool, ∑ b : Fin N → Bool,
          (if a = x ∧ b = y then (2 : ℂ) ^ N else 0) * A b a := by rw [hstep1]
    _ = ((2 : ℂ) ^ N)⁻¹ * ∑ a : Fin N → Bool, ∑ b : Fin N → Bool,
          (∑ P : PauliString N, pauliStringMatrix N P a b * pauliStringMatrix N P y x) * A b a := by
        congr 1
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [hstep2 a b]
    _ = ∑ P : PauliString N,
          ((2 : ℂ) ^ N)⁻¹ * (∑ a : Fin N → Bool, ∑ b : Fin N → Bool,
            pauliStringMatrix N P a b * A b a) * pauliStringMatrix N P y x := by
        have hrhs :
            ∑ P : PauliString N,
              ((2 : ℂ) ^ N)⁻¹ * (∑ a : Fin N → Bool, ∑ b : Fin N → Bool,
                pauliStringMatrix N P a b * A b a) * pauliStringMatrix N P y x =
            ((2 : ℂ) ^ N)⁻¹ * ∑ P : PauliString N, ∑ a : Fin N → Bool, ∑ b : Fin N → Bool,
              (pauliStringMatrix N P a b * pauliStringMatrix N P y x) * A b a := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun P _ => ?_
          rw [mul_assoc]
          congr 1
          simp only [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
        rw [hrhs]
        congr 1
        calc
          ∑ a, ∑ b, (∑ P : PauliString N,
              pauliStringMatrix N P a b * pauliStringMatrix N P y x) * A b a
            = ∑ a, ∑ b, ∑ P : PauliString N,
                (pauliStringMatrix N P a b * pauliStringMatrix N P y x) * A b a := by
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
                Finset.sum_mul _ _ _
          _ = ∑ a, ∑ P : PauliString N, ∑ b,
                (pauliStringMatrix N P a b * pauliStringMatrix N P y x) * A b a :=
              Finset.sum_congr rfl fun a _ => Finset.sum_comm
          _ = ∑ P : PauliString N, ∑ a, ∑ b,
                (pauliStringMatrix N P a b * pauliStringMatrix N P y x) * A b a :=
              Finset.sum_comm

theorem pauliCoeff_pauliStringMatrix {N : ℕ} (P Q : PauliString N) :
    pauliCoeff (pauliStringMatrix N Q) P = if P = Q then 1 else 0 := by
  rw [pauliCoeff, trace_pauliStringMatrix_mul]
  split_ifs
  · have h2N : ((2 : ℂ) ^ N) ≠ 0 := pow_ne_zero N (by norm_num)
    exact inv_mul_cancel₀ h2N
  · simp

theorem pauliCoeff_conjTranspose {N : ℕ}
    (A : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) (P : PauliString N) :
    pauliCoeff Aᴴ P = star (pauliCoeff A P) := by
  rw [pauliCoeff, pauliCoeff, star_mul', star_inv₀]
  have h2star : star ((2 : ℂ) ^ N) = (2 : ℂ) ^ N := by simp
  rw [h2star, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
    (pauliStringMatrix_isHermitian N P).eq, Matrix.trace_mul_comm]

theorem pauliCoeff_im_eq_zero_of_isHermitian {N : ℕ}
    {A : Matrix (Fin N → Bool) (Fin N → Bool) ℂ} (hA : A.IsHermitian) (P : PauliString N) :
    (pauliCoeff A P).im = 0 := by
  have h := pauliCoeff_conjTranspose A P
  rw [hA.eq] at h
  have him := congrArg Complex.im h
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

/-- Parseval's identity in the $N$-qubit Pauli basis. -/
theorem pauli_parseval {N : ℕ} (A : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :
    ∑ P : PauliString N, ‖pauliCoeff A P‖ ^ 2 = ((2 : ℝ) ^ N)⁻¹ * (Aᴴ * A).trace.re := by
  have htr : (Aᴴ * A).trace =
      (2 : ℂ) ^ N * ∑ P : PauliString N, star (pauliCoeff A P) * pauliCoeff A P := by
    conv_lhs => rw [pauliExpansion A]
    rw [Matrix.conjTranspose_sum, Finset.sum_mul]
    simp_rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.conjTranspose_smul,
      (pauliStringMatrix_isHermitian N _).eq, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_smul, smul_eq_mul, trace_pauliStringMatrix_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [Finset.sum_eq_single P]
    · simp; ring
    · intro Q _ hQP
      simp [Ne.symm hQP]
    · intro hP; exact absurd (Finset.mem_univ P) hP
  have hre := congrArg Complex.re htr
  have h2N : ((2 : ℝ) ^ N) ≠ 0 := by positivity
  have hsum_re :
      ((2 : ℂ) ^ N * ∑ P : PauliString N, star (pauliCoeff A P) * pauliCoeff A P).re =
        (2 : ℝ) ^ N * ∑ P : PauliString N, ‖pauliCoeff A P‖ ^ 2 := by
    have hpow : ((2 : ℂ) ^ N) = (((2 : ℝ) ^ N : ℝ) : ℂ) := by norm_cast
    rw [hpow, Complex.re_ofReal_mul, Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rw [hsum_re] at hre
  rw [hre]
  field_simp [h2N]

theorem pauli_parseval_pos_of_ne_zero {N : ℕ}
    {A : Matrix (Fin N → Bool) (Fin N → Bool) ℂ} (hA : A ≠ 0) :
    0 < ∑ P : PauliString N, ‖pauliCoeff A P‖ ^ 2 := by
  have hex : ∃ P : PauliString N, pauliCoeff A P ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hA
    rw [pauliExpansion A]
    simp [hall]
  obtain ⟨P, hP⟩ := hex
  exact Finset.sum_pos' (fun Q _ => sq_nonneg _)
    ⟨P, Finset.mem_univ P, sq_pos_of_pos (norm_pos_iff.mpr hP)⟩

theorem pauli_parseval_unitary_conj {N : ℕ}
    (U : Matrix.unitaryGroup (Fin N → Bool) ℂ)
    (A : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :
    ∑ P : PauliString N, ‖pauliCoeff ((U : Matrix _ _ ℂ)ᴴ * A * (U : Matrix _ _ ℂ)) P‖ ^ 2 =
      ∑ P : PauliString N, ‖pauliCoeff A P‖ ^ 2 := by
  rw [pauli_parseval, pauli_parseval]
  congr 2
  have hUU : (U : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) *
      (U : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)ᴴ = 1 := by
    simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.2
  calc
    (((U : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)ᴴ * A *
        (U : Matrix (Fin N → Bool) (Fin N → Bool) ℂ))ᴴ *
        ((U : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)ᴴ * A *
        (U : Matrix (Fin N → Bool) (Fin N → Bool) ℂ))).trace
      = ((U : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)ᴴ * Aᴴ *
          ((U : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) *
            (U : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)ᴴ) * A *
          (U : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)).trace := by
        simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = ((U : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)ᴴ * (Aᴴ * A) *
          (U : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)).trace := by
        rw [hUU, Matrix.mul_one]
        simp [Matrix.mul_assoc]
    _ = ((U : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) *
          (U : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)ᴴ * (Aᴴ * A)).trace := by
        rw [Matrix.trace_mul_cycle]
    _ = (Aᴴ * A).trace := by rw [hUU, Matrix.one_mul]

/-- Single-qubit Pauli-$Z$ rotation gate $\mathrm{RZ}(\theta) = \mathrm{diag}(e^{-i\theta/2},
e^{i\theta/2})$ as a unitary in `Cslib.Quantum.Gate 1`. -/
noncomputable def rzGate (θ : ℝ) : Cslib.Quantum.Gate 1 :=
  ⟨Matrix.diagonal fun b : Fin 1 → Bool =>
      if b 0 then Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))
      else Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ)), by
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply, Matrix.diagonal_apply]
    by_cases hyx : y = x
    · subst hyx
      rw [ite_eq_left_iff.mpr fun h => absurd rfl h, Finset.sum_eq_single y]
      · simp only [↓reduceIte]
        have hhalf : (starRingEnd ℂ) ((θ / 2 : ℝ) : ℂ) = ((θ / 2 : ℝ) : ℂ) :=
          Complex.conj_ofReal _
        cases hy : y 0
        · simp only [Bool.false_eq_true, ↓reduceIte, Complex.star_def, ← Complex.exp_conj]
          rw [← Complex.exp_add, map_mul, map_neg, Complex.conj_I, hhalf]
          simp
        · simp only [↓reduceIte, Complex.star_def, ← Complex.exp_conj]
          rw [← Complex.exp_add, map_mul, Complex.conj_I, hhalf]
          simp
      · intro z _ hzy
        rw [ite_eq_right_iff.mpr fun h => absurd h.symm hzy, zero_mul]
      · intro hy; exact absurd (Finset.mem_univ y) hy
    · rw [ite_eq_right_iff.mpr fun h => absurd h hyx]
      refine Finset.sum_eq_zero fun z _ => ?_
      by_cases hyz : y = z
      · subst hyz
        have hxy : x ≠ y := Ne.symm hyx
        simp [hxy]
      · simp [hyz]⟩

/-- The $N$-qubit Pauli-$Z$ rotation $\mathrm{RZ}_q(\theta)$ placed on wire `q : Fin N`. -/
noncomputable def rzMatrix (N : ℕ) (q : Fin N) (θ : ℝ) :
    Matrix.unitaryGroup (Fin N → Bool) ℂ :=
  Cslib.Quantum.place ⟨fun _ => q, fun i j _ => Subsingleton.elim i j⟩ (rzGate θ)

theorem rzMatrix_apply (N : ℕ) (q : Fin N) (θ : ℝ) (y x : Fin N → Bool) :
    (rzMatrix N q θ : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) y x =
      if y = x then
        (if y q then Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))
         else Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ)))
      else 0 := by
  rw [rzMatrix, Cslib.Quantum.place_apply]
  change (if ∀ j : Fin N, (¬∃ _ : Fin 1, q = j) → y j = x j then
    Matrix.diagonal (fun b : Fin 1 → Bool =>
      if b 0 then Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))
      else Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ)))
      (fun _ => y q) (fun _ => x q) else 0) = _
  by_cases hyx : y = x
  · subst hyx
    simp
  · rw [ite_eq_right_iff.mpr fun h => absurd h hyx]
    split_ifs with h1
    · rw [Matrix.diagonal_apply]
      have hq : (fun _ : Fin 1 => y q) ≠ (fun _ : Fin 1 => x q) := by
        intro hfun
        apply hyx
        funext j
        by_cases hj : q = j
        · subst hj; exact congrFun hfun 0
        · exact h1 j (by rintro ⟨_, rfl⟩; exact hj rfl)
      exact ite_eq_right_iff.mpr fun h => absurd h hq
    · rfl

theorem singleZ_matrix_apply {N : ℕ} (q : Fin N) (y x : Fin N → Bool) :
    pauliStringMatrix N (singleZ q) y x =
      if y = x then (if y q then -1 else 1) else 0 := by
  rw [pauliStringMatrix_apply]
  by_cases hyx : y = x
  · subst hyx
    rw [ite_eq_left_iff.mpr fun h => absurd rfl h, Finset.prod_eq_single q]
    · simp [singleZ]
    · intro j _ hjq
      simp [singleZ, hjq]
    · intro hq; exact absurd (Finset.mem_univ q) hq
  · rw [ite_eq_right_iff.mpr fun h => absurd h hyx]
    have hex : ∃ j : Fin N, y j ≠ x j := by
      by_contra hall; push Not at hall; exact hyx (funext hall)
    obtain ⟨j, hj⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    by_cases hjq : j = q
    · subst hjq; simp [singleZ, hj]
    · simp [singleZ, hjq, hj]

/-- Exact three-term trigonometric decomposition of conjugating an $N$-qubit operator by
$\mathrm{RZ}_q(\theta)$:
$$\mathrm{RZ}_q(\theta)^\dagger A \mathrm{RZ}_q(\theta)
  = \frac{A + Z_q A Z_q}{2} + \cos(\theta) \frac{A - Z_q A Z_q}{2}
    + \sin(\theta) \frac{i (Z_q A - A Z_q)}{2}.$$ -/
theorem rzMatrix_conj_eq {N : ℕ} (q : Fin N) (θ : ℝ)
    (A : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :
    (rzMatrix N q θ : Matrix _ _ ℂ)ᴴ * A * (rzMatrix N q θ : Matrix _ _ ℂ) =
      ((2 : ℂ)⁻¹ • (A + pauliStringMatrix N (singleZ q) * A * pauliStringMatrix N (singleZ q))) +
      (Real.cos θ : ℂ) •
        ((2 : ℂ)⁻¹ • (A - pauliStringMatrix N (singleZ q) * A * pauliStringMatrix N (singleZ q))) +
      (Real.sin θ : ℂ) •
        ((Complex.I / 2) •
          (pauliStringMatrix N (singleZ q) * A - A * pauliStringMatrix N (singleZ q))) := by
  ext y x
  have hmul_left (M : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) (d : (Fin N → Bool) → ℂ)
      (hd : ∀ a b, M a b = if a = b then d a else 0) (B : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)
      (a b : Fin N → Bool) : (M * B) a b = d a * B a b := by
    rw [Matrix.mul_apply, Finset.sum_eq_single a]
    · simp [hd]
    · intro k _ hka; simp [hd, Ne.symm hka]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  have hmul_right (M : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) (d : (Fin N → Bool) → ℂ)
      (hd : ∀ a b, M a b = if a = b then d a else 0) (B : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)
      (a b : Fin N → Bool) : (B * M) a b = B a b * d b := by
    rw [Matrix.mul_apply, Finset.sum_eq_single b]
    · simp [hd]
    · intro k _ hkb; simp [hd, hkb]
    · intro hb; exact absurd (Finset.mem_univ b) hb
  let rDiag : (Fin N → Bool) → ℂ := fun a =>
    if a q then Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))
    else Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ))
  let rStarDiag : (Fin N → Bool) → ℂ := fun a =>
    if a q then Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ))
    else Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))
  let zDiag : (Fin N → Bool) → ℂ := fun a => if a q then -1 else 1
  have hr : ∀ a b, (rzMatrix N q θ : Matrix _ _ ℂ) a b = if a = b then rDiag a else 0 :=
    rzMatrix_apply N q θ
  have hrStar : ∀ a b, (rzMatrix N q θ : Matrix _ _ ℂ)ᴴ a b =
      if a = b then rStarDiag a else 0 := by
    intro a b
    rw [Matrix.conjTranspose_apply, hr b a]
    by_cases hab : a = b
    · subst hab
      have hhalf : (starRingEnd ℂ) ((θ / 2 : ℝ) : ℂ) = ((θ / 2 : ℝ) : ℂ) :=
        Complex.conj_ofReal _
      simp only [↓reduceIte, rDiag, rStarDiag]
      cases a q
      · simp only [Bool.false_eq_true, ↓reduceIte, Complex.star_def, ← Complex.exp_conj,
          map_mul, map_neg, Complex.conj_I, hhalf, neg_neg]
      · simp only [↓reduceIte, Complex.star_def, ← Complex.exp_conj,
          map_mul, Complex.conj_I, hhalf, neg_mul]
    · simp [hab, Ne.symm hab]
  have hz : ∀ a b, pauliStringMatrix N (singleZ q) a b = if a = b then zDiag a else 0 :=
    singleZ_matrix_apply q
  have hlhs :
      ((rzMatrix N q θ : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)ᴴ * A *
        (rzMatrix N q θ : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)) y x =
        rStarDiag y * A y x * rDiag x := by
    rw [hmul_right _ rDiag hr, hmul_left _ rStarDiag hrStar]
  have hZAZ :
      (pauliStringMatrix N (singleZ q) * A * pauliStringMatrix N (singleZ q)) y x =
        zDiag y * A y x * zDiag x := by
    rw [hmul_right _ zDiag hz, hmul_left _ zDiag hz]
  have hZA : (pauliStringMatrix N (singleZ q) * A) y x = zDiag y * A y x :=
    hmul_left _ zDiag hz A y x
  have hAZ : (A * pauliStringMatrix N (singleZ q)) y x = A y x * zDiag x :=
    hmul_right _ zDiag hz A y x
  rw [hlhs]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hZAZ, hZA, hAZ]
  have hexp_pos : Complex.exp (Complex.I * (θ : ℂ)) =
      (Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ) := by
    have h := Complex.exp_mul_I (θ : ℂ)
    rw [mul_comm] at h
    simpa [Complex.ofReal_cos, Complex.ofReal_sin, mul_comm] using h
  have hexp_neg : Complex.exp (-Complex.I * (θ : ℂ)) =
      (Real.cos θ : ℂ) - Complex.I * (Real.sin θ : ℂ) := by
    have h := Complex.exp_mul_I (-(θ : ℂ))
    simp only [Complex.cos_neg, Complex.sin_neg] at h
    have heq : -(θ : ℂ) * Complex.I = -Complex.I * (θ : ℂ) := by ring
    rw [heq] at h
    simpa [Complex.ofReal_cos, Complex.ofReal_sin, sub_eq_add_neg, mul_comm] using h
  cases hy : y q <;> cases hx : x q <;>
    simp only [rDiag, rStarDiag, zDiag, hy, hx, Bool.false_eq_true, ↓reduceIte]
  · have h1 : Complex.exp (Complex.I * ↑(θ / 2)) * Complex.exp (-Complex.I * ↑(θ / 2)) = 1 := by
      rw [← Complex.exp_add]; simp
    calc
      Complex.exp (Complex.I * ↑(θ / 2)) * A y x * Complex.exp (-Complex.I * ↑(θ / 2))
        = (Complex.exp (Complex.I * ↑(θ / 2)) * Complex.exp (-Complex.I * ↑(θ / 2))) *
            A y x := by ring
      _ = A y x := by rw [h1, one_mul]
      _ = _ := by ring
  · have h1 : Complex.exp (Complex.I * ↑(θ / 2)) * Complex.exp (Complex.I * ↑(θ / 2)) =
        Complex.exp (Complex.I * (θ : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc
      Complex.exp (Complex.I * ↑(θ / 2)) * A y x * Complex.exp (Complex.I * ↑(θ / 2))
        = (Complex.exp (Complex.I * ↑(θ / 2)) * Complex.exp (Complex.I * ↑(θ / 2))) *
            A y x := by ring
      _ = ((Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ)) * A y x := by rw [h1, hexp_pos]
      _ = _ := by ring
  · have h1 : Complex.exp (-Complex.I * ↑(θ / 2)) * Complex.exp (-Complex.I * ↑(θ / 2)) =
        Complex.exp (-Complex.I * (θ : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc
      Complex.exp (-Complex.I * ↑(θ / 2)) * A y x * Complex.exp (-Complex.I * ↑(θ / 2))
        = (Complex.exp (-Complex.I * ↑(θ / 2)) * Complex.exp (-Complex.I * ↑(θ / 2))) *
            A y x := by ring
      _ = ((Real.cos θ : ℂ) - Complex.I * (Real.sin θ : ℂ)) * A y x := by rw [h1, hexp_neg]
      _ = _ := by ring
  · have h1 : Complex.exp (-Complex.I * ↑(θ / 2)) * Complex.exp (Complex.I * ↑(θ / 2)) = 1 := by
      rw [← Complex.exp_add]; simp
    calc
      Complex.exp (-Complex.I * ↑(θ / 2)) * A y x * Complex.exp (Complex.I * ↑(θ / 2))
        = (Complex.exp (-Complex.I * ↑(θ / 2)) * Complex.exp (Complex.I * ↑(θ / 2))) *
            A y x := by ring
      _ = A y x := by rw [h1, one_mul]
      _ = _ := by ring

end Papers.arxiv_2608_02325
