module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miroslav Korbelář, Jiří Tolar, "Structure
   of Clifford groups of composite finite quantum systems", arXiv:2606.08215 (v1),
   https://arxiv.org/abs/2606.08215. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_08215.PauliOperators

/-!
# Multipartite Kronecker Products and Weyl Operators

This module formalizes $k$-fold Kronecker products on `MultiIdx d`, composite Weyl operators
$W(a, b) = \bigotimes_{i=1}^k P_{d_i}^{a_i} Q_{d_i}^{b_i}$, their multiplication and inverse
laws, Hilbert–Schmidt trace orthogonality, and normal-form uniqueness $\lambda W(a, b)$.

All results in this module are proved unconditionally under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2606.08215».MultiIdx`: configuration multi-index type
  $\prod_{i=1}^k \mathbb{Z}_{d_i}$.
* `Papers.«arxiv-2606.08215».kronProd`, `Papers.«arxiv-2606.08215».kronUnit`: $k$-fold Kronecker
  products on matrices and unitaries.
* `Papers.«arxiv-2606.08215».weylOp`: composite Weyl operator $W(a, b)$ in
  $\mathrm{U}(\prod_i d_i)$.
* `Papers.«arxiv-2606.08215».weylOp_mul`, `Papers.«arxiv-2606.08215».weylOp_inv`: group-law
  identities for composite Weyl operators.
* `Papers.«arxiv-2606.08215».trace_weylOp_ortho`,
  `Papers.«arxiv-2606.08215».scalarUnit_mul_weylOp_eq_iff`: trace orthogonality and uniqueness of
  the normal form $\lambda W(a, b)$.

## Source correspondence

* `arXiv:2606.08215v1`, Section 2 (lines 228–240): $k$-fold Kronecker products of generalized
  Pauli operators, trace orthogonality, and uniqueness of normal forms.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2606_08215

open scoped Matrix

/-- Configuration multi-index type $\prod_{i=1}^k \mathbb{Z}_{d_i}$ for a $k$-partite system. -/
abbrev MultiIdx {k : ℕ} (d : Fin k → ℕ) := (i : Fin k) → Fin (d i)

/-- The $k$-fold Kronecker product $\bigotimes_{i=1}^k M_i$ on `MultiIdx d`. -/
def kronProd {k : ℕ} {d : Fin k → ℕ}
    (M : (i : Fin k) → Matrix (Fin (d i)) (Fin (d i)) ℂ) :
    Matrix (MultiIdx d) (MultiIdx d) ℂ :=
  Matrix.of fun x y ↦ ∏ i, M i (x i) (y i)

/-- Explicit matrix constructor formula for `kronProd`. -/
theorem kronProd_def {k : ℕ} {d : Fin k → ℕ}
    (M : (i : Fin k) → Matrix (Fin (d i)) (Fin (d i)) ℂ) :
    kronProd M = Matrix.of fun x y ↦ ∏ i, M i (x i) (y i) := by rfl

/-- Entrywise product formula for `kronProd`. -/
@[simp]
theorem kronProd_apply {k : ℕ} {d : Fin k → ℕ}
    (M : (i : Fin k) → Matrix (Fin (d i)) (Fin (d i)) ℂ) (x y : MultiIdx d) :
    kronProd M x y = ∏ i, M i (x i) (y i) := by rfl

/-- The $k$-fold Kronecker product of identity matrices is the identity matrix. -/
@[simp]
theorem kronProd_one {k : ℕ} {d : Fin k → ℕ} :
    kronProd (fun i : Fin k ↦ (1 : Matrix (Fin (d i)) (Fin (d i)) ℂ)) = 1 := by
  ext x y
  simp only [kronProd_apply, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy
    simp
  · simp only [hxy, ↓reduceIte]
    rcases Function.ne_iff.mp hxy with ⟨i, hi⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right_iff.mpr fun h ↦ (hi h).elim)

/-- Mixed-product property $(\bigotimes_i M_i)(\bigotimes_i N_i) = \bigotimes_i (M_i N_i)$. -/
theorem kronProd_mul {k : ℕ} {d : Fin k → ℕ}
    (M N : (i : Fin k) → Matrix (Fin (d i)) (Fin (d i)) ℂ) :
    kronProd M * kronProd N = kronProd fun i ↦ M i * N i := by
  ext x y
  simp only [Matrix.mul_apply, kronProd_apply]
  simp_rw [← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum fun i l ↦ M i (x i) l * N i l (y i)).symm

/-- Conjugate transpose distributes across `kronProd`. -/
theorem kronProd_conjTranspose {k : ℕ} {d : Fin k → ℕ}
    (M : (i : Fin k) → Matrix (Fin (d i)) (Fin (d i)) ℂ) :
    (kronProd M)ᴴ = kronProd fun i ↦ (M i)ᴴ := by
  ext x y
  simp [Matrix.conjTranspose_apply, star_prod]

/-- The trace of a $k$-fold Kronecker product equals the product of the factor traces. -/
theorem kronProd_trace {k : ℕ} {d : Fin k → ℕ}
    (M : (i : Fin k) → Matrix (Fin (d i)) (Fin (d i)) ℂ) :
    Matrix.trace (kronProd M) = ∏ i, Matrix.trace (M i) := by
  simp only [Matrix.trace, Matrix.diag_apply, kronProd_apply]
  exact (Fintype.prod_sum fun i r ↦ M i r r).symm

/-- Scaling a single tensor factor scales `kronProd`. -/
theorem kronProd_update_smul {k : ℕ} {d : Fin k → ℕ}
    (M : (i : Fin k) → Matrix (Fin (d i)) (Fin (d i)) ℂ) (s : Fin k) (c : ℂ) :
    kronProd (Function.update M s (c • M s)) = c • kronProd M := by
  ext x y
  simp only [kronProd_apply, Matrix.smul_apply, smul_eq_mul]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s)]
  simp only [Function.update_self, Matrix.smul_apply, smul_eq_mul, mul_assoc]
  congr 2
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have his : i ≠ s := (Finset.mem_erase.mp hi).1
  simp [his]

/-- The $k$-fold Kronecker product $\bigotimes_{i=1}^k U_i \in \mathrm{U}(\prod_i d_i)$ of unitary
matrices. -/
def kronUnit {k : ℕ} {d : Fin k → ℕ}
    (U : (i : Fin k) → Matrix.unitaryGroup (Fin (d i)) ℂ) :
    Matrix.unitaryGroup (MultiIdx d) ℂ :=
  ⟨kronProd fun i ↦ (U i).1, by
    rw [Matrix.mem_unitaryGroup_iff']
    simp only [Matrix.star_eq_conjTranspose, kronProd_conjTranspose, kronProd_mul]
    have hcomp : (fun i ↦ (U i).1ᴴ * (U i).1) = fun _ ↦ 1 := by
      funext i
      simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self (U i)
    rw [hcomp, kronProd_one]⟩

/-- Underlying matrix of `kronUnit U`. -/
@[simp]
theorem kronUnit_val {k : ℕ} {d : Fin k → ℕ}
    (U : (i : Fin k) → Matrix.unitaryGroup (Fin (d i)) ℂ) :
    (kronUnit U).1 = kronProd fun i ↦ (U i).1 := by rfl

/-- The Kronecker product of identity unitaries is the identity unitary. -/
@[simp]
theorem kronUnit_one {k : ℕ} {d : Fin k → ℕ} :
    kronUnit (fun i : Fin k ↦ (1 : Matrix.unitaryGroup (Fin (d i)) ℂ)) = 1 :=
  Subtype.ext kronProd_one

/-- Mixed-product property for unitary Kronecker products. -/
@[simp]
theorem kronUnit_mul {k : ℕ} {d : Fin k → ℕ}
    (U V : (i : Fin k) → Matrix.unitaryGroup (Fin (d i)) ℂ) :
    kronUnit U * kronUnit V = kronUnit fun i ↦ U i * V i :=
  Subtype.ext (kronProd_mul _ _)

/-- Inversion distributes across unitary Kronecker products. -/
@[simp]
theorem kronUnit_inv {k : ℕ} {d : Fin k → ℕ}
    (U : (i : Fin k) → Matrix.unitaryGroup (Fin (d i)) ℂ) :
    (kronUnit U)⁻¹ = kronUnit fun i ↦ (U i)⁻¹ := by
  apply mul_left_cancel (a := kronUnit U)
  rw [mul_inv_cancel, kronUnit_mul]
  simp

/-- Composite Weyl operator $W(a, b) = \bigotimes_{i=1}^k P_{d_i}^{a_i} Q_{d_i}^{b_i}$. -/
noncomputable def weylOp {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)] (a b : Fin k → ℤ) :
    Matrix.unitaryGroup (MultiIdx d) ℂ :=
  kronUnit fun i ↦ pauliP (d i) ^ a i * pauliQ (d i) ^ b i

/-- Explicit Kronecker-product formula for the composite Weyl operator $W(a, b)$. -/
theorem weylOp_def {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)] (a b : Fin k → ℤ) :
    weylOp d a b = kronUnit fun i ↦ pauliP (d i) ^ a i * pauliQ (d i) ^ b i := by rfl

/-- At zero phase-space displacement, $W(0, 0) = 1$. -/
@[simp]
theorem weylOp_zero {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)] :
    weylOp d 0 0 = 1 := by
  simp [weylOp_def]

/-- Congruence invariance of $W(a, b)$ modulo the subsystem dimensions $d_i$. -/
theorem weylOp_congr {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)] {a₁ b₁ a₂ b₂ : Fin k → ℤ}
    (ha : ∀ i, (a₁ i : ZMod (d i)) = a₂ i) (hb : ∀ i, (b₁ i : ZMod (d i)) = b₂ i) :
    weylOp d a₁ b₁ = weylOp d a₂ b₂ := by
  rw [weylOp_def, weylOp_def]
  congr 1
  funext i
  rw [pauliP_zpow_congr (d i) (ha i), pauliQ_zpow_congr (d i) (hb i)]

/-- Product law for composite Weyl operators
$W(a_1, b_1) W(a_2, b_2) = (\prod_{i=1}^k \omega_{d_i}^{a_{2,i} b_{1,i}}) W(a_1 + a_2, b_1 + b_2)$.
-/
theorem weylOp_mul {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)] (a₁ b₁ a₂ b₂ : Fin k → ℤ) :
    weylOp d a₁ b₁ * weylOp d a₂ b₂ =
      scalarUnit (MultiIdx d)
        ⟨∏ i, (omega (d i)) ^ (a₂ i * b₁ i),
          Submonoid.prod_mem _ fun i _ ↦ omega_zpow_mem_unitary (d i) _⟩ *
      weylOp d (a₁ + a₂) (b₁ + b₂) := by
  apply Subtype.ext
  simp only [weylOp_def, kronUnit_mul, kronUnit_val, pauli_weyl_mul, omegaUnit_def,
    scalarUnit_zpow, Submonoid.coe_mul, Unitary.coe_zpow, scalarUnit_val, Pi.add_apply,
    smul_mul_assoc, one_mul]
  have hprod : ∀ s : Finset (Fin k),
      kronProd (fun i ↦
        (if i ∈ s then ((omega (d i)) ^ (a₂ i * b₁ i) : ℂ) else 1) •
          (pauliP (d i) ^ (a₁ i + a₂ i) * pauliQ (d i) ^ (b₁ i + b₂ i)).1) =
      (∏ i ∈ s, (omega (d i)) ^ (a₂ i * b₁ i)) •
        kronProd (fun i ↦ (pauliP (d i) ^ (a₁ i + a₂ i) * pauliQ (d i) ^ (b₁ i + b₂ i)).1) := by
    intro s
    induction s using Finset.induction with
    | empty =>
      simp
    | insert a s ha ih =>
      have hupd :
          (fun i ↦ (if i ∈ insert a s then ((omega (d i)) ^ (a₂ i * b₁ i) : ℂ) else 1) •
            (pauliP (d i) ^ (a₁ i + a₂ i) * pauliQ (d i) ^ (b₁ i + b₂ i)).1) =
          Function.update
            (fun i ↦ (if i ∈ s then ((omega (d i)) ^ (a₂ i * b₁ i) : ℂ) else 1) •
              (pauliP (d i) ^ (a₁ i + a₂ i) * pauliQ (d i) ^ (b₁ i + b₂ i)).1)
            a
            (((omega (d a)) ^ (a₂ a * b₁ a) : ℂ) •
              ((if a ∈ s then ((omega (d a)) ^ (a₂ a * b₁ a) : ℂ) else 1) •
                (pauliP (d a) ^ (a₁ a + a₂ a) * pauliQ (d a) ^ (b₁ a + b₂ a)).1)) := by
        funext i
        by_cases hia : i = a
        · subst hia
          simp [ha]
        · simp [hia]
      rw [hupd, kronProd_update_smul, ih, Finset.prod_insert ha, smul_smul]
  simpa using hprod Finset.univ

/-- Inverse formula for composite Weyl operators
$W(a, b)^{-1} = (\prod_{i=1}^k \omega_{d_i}^{a_i b_i}) W(-a, -b)$. -/
theorem weylOp_inv {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)] (a b : Fin k → ℤ) :
    (weylOp d a b)⁻¹ =
      scalarUnit (MultiIdx d)
        ⟨∏ i, (omega (d i)) ^ (a i * b i),
          Submonoid.prod_mem _ fun i _ ↦ omega_zpow_mem_unitary (d i) _⟩ *
      weylOp d (-a) (-b) := by
  apply mul_left_cancel (a := weylOp d a b)
  rw [mul_inv_cancel, ← mul_assoc, ← scalarUnit_comm (MultiIdx d) _ (weylOp d a b), mul_assoc,
    weylOp_mul]
  simp only [add_neg_cancel, weylOp_zero, mul_one, scalarUnit_mul]
  rw [← scalarUnit_one]
  congr 1
  apply Subtype.ext
  simp only [Submonoid.coe_mul, OneMemClass.coe_one, ← Finset.prod_mul_distrib]
  symm
  refine Finset.prod_eq_one fun i _ ↦ ?_
  rw [Pi.neg_apply, neg_mul, zpow_neg, mul_inv_cancel₀ (zpow_ne_zero _ (omega_ne_zero (d i)))]

/-- Hilbert–Schmidt trace orthogonality of composite Weyl operators $W(a, b)$. -/
theorem trace_weylOp_ortho {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)]
    (a₁ b₁ a₂ b₂ : Fin k → ℤ) :
    Matrix.trace ((weylOp d a₁ b₁).1ᴴ * (weylOp d a₂ b₂).1) =
      if (∀ i, (a₁ i : ZMod (d i)) = a₂ i ∧ (b₁ i : ZMod (d i)) = b₂ i) then
        (∏ i, (d i : ℂ))
      else 0 := by
  rw [weylOp_def, weylOp_def, kronUnit_val, kronUnit_val, kronProd_conjTranspose,
    kronProd_mul, kronProd_trace]
  simp_rw [trace_pauli_ortho]
  by_cases h : ∀ i, (a₁ i : ZMod (d i)) = a₂ i ∧ (b₁ i : ZMod (d i)) = b₂ i
  · simp [h]
  · rw [ite_eq_right_iff.mpr fun hc ↦ (h hc).elim]
    push Not at h
    obtain ⟨i, hi⟩ := h
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [ite_eq_right_iff.mpr fun hc ↦ (hi hc.1 hc.2).elim]

/-- Trace of a composite Weyl operator $W(a, b)$: nonzero only on the zero phase-space coset. -/
theorem trace_weylOp {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)] (a b : Fin k → ℤ) :
    Matrix.trace (weylOp d a b).1 =
      if (∀ i, (a i : ZMod (d i)) = 0 ∧ (b i : ZMod (d i)) = 0) then
        (∏ i, (d i : ℂ))
      else 0 := by
  have h := trace_weylOp_ortho d 0 0 a b
  simp only [weylOp_zero, Submonoid.coe_one, Matrix.conjTranspose_one, one_mul,
    Pi.zero_apply, Int.cast_zero] at h
  rw [h]
  exact if_congr (forall_congr' fun i ↦ and_congr eq_comm eq_comm) rfl rfl

/-- Uniqueness of the Heisenberg normal form $\lambda W(a, b)$: scalar phase and modular
exponents are uniquely determined. -/
theorem scalarUnit_mul_weylOp_eq_iff {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)]
    (z₁ z₂ : unitary ℂ) (a₁ b₁ a₂ b₂ : Fin k → ℤ) :
    scalarUnit (MultiIdx d) z₁ * weylOp d a₁ b₁ =
      scalarUnit (MultiIdx d) z₂ * weylOp d a₂ b₂ ↔
      z₁ = z₂ ∧ ∀ i, (a₁ i : ZMod (d i)) = a₂ i ∧ (b₁ i : ZMod (d i)) = b₂ i := by
  constructor
  · intro h
    have htr := congrArg (fun U : Matrix.unitaryGroup (MultiIdx d) ℂ ↦
      Matrix.trace ((weylOp d a₁ b₁).1ᴴ * U.1)) h
    simp only [Submonoid.coe_mul, scalarUnit_val, smul_mul_assoc, one_mul, mul_smul_comm,
      Matrix.trace_smul, smul_eq_mul, trace_weylOp_ortho] at htr
    simp only [and_self, implies_true, ↓reduceIte] at htr
    have hprod_ne : (∏ i, (d i : ℂ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (NeZero.ne (d i))
    have hz₁_ne : z₁.1 ≠ 0 := right_ne_zero_of_mul_eq_one (Unitary.coe_star_mul_self z₁)
    by_cases hab : ∀ i, (a₁ i : ZMod (d i)) = a₂ i ∧ (b₁ i : ZMod (d i)) = b₂ i
    · rw [ite_eq_left_iff.mpr fun hc ↦ (hc hab).elim] at htr
      exact ⟨Subtype.ext (mul_right_cancel₀ hprod_ne htr), hab⟩
    · rw [ite_eq_right_iff.mpr fun hc ↦ (hab hc).elim, mul_zero] at htr
      exact (mul_ne_zero hz₁_ne hprod_ne htr).elim
  · rintro ⟨rfl, hab⟩
    rw [weylOp_congr d (fun i ↦ (hab i).1) (fun i ↦ (hab i).2)]

end Papers.arxiv_2606_08215
